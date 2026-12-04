module

public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ComplexDeriv

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Jacobi Elliptic Solutions to the Cubic Anharmonic Oscillator

This module establishes the complex and real Jacobi elliptic `sn` solutions to the undamped
cubic anharmonic oscillator `y'' = 8 * β₁ * (β₀ * y + β₁ * y ^ 3)`:

1. `JacobiElliptic.anharmonicSnSol`, its first derivative `hasDerivAt_anharmonicSnSol`, its second
   derivative `hasDerivAt_deriv_anharmonicSnSol`, and the algebraic first-integral modulus relation
   `anharmonicSnSol_modulus_relation` on the analyticity strip
   `{t : ℝ | |(lam * (t : ℂ) + ρ).im| < legendreK (complementaryModulus k)}`.
2. The real specialization `JacobiElliptic.realAnharmonicSnSol`, its real derivatives
   `hasDerivAt_realAnharmonicSnSol` and `hasDerivAt_deriv_realAnharmonicSnSol`, and the real
   modulus relation `realAnharmonicSnSol_modulus_relation` for all `t : ℝ`.
3. Initial-value parameter existence `JacobiElliptic.exists_real_anharmonicSnSol_of_ivp` (and
   `exists_realAnharmonicSnSol_ivp`) in the oscillatory potential well `β₀ > 0`, `β₁ < 0`,
   `y₀ ^ 2 < -β₀ / β₁`, and `0 < yd₀ ^ 2 - 8 * β₀ * β₁ * y₀ ^ 2 - 4 * β₁ ^ 2 * y₀ ^ 4 < 4 * β₀ ^ 2`.

All results are proved from standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter Set Topology
open scoped Real

namespace JacobiElliptic

open TauCeti.Real

/-! ### Complex Jacobi elliptic `sn` solutions -/

/-- Complex Jacobi elliptic `sn` ansatz `t ↦ μ * complexJacobiSn k (lam * (t : ℂ) + ρ)` for the
cubic anharmonic oscillator. -/
def anharmonicSnSol (k : ℝ) (lam μ ρ : ℂ) (t : ℝ) : ℂ :=
  μ * complexJacobiSn k (lam * (t : ℂ) + ρ)

@[simp]
theorem anharmonicSnSol_def (k : ℝ) (lam μ ρ : ℂ) (t : ℝ) :
    anharmonicSnSol k lam μ ρ t = μ * complexJacobiSn k (lam * (t : ℂ) + ρ) := by
  unfold anharmonicSnSol
  rfl

private lemma one_add_ofReal_sq_ne_zero (k : ℝ) : (1 : ℂ) + (k : ℂ) ^ 2 ≠ 0 := by
  have hpos : (0 : ℝ) < 1 + k ^ 2 := by positivity
  exact_mod_cast hpos.ne'

private lemma isOpen_anharmonicStrip (k : ℝ) (lam ρ : ℂ) :
    IsOpen {t : ℝ | |(lam * (t : ℂ) + ρ).im| < legendreK (complementaryModulus k)} := by
  have hcont : Continuous fun t : ℝ ↦ (lam * (t : ℂ) + ρ).im :=
    Complex.continuous_im.comp
      ((continuous_const.mul Complex.continuous_ofReal).add continuous_const)
  have hset : {t : ℝ | |(lam * (t : ℂ) + ρ).im| < legendreK (complementaryModulus k)} =
      (fun t : ℝ ↦ (lam * (t : ℂ) + ρ).im) ⁻¹'
        Ioo (-legendreK (complementaryModulus k)) (legendreK (complementaryModulus k)) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo, abs_lt]
  rw [hset]
  exact isOpen_Ioo.preimage hcont

private lemma complex_param_identities {k : ℝ} {β₀ β₁ lam μ : ℂ} (hβ₁ : β₁ ≠ 0)
    (hlam : lam ^ 2 = -8 * β₀ * β₁ / (1 + (k : ℂ) ^ 2))
    (hμ : μ ^ 2 = -2 * β₀ * (k : ℂ) ^ 2 / (β₁ * (1 + (k : ℂ) ^ 2))) :
    lam ^ 2 * (1 + (k : ℂ) ^ 2) = -8 * β₀ * β₁ ∧
    lam ^ 2 * (k : ℂ) ^ 2 = 4 * β₁ ^ 2 * μ ^ 2 ∧
    μ ^ 2 * lam ^ 2 * (1 + (k : ℂ) ^ 2) ^ 2 = (4 * β₀) ^ 2 * (k : ℂ) ^ 2 := by
  have h1k : (1 : ℂ) + (k : ℂ) ^ 2 ≠ 0 := one_add_ofReal_sq_ne_zero k
  have hlam_eq : lam ^ 2 * (1 + (k : ℂ) ^ 2) = -8 * β₀ * β₁ := by
    rw [hlam, div_mul_cancel₀ _ h1k]
  have hμ_eq : μ ^ 2 * (β₁ * (1 + (k : ℂ) ^ 2)) = -2 * β₀ * (k : ℂ) ^ 2 := by
    rw [hμ, div_mul_cancel₀ _ (mul_ne_zero hβ₁ h1k)]
  have h2 : lam ^ 2 * (k : ℂ) ^ 2 = 4 * β₁ ^ 2 * μ ^ 2 := by
    have hmul : (lam ^ 2 * (k : ℂ) ^ 2 - 4 * β₁ ^ 2 * μ ^ 2) * (1 + (k : ℂ) ^ 2) = 0 := by
      calc (lam ^ 2 * (k : ℂ) ^ 2 - 4 * β₁ ^ 2 * μ ^ 2) * (1 + (k : ℂ) ^ 2)
          = (lam ^ 2 * (1 + (k : ℂ) ^ 2)) * (k : ℂ) ^ 2 -
              4 * β₁ * (μ ^ 2 * (β₁ * (1 + (k : ℂ) ^ 2))) := by ring
        _ = (-8 * β₀ * β₁) * (k : ℂ) ^ 2 - 4 * β₁ * (-2 * β₀ * (k : ℂ) ^ 2) := by
              rw [hlam_eq, hμ_eq]
        _ = 0 := by ring
    exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right h1k)
  have h3 : μ ^ 2 * lam ^ 2 * (1 + (k : ℂ) ^ 2) ^ 2 = (4 * β₀) ^ 2 * (k : ℂ) ^ 2 := by
    have hmul : β₁ * (μ ^ 2 * lam ^ 2 * (1 + (k : ℂ) ^ 2) ^ 2) =
        β₁ * ((4 * β₀) ^ 2 * (k : ℂ) ^ 2) := by
      calc β₁ * (μ ^ 2 * lam ^ 2 * (1 + (k : ℂ) ^ 2) ^ 2)
          = (μ ^ 2 * (β₁ * (1 + (k : ℂ) ^ 2))) * (lam ^ 2 * (1 + (k : ℂ) ^ 2)) := by ring
        _ = (-2 * β₀ * (k : ℂ) ^ 2) * (-8 * β₀ * β₁) := by rw [hμ_eq, hlam_eq]
        _ = β₁ * ((4 * β₀) ^ 2 * (k : ℂ) ^ 2) := by ring
    exact mul_left_cancel₀ hβ₁ hmul
  exact ⟨hlam_eq, h2, h3⟩

/-- First time derivative of `anharmonicSnSol` on the analyticity strip. -/
theorem hasDerivAt_anharmonicSnSol {k : ℝ} (hk : k ^ 2 < 1) {lam μ ρ : ℂ} {t : ℝ}
    (ht : |(lam * (t : ℂ) + ρ).im| < legendreK (complementaryModulus k)) :
    HasDerivAt (anharmonicSnSol k lam μ ρ)
      (μ * lam * complexJacobiCn k (lam * (t : ℂ) + ρ) *
        complexJacobiDn k (lam * (t : ℂ) + ρ)) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ lam * (s : ℂ) + ρ) lam t := by
    simpa using (((hasDerivAt_id t).ofReal_comp.const_mul lam).add_const ρ)
  have hsn := (hasDerivAt_complexJacobiSn hk ht).comp t harg
  have hfun : (fun s : ℝ ↦ μ * complexJacobiSn k (lam * (s : ℂ) + ρ)) =
      anharmonicSnSol k lam μ ρ :=
    funext fun s ↦ (anharmonicSnSol_def k lam μ ρ s).symm
  rw [← hfun]
  refine (hsn.const_mul μ).congr_deriv ?_
  ring

/-- Second time derivative of `anharmonicSnSol` solving `y'' = 8 * β₁ * (β₀ * y + β₁ * y ^ 3)`
on the analyticity strip. -/
theorem hasDerivAt_deriv_anharmonicSnSol {k : ℝ} (hk : k ^ 2 < 1) {β₀ β₁ lam μ ρ : ℂ}
    (hβ₁ : β₁ ≠ 0) (hlam : lam ^ 2 = -8 * β₀ * β₁ / (1 + (k : ℂ) ^ 2))
    (hμ : μ ^ 2 = -2 * β₀ * (k : ℂ) ^ 2 / (β₁ * (1 + (k : ℂ) ^ 2))) {t : ℝ}
    (ht : |(lam * (t : ℂ) + ρ).im| < legendreK (complementaryModulus k)) :
    HasDerivAt (deriv (anharmonicSnSol k lam μ ρ))
      (8 * β₁ * (β₀ * anharmonicSnSol k lam μ ρ t +
        β₁ * anharmonicSnSol k lam μ ρ t ^ 3)) t := by
  let f : ℝ → ℂ := fun s ↦
    μ * lam * complexJacobiCn k (lam * (s : ℂ) + ρ) *
      complexJacobiDn k (lam * (s : ℂ) + ρ)
  have heq : deriv (anharmonicSnSol k lam μ ρ) =ᶠ[𝓝 t] f := by
    filter_upwards [(isOpen_anharmonicStrip k lam ρ).mem_nhds ht] with s hs
    exact (hasDerivAt_anharmonicSnSol hk hs).deriv
  have harg : HasDerivAt (fun s : ℝ ↦ lam * (s : ℂ) + ρ) lam t := by
    simpa using (((hasDerivAt_id t).ofReal_comp.const_mul lam).add_const ρ)
  have hcn := (hasDerivAt_complexJacobiCn hk ht).comp t harg
  have hdn := (hasDerivAt_complexJacobiDn hk ht).comp t harg
  obtain ⟨hlam_eq, hk2_eq, _⟩ := complex_param_identities hβ₁ hlam hμ
  have h1 := complexJacobiSn_sq_add_complexJacobiCn_sq hk ht
  have h2 := complexJacobiDn_sq_add_sq_mul_complexJacobiSn_sq hk ht
  have hf : HasDerivAt f
      (8 * β₁ * (β₀ * anharmonicSnSol k lam μ ρ t +
        β₁ * anharmonicSnSol k lam μ ρ t ^ 3)) t := by
    refine ((hcn.const_mul (μ * lam)).mul hdn).congr_deriv ?_
    dsimp only [Function.comp_apply]
    set sn := complexJacobiSn k (lam * (t : ℂ) + ρ)
    set cn := complexJacobiCn k (lam * (t : ℂ) + ρ)
    set dn := complexJacobiDn k (lam * (t : ℂ) + ρ)
    have hcn2 : cn ^ 2 = 1 - sn ^ 2 := eq_sub_of_add_eq' h1
    have hdn2 : dn ^ 2 = 1 - (k : ℂ) ^ 2 * sn ^ 2 := eq_sub_of_add_eq h2
    calc μ * lam * (-sn * dn * lam) * dn + μ * lam * cn * (-(k : ℂ) ^ 2 * sn * cn * lam)
        = -μ * lam ^ 2 * sn * (dn ^ 2 + (k : ℂ) ^ 2 * cn ^ 2) := by ring
      _ = -μ * lam ^ 2 * sn * ((1 - (k : ℂ) ^ 2 * sn ^ 2) + (k : ℂ) ^ 2 * (1 - sn ^ 2)) := by
            rw [hdn2, hcn2]
      _ = -(lam ^ 2 * (1 + (k : ℂ) ^ 2)) * (μ * sn) +
            2 * (lam ^ 2 * (k : ℂ) ^ 2) * μ * sn ^ 3 := by ring
      _ = -(-8 * β₀ * β₁) * (μ * sn) + 2 * (4 * β₁ ^ 2 * μ ^ 2) * μ * sn ^ 3 := by
            rw [hlam_eq, hk2_eq]
      _ = 8 * β₁ * (β₀ * anharmonicSnSol k lam μ ρ t +
            β₁ * anharmonicSnSol k lam μ ρ t ^ 3) := by
            rw [anharmonicSnSol_def]; ring
  exact hf.congr_of_eventuallyEq heq

/-- First-integral algebraic relation along `anharmonicSnSol` at any time in the strip. -/
theorem anharmonicSnSol_first_integral {k : ℝ} (hk : k ^ 2 < 1) {β₀ β₁ lam μ ρ : ℂ}
    (hβ₁ : β₁ ≠ 0) (hlam : lam ^ 2 = -8 * β₀ * β₁ / (1 + (k : ℂ) ^ 2))
    (hμ : μ ^ 2 = -2 * β₀ * (k : ℂ) ^ 2 / (β₁ * (1 + (k : ℂ) ^ 2))) {t : ℝ}
    (ht : |(lam * (t : ℂ) + ρ).im| < legendreK (complementaryModulus k)) :
    (deriv (anharmonicSnSol k lam μ ρ) t ^ 2 -
        8 * β₀ * β₁ * anharmonicSnSol k lam μ ρ t ^ 2 -
        (2 * β₁) ^ 2 * anharmonicSnSol k lam μ ρ t ^ 4) * (1 + (k : ℂ) ^ 2) ^ 2 =
      (4 * β₀) ^ 2 * (k : ℂ) ^ 2 := by
  have hderiv := (hasDerivAt_anharmonicSnSol hk (μ := μ) ht).deriv
  obtain ⟨hlam_eq, hk2_eq, hmul_eq⟩ := complex_param_identities hβ₁ hlam hμ
  have h1 := complexJacobiSn_sq_add_complexJacobiCn_sq hk ht
  have h2 := complexJacobiDn_sq_add_sq_mul_complexJacobiSn_sq hk ht
  set sn := complexJacobiSn k (lam * (t : ℂ) + ρ)
  set cn := complexJacobiCn k (lam * (t : ℂ) + ρ)
  set dn := complexJacobiDn k (lam * (t : ℂ) + ρ)
  have hcn2 : cn ^ 2 = 1 - sn ^ 2 := eq_sub_of_add_eq' h1
  have hdn2 : dn ^ 2 = 1 - (k : ℂ) ^ 2 * sn ^ 2 := eq_sub_of_add_eq h2
  rw [hderiv, anharmonicSnSol_def]
  calc ((μ * lam * cn * dn) ^ 2 - 8 * β₀ * β₁ * (μ * sn) ^ 2 -
          (2 * β₁) ^ 2 * (μ * sn) ^ 4) * (1 + (k : ℂ) ^ 2) ^ 2
      = (μ ^ 2 * lam ^ 2 * cn ^ 2 * dn ^ 2 - 8 * β₀ * β₁ * μ ^ 2 * sn ^ 2 -
          4 * β₁ ^ 2 * μ ^ 4 * sn ^ 4) * (1 + (k : ℂ) ^ 2) ^ 2 := by ring
    _ = (μ ^ 2 * lam ^ 2 * (1 - sn ^ 2) * (1 - (k : ℂ) ^ 2 * sn ^ 2) -
          8 * β₀ * β₁ * μ ^ 2 * sn ^ 2 - 4 * β₁ ^ 2 * μ ^ 4 * sn ^ 4) *
          (1 + (k : ℂ) ^ 2) ^ 2 := by rw [hcn2, hdn2]
    _ = μ ^ 2 * lam ^ 2 * (1 + (k : ℂ) ^ 2) ^ 2 -
          μ ^ 2 * sn ^ 2 * (1 + (k : ℂ) ^ 2) ^ 2 *
            (lam ^ 2 * (1 + (k : ℂ) ^ 2) + 8 * β₀ * β₁) +
          μ ^ 2 * sn ^ 4 * (1 + (k : ℂ) ^ 2) ^ 2 *
            (lam ^ 2 * (k : ℂ) ^ 2 - 4 * β₁ ^ 2 * μ ^ 2) := by ring
    _ = (4 * β₀) ^ 2 * (k : ℂ) ^ 2 := by rw [hmul_eq, hlam_eq, hk2_eq]; ring

/-- First-order conservation / modulus algebraic relation at `t = 0` for `anharmonicSnSol`. -/
theorem anharmonicSnSol_modulus_relation {k : ℝ} (hk : k ^ 2 < 1) {β₀ β₁ lam μ ρ : ℂ}
    (hβ₁ : β₁ ≠ 0) (hlam : lam ^ 2 = -8 * β₀ * β₁ / (1 + (k : ℂ) ^ 2))
    (hμ : μ ^ 2 = -2 * β₀ * (k : ℂ) ^ 2 / (β₁ * (1 + (k : ℂ) ^ 2)))
    (hρ : |ρ.im| < legendreK (complementaryModulus k)) :
    (deriv (anharmonicSnSol k lam μ ρ) 0 ^ 2 -
        8 * β₀ * β₁ * anharmonicSnSol k lam μ ρ 0 ^ 2 -
        (2 * β₁) ^ 2 * anharmonicSnSol k lam μ ρ 0 ^ 4) * (1 + (k : ℂ) ^ 2) ^ 2 =
      (4 * β₀) ^ 2 * (k : ℂ) ^ 2 := by
  simpa using anharmonicSnSol_first_integral hk hβ₁ hlam hμ (t := 0) (by simpa using hρ)

/-! ### Real Jacobi elliptic `sn` specialization and initial-value solvability -/

/-- Real Jacobi elliptic `sn` ansatz `t ↦ μ * jacobiSn k (lam * t + ρ)` for the cubic
anharmonic oscillator. -/
def realAnharmonicSnSol (k lam μ ρ t : ℝ) : ℝ :=
  μ * jacobiSn k (lam * t + ρ)

@[simp]
theorem realAnharmonicSnSol_def (k lam μ ρ t : ℝ) :
    realAnharmonicSnSol k lam μ ρ t = μ * jacobiSn k (lam * t + ρ) := by
  unfold realAnharmonicSnSol
  rfl

/-- Complexification agreement between `anharmonicSnSol` and `realAnharmonicSnSol`. -/
theorem anharmonicSnSol_ofReal {k : ℝ} (hk : k ^ 2 < 1) (lam μ ρ t : ℝ) :
    anharmonicSnSol k (lam : ℂ) (μ : ℂ) (ρ : ℂ) t = (realAnharmonicSnSol k lam μ ρ t : ℂ) := by
  simp only [anharmonicSnSol_def, realAnharmonicSnSol_def, Complex.ofReal_mul]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_add, complexJacobiSn_ofReal hk]

private lemma real_param_identities {k β₀ β₁ lam μ : ℝ} (hβ₁ : β₁ ≠ 0)
    (hlam : lam ^ 2 = -8 * β₀ * β₁ / (1 + k ^ 2))
    (hμ : μ ^ 2 = -2 * β₀ * k ^ 2 / (β₁ * (1 + k ^ 2))) :
    lam ^ 2 * (1 + k ^ 2) = -8 * β₀ * β₁ ∧
    lam ^ 2 * k ^ 2 = 4 * β₁ ^ 2 * μ ^ 2 ∧
    μ ^ 2 * lam ^ 2 * (1 + k ^ 2) ^ 2 = (4 * β₀) ^ 2 * k ^ 2 := by
  have h1k : 1 + k ^ 2 ≠ 0 := by positivity
  have hlam_eq : lam ^ 2 * (1 + k ^ 2) = -8 * β₀ * β₁ := by
    rw [hlam, div_mul_cancel₀ _ h1k]
  have hμ_eq : μ ^ 2 * (β₁ * (1 + k ^ 2)) = -2 * β₀ * k ^ 2 := by
    rw [hμ, div_mul_cancel₀ _ (mul_ne_zero hβ₁ h1k)]
  have h2 : lam ^ 2 * k ^ 2 = 4 * β₁ ^ 2 * μ ^ 2 := by
    have hmul : (lam ^ 2 * k ^ 2 - 4 * β₁ ^ 2 * μ ^ 2) * (1 + k ^ 2) = 0 := by
      calc (lam ^ 2 * k ^ 2 - 4 * β₁ ^ 2 * μ ^ 2) * (1 + k ^ 2)
          = (lam ^ 2 * (1 + k ^ 2)) * k ^ 2 -
              4 * β₁ * (μ ^ 2 * (β₁ * (1 + k ^ 2))) := by ring
        _ = (-8 * β₀ * β₁) * k ^ 2 - 4 * β₁ * (-2 * β₀ * k ^ 2) := by rw [hlam_eq, hμ_eq]
        _ = 0 := by ring
    exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right h1k)
  have h3 : μ ^ 2 * lam ^ 2 * (1 + k ^ 2) ^ 2 = (4 * β₀) ^ 2 * k ^ 2 := by
    have hmul : β₁ * (μ ^ 2 * lam ^ 2 * (1 + k ^ 2) ^ 2) = β₁ * ((4 * β₀) ^ 2 * k ^ 2) := by
      calc β₁ * (μ ^ 2 * lam ^ 2 * (1 + k ^ 2) ^ 2)
          = (μ ^ 2 * (β₁ * (1 + k ^ 2))) * (lam ^ 2 * (1 + k ^ 2)) := by ring
        _ = (-2 * β₀ * k ^ 2) * (-8 * β₀ * β₁) := by rw [hμ_eq, hlam_eq]
        _ = β₁ * ((4 * β₀) ^ 2 * k ^ 2) := by ring
    exact mul_left_cancel₀ hβ₁ hmul
  exact ⟨hlam_eq, h2, h3⟩

/-- First time derivative of `realAnharmonicSnSol` for all `t : ℝ`. -/
theorem hasDerivAt_realAnharmonicSnSol {k : ℝ} (hk : k ^ 2 < 1) (lam μ ρ t : ℝ) :
    HasDerivAt (realAnharmonicSnSol k lam μ ρ)
      (μ * lam * jacobiCn k (lam * t + ρ) * jacobiDn k (lam * t + ρ)) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ lam * s + ρ) lam t := by
    simpa using ((hasDerivAt_id t).const_mul lam).add_const ρ
  have hsn := (hasDerivAt_jacobiSn hk (lam * t + ρ)).comp t harg
  have hfun : (fun s : ℝ ↦ μ * jacobiSn k (lam * s + ρ)) = realAnharmonicSnSol k lam μ ρ :=
    funext fun s ↦ (realAnharmonicSnSol_def k lam μ ρ s).symm
  rw [← hfun]
  refine (hsn.const_mul μ).congr_deriv ?_
  ring

/-- Second time derivative of `realAnharmonicSnSol` solving `y'' = 8 * β₁ * (β₀ * y + β₁ * y ^ 3)`
for all `t : ℝ`. -/
theorem hasDerivAt_deriv_realAnharmonicSnSol {k : ℝ} (hk : k ^ 2 < 1) {β₀ β₁ lam μ ρ : ℝ}
    (hβ₁ : β₁ ≠ 0) (hlam : lam ^ 2 = -8 * β₀ * β₁ / (1 + k ^ 2))
    (hμ : μ ^ 2 = -2 * β₀ * k ^ 2 / (β₁ * (1 + k ^ 2))) (t : ℝ) :
    HasDerivAt (deriv (realAnharmonicSnSol k lam μ ρ))
      (8 * β₁ * (β₀ * realAnharmonicSnSol k lam μ ρ t +
        β₁ * realAnharmonicSnSol k lam μ ρ t ^ 3)) t := by
  have heq : deriv (realAnharmonicSnSol k lam μ ρ) =
      fun s ↦ μ * lam * jacobiCn k (lam * s + ρ) * jacobiDn k (lam * s + ρ) :=
    funext fun s ↦ (hasDerivAt_realAnharmonicSnSol hk lam μ ρ s).deriv
  have harg : HasDerivAt (fun s : ℝ ↦ lam * s + ρ) lam t := by
    simpa using ((hasDerivAt_id t).const_mul lam).add_const ρ
  have hcn := (hasDerivAt_jacobiCn hk (lam * t + ρ)).comp t harg
  have hdn := (hasDerivAt_jacobiDn hk (lam * t + ρ)).comp t harg
  obtain ⟨hlam_eq, hk2_eq, _⟩ := real_param_identities hβ₁ hlam hμ
  have h1 := jacobiSn_sq_add_jacobiCn_sq k (lam * t + ρ)
  have h2 := jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le (lam * t + ρ)
  rw [heq]
  refine ((hcn.const_mul (μ * lam)).mul hdn).congr_deriv ?_
  dsimp only [Function.comp_apply]
  set sn := jacobiSn k (lam * t + ρ)
  set cn := jacobiCn k (lam * t + ρ)
  set dn := jacobiDn k (lam * t + ρ)
  have hcn2 : cn ^ 2 = 1 - sn ^ 2 := eq_sub_of_add_eq' h1
  have hdn2 : dn ^ 2 = 1 - k ^ 2 * sn ^ 2 := eq_sub_of_add_eq h2
  calc μ * lam * (-sn * dn * lam) * dn + μ * lam * cn * (-k ^ 2 * sn * cn * lam)
      = -μ * lam ^ 2 * sn * (dn ^ 2 + k ^ 2 * cn ^ 2) := by ring
    _ = -μ * lam ^ 2 * sn * ((1 - k ^ 2 * sn ^ 2) + k ^ 2 * (1 - sn ^ 2)) := by rw [hdn2, hcn2]
    _ = -(lam ^ 2 * (1 + k ^ 2)) * (μ * sn) + 2 * (lam ^ 2 * k ^ 2) * μ * sn ^ 3 := by ring
    _ = -(-8 * β₀ * β₁) * (μ * sn) + 2 * (4 * β₁ ^ 2 * μ ^ 2) * μ * sn ^ 3 := by
          rw [hlam_eq, hk2_eq]
    _ = 8 * β₁ * (β₀ * realAnharmonicSnSol k lam μ ρ t +
          β₁ * realAnharmonicSnSol k lam μ ρ t ^ 3) := by
          rw [realAnharmonicSnSol_def]; ring

/-- First-integral algebraic relation along `realAnharmonicSnSol` for all `t : ℝ`. -/
theorem realAnharmonicSnSol_first_integral {k : ℝ} (hk : k ^ 2 < 1) {β₀ β₁ lam μ ρ : ℝ}
    (hβ₁ : β₁ ≠ 0) (hlam : lam ^ 2 = -8 * β₀ * β₁ / (1 + k ^ 2))
    (hμ : μ ^ 2 = -2 * β₀ * k ^ 2 / (β₁ * (1 + k ^ 2))) (t : ℝ) :
    (deriv (realAnharmonicSnSol k lam μ ρ) t ^ 2 -
        8 * β₀ * β₁ * realAnharmonicSnSol k lam μ ρ t ^ 2 -
        (2 * β₁) ^ 2 * realAnharmonicSnSol k lam μ ρ t ^ 4) * (1 + k ^ 2) ^ 2 =
      (4 * β₀) ^ 2 * k ^ 2 := by
  have hderiv := (hasDerivAt_realAnharmonicSnSol hk lam μ ρ t).deriv
  obtain ⟨hlam_eq, hk2_eq, hmul_eq⟩ := real_param_identities hβ₁ hlam hμ
  have h1 := jacobiSn_sq_add_jacobiCn_sq k (lam * t + ρ)
  have h2 := jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le (lam * t + ρ)
  set sn := jacobiSn k (lam * t + ρ)
  set cn := jacobiCn k (lam * t + ρ)
  set dn := jacobiDn k (lam * t + ρ)
  have hcn2 : cn ^ 2 = 1 - sn ^ 2 := eq_sub_of_add_eq' h1
  have hdn2 : dn ^ 2 = 1 - k ^ 2 * sn ^ 2 := eq_sub_of_add_eq h2
  rw [hderiv, realAnharmonicSnSol_def]
  calc ((μ * lam * cn * dn) ^ 2 - 8 * β₀ * β₁ * (μ * sn) ^ 2 -
          (2 * β₁) ^ 2 * (μ * sn) ^ 4) * (1 + k ^ 2) ^ 2
      = (μ ^ 2 * lam ^ 2 * cn ^ 2 * dn ^ 2 - 8 * β₀ * β₁ * μ ^ 2 * sn ^ 2 -
          4 * β₁ ^ 2 * μ ^ 4 * sn ^ 4) * (1 + k ^ 2) ^ 2 := by ring
    _ = (μ ^ 2 * lam ^ 2 * (1 - sn ^ 2) * (1 - k ^ 2 * sn ^ 2) -
          8 * β₀ * β₁ * μ ^ 2 * sn ^ 2 - 4 * β₁ ^ 2 * μ ^ 4 * sn ^ 4) *
          (1 + k ^ 2) ^ 2 := by rw [hcn2, hdn2]
    _ = μ ^ 2 * lam ^ 2 * (1 + k ^ 2) ^ 2 -
          μ ^ 2 * sn ^ 2 * (1 + k ^ 2) ^ 2 * (lam ^ 2 * (1 + k ^ 2) + 8 * β₀ * β₁) +
          μ ^ 2 * sn ^ 4 * (1 + k ^ 2) ^ 2 * (lam ^ 2 * k ^ 2 - 4 * β₁ ^ 2 * μ ^ 2) := by ring
    _ = (4 * β₀) ^ 2 * k ^ 2 := by rw [hmul_eq, hlam_eq, hk2_eq]; ring

/-- First-order conservation / modulus algebraic relation at `t = 0` for `realAnharmonicSnSol`. -/
theorem realAnharmonicSnSol_modulus_relation {k : ℝ} (hk : k ^ 2 < 1) {β₀ β₁ lam μ ρ : ℝ}
    (hβ₁ : β₁ ≠ 0) (hlam : lam ^ 2 = -8 * β₀ * β₁ / (1 + k ^ 2))
    (hμ : μ ^ 2 = -2 * β₀ * k ^ 2 / (β₁ * (1 + k ^ 2))) :
    (deriv (realAnharmonicSnSol k lam μ ρ) 0 ^ 2 -
        8 * β₀ * β₁ * realAnharmonicSnSol k lam μ ρ 0 ^ 2 -
        (2 * β₁) ^ 2 * realAnharmonicSnSol k lam μ ρ 0 ^ 4) * (1 + k ^ 2) ^ 2 =
      (4 * β₀) ^ 2 * k ^ 2 :=
  realAnharmonicSnSol_first_integral hk hβ₁ hlam hμ 0

private lemma exists_angle_sin_cos_eq {s c : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) :
    ∃ φ : ℝ, Real.sin φ = s ∧ Real.cos φ = c := by
  have hs_abs : s ^ 2 ≤ 1 := by linarith [sq_nonneg c]
  have hs_lo : -1 ≤ s := by nlinarith
  have hs_hi : s ≤ 1 := by nlinarith
  have hcos_arcsin : Real.cos (Real.arcsin s) = |c| := by
    rw [Real.cos_arcsin, show 1 - s ^ 2 = c ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hc : 0 ≤ c
  · refine ⟨Real.arcsin s, Real.sin_arcsin hs_lo hs_hi, ?_⟩
    rw [hcos_arcsin, abs_of_nonneg hc]
  · refine ⟨π - Real.arcsin s, ?_, ?_⟩
    · rw [Real.sin_pi_sub, Real.sin_arcsin hs_lo hs_hi]
    · rw [Real.cos_pi_sub, hcos_arcsin, abs_of_neg (not_le.1 hc), neg_neg]

/-- Initial-value parameter existence in the real oscillatory potential well for
`y'' = 8 * β₁ * (β₀ * y + β₁ * y ^ 3)`. -/
theorem exists_real_anharmonicSnSol_of_ivp {β₀ β₁ y₀ yd₀ : ℝ}
    (hβ₀ : 0 < β₀) (hβ₁ : β₁ < 0) (hwell : y₀ ^ 2 < -β₀ / β₁)
    (hC_pos : 0 < yd₀ ^ 2 - 8 * β₀ * β₁ * y₀ ^ 2 - 4 * β₁ ^ 2 * y₀ ^ 4)
    (hC_lt : yd₀ ^ 2 - 8 * β₀ * β₁ * y₀ ^ 2 - 4 * β₁ ^ 2 * y₀ ^ 4 < 4 * β₀ ^ 2) :
    ∃ k lam μ ρ : ℝ, 0 < k ∧ k < 1 ∧
      lam ^ 2 = -8 * β₀ * β₁ / (1 + k ^ 2) ∧
      μ ^ 2 = -2 * β₀ * k ^ 2 / (β₁ * (1 + k ^ 2)) ∧
      μ * jacobiSn k ρ = y₀ ∧
      μ * lam * jacobiCn k ρ * jacobiDn k ρ = yd₀ := by
  let C : ℝ := yd₀ ^ 2 - 8 * β₀ * β₁ * y₀ ^ 2 - 4 * β₁ ^ 2 * y₀ ^ 4
  let u : ℝ := (-β₁ / β₀) * y₀ ^ 2
  have hratio_pos : 0 < -β₁ / β₀ := div_pos (neg_pos.2 hβ₁) hβ₀
  have hu_lt : u < 1 := by
    dsimp only [u]
    calc (-β₁ / β₀) * y₀ ^ 2 < (-β₁ / β₀) * (-β₀ / β₁) :=
          mul_lt_mul_of_pos_left hwell hratio_pos
      _ = 1 := by
          rw [div_mul_div_comm, neg_mul_neg, mul_comm β₁ β₀,
            div_self (mul_ne_zero hβ₀.ne' hβ₁.ne)]
  have h4β_pos : 0 < 4 * β₀ ^ 2 := by positivity
  have hC_div_pos : 0 < C / (4 * β₀ ^ 2) := div_pos hC_pos h4β_pos
  have hC_div_lt : C / (4 * β₀ ^ 2) < 1 := (div_lt_one h4β_pos).2 hC_lt
  let r : ℝ := √(1 - C / (4 * β₀ ^ 2))
  have hr_pos : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr_sq : r ^ 2 = 1 - C / (4 * β₀ ^ 2) := Real.sq_sqrt (by linarith)
  have hr_lt : r < 1 := by nlinarith
  have hr_le : r ≤ 1 - u := by
    have hdiff : (1 - u) ^ 2 - r ^ 2 = yd₀ ^ 2 / (4 * β₀ ^ 2) := by
      rw [hr_sq]
      dsimp only [u, C]
      field_simp [hβ₀.ne']
      ring
    have hr2_le : r ^ 2 ≤ (1 - u) ^ 2 := by
      have : 0 ≤ yd₀ ^ 2 / (4 * β₀ ^ 2) := by positivity
      linarith
    nlinarith
  let K : ℝ := (1 - r) / (1 + r)
  have h1r_pos : 0 < 1 + r := by linarith
  have hK_pos : 0 < K := div_pos (by linarith) h1r_pos
  have hK_lt : K < 1 := (div_lt_one h1r_pos).2 (by linarith)
  have h1K_pos : 0 < 1 + K := by linarith
  have h2K : 2 * K / (1 + K) = 1 - r := by
    dsimp only [K]
    field_simp
    ring
  have h4K : 4 * K / (1 + K) ^ 2 = C / (4 * β₀ ^ 2) := by
    have h1 : 4 * K / (1 + K) ^ 2 = 1 - r ^ 2 := by
      dsimp only [K]
      field_simp
      ring
    rw [h1, hr_sq, sub_sub_cancel]
  let k : ℝ := √K
  have hk_pos : 0 < k := Real.sqrt_pos.2 hK_pos
  have hk_sq_val : k ^ 2 = K := Real.sq_sqrt hK_pos.le
  have hk_lt : k < 1 := by nlinarith
  have hk_sq : k ^ 2 < 1 := by linarith
  let lam : ℝ := √(-8 * β₀ * β₁ / (1 + k ^ 2))
  let μ : ℝ := √(-2 * β₀ * k ^ 2 / (β₁ * (1 + k ^ 2)))
  have hlam_rad_pos : 0 < -8 * β₀ * β₁ / (1 + k ^ 2) :=
    div_pos (by nlinarith) (by positivity)
  have hμ_rad_pos : 0 < -2 * β₀ * k ^ 2 / (β₁ * (1 + k ^ 2)) :=
    div_pos_of_neg_of_neg (by nlinarith [sq_pos_of_pos hk_pos])
      (mul_neg_of_neg_of_pos hβ₁ (by positivity))
  have hlam_pos : 0 < lam := Real.sqrt_pos.2 hlam_rad_pos
  have hlam_sq : lam ^ 2 = -8 * β₀ * β₁ / (1 + k ^ 2) := Real.sq_sqrt hlam_rad_pos.le
  have hμ_pos : 0 < μ := Real.sqrt_pos.2 hμ_rad_pos
  have hμ_sq : μ ^ 2 = -2 * β₀ * k ^ 2 / (β₁ * (1 + k ^ 2)) := Real.sq_sqrt hμ_rad_pos.le
  have hy0_le_mu2 : y₀ ^ 2 ≤ μ ^ 2 := by
    have hu_le : u ≤ 2 * K / (1 + K) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hu_le (div_pos hβ₀ (neg_pos.2 hβ₁)).le
    have hlhs : (β₀ / -β₁) * u = y₀ ^ 2 := by
      dsimp only [u]
      calc (β₀ / -β₁) * (-β₁ / β₀ * y₀ ^ 2)
          = (β₀ / β₀) * ((-β₁) / (-β₁)) * y₀ ^ 2 := by ring
        _ = y₀ ^ 2 := by
            rw [div_self hβ₀.ne', div_self (neg_ne_zero.2 hβ₁.ne), one_mul, one_mul]
    have hrhs : (β₀ / -β₁) * (2 * K / (1 + K)) = μ ^ 2 := by
      rw [hμ_sq, hk_sq_val]
      field_simp [hβ₁.ne, h1K_pos.ne']
    linarith
  let s : ℝ := y₀ / μ
  have hs_sq : s ^ 2 ≤ 1 := by
    dsimp only [s]
    rw [div_pow, div_le_one (sq_pos_of_pos hμ_pos)]
    exact hy0_le_mu2
  have hd_rad_pos : 0 < 1 - k ^ 2 * s ^ 2 := by nlinarith [sq_nonneg k, sq_nonneg s]
  let d : ℝ := √(1 - k ^ 2 * s ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.2 hd_rad_pos
  have hd_sq : d ^ 2 = 1 - k ^ 2 * s ^ 2 := Real.sq_sqrt hd_rad_pos.le
  let c : ℝ := yd₀ / (μ * lam * d)
  obtain ⟨hlam_eq, hk2_eq, hmul_eq⟩ := real_param_identities hβ₁.ne hlam_sq hμ_sq
  have hμlam_eq_C : μ ^ 2 * lam ^ 2 = C := by
    have h1 : μ ^ 2 * lam ^ 2 * (1 + K) ^ 2 = C * (1 + K) ^ 2 := by
      calc μ ^ 2 * lam ^ 2 * (1 + K) ^ 2
          = μ ^ 2 * lam ^ 2 * (1 + k ^ 2) ^ 2 := by rw [hk_sq_val]
        _ = (4 * β₀) ^ 2 * k ^ 2 := hmul_eq
        _ = (4 * β₀ ^ 2) * (4 * K) := by rw [hk_sq_val]; ring
        _ = (4 * β₀ ^ 2) * (C / (4 * β₀ ^ 2) * (1 + K) ^ 2) := by
              rw [← h4K, div_mul_cancel₀ _ (pow_ne_zero 2 h1K_pos.ne')]
        _ = C * (1 + K) ^ 2 := by field_simp [hβ₀.ne']
    exact mul_right_cancel₀ (pow_ne_zero 2 h1K_pos.ne') h1
  have hyd0_eq : μ ^ 2 * lam ^ 2 * (1 - s ^ 2) * d ^ 2 = yd₀ ^ 2 := by
    rw [hd_sq]
    have h1 : μ ^ 2 * lam ^ 2 * (1 - s ^ 2) * (1 - k ^ 2 * s ^ 2) =
        μ ^ 2 * lam ^ 2 - lam ^ 2 * (1 + k ^ 2) * y₀ ^ 2 +
          4 * β₁ ^ 2 * y₀ ^ 4 := by
      have hs2_mu : μ ^ 2 * s ^ 2 = y₀ ^ 2 := by
        dsimp only [s]; field_simp [hμ_pos.ne']
      have hs4_mu : μ ^ 4 * s ^ 4 = y₀ ^ 4 := by
        dsimp only [s]; field_simp [hμ_pos.ne']
      calc μ ^ 2 * lam ^ 2 * (1 - s ^ 2) * (1 - k ^ 2 * s ^ 2)
          = μ ^ 2 * lam ^ 2 - (lam ^ 2 * (1 + k ^ 2)) * (μ ^ 2 * s ^ 2) +
              (lam ^ 2 * k ^ 2) * μ ^ 2 * s ^ 4 := by ring
        _ = μ ^ 2 * lam ^ 2 - (lam ^ 2 * (1 + k ^ 2)) * y₀ ^ 2 +
              (4 * β₁ ^ 2 * μ ^ 2) * μ ^ 2 * s ^ 4 := by rw [hs2_mu, hk2_eq]
        _ = μ ^ 2 * lam ^ 2 - lam ^ 2 * (1 + k ^ 2) * y₀ ^ 2 +
              4 * β₁ ^ 2 * (μ ^ 4 * s ^ 4) := by ring
        _ = μ ^ 2 * lam ^ 2 - lam ^ 2 * (1 + k ^ 2) * y₀ ^ 2 + 4 * β₁ ^ 2 * y₀ ^ 4 := by
              rw [hs4_mu]
    rw [h1, hμlam_eq_C, hlam_eq]
    dsimp only [C]
    ring
  have hsc : s ^ 2 + c ^ 2 = 1 := by
    have hc_sq : c ^ 2 = 1 - s ^ 2 := by
      dsimp only [c]
      rw [div_pow, ← hyd0_eq]
      field_simp [hμ_pos.ne', hlam_pos.ne', hd_pos.ne']
    linarith
  obtain ⟨φ, hsin_φ, hcos_φ⟩ := exists_angle_sin_cos_eq hsc
  let ρ : ℝ := legendreF φ k
  have ham : jacobiAm k ρ = φ := jacobiAm_legendreF hk_sq φ
  have hsn : jacobiSn k ρ = s := by rw [jacobiSn_def, ham, hsin_φ]
  have hcn : jacobiCn k ρ = c := by rw [jacobiCn_def, ham, hcos_φ]
  have hdn : jacobiDn k ρ = d := by rw [jacobiDn_def, hsn]
  refine ⟨k, lam, μ, ρ, hk_pos, hk_lt, hlam_sq, hμ_sq, ?_, ?_⟩
  · rw [hsn]; dsimp only [s]; field_simp [hμ_pos.ne']
  · rw [hcn, hdn]; dsimp only [c]; field_simp [hμ_pos.ne', hlam_pos.ne', hd_pos.ne']

/-- Full real IVP solvability for `realAnharmonicSnSol` in the oscillatory potential well. -/
theorem exists_realAnharmonicSnSol_ivp {β₀ β₁ y₀ yd₀ : ℝ}
    (hβ₀ : 0 < β₀) (hβ₁ : β₁ < 0) (hwell : y₀ ^ 2 < -β₀ / β₁)
    (hC_pos : 0 < yd₀ ^ 2 - 8 * β₀ * β₁ * y₀ ^ 2 - 4 * β₁ ^ 2 * y₀ ^ 4)
    (hC_lt : yd₀ ^ 2 - 8 * β₀ * β₁ * y₀ ^ 2 - 4 * β₁ ^ 2 * y₀ ^ 4 < 4 * β₀ ^ 2) :
    ∃ k lam μ ρ : ℝ, 0 < k ∧ k < 1 ∧
      realAnharmonicSnSol k lam μ ρ 0 = y₀ ∧
      deriv (realAnharmonicSnSol k lam μ ρ) 0 = yd₀ ∧
      ∀ t : ℝ, HasDerivAt (deriv (realAnharmonicSnSol k lam μ ρ))
        (8 * β₁ * (β₀ * realAnharmonicSnSol k lam μ ρ t +
          β₁ * realAnharmonicSnSol k lam μ ρ t ^ 3)) t := by
  obtain ⟨k, lam, μ, ρ, hk_pos, hk_lt, hlam, hμ, hy0, hyd0⟩ :=
    exists_real_anharmonicSnSol_of_ivp hβ₀ hβ₁ hwell hC_pos hC_lt
  have hk_sq : k ^ 2 < 1 := by nlinarith
  refine ⟨k, lam, μ, ρ, hk_pos, hk_lt, ?_, ?_, fun t ↦ ?_⟩
  · simpa [realAnharmonicSnSol_def] using hy0
  · simpa using (hasDerivAt_realAnharmonicSnSol hk_sq lam μ ρ 0).deriv.trans (by simpa using hyd0)
  · exact hasDerivAt_deriv_realAnharmonicSnSol hk_sq hβ₁.ne hlam hμ t

end JacobiElliptic

end
