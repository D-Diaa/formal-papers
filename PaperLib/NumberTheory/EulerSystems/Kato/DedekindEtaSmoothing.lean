/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.LevelOne.Basic

import Mathlib.Tactic.Ring

public section

/-!
# Dedekind Eta Twelfth-Power Smoothing and Level-c Discriminant Quotient Invariance

For an integer $c \ge 1$ coprime to $6$, the twelfth-power smoothing auxiliary parameter in
Kato's construction of modular units satisfies $12 \mid (c^2 - 1)$, while Ramanujan's
weight-$12$ modular discriminant $\Delta(\tau) = \eta(\tau)^{24}$ never vanishes on the complex
upper half-plane $\mathcal{H}$. Consequently, the level-$c$ discriminant quotient
$g_c(\tau) = \Delta(c\tau) / \Delta(\tau)$ is holomorphic and nonvanishing on $\mathcal{H}$ and
is invariant of weight $0$ under the Hecke congruence subgroup
$\Gamma_0(c) \le \mathrm{SL}_2(\mathbb{Z})$ via the lifted matrix conjugate in
$\mathrm{SL}_2(\mathbb{Z})$ sharing the same automorphy factor $c_0 \tau + d$.

## Main declarations

- `PaperLib.NumberTheory.EulerSystems.Kato.DedekindEtaSmoothing.dedekindEta_twelve_smoothing`:
  twelfth-power divisibility $12 \mid (c^2 - 1)$ for $\gcd(c, 6) = 1$, nonvanishing of
  $\Delta(\tau)$ on $\mathcal{H}$, and $\Gamma_0(c)$-invariance of $\Delta(c\tau) / \Delta(\tau)$.
-/

open ModularForm Matrix.SpecialLinearGroup
open _root_.UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm

noncomputable section

namespace PaperLib.NumberTheory.EulerSystems.Kato.DedekindEtaSmoothing

/-- Twelfth-power arithmetic divisibility for integers coprime to `6`, nonvanishing of the
modular discriminant on the upper half-plane, and `Γ₀(c)`-invariance of the level-`c`
discriminant quotient `Δ(cτ) / Δ(τ)`. -/
theorem dedekindEta_twelve_smoothing (c : ℕ) (hc : 1 ≤ c) (hcop : Nat.Coprime c 6) :
    (12 : ℤ) ∣ ((c : ℤ) ^ 2 - 1) ∧
    (∀ τ : ℍ, CuspForm.discriminant τ ≠ 0) ∧
    ∀ (γ : SL(2, ℤ)), (c : ℤ) ∣ γ.1 1 0 → ∀ (τ cτ cγτ : ℍ),
      (cτ : ℂ) = (c : ℂ) * (τ : ℂ) →
      (cγτ : ℂ) = (c : ℂ) * ((γ • τ : ℍ) : ℂ) →
      CuspForm.discriminant cγτ / CuspForm.discriminant (γ • τ) =
        CuspForm.discriminant cτ / CuspForm.discriminant τ := by
  refine ⟨?_, fun τ => discriminant_ne_zero τ, ?_⟩
  · have h2 : ¬ (2 ∣ c) := fun hd => by
      have h1 : 2 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hd ⟨3, rfl⟩
      omega
    have h3 : ¬ (3 ∣ c) := fun hd => by
      have h1 : 3 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hd ⟨2, rfl⟩
      omega
    have hrem : c % 6 = 1 ∨ c % 6 = 5 := by omega
    have hdiv : (c : ℤ) = 6 * ((c / 6 : ℕ) : ℤ) + ((c % 6 : ℕ) : ℤ) := by omega
    rcases hrem with h1 | h5
    · refine ⟨3 * ((c / 6 : ℕ) : ℤ) ^ 2 + ((c / 6 : ℕ) : ℤ), ?_⟩
      rw [hdiv, h1]
      push_cast
      ring
    · refine ⟨3 * ((c / 6 : ℕ) : ℤ) ^ 2 + 5 * ((c / 6 : ℕ) : ℤ) + 2, ?_⟩
      rw [hdiv, h5]
      push_cast
      ring
  · intro γ hC τ cτ cγτ hcτ hcγτ
    have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hc)
    rcases hC with ⟨k, hk⟩
    let M : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of ![![γ.1 0 0, (c : ℤ) * γ.1 0 1], ![k, γ.1 1 1]]
    have hM_det : M.det = 1 := by
      rw [Matrix.det_fin_two]
      change γ.1 0 0 * γ.1 1 1 - (c : ℤ) * γ.1 0 1 * k = 1
      calc
        γ.1 0 0 * γ.1 1 1 - (c : ℤ) * γ.1 0 1 * k
            = γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * ((c : ℤ) * k) := by ring
        _ = γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 := by rw [← hk]
        _ = γ.1.det := (Matrix.det_fin_two γ.1).symm
        _ = 1 := γ.2
    let γ' : SL(2, ℤ) := ⟨M, hM_det⟩
    have hdenom_eq :
        ((γ'.1 1 0 : ℂ) * (cτ : ℂ) + (γ'.1 1 1 : ℂ)) =
          ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) := by
      apply mul_left_cancel₀ hc_ne
      change (c : ℂ) * ((k : ℂ) * (cτ : ℂ) + (γ.1 1 1 : ℂ)) =
        (c : ℂ) * ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ))
      rw [hcτ, hk]
      push_cast
      ring
    have hcγτ_eq : cγτ = γ' • cτ := by
      apply UpperHalfPlane.ext
      rw [hcγτ, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
      change (c : ℂ) * (((γ.1 0 0 : ℂ) * (τ : ℂ) + (γ.1 0 1 : ℂ)) /
          ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ))) =
        ((γ.1 0 0 : ℂ) * (cτ : ℂ) + (((c : ℤ) * γ.1 0 1 : ℤ) : ℂ)) /
          ((k : ℂ) * (cτ : ℂ) + (γ.1 1 1 : ℂ))
      have hd : ((k : ℂ) * (cτ : ℂ) + (γ.1 1 1 : ℂ)) =
          ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) := hdenom_eq
      rw [hd, ← mul_div_assoc]
      congr 1
      rw [hcτ]
      push_cast
      ring
    have hmod : ∀ (g : SL(2, ℤ)) (z : ℍ),
        CuspForm.discriminant (g • z) =
          ((g.1 1 0 : ℂ) * (z : ℂ) + (g.1 1 1 : ℂ)) ^ (12 : ℤ) * CuspForm.discriminant z := by
      intro g z
      rw [CuspForm.coe_discriminant]
      exact (slash_action_eq'_iff 12 discriminant g z).mp
        (congrFun (SlashInvariantForm.slash_action_generators_SL2Z
          discriminant_S_invariant discriminant_T_invariant g) z)
    have hpow_ne : ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) ^ (12 : ℤ) ≠ 0 :=
      zpow_ne_zero 12 (denom_ne_zero γ τ)
    rw [hcγτ_eq, hmod γ' cτ, hmod γ τ, hdenom_eq]
    exact mul_div_mul_left (CuspForm.discriminant cτ) (CuspForm.discriminant τ) hpow_ne

end PaperLib.NumberTheory.EulerSystems.Kato.DedekindEtaSmoothing

end

end
