/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.PerrinRiouSyntomicRegulator.AmiceIwasawaAlgebra
public import PaperLib.NumberTheory.PerrinRiouSyntomicRegulator.KerPsiTwists
public import PaperLib.NumberTheory.PerrinRiouSyntomicRegulator.BigExponentialMap

/-!
# Iwasawa Convolution and the $\Lambda_{\mathbb{Q}_p}^{\psi = 0}$-Valued Local Pairing

This module constructs the Iwasawa convolution product on the bounded $\psi$-kernel
$\Lambda_{\mathbb{Q}_p}^{\psi = 0} = \mathrm{ker}(\psi)$ and the canonical
$\Lambda_{\mathbb{Q}_p}^{\psi = 0}$-valued Iwasawa pairing
$$\langle \cdot, \cdot \rangle_{\mathrm{Iw}} :
  (D^* \otimes_{\mathbb{Q}_p} \Lambda_{\mathbb{Q}_p}^{\psi = 0}) \times
  (D \otimes_{\mathbb{Q}_p} \Lambda_{\mathbb{Q}_p}^{\psi = 0})^\iota
  \longrightarrow \Lambda_{\mathbb{Q}_p}^{\psi = 0}$$
underlying Colmez's explicit reciprocity law.

## Main Definitions

* `SyntomicRegulator.kerPsiConv`: commutative, associative Iwasawa convolution on
  $\Lambda_{\mathbb{Q}_p}^{\psi = 0}$ lifted from measure convolution on
  $D(\mathbb{Z}_p^\times, \mathbb{Z}_p)$.
* `SyntomicRegulator.iwasawaLambdaPairing`: the $\Lambda_{\mathbb{Q}_p}^{\psi = 0}$-valued
  Iwasawa pairing on pure tensors $\langle \ell \otimes f^*, d \otimes f \rangle_{\mathrm{Iw}} =
  \ell(d) \cdot (f^* *_{\mathrm{Iw}} \iota(f))$.
* `SyntomicRegulator.iwasawaLocalPairingTwist`: the twist-$j$ scalar specialization
  $\langle \mathrm{ev}_j(g^*), \mathrm{ev}_{-j}(g) \rangle_{D^*, D}$.

## Main Theorems

* `SyntomicRegulator.kerPsiConv_comm`, `SyntomicRegulator.kerPsiConv_assoc`,
  `SyntomicRegulator.kerPsiConv_gammaAct_left`, `SyntomicRegulator.kerPsiConv_gammaAct_right`,
  `SyntomicRegulator.iwasawaInvolutionKerPsi_kerPsiConv`: algebraic and $\Gamma$-equivariance
  laws of Iwasawa convolution.
* `SyntomicRegulator.constantCoeff_zpowPartialKerPsi_kerPsiConv`: exact Mellin multiplicativity
  $(\partial^j (f *_{\mathrm{Iw}} g))(0) = (\partial^j f)(0) \cdot (\partial^j g)(0)$.
* `SyntomicRegulator.iwasawaLambdaPairing_gammaAct_diag`,
  `SyntomicRegulator.iwasawaLambdaPairing_involution`, and
  `SyntomicRegulator.constantCoeff_zpowPartialKerPsi_iwasawaLambdaPairing`: diagonal
  $\Gamma$-invariance, involution symmetry, and exact twist-$j$ specialization of the
  $\Lambda$-valued Iwasawa pairing.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* B. Perrin-Riou (1994), *Théorie d'Iwasawa des représentations $p$-adiques sur un corps local*,
  Invent. Math. 115, 81–161.
* P. Colmez (1998), *Théorie d'Iwasawa des représentations de de Rham d'un corps local*,
  Ann. of Math. (2) 148, 485–571.
-/

open scoped TensorProduct PowerSeries

namespace SyntomicRegulator

public section

noncomputable section

/-! ### 1. Iwasawa Convolution on $\Lambda_{\mathbb{Q}_p}^{\psi = 0}$ -/

section IwasawaConvolution

variable (p : ℕ) [hp : Fact p.Prime]

private theorem padic_pow_ne_zero (k : ℕ) : ((p : ℚ_[p]) ^ k) ≠ 0 :=
  pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)

private theorem padicInt_coe_pow (k : ℕ) :
    (((p : ℤ_[p]) ^ k : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ k := by
  simp

private def kerPsiConvLeftAux (f : kerPsiBounded p) : kerPsiBounded p →ₗ[ℚ_[p]] kerPsiBounded p :=
  let h := exists_pow_smul_eq_ofUnitsMeasureKerPsi p f
  ((p : ℚ_[p]) ^ h.choose)⁻¹ • liftUnitsMeasureEndo p (LinearMap.mulLeft ℤ_[p] h.choose_spec.choose)

private theorem kerPsiConvLeftAux_eq_of_scale (f : kerPsiBounded p) {k : ℕ}
    {μ : AbstractMeasure ℤ_[p]ˣ ℤ_[p] ℤ_[p]}
    (hf : ((p : ℚ_[p]) ^ k) • f = ofUnitsMeasureKerPsi p μ) :
    kerPsiConvLeftAux p f = ((p : ℚ_[p]) ^ k)⁻¹ • liftUnitsMeasureEndo p (LinearMap.mulLeft ℤ_[p] μ)
      := by
  unfold kerPsiConvLeftAux
  set h := exists_pow_smul_eq_ofUnitsMeasureKerPsi p f
  set k₀ : ℕ := h.choose
  set μ₀ : AbstractMeasure ℤ_[p]ˣ ℤ_[p] ℤ_[p] := h.choose_spec.choose
  have hf₀ : ((p : ℚ_[p]) ^ k₀) • f = ofUnitsMeasureKerPsi p μ₀ := h.choose_spec.choose_spec
  have hmul : ofUnitsMeasureKerPsi p (((p : ℤ_[p]) ^ k) • μ₀) =
      ofUnitsMeasureKerPsi p (((p : ℤ_[p]) ^ k₀) • μ) := by
    rw [ofUnitsMeasureKerPsi_smul, ofUnitsMeasureKerPsi_smul, padicInt_coe_pow, padicInt_coe_pow,
      ← hf₀, ← hf, smul_smul, smul_smul, mul_comm]
  have hmeas : ((p : ℤ_[p]) ^ k) • μ₀ = ((p : ℤ_[p]) ^ k₀) • μ :=
    ofUnitsMeasureKerPsi_injective p hmul
  have hendo : ((p : ℤ_[p]) ^ k) • LinearMap.mulLeft ℤ_[p] μ₀ =
      ((p : ℤ_[p]) ^ k₀) • LinearMap.mulLeft ℤ_[p] μ := by
    ext ν
    simp only [LinearMap.smul_apply, LinearMap.mulLeft_apply, ← smul_mul_assoc, hmeas]
  have hlift : ((p : ℚ_[p]) ^ k) • liftUnitsMeasureEndo p (LinearMap.mulLeft ℤ_[p] μ₀) =
      ((p : ℚ_[p]) ^ k₀) • liftUnitsMeasureEndo p (LinearMap.mulLeft ℤ_[p] μ) := by
    rw [← padicInt_coe_pow p k, ← padicInt_coe_pow p k₀, ← liftUnitsMeasureEndo_smul,
      ← liftUnitsMeasureEndo_smul, hendo]
  have hk0 : ((p : ℚ_[p]) ^ k₀) ≠ 0 := padic_pow_ne_zero p k₀
  have hk : ((p : ℚ_[p]) ^ k) ≠ 0 := padic_pow_ne_zero p k
  calc
    ((p : ℚ_[p]) ^ k₀)⁻¹ • liftUnitsMeasureEndo p (LinearMap.mulLeft ℤ_[p] μ₀)
        = (((p : ℚ_[p]) ^ k₀)⁻¹ * ((p : ℚ_[p]) ^ k)⁻¹) •
            (((p : ℚ_[p]) ^ k) • liftUnitsMeasureEndo p (LinearMap.mulLeft ℤ_[p] μ₀)) := by
          rw [smul_smul, mul_assoc, inv_mul_cancel₀ hk, mul_one]
    _ = (((p : ℚ_[p]) ^ k₀)⁻¹ * ((p : ℚ_[p]) ^ k)⁻¹) •
            (((p : ℚ_[p]) ^ k₀) • liftUnitsMeasureEndo p (LinearMap.mulLeft ℤ_[p] μ)) := by
          rw [hlift]
    _ = ((p : ℚ_[p]) ^ k)⁻¹ • liftUnitsMeasureEndo p (LinearMap.mulLeft ℤ_[p] μ) := by
          rw [smul_smul, show (((p : ℚ_[p]) ^ k₀)⁻¹ * ((p : ℚ_[p]) ^ k)⁻¹) * ((p : ℚ_[p]) ^ k₀) =
              ((p : ℚ_[p]) ^ k)⁻¹ by
            rw [mul_comm (((p : ℚ_[p]) ^ k₀)⁻¹), mul_assoc, inv_mul_cancel₀ hk0, mul_one]]

private theorem exists_common_scale_kerPsi (f₁ f₂ : kerPsiBounded p) :
    ∃ (k : ℕ) (μ₁ μ₂ : AbstractMeasure ℤ_[p]ˣ ℤ_[p] ℤ_[p]),
      ((p : ℚ_[p]) ^ k) • f₁ = ofUnitsMeasureKerPsi p μ₁ ∧
      ((p : ℚ_[p]) ^ k) • f₂ = ofUnitsMeasureKerPsi p μ₂ := by
  rcases exists_pow_smul_eq_ofUnitsMeasureKerPsi p f₁ with ⟨k₁, ν₁, h₁⟩
  rcases exists_pow_smul_eq_ofUnitsMeasureKerPsi p f₂ with ⟨k₂, ν₂, h₂⟩
  refine ⟨k₁ + k₂, ((p : ℤ_[p]) ^ k₂) • ν₁, ((p : ℤ_[p]) ^ k₁) • ν₂, ?_, ?_⟩
  · rw [ofUnitsMeasureKerPsi_smul, padicInt_coe_pow, ← h₁, smul_smul, ← pow_add, add_comm]
  · rw [ofUnitsMeasureKerPsi_smul, padicInt_coe_pow, ← h₂, smul_smul, ← pow_add]

private theorem exists_padic_int_scale (c : ℚ_[p]) :
    ∃ (k : ℕ) (a : ℤ_[p]), ((p : ℚ_[p]) ^ k) * c = (a : ℚ_[p]) := by
  by_cases hc : c = 0
  · exact ⟨0, 0, by simp [hc]⟩
  · by_cases hnorm : ‖c‖ ≤ 1
    · exact ⟨0, ⟨c, hnorm⟩, by simp⟩
    · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖c‖ (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p)
      have hp_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.out.pos) k
      have hle : ‖((p : ℚ_[p]) ^ k) * c‖ ≤ 1 := by
        rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ hp_pos, mul_one]
        exact le_of_lt hk
      exact ⟨k, ⟨((p : ℚ_[p]) ^ k) * c, hle⟩, rfl⟩

private theorem kerPsiConvLeftAux_add (f₁ f₂ : kerPsiBounded p) :
    kerPsiConvLeftAux p (f₁ + f₂) = kerPsiConvLeftAux p f₁ + kerPsiConvLeftAux p f₂ := by
  rcases exists_common_scale_kerPsi p f₁ f₂ with ⟨k, μ₁, μ₂, h₁, h₂⟩
  have hadd : ((p : ℚ_[p]) ^ k) • (f₁ + f₂) = ofUnitsMeasureKerPsi p (μ₁ + μ₂) := by
    rw [smul_add, h₁, h₂, map_add]
  rw [kerPsiConvLeftAux_eq_of_scale p (f₁ + f₂) hadd,
    kerPsiConvLeftAux_eq_of_scale p f₁ h₁, kerPsiConvLeftAux_eq_of_scale p f₂ h₂, ← smul_add]
  congr 1
  ext g
  rcases exists_pow_smul_eq_ofUnitsMeasureKerPsi p g with ⟨m, ν, hg⟩
  rw [LinearMap.add_apply, liftUnitsMeasureEndo_eq_of_scale p _ g hg,
    liftUnitsMeasureEndo_eq_of_scale p _ g hg, liftUnitsMeasureEndo_eq_of_scale p _ g hg,
    ← smul_add, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
    add_mul, map_add]

private theorem kerPsiConvLeftAux_smul (c : ℚ_[p]) (f : kerPsiBounded p) :
    kerPsiConvLeftAux p (c • f) = c • kerPsiConvLeftAux p f := by
  rcases exists_padic_int_scale p c with ⟨k₁, a, ha⟩
  rcases exists_pow_smul_eq_ofUnitsMeasureKerPsi p f with ⟨k₂, μ, hf⟩
  have hcf : ((p : ℚ_[p]) ^ (k₁ + k₂)) • (c • f) = ofUnitsMeasureKerPsi p (a • μ) := by
    rw [ofUnitsMeasureKerPsi_smul, ← hf, smul_smul, smul_smul, ← ha, pow_add]
    congr 1
    ring
  rw [kerPsiConvLeftAux_eq_of_scale p (c • f) hcf, kerPsiConvLeftAux_eq_of_scale p f hf]
  have hmulLeft : LinearMap.mulLeft ℤ_[p] (a • μ) = a • LinearMap.mulLeft ℤ_[p] μ := by
    apply LinearMap.ext; intro ν
    rw [LinearMap.smul_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, smul_mul_assoc]
  rw [hmulLeft, liftUnitsMeasureEndo_smul, smul_smul, smul_smul]
  have hk₁ : ((p : ℚ_[p]) ^ k₁) ≠ 0 := padic_pow_ne_zero p k₁
  have hsc : ((p : ℚ_[p]) ^ (k₁ + k₂))⁻¹ * (a : ℚ_[p]) = c * ((p : ℚ_[p]) ^ k₂)⁻¹ := by
    rw [← ha, pow_add, mul_inv]
    calc
      ((p : ℚ_[p]) ^ k₁)⁻¹ * ((p : ℚ_[p]) ^ k₂)⁻¹ * (((p : ℚ_[p]) ^ k₁) * c)
          = (((p : ℚ_[p]) ^ k₁)⁻¹ * ((p : ℚ_[p]) ^ k₁)) * (c * ((p : ℚ_[p]) ^ k₂)⁻¹) := by ring
      _ = c * ((p : ℚ_[p]) ^ k₂)⁻¹ := by rw [inv_mul_cancel₀ hk₁, one_mul]
  rw [hsc]

private theorem kerPsiConv_exists :
    ∃ mul : kerPsiBounded p →ₗ[ℚ_[p]] kerPsiBounded p →ₗ[ℚ_[p]] kerPsiBounded p,
      ∀ μ ν : AbstractMeasure ℤ_[p]ˣ ℤ_[p] ℤ_[p],
        mul (ofUnitsMeasureKerPsi p μ) (ofUnitsMeasureKerPsi p ν) =
          ofUnitsMeasureKerPsi p (μ * ν) := by
  refine ⟨⟨⟨kerPsiConvLeftAux p, kerPsiConvLeftAux_add p⟩, kerPsiConvLeftAux_smul p⟩,
    fun μ ν ↦ ?_⟩
  have h0 : ((p : ℚ_[p]) ^ 0) • ofUnitsMeasureKerPsi p μ = ofUnitsMeasureKerPsi p μ := by simp
  change kerPsiConvLeftAux p (ofUnitsMeasureKerPsi p μ) (ofUnitsMeasureKerPsi p ν) = _
  rw [kerPsiConvLeftAux_eq_of_scale p _ h0, pow_zero, inv_one, one_smul,
    liftUnitsMeasureEndo_ofUnitsMeasureKerPsi, LinearMap.mulLeft_apply]

/-- The commutative, associative Iwasawa convolution multiplication
$*_{\mathrm{Iw}} : \Lambda_{\mathbb{Q}_p}^{\psi = 0} \times \Lambda_{\mathbb{Q}_p}^{\psi = 0}
\to \Lambda_{\mathbb{Q}_p}^{\psi = 0}$, lifted from convolution of $p$-adic measures on
$D(\mathbb{Z}_p^\times, \mathbb{Z}_p)$. -/
def kerPsiConv : kerPsiBounded p →ₗ[ℚ_[p]] kerPsiBounded p →ₗ[ℚ_[p]] kerPsiBounded p :=
  (kerPsiConv_exists p).choose

theorem kerPsiConv_ofUnitsMeasureKerPsi (μ ν : AbstractMeasure ℤ_[p]ˣ ℤ_[p] ℤ_[p]) :
    kerPsiConv p (ofUnitsMeasureKerPsi p μ) (ofUnitsMeasureKerPsi p ν) =
      ofUnitsMeasureKerPsi p (μ * ν) :=
  (kerPsiConv_exists p).choose_spec μ ν

private theorem kerPsiConv_smul_left (c : ℚ_[p]) (f g : kerPsiBounded p) :
    kerPsiConv p (c • f) g = c • kerPsiConv p f g := by
  rw [(kerPsiConv p).map_smul, LinearMap.smul_apply]

private theorem kerPsiConv_smul_right (c : ℚ_[p]) (f g : kerPsiBounded p) :
    kerPsiConv p f (c • g) = c • kerPsiConv p f g :=
  (kerPsiConv p f).map_smul c g

private theorem kerPsiConv_add_left (f₁ f₂ g : kerPsiBounded p) :
    kerPsiConv p (f₁ + f₂) g = kerPsiConv p f₁ g + kerPsiConv p f₂ g := by
  rw [(kerPsiConv p).map_add, LinearMap.add_apply]

private theorem kerPsiConv_add_right (f g₁ g₂ : kerPsiBounded p) :
    kerPsiConv p f (g₁ + g₂) = kerPsiConv p f g₁ + kerPsiConv p f g₂ :=
  (kerPsiConv p f).map_add g₁ g₂

private theorem gammaActKerPsi_smul (u : ℤ_[p]ˣ) (c : ℚ_[p]) (f : kerPsiBounded p) :
    gammaActKerPsi p u (c • f) = c • gammaActKerPsi p u f :=
  (gammaActKerPsi p u).toLinearMap.map_smul c f

private theorem gammaActKerPsi_add (u : ℤ_[p]ˣ) (f g : kerPsiBounded p) :
    gammaActKerPsi p u (f + g) = gammaActKerPsi p u f + gammaActKerPsi p u g :=
  (gammaActKerPsi p u).toLinearMap.map_add f g

private theorem iwasawaInvolutionKerPsi_smul (c : ℚ_[p]) (f : kerPsiBounded p) :
    iwasawaInvolutionKerPsi p (c • f) = c • iwasawaInvolutionKerPsi p f :=
  (iwasawaInvolutionKerPsi p).toLinearMap.map_smul c f

private theorem iwasawaInvolutionKerPsi_add (f g : kerPsiBounded p) :
    iwasawaInvolutionKerPsi p (f + g) =
      iwasawaInvolutionKerPsi p f + iwasawaInvolutionKerPsi p g :=
  (iwasawaInvolutionKerPsi p).toLinearMap.map_add f g

private theorem zpowPartialKerPsi_smul (j : ℤ) (c : ℚ_[p]) (f : kerPsiBounded p) :
    zpowPartialKerPsi p j (c • f) = c • zpowPartialKerPsi p j f :=
  (zpowPartialKerPsi p j).toLinearMap.map_smul c f

private theorem zpowPartialKerPsi_map_add (j : ℤ) (f g : kerPsiBounded p) :
    zpowPartialKerPsi p j (f + g) = zpowPartialKerPsi p j f + zpowPartialKerPsi p j g :=
  (zpowPartialKerPsi p j).toLinearMap.map_add f g

private theorem kerPsi_smul_add (c : ℚ_[p]) (x y : kerPsiBounded p) :
    c • (x + y) = c • x + c • y :=
  smul_add c x y

private theorem kerPsi_add_smul (a b : ℚ_[p]) (x : kerPsiBounded p) :
    (a + b) • x = a • x + b • x :=
  add_smul a b x

private theorem kerPsi_smul_smul (a b : ℚ_[p]) (x : kerPsiBounded p) :
    a • (b • x) = (a * b) • x :=
  smul_smul a b x

private theorem kerPsi_smul_cancel {c : ℚ_[p]} (hc : c ≠ 0) {x y : kerPsiBounded p}
    (h : c • x = c • y) : x = y :=
  calc
    x = (1 : ℚ_[p]) • x := (one_smul ℚ_[p] x).symm
    _ = (c⁻¹ * c) • x := congrArg (· • x) (inv_mul_cancel₀ hc).symm
    _ = c⁻¹ • (c • x) := (kerPsi_smul_smul p c⁻¹ c x).symm
    _ = c⁻¹ • (c • y) := congrArg (c⁻¹ • ·) h
    _ = (c⁻¹ * c) • y := kerPsi_smul_smul p c⁻¹ c y
    _ = (1 : ℚ_[p]) • y := congrArg (· • y) (inv_mul_cancel₀ hc)
    _ = y := one_smul ℚ_[p] y

theorem kerPsiConv_comm (f g : kerPsiBounded p) :
    kerPsiConv p f g = kerPsiConv p g f := by
  rcases exists_pow_smul_eq_ofUnitsMeasureKerPsi p f with ⟨k₁, μ, hf⟩
  rcases exists_pow_smul_eq_ofUnitsMeasureKerPsi p g with ⟨k₂, ν, hg⟩
  have hne : ((p : ℚ_[p]) ^ k₁ * (p : ℚ_[p]) ^ k₂) ≠ 0 :=
    mul_ne_zero (padic_pow_ne_zero p k₁) (padic_pow_ne_zero p k₂)
  apply kerPsi_smul_cancel p hne
  have hL : kerPsiConv p (((p : ℚ_[p]) ^ k₁) • f) (((p : ℚ_[p]) ^ k₂) • g) =
      ((p : ℚ_[p]) ^ k₁ * (p : ℚ_[p]) ^ k₂) • kerPsiConv p f g :=
    (kerPsiConv_smul_left p _ f _).trans
      ((congrArg (((p : ℚ_[p]) ^ k₁) • ·) (kerPsiConv_smul_right p _ f g)).trans
        (kerPsi_smul_smul p _ _ _))
  have hR : kerPsiConv p (((p : ℚ_[p]) ^ k₂) • g) (((p : ℚ_[p]) ^ k₁) • f) =
      ((p : ℚ_[p]) ^ k₁ * (p : ℚ_[p]) ^ k₂) • kerPsiConv p g f :=
    (kerPsiConv_smul_left p _ g _).trans
      ((congrArg (((p : ℚ_[p]) ^ k₂) • ·) (kerPsiConv_smul_right p _ g f)).trans
        ((kerPsi_smul_smul p _ _ _).trans
          (congrArg (· • kerPsiConv p g f) (mul_comm _ _))))
  have hM1 : kerPsiConv p (((p : ℚ_[p]) ^ k₁) • f) (((p : ℚ_[p]) ^ k₂) • g) =
      ofUnitsMeasureKerPsi p (μ * ν) :=
    (congrArg₂ (fun a b ↦ kerPsiConv p a b) hf hg).trans
      (kerPsiConv_ofUnitsMeasureKerPsi p μ ν)
  have hM2 : kerPsiConv p (((p : ℚ_[p]) ^ k₂) • g) (((p : ℚ_[p]) ^ k₁) • f) =
      ofUnitsMeasureKerPsi p (ν * μ) :=
    (congrArg₂ (fun a b ↦ kerPsiConv p a b) hg hf).trans
      (kerPsiConv_ofUnitsMeasureKerPsi p ν μ)
  exact hL.symm.trans (hM1.trans ((congrArg (ofUnitsMeasureKerPsi p) (mul_comm μ ν)).trans
    (hM2.symm.trans hR)))

theorem kerPsiConv_assoc (f g h : kerPsiBounded p) :
    kerPsiConv p (kerPsiConv p f g) h = kerPsiConv p f (kerPsiConv p g h) := by
  rcases exists_pow_smul_eq_ofUnitsMeasureKerPsi p f with ⟨k₁, μ₁, hf⟩
  rcases exists_pow_smul_eq_ofUnitsMeasureKerPsi p g with ⟨k₂, μ₂, hg⟩
  rcases exists_pow_smul_eq_ofUnitsMeasureKerPsi p h with ⟨k₃, μ₃, hh⟩
  have hne : (((p : ℚ_[p]) ^ k₁) * ((p : ℚ_[p]) ^ k₂) * ((p : ℚ_[p]) ^ k₃)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (padic_pow_ne_zero p k₁) (padic_pow_ne_zero p k₂))
      (padic_pow_ne_zero p k₃)
  apply kerPsi_smul_cancel p hne
  have hL : kerPsiConv p (kerPsiConv p (((p : ℚ_[p]) ^ k₁) • f) (((p : ℚ_[p]) ^ k₂) • g))
        (((p : ℚ_[p]) ^ k₃) • h) =
      (((p : ℚ_[p]) ^ k₁) * ((p : ℚ_[p]) ^ k₂) * ((p : ℚ_[p]) ^ k₃)) •
        kerPsiConv p (kerPsiConv p f g) h :=
    calc
      kerPsiConv p (kerPsiConv p (((p : ℚ_[p]) ^ k₁) • f) (((p : ℚ_[p]) ^ k₂) • g))
          (((p : ℚ_[p]) ^ k₃) • h)
          = ((p : ℚ_[p]) ^ k₃) •
              kerPsiConv p (kerPsiConv p (((p : ℚ_[p]) ^ k₁) • f) (((p : ℚ_[p]) ^ k₂) • g)) h :=
            kerPsiConv_smul_right p _ _ h
      _ = ((p : ℚ_[p]) ^ k₃) •
            kerPsiConv p (((p : ℚ_[p]) ^ k₁) • kerPsiConv p f (((p : ℚ_[p]) ^ k₂) • g)) h :=
            congrArg (fun x ↦ ((p : ℚ_[p]) ^ k₃) • kerPsiConv p x h)
              (kerPsiConv_smul_left p _ f _)
      _ = ((p : ℚ_[p]) ^ k₃) •
            (((p : ℚ_[p]) ^ k₁) • kerPsiConv p (kerPsiConv p f (((p : ℚ_[p]) ^ k₂) • g)) h) :=
            congrArg (((p : ℚ_[p]) ^ k₃) • ·) (kerPsiConv_smul_left p _ _ h)
      _ = ((p : ℚ_[p]) ^ k₃) •
            (((p : ℚ_[p]) ^ k₁) • kerPsiConv p (((p : ℚ_[p]) ^ k₂) • kerPsiConv p f g) h) :=
            congrArg (fun x ↦ ((p : ℚ_[p]) ^ k₃) • (((p : ℚ_[p]) ^ k₁) • kerPsiConv p x h))
              (kerPsiConv_smul_right p _ f g)
      _ = ((p : ℚ_[p]) ^ k₃) •
            (((p : ℚ_[p]) ^ k₁) • (((p : ℚ_[p]) ^ k₂) • kerPsiConv p (kerPsiConv p f g) h)) :=
            congrArg (fun x ↦ ((p : ℚ_[p]) ^ k₃) • (((p : ℚ_[p]) ^ k₁) • x))
              (kerPsiConv_smul_left p _ _ h)
      _ = ((p : ℚ_[p]) ^ k₃) •
            ((((p : ℚ_[p]) ^ k₁) * ((p : ℚ_[p]) ^ k₂)) • kerPsiConv p (kerPsiConv p f g) h) :=
            congrArg (((p : ℚ_[p]) ^ k₃) • ·) (kerPsi_smul_smul p _ _ _)
      _ = (((p : ℚ_[p]) ^ k₃) * (((p : ℚ_[p]) ^ k₁) * ((p : ℚ_[p]) ^ k₂))) •
            kerPsiConv p (kerPsiConv p f g) h :=
            kerPsi_smul_smul p _ _ _
      _ = (((p : ℚ_[p]) ^ k₁) * ((p : ℚ_[p]) ^ k₂) * ((p : ℚ_[p]) ^ k₃)) •
            kerPsiConv p (kerPsiConv p f g) h :=
            congrArg (· • kerPsiConv p (kerPsiConv p f g) h) (by ring)
  have hR : kerPsiConv p (((p : ℚ_[p]) ^ k₁) • f)
        (kerPsiConv p (((p : ℚ_[p]) ^ k₂) • g) (((p : ℚ_[p]) ^ k₃) • h)) =
      (((p : ℚ_[p]) ^ k₁) * ((p : ℚ_[p]) ^ k₂) * ((p : ℚ_[p]) ^ k₃)) •
        kerPsiConv p f (kerPsiConv p g h) :=
    calc
      kerPsiConv p (((p : ℚ_[p]) ^ k₁) • f)
          (kerPsiConv p (((p : ℚ_[p]) ^ k₂) • g) (((p : ℚ_[p]) ^ k₃) • h))
          = ((p : ℚ_[p]) ^ k₁) •
              kerPsiConv p f (kerPsiConv p (((p : ℚ_[p]) ^ k₂) • g) (((p : ℚ_[p]) ^ k₃) • h)) :=
            kerPsiConv_smul_left p _ f _
      _ = ((p : ℚ_[p]) ^ k₁) •
            kerPsiConv p f (((p : ℚ_[p]) ^ k₂) • kerPsiConv p g (((p : ℚ_[p]) ^ k₃) • h)) :=
            congrArg (fun x ↦ ((p : ℚ_[p]) ^ k₁) • kerPsiConv p f x)
              (kerPsiConv_smul_left p _ g _)
      _ = ((p : ℚ_[p]) ^ k₁) •
            (((p : ℚ_[p]) ^ k₂) • kerPsiConv p f (kerPsiConv p g (((p : ℚ_[p]) ^ k₃) • h))) :=
            congrArg (((p : ℚ_[p]) ^ k₁) • ·) (kerPsiConv_smul_right p _ f _)
      _ = ((p : ℚ_[p]) ^ k₁) •
            (((p : ℚ_[p]) ^ k₂) • kerPsiConv p f (((p : ℚ_[p]) ^ k₃) • kerPsiConv p g h)) :=
            congrArg (fun x ↦ ((p : ℚ_[p]) ^ k₁) • (((p : ℚ_[p]) ^ k₂) • kerPsiConv p f x))
              (kerPsiConv_smul_right p _ g h)
      _ = ((p : ℚ_[p]) ^ k₁) •
            (((p : ℚ_[p]) ^ k₂) • (((p : ℚ_[p]) ^ k₃) • kerPsiConv p f (kerPsiConv p g h))) :=
            congrArg (fun x ↦ ((p : ℚ_[p]) ^ k₁) • (((p : ℚ_[p]) ^ k₂) • x))
              (kerPsiConv_smul_right p _ f _)
      _ = ((p : ℚ_[p]) ^ k₁) •
            ((((p : ℚ_[p]) ^ k₂) * ((p : ℚ_[p]) ^ k₃)) • kerPsiConv p f (kerPsiConv p g h)) :=
            congrArg (((p : ℚ_[p]) ^ k₁) • ·) (kerPsi_smul_smul p _ _ _)
      _ = (((p : ℚ_[p]) ^ k₁) * (((p : ℚ_[p]) ^ k₂) * ((p : ℚ_[p]) ^ k₃))) •
            kerPsiConv p f (kerPsiConv p g h) :=
            kerPsi_smul_smul p _ _ _
      _ = (((p : ℚ_[p]) ^ k₁) * ((p : ℚ_[p]) ^ k₂) * ((p : ℚ_[p]) ^ k₃)) •
            kerPsiConv p f (kerPsiConv p g h) :=
            congrArg (· • kerPsiConv p f (kerPsiConv p g h)) (by ring)
  have hML : kerPsiConv p (kerPsiConv p (((p : ℚ_[p]) ^ k₁) • f) (((p : ℚ_[p]) ^ k₂) • g))
        (((p : ℚ_[p]) ^ k₃) • h) =
      ofUnitsMeasureKerPsi p (μ₁ * μ₂ * μ₃) :=
    (congrArg₂ (fun a b ↦ kerPsiConv p a b)
      ((congrArg₂ (fun a b ↦ kerPsiConv p a b) hf hg).trans
        (kerPsiConv_ofUnitsMeasureKerPsi p μ₁ μ₂)) hh).trans
      (kerPsiConv_ofUnitsMeasureKerPsi p (μ₁ * μ₂) μ₃)
  have hMR : kerPsiConv p (((p : ℚ_[p]) ^ k₁) • f)
        (kerPsiConv p (((p : ℚ_[p]) ^ k₂) • g) (((p : ℚ_[p]) ^ k₃) • h)) =
      ofUnitsMeasureKerPsi p (μ₁ * (μ₂ * μ₃)) :=
    (congrArg₂ (fun a b ↦ kerPsiConv p a b) hf
      ((congrArg₂ (fun a b ↦ kerPsiConv p a b) hg hh).trans
        (kerPsiConv_ofUnitsMeasureKerPsi p μ₂ μ₃))).trans
      (kerPsiConv_ofUnitsMeasureKerPsi p μ₁ (μ₂ * μ₃))
  exact hL.symm.trans (hML.trans ((congrArg (ofUnitsMeasureKerPsi p) (mul_assoc μ₁ μ₂ μ₃)).trans
    (hMR.symm.trans hR)))

private theorem gammaActUnitsMeasure_eq_dirac_mul (u : ℤ_[p]ˣ)
    (μ : AbstractMeasure ℤ_[p]ˣ ℤ_[p] ℤ_[p]) :
    gammaActUnitsMeasure p u μ = AbstractMeasure.dirac ℤ_[p] u * μ := by
  apply AbstractMeasure.ext fun φ ↦ ?_
  rw [gammaActUnitsMeasure_apply, AbstractMeasure.mul_apply, AbstractMeasure.dirac_apply,
    AbstractMeasure.convolveFunRight_apply]
  congr 1

/-- $\Gamma$-equivariance of Iwasawa convolution in the left factor:
$(\sigma_u f) *_{\mathrm{Iw}} g = \sigma_u (f *_{\mathrm{Iw}} g)$. -/
theorem kerPsiConv_gammaAct_left (u : ℤ_[p]ˣ) (f g : kerPsiBounded p) :
    kerPsiConv p (gammaActKerPsi p u f) g = gammaActKerPsi p u (kerPsiConv p f g) := by
  rcases exists_pow_smul_eq_ofUnitsMeasureKerPsi p f with ⟨k₁, μ, hf⟩
  rcases exists_pow_smul_eq_ofUnitsMeasureKerPsi p g with ⟨k₂, ν, hg⟩
  have hne : (((p : ℚ_[p]) ^ k₁) * ((p : ℚ_[p]) ^ k₂)) ≠ 0 :=
    mul_ne_zero (padic_pow_ne_zero p k₁) (padic_pow_ne_zero p k₂)
  apply kerPsi_smul_cancel p hne
  have h1 : kerPsiConv p (gammaActKerPsi p u (((p : ℚ_[p]) ^ k₁) • f)) (((p : ℚ_[p]) ^ k₂) • g) =
      (((p : ℚ_[p]) ^ k₁) * ((p : ℚ_[p]) ^ k₂)) • kerPsiConv p (gammaActKerPsi p u f) g :=
    (congrArg (kerPsiConv p · _) (gammaActKerPsi_smul p u _ f)).trans
      ((kerPsiConv_smul_left p _ _ _).trans
        ((congrArg (((p : ℚ_[p]) ^ k₁) • ·) (kerPsiConv_smul_right p _ _ g)).trans
          (kerPsi_smul_smul p _ _ _)))
  have h2 : gammaActKerPsi p u (kerPsiConv p (((p : ℚ_[p]) ^ k₁) • f) (((p : ℚ_[p]) ^ k₂) • g)) =
      (((p : ℚ_[p]) ^ k₁) * ((p : ℚ_[p]) ^ k₂)) • gammaActKerPsi p u (kerPsiConv p f g) :=
    (congrArg (gammaActKerPsi p u) (kerPsiConv_smul_left p _ f _)).trans
      ((gammaActKerPsi_smul p u _ _).trans
        ((congrArg (fun x ↦ ((p : ℚ_[p]) ^ k₁) • gammaActKerPsi p u x)
            (kerPsiConv_smul_right p _ f g)).trans
          ((congrArg (((p : ℚ_[p]) ^ k₁) • ·) (gammaActKerPsi_smul p u _ _)).trans
            (kerPsi_smul_smul p _ _ _))))
  have hM1 : kerPsiConv p (gammaActKerPsi p u (((p : ℚ_[p]) ^ k₁) • f)) (((p : ℚ_[p]) ^ k₂) • g) =
      ofUnitsMeasureKerPsi p (gammaActUnitsMeasure p u μ * ν) :=
    (congrArg₂ (fun a b ↦ kerPsiConv p a b)
      ((congrArg (gammaActKerPsi p u) hf).trans (gammaActKerPsi_ofUnitsMeasureKerPsi p u μ))
      hg).trans (kerPsiConv_ofUnitsMeasureKerPsi p _ ν)
  have hM2 : gammaActKerPsi p u (kerPsiConv p (((p : ℚ_[p]) ^ k₁) • f) (((p : ℚ_[p]) ^ k₂) • g)) =
      ofUnitsMeasureKerPsi p (gammaActUnitsMeasure p u (μ * ν)) :=
    (congrArg (gammaActKerPsi p u)
      ((congrArg₂ (fun a b ↦ kerPsiConv p a b) hf hg).trans
        (kerPsiConv_ofUnitsMeasureKerPsi p μ ν))).trans
      (gammaActKerPsi_ofUnitsMeasureKerPsi p u (μ * ν))
  have hmul : gammaActUnitsMeasure p u μ * ν = gammaActUnitsMeasure p u (μ * ν) := by
    rw [gammaActUnitsMeasure_eq_dirac_mul p, gammaActUnitsMeasure_eq_dirac_mul p, mul_assoc]
  exact h1.symm.trans (hM1.trans ((congrArg (ofUnitsMeasureKerPsi p) hmul).trans
    (hM2.symm.trans h2)))

/-- $\Gamma$-equivariance of Iwasawa convolution in the right factor:
$f *_{\mathrm{Iw}} (\sigma_u g) = \sigma_u (f *_{\mathrm{Iw}} g)$. -/
theorem kerPsiConv_gammaAct_right (u : ℤ_[p]ˣ) (f g : kerPsiBounded p) :
    kerPsiConv p f (gammaActKerPsi p u g) = gammaActKerPsi p u (kerPsiConv p f g) :=
  (kerPsiConv_comm p f (gammaActKerPsi p u g)).trans
    ((kerPsiConv_gammaAct_left p u g f).trans
      (congrArg (gammaActKerPsi p u) (kerPsiConv_comm p g f)))

/-- Compatibility of the Iwasawa involution $\iota$ with convolution:
$\iota(f *_{\mathrm{Iw}} g) = \iota(f) *_{\mathrm{Iw}} \iota(g)$. -/
theorem iwasawaInvolutionKerPsi_kerPsiConv (f g : kerPsiBounded p) :
    iwasawaInvolutionKerPsi p (kerPsiConv p f g) =
      kerPsiConv p (iwasawaInvolutionKerPsi p f) (iwasawaInvolutionKerPsi p g) := by
  rcases exists_pow_smul_eq_ofUnitsMeasureKerPsi p f with ⟨k₁, μ, hf⟩
  rcases exists_pow_smul_eq_ofUnitsMeasureKerPsi p g with ⟨k₂, ν, hg⟩
  have hne : (((p : ℚ_[p]) ^ k₁) * ((p : ℚ_[p]) ^ k₂)) ≠ 0 :=
    mul_ne_zero (padic_pow_ne_zero p k₁) (padic_pow_ne_zero p k₂)
  apply kerPsi_smul_cancel p hne
  have h1 : iwasawaInvolutionKerPsi p
        (kerPsiConv p (((p : ℚ_[p]) ^ k₁) • f) (((p : ℚ_[p]) ^ k₂) • g)) =
      (((p : ℚ_[p]) ^ k₁) * ((p : ℚ_[p]) ^ k₂)) •
        iwasawaInvolutionKerPsi p (kerPsiConv p f g) :=
    (congrArg (iwasawaInvolutionKerPsi p) (kerPsiConv_smul_left p _ f _)).trans
      ((iwasawaInvolutionKerPsi_smul p _ _).trans
        ((congrArg (fun x ↦ ((p : ℚ_[p]) ^ k₁) • iwasawaInvolutionKerPsi p x)
            (kerPsiConv_smul_right p _ f g)).trans
          ((congrArg (((p : ℚ_[p]) ^ k₁) • ·) (iwasawaInvolutionKerPsi_smul p _ _)).trans
            (kerPsi_smul_smul p _ _ _))))
  have h2 : kerPsiConv p (iwasawaInvolutionKerPsi p (((p : ℚ_[p]) ^ k₁) • f))
        (iwasawaInvolutionKerPsi p (((p : ℚ_[p]) ^ k₂) • g)) =
      (((p : ℚ_[p]) ^ k₁) * ((p : ℚ_[p]) ^ k₂)) •
        kerPsiConv p (iwasawaInvolutionKerPsi p f) (iwasawaInvolutionKerPsi p g) :=
    (congrArg (kerPsiConv p · _) (iwasawaInvolutionKerPsi_smul p _ f)).trans
      ((kerPsiConv_smul_left p _ _ _).trans
        ((congrArg (fun x ↦ ((p : ℚ_[p]) ^ k₁) • kerPsiConv p _ x)
            (iwasawaInvolutionKerPsi_smul p _ g)).trans
          ((congrArg (((p : ℚ_[p]) ^ k₁) • ·) (kerPsiConv_smul_right p _ _ _)).trans
            (kerPsi_smul_smul p _ _ _))))
  have hM1 : iwasawaInvolutionKerPsi p
        (kerPsiConv p (((p : ℚ_[p]) ^ k₁) • f) (((p : ℚ_[p]) ^ k₂) • g)) =
      ofUnitsMeasureKerPsi p (iwasawaInvolutionMeasure p (μ * ν)) :=
    (congrArg (iwasawaInvolutionKerPsi p)
      ((congrArg₂ (fun a b ↦ kerPsiConv p a b) hf hg).trans
        (kerPsiConv_ofUnitsMeasureKerPsi p μ ν))).trans
      (iwasawaInvolutionKerPsi_ofUnitsMeasureKerPsi p (μ * ν))
  have hM2 : kerPsiConv p (iwasawaInvolutionKerPsi p (((p : ℚ_[p]) ^ k₁) • f))
        (iwasawaInvolutionKerPsi p (((p : ℚ_[p]) ^ k₂) • g)) =
      ofUnitsMeasureKerPsi p (iwasawaInvolutionMeasure p μ * iwasawaInvolutionMeasure p ν) :=
    (congrArg₂ (fun a b ↦ kerPsiConv p a b)
      ((congrArg (iwasawaInvolutionKerPsi p) hf).trans
        (iwasawaInvolutionKerPsi_ofUnitsMeasureKerPsi p μ))
      ((congrArg (iwasawaInvolutionKerPsi p) hg).trans
        (iwasawaInvolutionKerPsi_ofUnitsMeasureKerPsi p ν))).trans
      (kerPsiConv_ofUnitsMeasureKerPsi p _ _)
  exact h1.symm.trans (hM1.trans ((congrArg (ofUnitsMeasureKerPsi p)
    ((iwasawaInvolutionMeasure p).map_mul μ ν)).trans (hM2.symm.trans h2)))

private theorem constantCoeff_kerPsi_smul (c : ℚ_[p]) (x : kerPsiBounded p) :
    PowerSeries.constantCoeff ((c • x).1.1 : ℚ_[p]⟦X⟧) =
      c * PowerSeries.constantCoeff (x.1.1 : ℚ_[p]⟦X⟧) := by
  change PowerSeries.constantCoeff (c • (x.1.1 : ℚ_[p]⟦X⟧)) = _
  rw [PowerSeries.constantCoeff_smul, smul_eq_mul]

private theorem constantCoeff_kerPsi_add (x y : kerPsiBounded p) :
    PowerSeries.constantCoeff ((x + y).1.1 : ℚ_[p]⟦X⟧) =
      PowerSeries.constantCoeff (x.1.1 : ℚ_[p]⟦X⟧) +
        PowerSeries.constantCoeff (y.1.1 : ℚ_[p]⟦X⟧) := by
  change PowerSeries.constantCoeff ((x.1.1 : ℚ_[p]⟦X⟧) + (y.1.1 : ℚ_[p]⟦X⟧)) = _
  rw [map_add]

/-- Exact Mellin multiplicativity of Iwasawa convolution across every integer twist
$j \in \mathbb{Z}$:
$$(\partial^j (f *_{\mathrm{Iw}} g))(0) = (\partial^j f)(0) \cdot (\partial^j g)(0).$$ -/
theorem constantCoeff_zpowPartialKerPsi_kerPsiConv (j : ℤ) (f g : kerPsiBounded p) :
    PowerSeries.constantCoeff ((zpowPartialKerPsi p j (kerPsiConv p f g)).1.1 : ℚ_[p]⟦X⟧) =
      PowerSeries.constantCoeff ((zpowPartialKerPsi p j f).1.1 : ℚ_[p]⟦X⟧) *
        PowerSeries.constantCoeff ((zpowPartialKerPsi p j g).1.1 : ℚ_[p]⟦X⟧) := by
  rcases exists_pow_smul_eq_ofUnitsMeasureKerPsi p f with ⟨k₁, μ, hf⟩
  rcases exists_pow_smul_eq_ofUnitsMeasureKerPsi p g with ⟨k₂, ν, hg⟩
  have hne : ((p : ℚ_[p]) ^ k₁ * (p : ℚ_[p]) ^ k₂) ≠ 0 :=
    mul_ne_zero (padic_pow_ne_zero p k₁) (padic_pow_ne_zero p k₂)
  apply mul_left_cancel₀ hne
  have hLHS : ((p : ℚ_[p]) ^ k₁ * (p : ℚ_[p]) ^ k₂) *
        PowerSeries.constantCoeff ((zpowPartialKerPsi p j (kerPsiConv p f g)).1.1 : ℚ_[p]⟦X⟧) =
      (((μ * ν) (unitsZPowCharacter p j) : ℤ_[p]) : ℚ_[p]) := by
    have hscale : ((p : ℚ_[p]) ^ k₁ * (p : ℚ_[p]) ^ k₂) • kerPsiConv p f g =
        ofUnitsMeasureKerPsi p (μ * ν) :=
      ((kerPsi_smul_smul p _ _ _).symm).trans
        ((congrArg (((p : ℚ_[p]) ^ k₁) • ·) (kerPsiConv_smul_right p _ f g).symm).trans
          (((kerPsiConv_smul_left p _ f _).symm).trans
            ((congrArg₂ (fun a b ↦ kerPsiConv p a b) hf hg).trans
              (kerPsiConv_ofUnitsMeasureKerPsi p μ ν))))
    have hconst := congrArg
      (fun x : kerPsiBounded p ↦
        PowerSeries.constantCoeff ((zpowPartialKerPsi p j x).1.1 : ℚ_[p]⟦X⟧))
      hscale
    rw [zpowPartialKerPsi_smul p, constantCoeff_kerPsi_smul p,
      constantCoeff_zpowPartialKerPsi_ofUnitsMeasureKerPsi p] at hconst
    exact hconst
  have hF : ((p : ℚ_[p]) ^ k₁) *
        PowerSeries.constantCoeff ((zpowPartialKerPsi p j f).1.1 : ℚ_[p]⟦X⟧) =
      ((μ (unitsZPowCharacter p j) : ℤ_[p]) : ℚ_[p]) := by
    have hconst := congrArg
      (fun x : kerPsiBounded p ↦
        PowerSeries.constantCoeff ((zpowPartialKerPsi p j x).1.1 : ℚ_[p]⟦X⟧))
      hf
    rw [zpowPartialKerPsi_smul p, constantCoeff_kerPsi_smul p,
      constantCoeff_zpowPartialKerPsi_ofUnitsMeasureKerPsi p] at hconst
    exact hconst
  have hG : ((p : ℚ_[p]) ^ k₂) *
        PowerSeries.constantCoeff ((zpowPartialKerPsi p j g).1.1 : ℚ_[p]⟦X⟧) =
      ((ν (unitsZPowCharacter p j) : ℤ_[p]) : ℚ_[p]) := by
    have hconst := congrArg
      (fun x : kerPsiBounded p ↦
        PowerSeries.constantCoeff ((zpowPartialKerPsi p j x).1.1 : ℚ_[p]⟦X⟧))
      hg
    rw [zpowPartialKerPsi_smul p, constantCoeff_kerPsi_smul p,
      constantCoeff_zpowPartialKerPsi_ofUnitsMeasureKerPsi p] at hconst
    exact hconst
  have hchar : (μ * ν) (unitsZPowCharacter p j) =
      μ (unitsZPowCharacter p j) * ν (unitsZPowCharacter p j) := by
    rw [← ContinuousMonoidHom.characterIntegralAlgHom_apply, map_mul,
      ContinuousMonoidHom.characterIntegralAlgHom_apply,
      ContinuousMonoidHom.characterIntegralAlgHom_apply]
  rw [hLHS, hchar, PadicInt.coe_mul, ← hF, ← hG]
  ring

end IwasawaConvolution

/-! ### 2. The $\Lambda_{\mathbb{Q}_p}^{\psi = 0}$-Valued Iwasawa Pairing -/

section IwasawaLambdaPairing

variable (p : ℕ) [hp : Fact p.Prime]
variable (D : Type*) [AddCommGroup D] [Module ℚ_[p] D]

private def iwasawaLambdaPairingInner (ℓ : Module.Dual ℚ_[p] D) (fDual : kerPsiBounded p) :
    IwasawaKerPsi p D →ₗ[ℚ_[p]] kerPsiBounded p :=
  TensorProduct.lift <|
    LinearMap.mk₂ ℚ_[p]
      (fun (d : D) (f : kerPsiBounded p) ↦ ℓ d • kerPsiConv p fDual (iwasawaInvolutionKerPsi p f))
      (fun d₁ d₂ f ↦
        (congrArg (· • kerPsiConv p fDual (iwasawaInvolutionKerPsi p f)) (ℓ.map_add d₁ d₂)).trans
          (kerPsi_add_smul p (ℓ d₁) (ℓ d₂) _))
      (fun c d f ↦
        (congrArg (· • kerPsiConv p fDual (iwasawaInvolutionKerPsi p f))
          ((ℓ.map_smul c d).trans (smul_eq_mul c (ℓ d)))).trans
          (kerPsi_smul_smul p c (ℓ d) _).symm)
      (fun d f₁ f₂ ↦
        (congrArg (fun x ↦ ℓ d • kerPsiConv p fDual x)
          (iwasawaInvolutionKerPsi_add p f₁ f₂)).trans
          ((congrArg (ℓ d • ·) (kerPsiConv_add_right p fDual _ _)).trans
            (kerPsi_smul_add p (ℓ d) _ _)))
      (fun c d f ↦
        (congrArg (fun x ↦ ℓ d • kerPsiConv p fDual x)
          (iwasawaInvolutionKerPsi_smul p c f)).trans
          ((congrArg (ℓ d • ·) (kerPsiConv_smul_right p c fDual _)).trans
            ((kerPsi_smul_smul p (ℓ d) c _).trans
              ((congrArg (· • _) (mul_comm (ℓ d) c)).trans
                (kerPsi_smul_smul p c (ℓ d) _).symm))))

private theorem iwasawaLambdaPairingInner_tmul (ℓ : Module.Dual ℚ_[p] D) (fDual : kerPsiBounded p)
    (d : D) (f : kerPsiBounded p) :
    iwasawaLambdaPairingInner p D ℓ fDual (d ⊗ₜ[ℚ_[p]] f) =
      ℓ d • kerPsiConv p fDual (iwasawaInvolutionKerPsi p f) := by
  rfl

/-- The canonical $\Lambda_{\mathbb{Q}_p}^{\psi = 0}$-valued Iwasawa pairing
$$\langle \cdot, \cdot \rangle_{\mathrm{Iw}} :
  (D^* \otimes_{\mathbb{Q}_p} \Lambda_{\mathbb{Q}_p}^{\psi = 0}) \times
  (D \otimes_{\mathbb{Q}_p} \Lambda_{\mathbb{Q}_p}^{\psi = 0})^\iota
  \longrightarrow \Lambda_{\mathbb{Q}_p}^{\psi = 0},$$
defined on pure tensors by
$\langle \ell \otimes f^*, d \otimes f \rangle_{\mathrm{Iw}} =
  \ell(d) \cdot (f^* *_{\mathrm{Iw}} \iota(f))$. -/
def iwasawaLambdaPairing :
    IwasawaKerPsi p (Module.Dual ℚ_[p] D) →ₗ[ℚ_[p]]
      IwasawaKerPsi p D →ₗ[ℚ_[p]] kerPsiBounded p :=
  TensorProduct.lift <|
    LinearMap.mk₂ ℚ_[p]
      (iwasawaLambdaPairingInner p D)
      (fun ℓ₁ ℓ₂ fDual ↦ by
        apply TensorProduct.ext'
        intro d f
        exact (iwasawaLambdaPairingInner_tmul p D (ℓ₁ + ℓ₂) fDual d f).trans
          ((kerPsi_add_smul p (ℓ₁ d) (ℓ₂ d) _).trans
            (congrArg₂ (· + ·)
              (iwasawaLambdaPairingInner_tmul p D ℓ₁ fDual d f).symm
              (iwasawaLambdaPairingInner_tmul p D ℓ₂ fDual d f).symm)))
      (fun c ℓ fDual ↦ by
        apply TensorProduct.ext'
        intro d f
        exact (iwasawaLambdaPairingInner_tmul p D (c • ℓ) fDual d f).trans
          ((kerPsi_smul_smul p c (ℓ d) _).symm.trans
            (congrArg (c • ·) (iwasawaLambdaPairingInner_tmul p D ℓ fDual d f).symm)))
      (fun ℓ f₁ f₂ ↦ by
        apply TensorProduct.ext'
        intro d f
        exact (iwasawaLambdaPairingInner_tmul p D ℓ (f₁ + f₂) d f).trans
          ((congrArg (ℓ d • ·) (kerPsiConv_add_left p f₁ f₂ _)).trans
            ((kerPsi_smul_add p (ℓ d) _ _).trans
              (congrArg₂ (· + ·)
                (iwasawaLambdaPairingInner_tmul p D ℓ f₁ d f).symm
                (iwasawaLambdaPairingInner_tmul p D ℓ f₂ d f).symm))))
      (fun c ℓ f₁ ↦ by
        apply TensorProduct.ext'
        intro d f
        exact (iwasawaLambdaPairingInner_tmul p D ℓ (c • f₁) d f).trans
          ((congrArg (ℓ d • ·) (kerPsiConv_smul_left p c f₁ _)).trans
            ((kerPsi_smul_smul p (ℓ d) c _).trans
              ((congrArg (· • _) (mul_comm (ℓ d) c)).trans
                ((kerPsi_smul_smul p c (ℓ d) _).symm.trans
                  (congrArg (c • ·) (iwasawaLambdaPairingInner_tmul p D ℓ f₁ d f).symm))))))

@[simp]
theorem iwasawaLambdaPairing_tmul (ℓ : Module.Dual ℚ_[p] D) (fDual : kerPsiBounded p)
    (d : D) (f : kerPsiBounded p) :
    iwasawaLambdaPairing p D (ℓ ⊗ₜ[ℚ_[p]] fDual) (d ⊗ₜ[ℚ_[p]] f) =
      ℓ d • kerPsiConv p fDual (iwasawaInvolutionKerPsi p f) := by
  rfl

/-- Left $\Gamma$-equivariance of the $\Lambda$-valued Iwasawa pairing:
$\langle \sigma_u g^*, g \rangle_{\mathrm{Iw}} = \sigma_u \langle g^*, g \rangle_{\mathrm{Iw}}$. -/
theorem iwasawaLambdaPairing_gammaAct_left (u : ℤ_[p]ˣ)
    (gDual : IwasawaKerPsi p (Module.Dual ℚ_[p] D)) (g : IwasawaKerPsi p D) :
    iwasawaLambdaPairing p D (iwasawaGammaAct p (Module.Dual ℚ_[p] D) u gDual) g =
      gammaActKerPsi p u (iwasawaLambdaPairing p D gDual g) := by
  induction gDual using TensorProduct.inductionOn with
  | tmul ℓ fDual =>
    induction g using TensorProduct.inductionOn with
    | tmul d f =>
      exact (congrArg (iwasawaLambdaPairing p D · (d ⊗ₜ[ℚ_[p]] f))
          (iwasawaGammaAct_tmul p (Module.Dual ℚ_[p] D) u ℓ fDual)).trans
        ((iwasawaLambdaPairing_tmul p D ℓ (gammaActKerPsi p u fDual) d f).trans
          ((congrArg (ℓ d • ·) (kerPsiConv_gammaAct_left p u fDual _)).trans
            ((gammaActKerPsi_smul p u (ℓ d) _).symm.trans
              (congrArg (gammaActKerPsi p u) (iwasawaLambdaPairing_tmul p D ℓ fDual d f).symm))))
    | add x y ihx ihy =>
      exact ((iwasawaLambdaPairing p D _).map_add x y).trans
        ((congrArg₂ (· + ·) ihx ihy).trans
          ((gammaActKerPsi_add p u _ _).symm.trans
            (congrArg (gammaActKerPsi p u) ((iwasawaLambdaPairing p D _).map_add x y).symm)))
  | add x y ihx ihy =>
    have h1 : iwasawaLambdaPairing p D (iwasawaGammaAct p (Module.Dual ℚ_[p] D) u (x + y)) g =
        iwasawaLambdaPairing p D (iwasawaGammaAct p (Module.Dual ℚ_[p] D) u x) g +
          iwasawaLambdaPairing p D (iwasawaGammaAct p (Module.Dual ℚ_[p] D) u y) g :=
      (congrArg (iwasawaLambdaPairing p D · g)
        ((iwasawaGammaAct p (Module.Dual ℚ_[p] D) u).map_add x y)).trans
        (congrArg (fun L ↦ L g) ((iwasawaLambdaPairing p D).map_add _ _))
    have h2 : iwasawaLambdaPairing p D (x + y) g =
        iwasawaLambdaPairing p D x g + iwasawaLambdaPairing p D y g :=
      congrArg (fun L ↦ L g) ((iwasawaLambdaPairing p D).map_add x y)
    exact h1.trans ((congrArg₂ (· + ·) ihx ihy).trans
      ((gammaActKerPsi_add p u _ _).symm.trans (congrArg (gammaActKerPsi p u) h2.symm)))

/-- Right $\Gamma$-contravariance (from the Iwasawa involution $\iota$):
$\langle g^*, \sigma_u g \rangle_{\mathrm{Iw}} =
  \sigma_{u^{-1}} \langle g^*, g \rangle_{\mathrm{Iw}}$. -/
theorem iwasawaLambdaPairing_gammaAct_right (u : ℤ_[p]ˣ)
    (gDual : IwasawaKerPsi p (Module.Dual ℚ_[p] D)) (g : IwasawaKerPsi p D) :
    iwasawaLambdaPairing p D gDual (iwasawaGammaAct p D u g) =
      gammaActKerPsi p u⁻¹ (iwasawaLambdaPairing p D gDual g) := by
  induction gDual using TensorProduct.inductionOn with
  | tmul ℓ fDual =>
    induction g using TensorProduct.inductionOn with
    | tmul d f =>
      exact (congrArg (iwasawaLambdaPairing p D (ℓ ⊗ₜ[ℚ_[p]] fDual))
          (iwasawaGammaAct_tmul p D u d f)).trans
        ((iwasawaLambdaPairing_tmul p D ℓ fDual d (gammaActKerPsi p u f)).trans
          ((congrArg (fun x ↦ ℓ d • kerPsiConv p fDual x)
              (iwasawaInvolutionKerPsi_gammaAct p u f)).trans
            ((congrArg (ℓ d • ·) (kerPsiConv_gammaAct_right p u⁻¹ fDual _)).trans
              ((gammaActKerPsi_smul p u⁻¹ (ℓ d) _).symm.trans
                (congrArg (gammaActKerPsi p u⁻¹)
                  (iwasawaLambdaPairing_tmul p D ℓ fDual d f).symm)))))
    | add x y ihx ihy =>
      exact ((congrArg (iwasawaLambdaPairing p D (ℓ ⊗ₜ[ℚ_[p]] fDual))
          ((iwasawaGammaAct p D u).map_add x y)).trans
        ((iwasawaLambdaPairing p D (ℓ ⊗ₜ[ℚ_[p]] fDual)).map_add _ _)).trans
        ((congrArg₂ (· + ·) ihx ihy).trans
          ((gammaActKerPsi_add p u⁻¹ _ _).symm.trans
            (congrArg (gammaActKerPsi p u⁻¹)
              ((iwasawaLambdaPairing p D (ℓ ⊗ₜ[ℚ_[p]] fDual)).map_add x y).symm)))
  | add x y ihx ihy =>
    have h1 : iwasawaLambdaPairing p D (x + y) (iwasawaGammaAct p D u g) =
        iwasawaLambdaPairing p D x (iwasawaGammaAct p D u g) +
          iwasawaLambdaPairing p D y (iwasawaGammaAct p D u g) :=
      congrArg (fun L ↦ L (iwasawaGammaAct p D u g)) ((iwasawaLambdaPairing p D).map_add x y)
    have h2 : iwasawaLambdaPairing p D (x + y) g =
        iwasawaLambdaPairing p D x g + iwasawaLambdaPairing p D y g :=
      congrArg (fun L ↦ L g) ((iwasawaLambdaPairing p D).map_add x y)
    exact h1.trans ((congrArg₂ (· + ·) ihx ihy).trans
      ((gammaActKerPsi_add p u⁻¹ _ _).symm.trans (congrArg (gammaActKerPsi p u⁻¹) h2.symm)))

/-- Diagonal $\Gamma$-invariance of the $\Lambda$-valued Iwasawa pairing:
$\langle \sigma_u g^*, \sigma_u g \rangle_{\mathrm{Iw}} = \langle g^*, g \rangle_{\mathrm{Iw}}$. -/
theorem iwasawaLambdaPairing_gammaAct_diag (u : ℤ_[p]ˣ)
    (gDual : IwasawaKerPsi p (Module.Dual ℚ_[p] D)) (g : IwasawaKerPsi p D) :
    iwasawaLambdaPairing p D (iwasawaGammaAct p (Module.Dual ℚ_[p] D) u gDual)
        (iwasawaGammaAct p D u g) =
      iwasawaLambdaPairing p D gDual g :=
  (iwasawaLambdaPairing_gammaAct_left p D u gDual (iwasawaGammaAct p D u g)).trans
    ((congrArg (gammaActKerPsi p u) (iwasawaLambdaPairing_gammaAct_right p D u gDual g)).trans
      ((gammaActKerPsi_mul p u u⁻¹ _).symm.trans
        ((congrArg (fun v ↦ gammaActKerPsi p v _) (mul_inv_cancel u)).trans
          (gammaActKerPsi_one p _))))

/-- Involution symmetry of the $\Lambda$-valued Iwasawa pairing:
$\iota(\langle g^*, g \rangle_{\mathrm{Iw}}) = \langle \iota g^*, \iota g \rangle_{\mathrm{Iw}}$. -/
theorem iwasawaLambdaPairing_involution
    (gDual : IwasawaKerPsi p (Module.Dual ℚ_[p] D)) (g : IwasawaKerPsi p D) :
    iwasawaInvolutionKerPsi p (iwasawaLambdaPairing p D gDual g) =
      iwasawaLambdaPairing p D (iwasawaInvolution p (Module.Dual ℚ_[p] D) gDual)
        (iwasawaInvolution p D g) := by
  induction gDual using TensorProduct.inductionOn with
  | tmul ℓ fDual =>
    induction g using TensorProduct.inductionOn with
    | tmul d f =>
      exact (congrArg (iwasawaInvolutionKerPsi p) (iwasawaLambdaPairing_tmul p D ℓ fDual d f)).trans
        ((iwasawaInvolutionKerPsi_smul p (ℓ d) _).trans
          ((congrArg (ℓ d • ·) (iwasawaInvolutionKerPsi_kerPsiConv p fDual _)).trans
            ((iwasawaLambdaPairing_tmul p D ℓ (iwasawaInvolutionKerPsi p fDual) d
                (iwasawaInvolutionKerPsi p f)).symm.trans
              (congrArg₂ (fun a b ↦ iwasawaLambdaPairing p D a b)
                (iwasawaInvolution_tmul p (Module.Dual ℚ_[p] D) ℓ fDual).symm
                (iwasawaInvolution_tmul p D d f).symm))))
    | add x y ihx ihy =>
      have hL : iwasawaInvolutionKerPsi p (iwasawaLambdaPairing p D (ℓ ⊗ₜ[ℚ_[p]] fDual) (x + y)) =
          iwasawaInvolutionKerPsi p (iwasawaLambdaPairing p D (ℓ ⊗ₜ[ℚ_[p]] fDual) x) +
            iwasawaInvolutionKerPsi p (iwasawaLambdaPairing p D (ℓ ⊗ₜ[ℚ_[p]] fDual) y) :=
        (congrArg (iwasawaInvolutionKerPsi p)
          ((iwasawaLambdaPairing p D (ℓ ⊗ₜ[ℚ_[p]] fDual)).map_add x y)).trans
          (iwasawaInvolutionKerPsi_add p _ _)
      have hR : iwasawaLambdaPairing p D
            (iwasawaInvolution p (Module.Dual ℚ_[p] D) (ℓ ⊗ₜ[ℚ_[p]] fDual))
            (iwasawaInvolution p D (x + y)) =
          iwasawaLambdaPairing p D
            (iwasawaInvolution p (Module.Dual ℚ_[p] D) (ℓ ⊗ₜ[ℚ_[p]] fDual))
            (iwasawaInvolution p D x) +
          iwasawaLambdaPairing p D
            (iwasawaInvolution p (Module.Dual ℚ_[p] D) (ℓ ⊗ₜ[ℚ_[p]] fDual))
            (iwasawaInvolution p D y) :=
        (congrArg (iwasawaLambdaPairing p D _) ((iwasawaInvolution p D).map_add x y)).trans
          ((iwasawaLambdaPairing p D _).map_add _ _)
      exact hL.trans ((congrArg₂ (· + ·) ihx ihy).trans hR.symm)
  | add x y ihx ihy =>
    have hL : iwasawaInvolutionKerPsi p (iwasawaLambdaPairing p D (x + y) g) =
        iwasawaInvolutionKerPsi p (iwasawaLambdaPairing p D x g) +
          iwasawaInvolutionKerPsi p (iwasawaLambdaPairing p D y g) :=
      (congrArg (iwasawaInvolutionKerPsi p)
        (congrArg (fun L ↦ L g) ((iwasawaLambdaPairing p D).map_add x y))).trans
        (iwasawaInvolutionKerPsi_add p _ _)
    have hR : iwasawaLambdaPairing p D (iwasawaInvolution p (Module.Dual ℚ_[p] D) (x + y))
          (iwasawaInvolution p D g) =
        iwasawaLambdaPairing p D (iwasawaInvolution p (Module.Dual ℚ_[p] D) x)
          (iwasawaInvolution p D g) +
        iwasawaLambdaPairing p D (iwasawaInvolution p (Module.Dual ℚ_[p] D) y)
          (iwasawaInvolution p D g) :=
      (congrArg (iwasawaLambdaPairing p D · (iwasawaInvolution p D g))
        ((iwasawaInvolution p (Module.Dual ℚ_[p] D)).map_add x y)).trans
        (congrArg (fun L ↦ L (iwasawaInvolution p D g)) ((iwasawaLambdaPairing p D).map_add _ _))
    exact hL.trans ((congrArg₂ (· + ·) ihx ihy).trans hR.symm)

/-- The twist-$j$ scalar specialization of the Iwasawa local pairing:
$\langle g^*, g \rangle_{\mathrm{Iw}, j} =
  \langle \mathrm{ev}_j(g^*),\, \mathrm{ev}_{-j}(g) \rangle_{D^*, D}$, where
$\mathrm{ev}_m(h) = \mathrm{ev}_0(\partial^m h)$. -/
def iwasawaLocalPairingTwist (j : ℤ) :
    IwasawaKerPsi p (Module.Dual ℚ_[p] D) →ₗ[ℚ_[p]] IwasawaKerPsi p D →ₗ[ℚ_[p]] ℚ_[p] where
  toFun gDual := (iwasawaEvalTwist p (Module.Dual ℚ_[p] D) (-j) gDual).comp (iwasawaEvalTwist p D j)
  map_add' g₁ g₂ := by ext g; simp
  map_smul' c g₁ := by ext g; simp

theorem iwasawaLocalPairingTwist_apply (j : ℤ)
    (gDual : IwasawaKerPsi p (Module.Dual ℚ_[p] D)) (g : IwasawaKerPsi p D) :
    iwasawaLocalPairingTwist p D j gDual g =
      (iwasawaEvalTwist p (Module.Dual ℚ_[p] D) (-j) gDual) (iwasawaEvalTwist p D j g) := by
  rfl

/-- Exact twist-$j$ specialization of the $\Lambda$-valued Iwasawa pairing:
for every $j \in \mathbb{Z}$, $g^* \in \mathcal{M}_{\mathrm{Iw}}(D^*)$, and
$g \in \mathcal{M}_{\mathrm{Iw}}(D)$,
$$(\partial^j \langle g^*, g \rangle_{\mathrm{Iw}})(0) =
  \langle \mathrm{ev}_j(g^*),\, \mathrm{ev}_{-j}(g) \rangle_{D^*, D}.$$ -/
theorem constantCoeff_zpowPartialKerPsi_iwasawaLambdaPairing (j : ℤ)
    (gDual : IwasawaKerPsi p (Module.Dual ℚ_[p] D)) (g : IwasawaKerPsi p D) :
    PowerSeries.constantCoeff
        ((zpowPartialKerPsi p j (iwasawaLambdaPairing p D gDual g)).1.1 : ℚ_[p]⟦X⟧) =
      iwasawaLocalPairingTwist p D j gDual g := by
  induction gDual using TensorProduct.inductionOn with
  | tmul ℓ fDual =>
    induction g using TensorProduct.inductionOn with
    | tmul d f =>
      have hL : PowerSeries.constantCoeff
            ((zpowPartialKerPsi p j
              (iwasawaLambdaPairing p D (ℓ ⊗ₜ[ℚ_[p]] fDual) (d ⊗ₜ[ℚ_[p]] f))).1.1 : ℚ_[p]⟦X⟧) =
          ℓ d * (PowerSeries.constantCoeff ((zpowPartialKerPsi p j fDual).1.1 : ℚ_[p]⟦X⟧) *
            PowerSeries.constantCoeff ((zpowPartialKerPsi p (-j) f).1.1 : ℚ_[p]⟦X⟧)) := by
        have hstep : zpowPartialKerPsi p j
              (iwasawaLambdaPairing p D (ℓ ⊗ₜ[ℚ_[p]] fDual) (d ⊗ₜ[ℚ_[p]] f)) =
            ℓ d • zpowPartialKerPsi p j (kerPsiConv p fDual (iwasawaInvolutionKerPsi p f)) :=
          (congrArg (zpowPartialKerPsi p j) (iwasawaLambdaPairing_tmul p D ℓ fDual d f)).trans
            (zpowPartialKerPsi_smul p j (ℓ d) _)
        rw [hstep, constantCoeff_kerPsi_smul p, constantCoeff_zpowPartialKerPsi_kerPsiConv p,
          constantCoeff_zpowPartialKerPsi_iwasawaInvolutionKerPsi p]
      have hR : iwasawaLocalPairingTwist p D j (ℓ ⊗ₜ[ℚ_[p]] fDual) (d ⊗ₜ[ℚ_[p]] f) =
          PowerSeries.constantCoeff ((zpowPartialKerPsi p (-(-j)) fDual).1.1 : ℚ_[p]⟦X⟧) *
            (PowerSeries.constantCoeff ((zpowPartialKerPsi p (-j) f).1.1 : ℚ_[p]⟦X⟧) * ℓ d) := by
        rw [iwasawaLocalPairingTwist_apply p D, iwasawaEvalTwist_tmul, iwasawaEvalTwist_tmul,
          LinearMap.smul_apply, ℓ.map_smul, smul_eq_mul, smul_eq_mul]
      rw [hL, hR, neg_neg]
      ring
    | add x y ihx ihy =>
      have hL : PowerSeries.constantCoeff
            ((zpowPartialKerPsi p j
              (iwasawaLambdaPairing p D (ℓ ⊗ₜ[ℚ_[p]] fDual) (x + y))).1.1 : ℚ_[p]⟦X⟧) =
          PowerSeries.constantCoeff
            ((zpowPartialKerPsi p j
              (iwasawaLambdaPairing p D (ℓ ⊗ₜ[ℚ_[p]] fDual) x)).1.1 : ℚ_[p]⟦X⟧) +
          PowerSeries.constantCoeff
            ((zpowPartialKerPsi p j
              (iwasawaLambdaPairing p D (ℓ ⊗ₜ[ℚ_[p]] fDual) y)).1.1 : ℚ_[p]⟦X⟧) := by
        have h1 : zpowPartialKerPsi p j
              (iwasawaLambdaPairing p D (ℓ ⊗ₜ[ℚ_[p]] fDual) (x + y)) =
            zpowPartialKerPsi p j (iwasawaLambdaPairing p D (ℓ ⊗ₜ[ℚ_[p]] fDual) x) +
              zpowPartialKerPsi p j (iwasawaLambdaPairing p D (ℓ ⊗ₜ[ℚ_[p]] fDual) y) :=
          (congrArg (zpowPartialKerPsi p j)
            ((iwasawaLambdaPairing p D (ℓ ⊗ₜ[ℚ_[p]] fDual)).map_add x y)).trans
            (zpowPartialKerPsi_map_add p j _ _)
        exact (congrArg (fun z : kerPsiBounded p ↦ PowerSeries.constantCoeff (z.1.1 : ℚ_[p]⟦X⟧))
          h1).trans (constantCoeff_kerPsi_add p _ _)
      rw [hL, ihx, ihy, (iwasawaLocalPairingTwist p D j _).map_add]
  | add x y ihx ihy =>
    have hL : PowerSeries.constantCoeff
          ((zpowPartialKerPsi p j (iwasawaLambdaPairing p D (x + y) g)).1.1 : ℚ_[p]⟦X⟧) =
        PowerSeries.constantCoeff
          ((zpowPartialKerPsi p j (iwasawaLambdaPairing p D x g)).1.1 : ℚ_[p]⟦X⟧) +
        PowerSeries.constantCoeff
          ((zpowPartialKerPsi p j (iwasawaLambdaPairing p D y g)).1.1 : ℚ_[p]⟦X⟧) := by
      have h1 : zpowPartialKerPsi p j (iwasawaLambdaPairing p D (x + y) g) =
          zpowPartialKerPsi p j (iwasawaLambdaPairing p D x g) +
            zpowPartialKerPsi p j (iwasawaLambdaPairing p D y g) :=
        (congrArg (zpowPartialKerPsi p j)
          (congrArg (fun L ↦ L g) ((iwasawaLambdaPairing p D).map_add x y))).trans
          (zpowPartialKerPsi_map_add p j _ _)
      exact (congrArg (fun z : kerPsiBounded p ↦ PowerSeries.constantCoeff (z.1.1 : ℚ_[p]⟦X⟧))
        h1).trans (constantCoeff_kerPsi_add p _ _)
    rw [hL, ihx, ihy, (iwasawaLocalPairingTwist p D j).map_add, LinearMap.add_apply]

/-- Constant term of the twist-$j$ Mellin derivative of the Dirac unit $\delta_1$ in
$\Lambda_{\mathbb{Q}_p}^{\psi = 0}$ equals $1$. -/
theorem constantCoeff_zpowPartialKerPsi_dirac_one (j : ℤ) :
    PowerSeries.constantCoeff
      ((zpowPartialKerPsi p j (ofUnitsMeasureKerPsi p (AbstractMeasure.dirac ℤ_[p] 1))).1.1 :
        ℚ_[p]⟦X⟧) = 1 := by
  rw [constantCoeff_zpowPartialKerPsi_ofUnitsMeasureKerPsi, AbstractMeasure.dirac_apply]
  have hchar : unitsZPowCharacter p j 1 = 1 := by
    rw [unitsZPowCharacter_apply, one_zpow, Units.val_one]
  change ((unitsZPowCharacter p j 1 : ℤ_[p]) : ℚ_[p]) = 1
  rw [hchar, PadicInt.coe_one]

/-- Non-degenerate Dirac-pair evaluation of the $\Lambda$-valued Iwasawa pairing:
whenever $\ell(d) = 1$, pairing $\ell \otimes \delta_u$ against $d \otimes \delta_u$ yields
$\delta_1$ and evaluates to $1$ at every twist $j \in \mathbb{Z}$. -/
theorem constantCoeff_zpowPartialKerPsi_iwasawaLambdaPairing_tmul_dirac
    (j : ℤ) (u : ℤ_[p]ˣ) (ℓ : Module.Dual ℚ_[p] D) (d : D) (hℓd : ℓ d = 1) :
    PowerSeries.constantCoeff
        ((zpowPartialKerPsi p j
          (iwasawaLambdaPairing p D
            (ℓ ⊗ₜ[ℚ_[p]] ofUnitsMeasureKerPsi p (AbstractMeasure.dirac ℤ_[p] u))
            (d ⊗ₜ[ℚ_[p]] ofUnitsMeasureKerPsi p (AbstractMeasure.dirac ℤ_[p] u)))).1.1 :
          ℚ_[p]⟦X⟧) = 1 := by
  set f := ofUnitsMeasureKerPsi p (AbstractMeasure.dirac ℤ_[p] u)
  have h1 : iwasawaLambdaPairing p D (ℓ ⊗ₜ[ℚ_[p]] f) (d ⊗ₜ[ℚ_[p]] f) =
      ofUnitsMeasureKerPsi p (AbstractMeasure.dirac ℤ_[p] 1) :=
    calc
      iwasawaLambdaPairing p D (ℓ ⊗ₜ[ℚ_[p]] f) (d ⊗ₜ[ℚ_[p]] f)
          = ℓ d • kerPsiConv p f (iwasawaInvolutionKerPsi p f) :=
            iwasawaLambdaPairing_tmul p D ℓ f d f
      _ = (1 : ℚ_[p]) • kerPsiConv p f (iwasawaInvolutionKerPsi p f) :=
            congrArg (· • _) hℓd
      _ = kerPsiConv p f (iwasawaInvolutionKerPsi p f) := one_smul ℚ_[p] _
      _ = kerPsiConv p f (ofUnitsMeasureKerPsi p (AbstractMeasure.dirac ℤ_[p] u⁻¹)) :=
            congrArg (kerPsiConv p f)
              ((iwasawaInvolutionKerPsi_ofUnitsMeasureKerPsi p _).trans
                (congrArg (ofUnitsMeasureKerPsi p) (iwasawaInvolutionMeasure_dirac p u)))
      _ = ofUnitsMeasureKerPsi p
            (AbstractMeasure.dirac ℤ_[p] u * AbstractMeasure.dirac ℤ_[p] u⁻¹) :=
            kerPsiConv_ofUnitsMeasureKerPsi p _ _
      _ = ofUnitsMeasureKerPsi p (AbstractMeasure.dirac ℤ_[p] 1) :=
            congrArg (ofUnitsMeasureKerPsi p)
              ((AbstractMeasure.dirac_mul_dirac u u⁻¹).trans
                (congrArg (AbstractMeasure.dirac ℤ_[p]) (mul_inv_cancel u)))
  exact (congrArg (fun z : kerPsiBounded p ↦
      PowerSeries.constantCoeff ((zpowPartialKerPsi p j z).1.1 : ℚ_[p]⟦X⟧)) h1).trans
    (constantCoeff_zpowPartialKerPsi_dirac_one p j)

/-- Instantiated non-vacuity witness for the $\Lambda$-valued Iwasawa pairing at $u = 1 + p$:
the pairing of $\mathrm{id} \otimes \delta_{1 + p}$ with $1 \otimes \delta_{1 + p}$ is
$\Gamma$-invariant and specializes to $1 \neq 0$ at twist $j = 2$. -/
theorem iwasawaLambdaPairing_dirac_witness :
    ∃ u : ℤ_[p]ˣ,
      (u : ℤ_[p]) = 1 + (p : ℤ_[p]) ∧
      let f := ofUnitsMeasureKerPsi p (AbstractMeasure.dirac ℤ_[p] u)
      let g : IwasawaKerPsi p ℚ_[p] := (1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] f
      let gDual : IwasawaKerPsi p (Module.Dual ℚ_[p] ℚ_[p]) :=
        (LinearMap.id : Module.Dual ℚ_[p] ℚ_[p]) ⊗ₜ[ℚ_[p]] f
      iwasawaLambdaPairing p ℚ_[p] (iwasawaGammaAct p (Module.Dual ℚ_[p] ℚ_[p]) u gDual)
          (iwasawaGammaAct p ℚ_[p] u g) =
        iwasawaLambdaPairing p ℚ_[p] gDual g ∧
      PowerSeries.constantCoeff
          ((zpowPartialKerPsi p 2 (iwasawaLambdaPairing p ℚ_[p] gDual g)).1.1 : ℚ_[p]⟦X⟧) = 1 := by
  rcases kerPsiTwists_dirac_witness p with ⟨u, hu_int, -⟩
  refine ⟨u, hu_int, ?_, ?_⟩
  · exact iwasawaLambdaPairing_gammaAct_diag p ℚ_[p] u _ _
  · exact constantCoeff_zpowPartialKerPsi_iwasawaLambdaPairing_tmul_dirac p ℚ_[p] 2 u
      LinearMap.id 1 rfl

end IwasawaLambdaPairing

end

end

end SyntomicRegulator
