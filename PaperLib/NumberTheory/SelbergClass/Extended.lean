/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.SelbergClass.Basic

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaGrowthBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.LSeries.Injectivity
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip

/-!
# The Extended Selberg Class and Asymmetric Functional Equation

Develops the **extended Selberg class** $\mathcal{S}^\sharp$ of Kaczorowski and Perelli
(*Acta Math.* 182 (1999), 207–241) on `SelbergClass.SelbergLFunction` under standard Lean axioms:
archimedean invariants, reflection involution, `IsExtendedSelbergClass`, asymmetric functional
equation, vertical-strip polynomial growth, and canonical examples.

## Main declarations
- `SelbergClass.SelbergLFunction.invariantRootNumber`, `tauInvariant`, `absTauInvariant`,
  `xiInvariant`, `etaInvariant`, `internalShift`, `sineFactor`, `asymmetricGammaFactor`,
  `spectrum`, `polePoint`, `sineFactor_mul_asymmetricGammaFactor_refl`
- `SelbergClass.SelbergLFunction.IsExtendedSelbergClass`, `isExtendedSelbergClass_one`,
  `IsExtendedSelbergClass.funVal_eq_asymmetric`, `isExtendedSelbergClass_riemannZeta`,
  `IsExtendedSelbergClass.exists_verticalStrip_poly_bound`, `exists_not_isExtendedSelbergClass`
-/

public section
open Complex Filter Set Topology
open scoped ComplexConjugate

namespace SelbergClass.SelbergLFunction
private lemma conj_ofReal_cpow {r : ℝ} (hr : 0 < r) (z : ℂ) :
    conj ((r : ℂ) ^ z) = (r : ℂ) ^ (conj z) := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'; rw [cpow_def_of_ne_zero hr0,
    cpow_def_of_ne_zero hr0, ← exp_conj, map_mul, ← ofReal_log hr.le, conj_ofReal]

private lemma ofReal_cpow_add {r : ℝ} (hr : 0 < r) (z₁ z₂ : ℂ) :
    (r : ℂ) ^ (z₁ + z₂) = (r : ℂ) ^ z₁ * (r : ℂ) ^ z₂ := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  rw [cpow_def_of_ne_zero hr0, cpow_def_of_ne_zero hr0, cpow_def_of_ne_zero hr0, mul_add, exp_add]

private lemma norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one, norm_ofNat]
  have h1 : ‖Complex.exp (-z * I)‖ ≤ Real.exp |z.im| := by rw [norm_exp]; simp [le_abs_self]
  have h2 : ‖Complex.exp (z * I)‖ ≤ Real.exp |z.im| := by rw [norm_exp]; simp [neg_le_abs]
  linarith [norm_sub_le (Complex.exp (-z * I)) (Complex.exp (z * I))]

private lemma norm_cos_le_exp_norm (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.cos, norm_div, norm_ofNat]
  have he (w : ℂ) (h : w.re ≤ ‖z‖) : ‖Complex.exp w‖ ≤ Real.exp ‖z‖ := by
    rw [norm_exp]; exact Real.exp_le_exp.mpr h
  linarith [norm_add_le (Complex.exp (z * I)) (Complex.exp (-z * I)),
    he (z * I) (by simpa using (neg_le_abs z.im).trans (abs_im_le_norm z)),
    he (-z * I) (by simpa using (le_abs_self z.im).trans (abs_im_le_norm z))]

private lemma differentiableAt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z : ℂ)
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun w ↦ ∏ i ∈ s, f i w) z := by
  classical induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableAt_const 1
  | insert a t hat ih => simp only [Finset.prod_insert hat]; exact
      (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Canonical invariants for the extended Selberg class -/
/-- Invariant root number $\omega_F^* = \omega_F \prod_j \lambda_j^{-2 i \mathrm{Im}(\mu_j)}$. -/
noncomputable def invariantRootNumber (F : SelbergLFunction) : ℂ :=
  F.rootNumber * ∏ j : Fin F.numGamma, (F.gammaScale j : ℂ) ^ (-2 * I * ((F.gammaShift j).im : ℂ))

theorem invariantRootNumber_def (F : SelbergLFunction) : F.invariantRootNumber =
    F.rootNumber * ∏ j, (F.gammaScale j : ℂ) ^ (-2 * I * ((F.gammaShift j).im : ℂ)) := (rfl)

theorem norm_invariantRootNumber {F : SelbergLFunction} (hω : ‖F.rootNumber‖ = 1)
    (hscale : ∀ j, 0 < F.gammaScale j) : ‖F.invariantRootNumber‖ = 1 := by
  rw [invariantRootNumber_def, norm_mul, hω, one_mul, norm_prod]
  exact Finset.prod_eq_one fun j _ ↦ by rw [norm_cpow_eq_rpow_re_of_pos (hscale j),
    show (-2 * I * ((F.gammaShift j).im : ℂ)).re = 0 by simp, Real.rpow_zero]

theorem invariantRootNumber_ne_zero {F : SelbergLFunction} (hω : F.rootNumber ≠ 0)
    (hscale : ∀ j, 0 < F.gammaScale j) : F.invariantRootNumber ≠ 0 := by
  rw [invariantRootNumber_def]; refine mul_ne_zero hω (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (hscale j).ne')]; exact Complex.exp_ne_zero _

/-- Upper shift ratio $\tau_F = \max_j \mathrm{Im}(\mu_j)/\lambda_j$ ($0$ if $r = 0$). -/
noncomputable def tauInvariant (F : SelbergLFunction) : ℝ := if h : 0 < F.numGamma then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun j ↦ (F.gammaShift j).im / F.gammaScale j)
  else 0

theorem tauInvariant_def (F : SelbergLFunction) : F.tauInvariant = if h : 0 < F.numGamma then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun j ↦ (F.gammaShift j).im / F.gammaScale j)
  else 0 := (rfl)

theorem im_div_gammaScale_le_tauInvariant (F : SelbergLFunction) (j : Fin F.numGamma) :
    (F.gammaShift j).im / F.gammaScale j ≤ F.tauInvariant := by
  rw [tauInvariant_def]; split_ifs with h
  · exact Finset.le_sup' (fun k ↦ (F.gammaShift k).im / F.gammaScale k) (Finset.mem_univ j)
  · exact absurd j.pos h

/-- Maximal absolute shift ratio $|\tau|_F = \max_j |\mathrm{Im}(\mu_j)|/\lambda_j$. -/
noncomputable def absTauInvariant (F : SelbergLFunction) : ℝ := if h : 0 < F.numGamma then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun j ↦ |(F.gammaShift j).im| / F.gammaScale j)
  else 0

theorem absTauInvariant_def (F : SelbergLFunction) : F.absTauInvariant =
    if h : 0 < F.numGamma then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
      (fun j ↦ |(F.gammaShift j).im| / F.gammaScale j) else 0 := (rfl)

theorem abs_im_div_gammaScale_le_absTauInvariant (F : SelbergLFunction) (j : Fin F.numGamma) :
    |(F.gammaShift j).im| / F.gammaScale j ≤ F.absTauInvariant := by
  rw [absTauInvariant_def]; split_ifs with h
  · exact Finset.le_sup' (fun k ↦ |(F.gammaShift k).im| / F.gammaScale k) (Finset.mem_univ j)
  · exact absurd j.pos h

theorem absTauInvariant_nonneg {F : SelbergLFunction} (hscale : ∀ j, 0 < F.gammaScale j) :
    0 ≤ F.absTauInvariant := by
  by_cases h : 0 < F.numGamma
  · exact (div_nonneg (abs_nonneg _) (hscale ⟨0, h⟩).le).trans
      (F.abs_im_div_gammaScale_le_absTauInvariant ⟨0, h⟩)
  · simp [absTauInvariant_def, h]

theorem abs_im_le_gammaScale_mul_absTauInvariant {F : SelbergLFunction}
    (hscale : ∀ j, 0 < F.gammaScale j) (j : Fin F.numGamma) :
    |(F.gammaShift j).im| ≤ F.gammaScale j * F.absTauInvariant := by
  rw [mul_comm, ← div_le_iff₀ (hscale j)]; exact F.abs_im_div_gammaScale_le_absTauInvariant j

/-- Complex shift invariant $\xi_F = 2 \sum_{j=1}^r (\mu_j - 1/2)$. -/
noncomputable def xiInvariant (F : SelbergLFunction) : ℂ :=
  2 * ∑ j : Fin F.numGamma, (F.gammaShift j - 1 / 2)

theorem xiInvariant_def (F : SelbergLFunction) :
    F.xiInvariant = 2 * ∑ j : Fin F.numGamma, (F.gammaShift j - 1 / 2) := (rfl)

/-- Real shift invariant $\eta_F = \mathrm{Re}(\xi_F)$. -/
noncomputable def etaInvariant (F : SelbergLFunction) : ℝ := F.xiInvariant.re

theorem etaInvariant_def (F : SelbergLFunction) : F.etaInvariant = F.xiInvariant.re := (rfl)

/-- Internal shift $\theta_F = \mathrm{Im}(\xi_F) / d_F$. -/
noncomputable def internalShift (F : SelbergLFunction) : ℝ := F.xiInvariant.im / F.degree

theorem internalShift_def (F : SelbergLFunction) :
    F.internalShift = F.xiInvariant.im / F.degree := (rfl)

theorem degree_mul_internalShift {F : SelbergLFunction} (hd : F.degree ≠ 0) :
    F.degree * F.internalShift = 2 * ∑ j : Fin F.numGamma, (F.gammaShift j).im := by
  rw [internalShift_def, mul_div_cancel₀ _ hd, xiInvariant_def]; simp

theorem xiInvariant_eq_eta_add_I_mul_shift {F : SelbergLFunction} (hd : F.degree ≠ 0) :
    F.xiInvariant = (F.etaInvariant : ℂ) + I * (F.internalShift : ℂ) * (F.degree : ℂ) := by
  have him : F.internalShift * F.degree = F.xiInvariant.im := div_mul_cancel₀ _ hd
  rw [← re_add_im F.xiInvariant, ← etaInvariant_def, ← him]; push_cast; ring

/-- Trigonometric factor $S_F(s) = 2^r \prod_{j=1}^r \sin(\pi(\lambda_j s + \mu_j))$. -/
noncomputable def sineFactor (F : SelbergLFunction) (s : ℂ) : ℂ :=
  (2 : ℂ) ^ F.numGamma * ∏ j, Complex.sin (Real.pi * ((F.gammaScale j : ℂ) * s + F.gammaShift j))

theorem sineFactor_def (F : SelbergLFunction) (s : ℂ) : F.sineFactor s = (2 : ℂ) ^ F.numGamma *
    ∏ j, Complex.sin (Real.pi * ((F.gammaScale j : ℂ) * s + F.gammaShift j)) := (rfl)

theorem differentiable_sineFactor (F : SelbergLFunction) : Differentiable ℂ F.sineFactor := by
  rw [funext F.sineFactor_def]; intro s; fun_prop

/-- Asymmetric Gamma factor $G_F^{\mathrm{asym}}(s)$. -/
noncomputable def asymmetricGammaFactor (F : SelbergLFunction) (s : ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) ^ (-(F.numGamma : ℤ)) *
    (∏ j, (F.gammaScale j : ℂ) ^ (2 * I * ((F.gammaShift j).im : ℂ))) *
    (F.conductor : ℂ) ^ (1 - 2 * s) * ∏ j,
      (Gamma ((F.gammaScale j : ℂ) * (1 - s) + conj (F.gammaShift j)) *
        Gamma (1 - (F.gammaScale j : ℂ) * s - F.gammaShift j))

theorem asymmetricGammaFactor_def (F : SelbergLFunction) (s : ℂ) : F.asymmetricGammaFactor s =
    ((2 * Real.pi : ℝ) : ℂ) ^ (-(F.numGamma : ℤ)) *
      (∏ j, (F.gammaScale j : ℂ) ^ (2 * I * ((F.gammaShift j).im : ℂ))) *
      (F.conductor : ℂ) ^ (1 - 2 * s) * ∏ j,
        (Gamma ((F.gammaScale j : ℂ) * (1 - s) + conj (F.gammaShift j)) *
          Gamma (1 - (F.gammaScale j : ℂ) * s - F.gammaShift j)) := (rfl)

theorem differentiableAt_asymmetricGammaFactor {F : SelbergLFunction} (hQ : 0 < F.conductor)
    {s : ℂ} (hpole : ∀ j : Fin F.numGamma, ∀ k : ℕ,
      (F.gammaScale j : ℂ) * (1 - s) + conj (F.gammaShift j) ≠ -(k : ℂ) ∧
        1 - (F.gammaScale j : ℂ) * s - F.gammaShift j ≠ -(k : ℂ)) :
    DifferentiableAt ℂ F.asymmetricGammaFactor s := by
  have hQ0 : (F.conductor : ℂ) ≠ 0 := ofReal_ne_zero.mpr hQ.ne'
  have hdQ : DifferentiableAt ℂ (fun z : ℂ ↦ (F.conductor : ℂ) ^ (1 - 2 * z)) s := by
    rw [funext fun z ↦ cpow_def_of_ne_zero hQ0 (1 - 2 * z)]; fun_prop
  rw [funext F.asymmetricGammaFactor_def]
  exact ((differentiableAt_const _).mul hdQ).mul (differentiableAt_finset_prod Finset.univ _ s
    fun j _ ↦ ((differentiableAt_Gamma _ fun k ↦ (hpole j k).1).comp s (by fun_prop)).mul
      ((differentiableAt_Gamma _ fun k ↦ (hpole j k).2).comp s (by fun_prop)))

theorem differentiableAt_asymmetricGammaFactor_of_im_ne_zero {F : SelbergLFunction}
    (hQ : 0 < F.conductor) {s : ℂ}
    (him : ∀ j : Fin F.numGamma, ((F.gammaScale j : ℂ) * s + F.gammaShift j).im ≠ 0) :
    DifferentiableAt ℂ F.asymmetricGammaFactor s :=
  differentiableAt_asymmetricGammaFactor hQ fun j k ↦
    ⟨fun h1 ↦ him j (by have hc := congr_arg im h1; simp at hc ⊢; linarith),
     fun h2 ↦ him j (by have hc := congr_arg im h2; simp at hc ⊢; linarith)⟩

/-- Hyperbolic spectrum $\mathrm{Spec}(F)$ of $F$. -/
def spectrum (F : SelbergLFunction) : Set ℝ := {x | ∃ n : ℕ, 1 ≤ n ∧ F.coeff n ≠ 0 ∧
    x = F.degree * ((n : ℝ) / F.structuralConductor) ^ (1 / F.degree)}

theorem spectrum_def (F : SelbergLFunction) : F.spectrum = {x | ∃ n : ℕ, 1 ≤ n ∧
    F.coeff n ≠ 0 ∧ x = F.degree * ((n : ℝ) / F.structuralConductor) ^ (1 / F.degree)} := (rfl)

theorem mem_spectrum_iff {F : SelbergLFunction} {x : ℝ} : x ∈ F.spectrum ↔
    ∃ n : ℕ, 1 ≤ n ∧ F.coeff n ≠ 0 ∧
      x = F.degree * ((n : ℝ) / F.structuralConductor) ^ (1 / F.degree) := Iff.rfl

/-- Candidate pole progression $s_\ell(F)$. -/
noncomputable def polePoint (F : SelbergLFunction) (ℓ : ℕ) : ℂ :=
  (((F.degree + 1) / (2 * F.degree) - (ℓ : ℝ) / F.degree : ℝ) : ℂ) - I * (F.internalShift : ℂ)

theorem polePoint_def (F : SelbergLFunction) (ℓ : ℕ) : F.polePoint ℓ =
    (((F.degree + 1) / (2 * F.degree) - (ℓ : ℝ) / F.degree : ℝ) : ℂ) -
      I * (F.internalShift : ℂ) := (rfl)

@[simp] theorem polePoint_re (F : SelbergLFunction) (ℓ : ℕ) :
    (F.polePoint ℓ).re = (F.degree + 1) / (2 * F.degree) - (ℓ : ℝ) / F.degree := by
  rw [polePoint_def, sub_re, ofReal_re]; simp

@[simp] theorem polePoint_im (F : SelbergLFunction) (ℓ : ℕ) :
    (F.polePoint ℓ).im = -F.internalShift := by rw [polePoint_def, sub_im, ofReal_im]; simp

/-! ### 2. Euler reflection and the involution identity -/
private lemma sin_mul_Gamma_mul_Gamma_one_sub {w : ℂ} (hw : ∀ k : ℤ, w ≠ (k : ℂ)) :
    Complex.sin (Real.pi * w) * (Gamma w * Gamma (1 - w)) = Real.pi := by
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hne : Complex.sin (Real.pi * w) ≠ 0 := fun h0 ↦
    let ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
    hw k (mul_left_cancel₀ hpi (by linear_combination hk))
  rw [Gamma_mul_Gamma_one_sub]; exact mul_div_cancel₀ _ hne

private lemma arch_bridge {F : SelbergLFunction} (hQ : 0 < F.conductor)
    (hscale : ∀ j, 0 < F.gammaScale j) {s : ℂ}
    (hnoInt : ∀ j : Fin F.numGamma, ∀ k : ℤ, (F.gammaScale j : ℂ) * s + F.gammaShift j ≠ k) :
    (∏ j : Fin F.numGamma, (F.gammaScale j : ℂ) ^ (-2 * I * ((F.gammaShift j).im : ℂ))) *
      F.sineFactor s * F.asymmetricGammaFactor s * F.gammaFactor s =
      conj (F.gammaFactor (1 - conj s)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [sineFactor_def, asymmetricGammaFactor_def, gammaFactor_def, gammaFactor_def, map_mul]
  set P_neg := ∏ j : Fin F.numGamma, (F.gammaScale j : ℂ) ^ (-2 * I * ((F.gammaShift j).im : ℂ))
  set P_pos := ∏ j : Fin F.numGamma, (F.gammaScale j : ℂ) ^ (2 * I * ((F.gammaShift j).im : ℂ))
  set P_sin := ∏ j, Complex.sin (Real.pi * ((F.gammaScale j : ℂ) * s + F.gammaShift j))
  set P_asym := ∏ j, (Gamma ((F.gammaScale j : ℂ) * (1 - s) + conj (F.gammaShift j)) *
    Gamma (1 - (F.gammaScale j : ℂ) * s - F.gammaShift j))
  set P_gam := ∏ j : Fin F.numGamma, Gamma ((F.gammaScale j : ℂ) * s + F.gammaShift j)
  set P_refl := conj (∏ j, Gamma ((F.gammaScale j : ℂ) * (1 - conj s) + F.gammaShift j))
  set c2pi : ℂ := ((2 * Real.pi : ℝ) : ℂ) ^ (-(F.numGamma : ℤ))
  have hsc : P_neg * P_pos = 1 := by
    dsimp [P_neg, P_pos]; rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun j _ ↦ by
      rw [← ofReal_cpow_add (hscale j), show -2 * I * ((F.gammaShift j).im : ℂ) +
        2 * I * ((F.gammaShift j).im : ℂ) = 0 by ring, cpow_zero]
  have hQ_comb : (F.conductor : ℂ) ^ (1 - 2 * s) * (F.conductor : ℂ) ^ s =
      conj ((F.conductor : ℂ) ^ (1 - conj s)) := by
    rw [← ofReal_cpow_add hQ, conj_ofReal_cpow hQ]; congr 1; simp; ring
  have hG_prod : P_sin * P_asym * P_gam = (Real.pi : ℂ) ^ F.numGamma * P_refl := by
    dsimp [P_sin, P_asym, P_gam, P_refl]
    rw [show (Real.pi : ℂ) ^ F.numGamma = ∏ _ : Fin F.numGamma, (Real.pi : ℂ) by simp, map_prod,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    set u : ℂ := (F.gammaScale j : ℂ) * s + F.gammaShift j
    set v : ℂ := (F.gammaScale j : ℂ) * (1 - s) + conj (F.gammaShift j)
    have hu1 : 1 - (F.gammaScale j : ℂ) * s - F.gammaShift j = 1 - u := by dsimp [u]; ring
    have hconj : conj (Gamma ((F.gammaScale j : ℂ) * (1 - conj s) + F.gammaShift j)) = Gamma v :=
      by rw [← Gamma_conj]; congr 1; simp [v]
    rw [hu1, hconj, show Complex.sin (Real.pi * u) * (Gamma v * Gamma (1 - u)) * Gamma u =
      (Complex.sin (Real.pi * u) * (Gamma u * Gamma (1 - u))) * Gamma v by ring,
      sin_mul_Gamma_mul_Gamma_one_sub (hnoInt j)]
  have h2pi : (2 : ℂ) ^ F.numGamma * c2pi * (Real.pi : ℂ) ^ F.numGamma = 1 := by
    dsimp [c2pi]; rw [zpow_neg, zpow_natCast,
      show ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) by push_cast; rfl, mul_pow]
    field_simp [pow_ne_zero F.numGamma two_ne_zero, pow_ne_zero F.numGamma hpi]
  calc P_neg * ((2 : ℂ) ^ F.numGamma * P_sin) *
          (c2pi * P_pos * (F.conductor : ℂ) ^ (1 - 2 * s) * P_asym) *
          ((F.conductor : ℂ) ^ s * P_gam)
      = (P_neg * P_pos) * ((2 : ℂ) ^ F.numGamma * c2pi * (P_sin * P_asym * P_gam)) *
          ((F.conductor : ℂ) ^ (1 - 2 * s) * (F.conductor : ℂ) ^ s) := by ring
    _ = ((2 : ℂ) ^ F.numGamma * c2pi * (Real.pi : ℂ) ^ F.numGamma) *
          (conj ((F.conductor : ℂ) ^ (1 - conj s)) * P_refl) := by
        rw [hsc, hG_prod, hQ_comb]; ring
    _ = conj ((F.conductor : ℂ) ^ (1 - conj s)) * P_refl := by rw [h2pi, one_mul]

private lemma gammaFactor_ne_zero_of_no_int {F : SelbergLFunction} (hQ : 0 < F.conductor) {s : ℂ}
    (hnoInt : ∀ j : Fin F.numGamma, ∀ k : ℤ, (F.gammaScale j : ℂ) * s + F.gammaShift j ≠ k) :
    F.gammaFactor s ≠ 0 := by
  rw [gammaFactor_def]; refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ ?_)
  · rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hQ.ne')]; exact Complex.exp_ne_zero _
  · have hr := sin_mul_Gamma_mul_Gamma_one_sub (hnoInt j)
    rw [h0, zero_mul, mul_zero] at hr; exact Real.pi_ne_zero (ofReal_eq_zero.mp hr.symm)

/-- **Involution identity** for $S_F(s) G_F^{\mathrm{asym}}(s)$. -/
theorem sineFactor_mul_asymmetricGammaFactor_refl {F : SelbergLFunction} (hQ : 0 < F.conductor)
    (hscale : ∀ j, 0 < F.gammaScale j) {s : ℂ}
    (hnoInt : ∀ j : Fin F.numGamma, ∀ k : ℤ, (F.gammaScale j : ℂ) * s + F.gammaShift j ≠ k)
    (hnoInt_refl : ∀ j : Fin F.numGamma, ∀ k : ℤ,
      (F.gammaScale j : ℂ) * (1 - s) + conj (F.gammaShift j) ≠ k) :
    F.sineFactor s * F.asymmetricGammaFactor s *
      conj (F.sineFactor (1 - conj s)) * conj (F.asymmetricGammaFactor (1 - conj s)) = 1 := by
  have h1 := arch_bridge hQ hscale hnoInt
  have h2 := congr_arg conj (arch_bridge hQ hscale (s := 1 - conj s) fun j k hk ↦
    hnoInt_refl j k (by simpa using congr_arg conj hk))
  set P := ∏ j : Fin F.numGamma, (F.gammaScale j : ℂ) ^ (-2 * I * ((F.gammaShift j).im : ℂ))
  have hP : P * conj P = 1 := by
    dsimp [P]; rw [map_prod, ← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun j _ ↦ by
      rw [conj_ofReal_cpow (hscale j), ← ofReal_cpow_add (hscale j),
        show -2 * I * ((F.gammaShift j).im : ℂ) +
          conj (-2 * I * ((F.gammaShift j).im : ℂ)) = 0 by simp [map_ofNat], cpow_zero]
  simp only [map_mul, show 1 - conj (1 - conj s) = s by simp, conj_conj] at h2
  refine mul_right_cancel₀ (gammaFactor_ne_zero_of_no_int hQ hnoInt) ?_
  calc F.sineFactor s * F.asymmetricGammaFactor s * conj (F.sineFactor (1 - conj s)) *
          conj (F.asymmetricGammaFactor (1 - conj s)) * F.gammaFactor s
      = (P * conj P) * (F.sineFactor s * F.asymmetricGammaFactor s *
          conj (F.sineFactor (1 - conj s)) * conj (F.asymmetricGammaFactor (1 - conj s)) *
          F.gammaFactor s) := by rw [hP, one_mul]
    _ = conj P * conj (F.sineFactor (1 - conj s)) * conj (F.asymmetricGammaFactor (1 - conj s)) *
          (P * F.sineFactor s * F.asymmetricGammaFactor s * F.gammaFactor s) := by ring
    _ = 1 * F.gammaFactor s := by rw [h1, h2, one_mul]

theorem sineFactor_mul_asymmetricGammaFactor_refl_of_im_ne_zero {F : SelbergLFunction}
    (hQ : 0 < F.conductor) (hscale : ∀ j, 0 < F.gammaScale j) {s : ℂ}
    (him : ∀ j : Fin F.numGamma, ((F.gammaScale j : ℂ) * s + F.gammaShift j).im ≠ 0) :
    F.sineFactor s * F.asymmetricGammaFactor s *
      conj (F.sineFactor (1 - conj s)) * conj (F.asymmetricGammaFactor (1 - conj s)) = 1 :=
  sineFactor_mul_asymmetricGammaFactor_refl hQ hscale (fun j k hk ↦ him j (by rw [hk]; simp))
    (fun j k hk ↦ him j (by have hc := congr_arg im hk; simp at hc ⊢; linarith))

/-! ### 3. The Extended Selberg Class $\mathcal{S}^\sharp$ -/
/-- The **extended Selberg class** $\mathcal{S}^\sharp$ (Kaczorowski–Perelli). -/
structure IsExtendedSelbergClass (F : SelbergLFunction) : Prop where
  /-- Positivity $Q_F > 0$. -/ conductor_pos : 0 < F.conductor
  /-- Positivity $\lambda_j > 0$. -/ gammaScale_pos : ∀ j, 0 < F.gammaScale j
  /-- Bounds $\mathrm{Re}(\mu_j) \ge 0$. -/ gammaShift_re_nonneg : ∀ j, 0 ≤ (F.gammaShift j).re
  /-- Unimodularity $\|\omega_F\| = 1$. -/ rootNumber_norm : ‖F.rootNumber‖ = 1
  /-- Nonzero Dirichlet series. -/ coeff_ne_zero : ∃ n : ℕ, 1 ≤ n ∧ F.coeff n ≠ 0
  /-- Summability on $\mathrm{Re}(s) > 1$. -/
  dirichlet_summable : ∀ s : ℂ, 1 < s.re → LSeriesSummable F.coeff s
  /-- Series identity. -/ dirichlet_eq : ∀ s : ℂ, 1 < s.re → LSeries F.coeff s = F.funVal s
  /-- Holomorphy. -/ differentiableAt_of_ne_one : ∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ F.funVal s
  /-- Pole-cleared entire continuation of finite order. -/
  entire_finiteOrder : ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ TauCeti.IsFiniteOrder G ∧
    ∀ s : ℂ, s ≠ 1 → (s - 1) ^ F.poleOrder * F.funVal s = G s
  /-- Completed functional equation away from $0$ and $1$. -/
  phi_functionalEquation : ∀ s : ℂ, s ≠ 0 → s ≠ 1 →
    F.phiFunction s = F.rootNumber * conj (F.phiFunction (1 - conj s))

theorem numGamma_pos_of_degree_pos {F : SelbergLFunction} (hd : 0 < F.degree) :
    0 < F.numGamma := by
  by_contra h; rw [degree_def, Finset.eq_empty_of_forall_notMem (s := Finset.univ) fun j _ ↦
    h (Nat.zero_lt_of_lt j.isLt), Finset.sum_empty, mul_zero] at hd; exact lt_irrefl 0 hd

namespace IsExtendedSelbergClass
variable {F : SelbergLFunction}
theorem norm_invariantRootNumber (hF : F.IsExtendedSelbergClass) : ‖F.invariantRootNumber‖ = 1 :=
  SelbergLFunction.norm_invariantRootNumber hF.rootNumber_norm hF.gammaScale_pos

theorem invariantRootNumber_ne_zero (hF : F.IsExtendedSelbergClass) : F.invariantRootNumber ≠ 0 :=
  SelbergLFunction.invariantRootNumber_ne_zero
    (norm_ne_zero_iff.mp (by rw [hF.rootNumber_norm]; exact one_ne_zero)) hF.gammaScale_pos

theorem degree_nonneg (hF : F.IsExtendedSelbergClass) : 0 ≤ F.degree :=
  SelbergLFunction.degree_nonneg fun j ↦ (hF.gammaScale_pos j).le

theorem structuralConductor_pos (hF : F.IsExtendedSelbergClass) : 0 < F.structuralConductor :=
  SelbergLFunction.structuralConductor_pos hF.conductor_pos hF.gammaScale_pos

theorem spectrum_nonempty (hF : F.IsExtendedSelbergClass) : F.spectrum.Nonempty :=
  let ⟨n, hn1, hnc⟩ := hF.coeff_ne_zero; ⟨_, mem_spectrum_iff.mpr ⟨n, hn1, hnc, rfl⟩⟩

theorem degree_pos_iff (hF : F.IsExtendedSelbergClass) : 0 < F.degree ↔ 0 < F.numGamma :=
  ⟨numGamma_pos_of_degree_pos, fun hr ↦ SelbergLFunction.degree_pos hr hF.gammaScale_pos⟩

theorem numGamma_pos (hF : F.IsExtendedSelbergClass) (hd : 0 < F.degree) : 0 < F.numGamma :=
  hF.degree_pos_iff.mp hd

theorem exists_coeff_bound_sq (hF : F.IsExtendedSelbergClass) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ‖F.coeff n‖ ≤ C * (n : ℝ) ^ 2 := by
  have hsum := (hF.dirichlet_summable 2 (by norm_num)).norm
  refine ⟨(∑' k : ℕ, ‖LSeries.term F.coeff 2 k‖) + 1,
    add_pos_of_nonneg_of_pos (tsum_nonneg fun _ ↦ norm_nonneg _) zero_lt_one, fun n hn ↦ ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hle := (hsum.le_tsum n fun _ _ ↦ norm_nonneg _).trans (le_add_of_nonneg_right zero_le_one)
  simp only [LSeries.term, hn0, ↓reduceIte, norm_div] at hle
  rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast, norm_pow, norm_natCast] at hle
  exact (div_le_iff₀ (by positivity)).mp hle

theorem norm_funVal_le_of_re_ge (hF : F.IsExtendedSelbergClass) {σ₀ : ℝ} (hσ₀ : 1 < σ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, σ₀ ≤ s.re → ‖F.funVal s‖ ≤ C := by
  have hsum₀ := (hF.dirichlet_summable (σ₀ : ℂ) (by simpa using hσ₀)).norm
  refine ⟨∑' n, ‖LSeries.term F.coeff (σ₀ : ℂ) n‖,
    tsum_nonneg fun _ ↦ norm_nonneg _, fun s hs ↦ ?_⟩
  have hs1 : 1 < s.re := lt_of_lt_of_le hσ₀ hs; have hsum_s := (hF.dirichlet_summable s hs1).norm
  rw [← hF.dirichlet_eq s hs1, LSeries]; exact (norm_tsum_le_tsum_norm hsum_s).trans
    (hsum_s.tsum_le_tsum (fun n ↦ LSeries.norm_term_le_of_re_le_re F.coeff (by simpa using hs) n)
      hsum₀)

/-! ### 4. Asymmetric functional equation -/

private lemma continuousAt_gammaFactor_of_no_nonpos_int (hF : F.IsExtendedSelbergClass) {z : ℂ}
    (hno : ∀ j : Fin F.numGamma, ∀ k : ℕ, (F.gammaScale j : ℂ) * z + F.gammaShift j ≠ -(k : ℂ)) :
    ContinuousAt F.gammaFactor z := by
  have hQ0 : (F.conductor : ℂ) ≠ 0 := ofReal_ne_zero.mpr hF.conductor_pos.ne'
  have hcQ : ContinuousAt (fun w : ℂ ↦ (F.conductor : ℂ) ^ w) z := by
    rw [funext (cpow_def_of_ne_zero hQ0)]; fun_prop
  rw [funext F.gammaFactor_def]; exact hcQ.mul (tendsto_finsetProd _ fun j _ ↦
    (differentiableAt_Gamma _ (hno j)).continuousAt.comp (g := Gamma)
      (f := fun w : ℂ ↦ (F.gammaScale j : ℂ) * w + F.gammaShift j) (by fun_prop))

/-- **Asymmetric functional equation** for $F \in \mathcal{S}^\sharp$. -/
theorem funVal_eq_asymmetric (hF : F.IsExtendedSelbergClass) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hpole : ∀ j : Fin F.numGamma, ∀ k : ℕ,
      (F.gammaScale j : ℂ) * (1 - s) + conj (F.gammaShift j) ≠ -(k : ℂ) ∧
        1 - (F.gammaScale j : ℂ) * s - F.gammaShift j ≠ -(k : ℂ)) :
    F.funVal s = F.invariantRootNumber * F.sineFactor s * F.asymmetricGammaFactor s *
      conj (F.funVal (1 - conj s)) := by
  let rhs : ℂ → ℂ := fun z ↦ F.invariantRootNumber * F.sineFactor z * F.asymmetricGammaFactor z *
    conj (F.funVal (1 - conj z))
  have h1s : 1 - conj s ≠ 1 := fun h ↦
    hs0 (by simpa using congr_arg conj (by linear_combination -h : conj s = 0))
  have hc_rhs : ContinuousAt rhs s :=
    ((continuousAt_const.mul F.differentiable_sineFactor.continuous.continuousAt).mul
      (differentiableAt_asymmetricGammaFactor hF.conductor_pos hpole).continuousAt).mul
      (continuous_conj.continuousAt.comp (ContinuousAt.comp (g := F.funVal)
        (f := fun z : ℂ ↦ 1 - conj z) (hF.differentiableAt_of_ne_one _ h1s).continuousAt
        (by fun_prop)))
  let δ : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹; let z : ℕ → ℂ := fun m ↦ s + (δ m : ℂ) * I
  have hz_tend : Tendsto z atTop (𝓝 s) := by
    have hδ : Tendsto δ atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [z] using tendsto_const_nhds.add
      ((continuous_ofReal.continuousAt.tendsto.comp hδ).mul tendsto_const_nhds)
  have him_ev (j : Fin F.numGamma) :
      ∀ᶠ m in atTop, ((F.gammaScale j : ℂ) * z m + F.gammaShift j).im ≠ 0 := by
    by_cases hu : ((F.gammaScale j : ℂ) * s + F.gammaShift j).im = 0
    · refine Filter.Eventually.of_forall fun m ↦ ?_
      rw [show ((F.gammaScale j : ℂ) * z m + F.gammaShift j).im =
        ((F.gammaScale j : ℂ) * s + F.gammaShift j).im + F.gammaScale j * δ m by
          simp only [z, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring, hu, zero_add]
      exact (mul_pos (hF.gammaScale_pos j) (inv_pos.mpr (by positivity))).ne'
    · exact (continuous_im.continuousAt.tendsto.comp
        ((tendsto_const_nhds.mul hz_tend).add tendsto_const_nhds)).eventually_ne hu
  have hphi (w : ℂ) (hw1 : w ≠ 1)
      (hno : ∀ j : Fin F.numGamma, ∀ k : ℤ, (F.gammaScale j : ℂ) * w + F.gammaShift j ≠ k) :
      F.phiFunction w = F.gammaFactor w * F.funVal w := by
    rw [← rawPhiFunction_def]; refine phiFunction_eq_raw_of_continuousAt ?_
    rw [funext F.rawPhiFunction_def]; exact (continuousAt_gammaFactor_of_no_nonpos_int hF
      fun j k ↦ by simpa using hno j (-(k : ℤ))).mul
      (hF.differentiableAt_of_ne_one _ hw1).continuousAt
  have hev : (F.funVal ∘ z) =ᶠ[atTop] (rhs ∘ z) := by
    filter_upwards [hz_tend.eventually_ne hs0, hz_tend.eventually_ne hs1,
      Filter.eventually_all.mpr him_ev] with m hz0 hz1 him
    have hno1 (j) (k : ℤ) : (F.gammaScale j : ℂ) * z m + F.gammaShift j ≠ k :=
      fun hk ↦ him j (by rw [hk]; simp)
    have hno2 (j) (k : ℤ) : (F.gammaScale j : ℂ) * (1 - conj (z m)) + F.gammaShift j ≠ k :=
      fun hk ↦ him j (by have hc := congr_arg im hk; simp at hc ⊢; linarith)
    have hw1 : 1 - conj (z m) ≠ 1 := fun h ↦
      hz0 (by simpa using congr_arg conj (by linear_combination -h : conj (z m) = 0))
    have hfe := hF.phi_functionalEquation (z m) hz0 hz1
    rw [hphi _ hz1 hno1, hphi _ hw1 hno2, map_mul, ← mul_assoc] at hfe
    have hbr := arch_bridge hF.conductor_pos hF.gammaScale_pos hno1
    refine mul_left_cancel₀ (gammaFactor_ne_zero_of_no_int hF.conductor_pos hno1) ?_
    dsimp only [Function.comp_apply, rhs]; rw [hfe, ← hbr, invariantRootNumber_def]; ring
  exact tendsto_nhds_unique ((hF.differentiableAt_of_ne_one s hs1).continuousAt.tendsto.comp
    hz_tend) ((hc_rhs.tendsto.comp hz_tend).congr' hev.symm)

theorem funVal_eq_asymmetric_of_re_lt_zero (hF : F.IsExtendedSelbergClass) {s : ℂ} (hs : s.re < 0)
    (hpole : ∀ j : Fin F.numGamma, ∀ k : ℕ,
      1 - (F.gammaScale j : ℂ) * s - F.gammaShift j ≠ -(k : ℂ)) :
    F.funVal s = F.invariantRootNumber * F.sineFactor s * F.asymmetricGammaFactor s *
      conj (F.funVal (1 - conj s)) := by
  refine hF.funVal_eq_asymmetric (fun h ↦ by simp [h] at hs)
    (fun h ↦ by rw [h, one_re] at hs; linarith) fun j k ↦ ⟨fun h1 ↦ ?_, hpole j k⟩
  have hre := congr_arg re h1
  simp only [mul_re, ofReal_re, sub_re, one_re, ofReal_im, sub_im, one_im, zero_mul, sub_zero,
    add_re, conj_re, neg_re, natCast_re] at hre
  have hpos : 0 < F.gammaScale j * (1 - s.re) + (F.gammaShift j).re := add_pos_of_pos_of_nonneg
    (mul_pos (hF.gammaScale_pos j) (by linarith)) (hF.gammaShift_re_nonneg j)
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem funVal_eq_asymmetric_of_im_ne_zero (hF : F.IsExtendedSelbergClass) {s : ℂ} (hs : s.re < 0)
    (him : ∀ j : Fin F.numGamma, ((F.gammaScale j : ℂ) * s + F.gammaShift j).im ≠ 0) :
    F.funVal s = F.invariantRootNumber * F.sineFactor s * F.asymmetricGammaFactor s *
      conj (F.funVal (1 - conj s)) :=
  hF.funVal_eq_asymmetric_of_re_lt_zero hs fun j k hk ↦
    him j (by have hc := congr_arg im hk; simp at hc ⊢; linarith)

/-! ### 5. Uniform polynomial growth on vertical strips -/
/-- **Polynomial vertical-strip growth** for $F \in \mathcal{S}^\sharp$. -/
theorem exists_verticalStrip_poly_bound (hF : F.IsExtendedSelbergClass) (a b : ℝ) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| → ‖F.funVal s‖ ≤ C * (1 + |s.im|) ^ A := by
  let R : ℝ := max (max |a| |b|) 2; have hR2 : 2 ≤ R := le_max_right _ _
  have haR : -R ≤ a := by linarith [neg_abs_le a, (le_max_left |a| |b|).trans (le_max_left _ 2)]
  have hbR : b ≤ R := (le_abs_self b).trans ((le_max_right |a| |b|).trans (le_max_left _ 2))
  obtain ⟨G, hG_diff, hG_ord, hG_eq⟩ := hF.entire_finiteOrder
  obtain ⟨C_R, hCR_nn, hCR⟩ := hF.norm_funVal_le_of_re_ge (σ₀ := R) (by linarith)
  let g_t (k : Fin F.numGamma) : ℝ := (|(F.gammaShift k).im| + 1) / F.gammaScale k
  let T₀ : ℝ := (∑ j, g_t j) + 1; have hgt_nn (k) : 0 ≤ g_t k := by
    have := hF.gammaScale_pos k; positivity
  have hT₀ : 1 ≤ T₀ := le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ hgt_nn j)
  have hb_ge_one (t : ℝ) (ht : T₀ ≤ |t|) (j : Fin F.numGamma) :
      1 ≤ |F.gammaScale j * t + (F.gammaShift j).im| := by
    have hsc := hF.gammaScale_pos j
    have hmul := (div_le_iff₀ hsc).mp ((Finset.single_le_sum (fun k _ ↦ hgt_nn k)
      (Finset.mem_univ j)).trans ((le_add_of_nonneg_right zero_le_one).trans ht))
    have htri := abs_sub_abs_le_abs_sub (F.gammaScale j * t) (-(F.gammaShift j).im)
    rw [abs_mul, abs_of_pos hsc, abs_neg, sub_neg_eq_add] at htri; linarith
  let a₁ (j : Fin F.numGamma) : ℝ := F.gammaScale j * (1 + R) + (F.gammaShift j).re
  let a₂ (j : Fin F.numGamma) : ℝ := 1 + F.gammaScale j * R - (F.gammaShift j).re
  let A_max : ℝ := ∑ j, (|a₁ j| + |a₂ j|) + 1
  obtain ⟨_, c₂, _, _, hst⟩ := exists_vertical_strip_Gamma_bounds (-A_max) A_max
  have ha_mem (j : Fin F.numGamma) : a₁ j ∈ Icc (-A_max) A_max ∧ a₂ j ∈ Icc (-A_max) A_max := by
    have hs := Finset.single_le_sum (f := fun k ↦ |a₁ k| + |a₂ k|)
      (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [A_max] <;>
      linarith [neg_abs_le (a₁ j), le_abs_self (a₁ j), neg_abs_le (a₂ j), le_abs_self (a₂ j),
        abs_nonneg (a₁ j), abs_nonneg (a₂ j)]
  let p (j : Fin F.numGamma) : ℝ := F.gammaScale j * (2 * R + 1); let B_asym : ℝ := ∑ j, p j
  let d (j : Fin F.numGamma) : ℝ := F.gammaScale j + |(F.gammaShift j).im| + 1
  let K (j : Fin F.numGamma) : ℝ := c₂ ^ 2 * (d j) ^ (p j)
  let C_pre : ℂ := (2 : ℂ) ^ F.numGamma * ((2 * Real.pi : ℝ) : ℂ) ^ (-(F.numGamma : ℤ)) *
    (∏ j, (F.gammaScale j : ℂ) ^ (2 * I * ((F.gammaShift j).im : ℂ)))
  let M_asym : ℝ := ‖C_pre‖ * F.conductor ^ (1 + 2 * R) * ∏ j, K j
  have hK_nn : 0 ≤ ∏ j, K j :=
    Finset.prod_nonneg fun j _ ↦ by have := hF.gammaScale_pos j; dsimp [K, d]; positivity
  have hQ_pos := Real.rpow_pos_of_pos hF.conductor_pos (1 + 2 * R)
  have hMasym_nn : 0 ≤ M_asym := by dsimp [M_asym]; positivity
  have hBasym_nn : 0 ≤ B_asym :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hF.gammaScale_pos j).le (by linarith)
  have hasym_bd (s : ℂ) (hs_re : s.re = -R) (ht : T₀ ≤ |s.im|) :
      (∀ j, ((F.gammaScale j : ℂ) * s + F.gammaShift j).im ≠ 0) ∧
        ‖F.sineFactor s * F.asymmetricGammaFactor s‖ ≤ M_asym * (1 + |s.im|) ^ B_asym := by
    refine ⟨fun j h0 ↦ ?_, ?_⟩
    · have hb1 := hb_ge_one s.im ht j
      simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] at h0
      rw [h0, abs_zero] at hb1; linarith
    · have hnorm_Q : ‖(F.conductor : ℂ) ^ (1 - 2 * s)‖ = F.conductor ^ (1 + 2 * R) := by
        rw [norm_cpow_eq_rpow_re_of_pos hF.conductor_pos]; congr 1; simp [hs_re]
      let s_j (j) := Complex.sin (Real.pi * ((F.gammaScale j : ℂ) * s + F.gammaShift j))
      let g_j (j) := Gamma ((F.gammaScale j : ℂ) * (1 - s) + conj (F.gammaShift j)) *
        Gamma (1 - (F.gammaScale j : ℂ) * s - F.gammaShift j)
      let f_j (j) := s_j j * g_j j
      have hfactor (j : Fin F.numGamma) : ‖f_j j‖ ≤ K j * (1 + |s.im|) ^ (p j) := by
        set b : ℝ := F.gammaScale j * s.im + (F.gammaShift j).im
        have hb1 : 1 ≤ |b| := hb_ge_one s.im ht j
        have hsin : ‖s_j j‖ ≤ Real.exp (Real.pi * |b|) := (norm_sin_le_exp_abs_im _).trans_eq (by
          rw [show (Real.pi * ((F.gammaScale j : ℂ) * s + F.gammaShift j)).im =
            Real.pi * b by simp [b], abs_mul, abs_of_pos Real.pi_pos])
        have hw1 : (F.gammaScale j : ℂ) * (1 - s) + conj (F.gammaShift j) =
            (a₁ j : ℂ) + ((-b : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [a₁, b, hs_re]; ring
        have hw2 : 1 - (F.gammaScale j : ℂ) * s - F.gammaShift j =
            (a₂ j : ℂ) + ((-b : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [a₂, b, hs_re]; ring
        have hΓ1 := (hst (a₁ j) (ha_mem j).1 (-b) (by rwa [abs_neg])).2
        have hΓ2 := (hst (a₂ j) (ha_mem j).2 (-b) (by rwa [abs_neg])).2
        rw [abs_neg] at hΓ1 hΓ2; have hb_pos : 0 < |b| := by linarith
        have hp_eq : (a₁ j - 1 / 2) + (a₂ j - 1 / 2) = p j := by dsimp [a₁, a₂, p]; ring
        have hp_pos : 0 ≤ p j := mul_nonneg (hF.gammaScale_pos j).le (by linarith)
        have hb_up : |b| ≤ d j * (1 + |s.im|) := by
          have htri := (abs_add_le (F.gammaScale j * s.im) (F.gammaShift j).im).trans_eq
            (by rw [abs_mul, abs_of_pos (hF.gammaScale_pos j)])
          have hmu := abs_nonneg (F.gammaShift j).im
          dsimp [d]; nlinarith [hF.gammaScale_pos j, abs_nonneg s.im]
        calc ‖f_j j‖ = ‖s_j j‖ * (‖Gamma ((a₁ j : ℂ) + ((-b : ℝ) : ℂ) * I)‖ *
                ‖Gamma ((a₂ j : ℂ) + ((-b : ℝ) : ℂ) * I)‖) := by
              dsimp [f_j, g_j]; rw [norm_mul, hw1, hw2, norm_mul]
          _ ≤ Real.exp (Real.pi * |b|) * ((c₂ * |b| ^ (a₁ j - 1 / 2) *
                Real.exp (-Real.pi * |b| / 2)) *
                (c₂ * |b| ^ (a₂ j - 1 / 2) * Real.exp (-Real.pi * |b| / 2))) := by gcongr
          _ = c₂ ^ 2 * (|b| ^ (a₁ j - 1 / 2) * |b| ^ (a₂ j - 1 / 2)) *
                Real.exp (Real.pi * |b| + (-Real.pi * |b| / 2 + -Real.pi * |b| / 2)) := by
              rw [Real.exp_add, Real.exp_add]; ring
          _ = c₂ ^ 2 * |b| ^ (p j) := by rw [← Real.rpow_add hb_pos, hp_eq, show Real.pi * |b| +
              (-Real.pi * |b| / 2 + -Real.pi * |b| / 2) = 0 by ring, Real.exp_zero, mul_one]
          _ ≤ c₂ ^ 2 * (d j * (1 + |s.im|)) ^ (p j) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb_pos.le hb_up hp_pos) (sq_nonneg c₂)
          _ = K j * (1 + |s.im|) ^ (p j) := by
              rw [Real.mul_rpow (by have := hF.gammaScale_pos j; dsimp [d]; positivity)
                (by positivity)]; dsimp [K]; ring
      have hprod_eq : F.sineFactor s * F.asymmetricGammaFactor s =
          C_pre * (F.conductor : ℂ) ^ (1 - 2 * s) * ∏ j, f_j j := by
        rw [sineFactor_def, asymmetricGammaFactor_def]
        have hp : (∏ j, s_j j) * (∏ j, g_j j) = ∏ j, f_j j := Finset.prod_mul_distrib.symm
        dsimp [C_pre, s_j, g_j, f_j] at hp ⊢
        linear_combination C_pre * (F.conductor : ℂ) ^ (1 - 2 * s) * hp
      have hprod_bd : ‖∏ j, f_j j‖ ≤ (∏ j, K j) * (1 + |s.im|) ^ B_asym := by
        rw [norm_prod]; exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun j _ ↦ hfactor j).trans_eq
          (by rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (by positivity)])
      rw [hprod_eq, norm_mul, norm_mul, hnorm_Q]; exact (mul_le_mul_of_nonneg_left hprod_bd
        (by positivity)).trans_eq (by dsimp [M_asym]; ring)
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith))
    (by have := hG_diff.continuous; fun_prop :
      ContinuousOn (fun t : ℝ ↦ ‖G ((-R : ℝ) + (t : ℂ) * I)‖) (Icc (-T₀) T₀))
  let M_comp : ℝ := ‖G ((-R : ℝ) + (t_max : ℂ) * I)‖ + 1
  have hMcomp_pos : 0 < M_comp := by dsimp [M_comp]; positivity
  let N : ℕ := ⌈(F.poleOrder : ℝ) + B_asym⌉₊
  have hN_ge : (F.poleOrder : ℝ) + B_asym ≤ N := Nat.le_ceil _
  let K_F : ℝ := (M_asym + 1) * (C_R + 1); let M₀ : ℝ := max M_comp ((R + 1) ^ F.poleOrder * K_F)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hMcomp_pos (le_max_left _ _)
  have hG_line (s : ℂ) (hs : s.re = -R ∨ s.re = R) : ‖G s‖ ≤ M₀ * (1 + |s.im|) ^ N := by
    have hF_tail (hcase : s.re = R ∨ (s.re = -R ∧ T₀ ≤ |s.im|)) :
        ‖G s‖ ≤ M₀ * (1 + |s.im|) ^ N := by
      have hs1 : s ≠ 1 := fun h ↦ by rcases hs with hr | hr <;> (rw [h, one_re] at hr; linarith)
      have hs_abs : |s.re| ≤ R := by rcases hs with hr | hr <;>
        simp [hr, abs_of_pos (by linarith : 0 < R)]
      have hsm1 : ‖s - 1‖ ≤ (R + 1) * (1 + |s.im|) := by
        nlinarith [norm_le_abs_re_add_abs_im s, abs_nonneg s.im,
          (by simpa using norm_sub_le s 1 : ‖s - 1‖ ≤ ‖s‖ + 1)]
      have hfun : ‖F.funVal s‖ ≤ K_F * (1 + |s.im|) ^ B_asym := by
        rcases hcase with hr | ⟨hr, hge⟩
        · exact (by linarith [hCR s hr.ge] : ‖F.funVal s‖ ≤ (C_R + 1) * 1).trans (mul_le_mul
            (by dsimp [K_F]; nlinarith) (Real.one_le_rpow (by linarith [abs_nonneg s.im])
              hBasym_nn) zero_le_one (by dsimp [K_F]; positivity))
        · obtain ⟨him_ne, hasym⟩ := hasym_bd s hr hge
          have hfw : ‖conj (F.funVal (1 - conj s))‖ ≤ C_R + 1 := by
            rw [norm_conj]; linarith [hCR _ (by simp [hr] : R ≤ (1 - conj s).re)]
          rw [hF.funVal_eq_asymmetric_of_im_ne_zero (by linarith) him_ne,
            mul_assoc F.invariantRootNumber, norm_mul, norm_mul, hF.norm_invariantRootNumber,
            one_mul]
          exact (mul_le_mul hasym hfw (norm_nonneg _) (by positivity)).trans
            ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : M_asym ≤
              M_asym + 1) (by positivity)) (by positivity)).trans_eq (by dsimp [K_F]; ring))
      rw [← hG_eq s hs1, norm_mul, norm_pow]
      calc ‖s - 1‖ ^ F.poleOrder * ‖F.funVal s‖
          ≤ ((R + 1) * (1 + |s.im|)) ^ F.poleOrder * (K_F * (1 + |s.im|) ^ B_asym) := by gcongr
        _ = ((R + 1) ^ F.poleOrder * K_F) * (1 + |s.im|) ^ ((F.poleOrder : ℝ) + B_asym) := by
            rw [mul_pow, Real.rpow_add (by positivity), Real.rpow_natCast]; ring
        _ ≤ M₀ * (1 + |s.im|) ^ (N : ℝ) := mul_le_mul (le_max_right _ _)
            (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im]) hN_ge)
            (Real.rpow_nonneg (by positivity) _) hM₀_pos.le
        _ = M₀ * (1 + |s.im|) ^ N := by rw [Real.rpow_natCast]
    rcases hs with hr | hr
    · rcases le_total |s.im| T₀ with hle | hge
      · have hs_eq : s = (-R : ℝ) + (s.im : ℂ) * I := by apply Complex.ext <;> simp [hr]
        have hbd : ‖G s‖ ≤ M_comp := by
          rw [hs_eq]; exact (ht_max (abs_le.mp hle)).trans (by dsimp [M_comp]; linarith)
        exact (hbd.trans_eq (mul_one M_comp).symm).trans (mul_le_mul (le_max_left _ _)
          (one_le_pow₀ (by linarith [abs_nonneg s.im])) zero_le_one hM₀_pos.le)
      · exact hF_tail (Or.inr ⟨hr, hge⟩)
    · exact hF_tail (Or.inl hr)
  let cR : ℂ := ((2 * R : ℝ) : ℂ); let g : ℂ → ℂ := fun z ↦ G z / (z + cR) ^ N
  have hden_ge (z : ℂ) (hz : -R ≤ z.re) : (1 + |z.im|) / 2 ≤ ‖z + cR‖ := by
    have hre : R ≤ (z + cR).re := by simp [cR]; linarith
    linarith [(le_abs_self _).trans (abs_re_le_norm (z + cR)),
      (by simpa [cR] using abs_im_le_norm (z + cR) : |z.im| ≤ ‖z + cR‖)]
  have hg_diff (z : ℂ) (hz : -R ≤ z.re) : DifferentiableAt ℂ g z :=
    (hG_diff z).div ((differentiableAt_id.add (differentiableAt_const _)).pow N)
      (pow_ne_zero N fun h0 ↦ lt_irrefl (0 : ℝ) (by
        have hgt := lt_of_lt_of_le (by positivity : 0 < (1 + |z.im|) / 2) (hden_ge z hz)
        rwa [h0, norm_zero] at hgt))
  have hcl : closure (re ⁻¹' Ioo (-R) R) ⊆ re ⁻¹' Icc (-R) R :=
    closure_minimal (fun _ hw ↦ ⟨hw.1.le, hw.2.le⟩) (isClosed_Icc.preimage continuous_re)
  have hg_dc : DiffContOnCl ℂ g (re ⁻¹' Ioo (-R) R) :=
    ⟨fun z hz ↦ (hg_diff z hz.1.le).differentiableWithinAt,
     fun z hz ↦ (hg_diff z (hcl hz).1).continuousAt.continuousWithinAt⟩
  have hg_ord : TauCeti.IsFiniteOrder g := hG_ord.of_isBigO <| Asymptotics.IsBigO.of_bound 1 <| by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually
      (eventually_gt_atTop (2 * R + 1))] with z hzn
    have htri := norm_sub_le (z + cR) cR; rw [add_sub_cancel_right, show ‖cR‖ = 2 * R from
      (norm_real _).trans (Real.norm_of_nonneg (by positivity))] at htri
    dsimp [g]; rw [norm_div, norm_pow, one_mul]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ (by linarith))
  let M_bd : ℝ := M₀ * (2 : ℝ) ^ N; have hMbd_pos : 0 < M_bd := mul_pos hM₀_pos (by positivity)
  have hg_bd (w : ℂ) (hw : w.re = -R ∨ w.re = R) : ‖g w‖ ≤ M_bd := by
    have hd := hden_ge w (by rcases hw with h | h <;> linarith); dsimp [g]
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (lt_of_lt_of_le (by positivity) hd) N)]
    exact (hG_line w hw).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (b := 2 * ‖w + cR‖) (by positivity) (by linarith) N)
      hM₀_pos.le).trans_eq (by dsimp [M_bd]; rw [mul_pow]; ring))
  refine ⟨M_bd * (3 * R) ^ N, N, mul_pos hMbd_pos (by positivity), Nat.cast_nonneg N,
    fun s hsa hsb hsim ↦ ?_⟩
  have hs_mem : s.re ∈ Icc (-R) R := ⟨haR.trans hsa, hsb.trans hbR⟩
  have hpl := TauCeti.PhragmenLindelof.vertical_strip_of_isFiniteOrder (by linarith) hg_dc hg_ord
    (fun w hw ↦ hg_bd w (Or.inl hw)) (fun w hw ↦ hg_bd w (Or.inr hw)) hs_mem
  have hG_s : ‖G s‖ ≤ M_bd * ‖s + cR‖ ^ N := by
    dsimp [g] at hpl; rwa [norm_div, norm_pow,
      div_le_iff₀ (pow_pos (lt_of_lt_of_le (by positivity) (hden_ge s hs_mem.1)) N)] at hpl
  have hden_le : ‖s + cR‖ ≤ 3 * R * (1 + |s.im|) := by
    have h1 := norm_le_abs_re_add_abs_im (s + cR)
    simp only [cR, add_re, ofReal_re, add_im, ofReal_im, add_zero] at h1
    rw [abs_of_pos (by linarith [hs_mem.1])] at h1; nlinarith [hs_mem.2, abs_nonneg s.im]
  have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_im, abs_zero] at hsim; linarith
  calc ‖F.funVal s‖ ≤ ‖s - 1‖ ^ F.poleOrder * ‖F.funVal s‖ := le_mul_of_one_le_left
        (norm_nonneg _) (one_le_pow₀ (hsim.trans (by simpa using abs_im_le_norm (s - 1))))
    _ = ‖G s‖ := by rw [← norm_pow, ← norm_mul, hG_eq s hs1]
    _ ≤ M_bd * (3 * R * (1 + |s.im|)) ^ N := hG_s.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hden_le N) hMbd_pos.le)
    _ = M_bd * (3 * R) ^ N * (1 + |s.im|) ^ (N : ℝ) := by rw [mul_pow, Real.rpow_natCast]; ring
end IsExtendedSelbergClass

/-! ### 6. Canonical examples -/
@[simp] theorem one_invariantRootNumber : one.invariantRootNumber = 1 := by
  simp [invariantRootNumber_def]

@[simp] theorem one_tauInvariant : one.tauInvariant = 0 := by simp [tauInvariant_def]

@[simp] theorem one_absTauInvariant : one.absTauInvariant = 0 := by simp [absTauInvariant_def]

@[simp] theorem one_xiInvariant : one.xiInvariant = 0 := by simp [xiInvariant_def]

@[simp] theorem one_etaInvariant : one.etaInvariant = 0 := by simp [etaInvariant_def]

@[simp] theorem one_internalShift : one.internalShift = 0 := by simp [internalShift_def]

@[simp] theorem one_sineFactor (s : ℂ) : one.sineFactor s = 1 := by simp [sineFactor_def]

/-- The trivial element $1$ belongs to the extended Selberg class $\mathcal{S}^\sharp$. -/
theorem isExtendedSelbergClass_one : one.IsExtendedSelbergClass where
  conductor_pos := isSelbergClass_one.conductor_pos
  gammaScale_pos := isSelbergClass_one.gammaScale_pos
  gammaShift_re_nonneg := isSelbergClass_one.gammaShift_re_nonneg
  rootNumber_norm := isSelbergClass_one.rootNumber_norm; coeff_ne_zero := ⟨1, le_rfl, by simp⟩
  dirichlet_summable := isSelbergClass_one.dirichlet_summable
  dirichlet_eq := isSelbergClass_one.dirichlet_eq
  differentiableAt_of_ne_one _ _ := by rw [funext one_funVal]; exact differentiableAt_const 1
  entire_finiteOrder :=
    ⟨fun _ ↦ 1, differentiable_const 1, TauCeti.isFiniteOrder_const 1, fun _ _ ↦ by simp⟩
  phi_functionalEquation := isSelbergClass_one.phi_functionalEquation

@[simp] theorem riemannZeta_invariantRootNumber : riemannZeta.invariantRootNumber = 1 := by
  simp [invariantRootNumber_def]

@[simp] theorem riemannZeta_tauInvariant : riemannZeta.tauInvariant = 0 := by
  refine le_antisymm ?_
    (by simpa using riemannZeta.im_div_gammaScale_le_tauInvariant ⟨0, by simp⟩)
  rw [tauInvariant_def]; split_ifs; · exact Finset.sup'_le _ _ fun _ _ ↦ by simp
  · exact le_rfl

@[simp] theorem riemannZeta_absTauInvariant : riemannZeta.absTauInvariant = 0 := by
  refine le_antisymm ?_
    (by simpa using riemannZeta.abs_im_div_gammaScale_le_absTauInvariant ⟨0, by simp⟩)
  rw [absTauInvariant_def]; split_ifs; · exact Finset.sup'_le _ _ fun _ _ ↦ by simp
  · exact le_rfl

@[simp] theorem riemannZeta_xiInvariant : riemannZeta.xiInvariant = -1 := by
  simp [xiInvariant_def]

@[simp] theorem riemannZeta_etaInvariant : riemannZeta.etaInvariant = -1 := by
  simp [etaInvariant_def]

@[simp] theorem riemannZeta_internalShift : riemannZeta.internalShift = 0 := by
  simp [internalShift_def]

private theorem isFiniteOrder_riemannZeta₁ : TauCeti.IsFiniteOrder riemannZeta₁ := by
  have href : TauCeti.IsFiniteOrder (fun z : ℂ ↦ (Real.exp (‖z‖ ^ 3) : ℂ)) :=
    (TauCeti.isFiniteOrder_iff_exists_bound (by fun_prop)).mpr ⟨3, by norm_num, 1, zero_lt_one,
      fun z ↦ by
        rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_ofNat, one_mul]⟩
  refine href.of_isBigO <| Asymptotics.IsBigO.of_bound 1 <| by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 10)] with z hout
    rw [one_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rcases le_or_gt (1 / 2 : ℝ) z.re with hre | hre
    · have hbd := ExplicitPrimeAbundancy.norm_riemannZeta₁_le_of_re_pos (by linarith : 0 < z.re)
      have htri : ‖z - 1‖ ≤ ‖z‖ + 1 := by simpa using norm_sub_le z 1
      have hdiv : ‖z - 1‖ * ‖z‖ / z.re ≤ 2 * (‖z‖ + 1) * ‖z‖ :=
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) hre).trans (by nlinarith)
      exact (by nlinarith [sq_nonneg ‖z‖] : ‖riemannZeta₁ z‖ ≤ ‖z‖ ^ 3).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    · set w : ℂ := 1 - z; have hw_re : (1 / 2 : ℝ) ≤ w.re := by simp [w]; linarith
      have hw_no (n : ℕ) : w ≠ -(n : ℂ) := fun hn ↦ by
        have hc := congr_arg re hn; simp at hc; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hw1 : w ≠ 1 := fun h ↦ by
        rw [show z = 0 by dsimp [w] at h; linear_combination -h, norm_zero] at hout; linarith
      have hz1 : z ≠ 1 := fun h ↦ by rw [h, one_re] at hre; linarith
      have hwn_le : ‖w‖ ≤ ‖z‖ + 1 := by simpa [w, add_comm] using norm_sub_le (1 : ℂ) z
      have hzn_le : ‖z‖ ≤ ‖w‖ + 1 := by
        simpa [show z = 1 - w by dsimp [w]; ring, add_comm] using norm_sub_le (1 : ℂ) w
      rw [show riemannZeta₁ z = -w * _root_.riemannZeta (1 - w) by
            rw [show 1 - w = z by dsimp [w]; ring, show -w = z - 1 by dsimp [w]; ring,
              riemannZeta_eq_inv_sub_mul hz1]; field_simp [sub_ne_zero.mpr hz1],
        riemannZeta_one_sub hw_no hw1]
      have h2pi : ‖((2 : ℂ) * ↑Real.pi) ^ (-w)‖ ≤ 1 := by
        rw [show ((2 : ℂ) * ↑Real.pi) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          norm_cpow_eq_rpow_re_of_pos (by positivity)]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
          (by simp; linarith)
      have hΓ : ‖Gamma w‖ ≤ Real.exp (‖w‖ ^ 2 + 8) := by
        rw [← Real.exp_log (norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by linarith)))]
        have hlog := ExplicitPrimeAbundancy.log_norm_Gamma_le_of_re_pos (by linarith : 0 < w.re)
        have hl1 : (w.re - 1 / 2) * Real.log ‖w‖ ≤ ‖w‖ ^ 2 := by
          rw [sq]; exact mul_le_mul (by linarith [(le_abs_self w.re).trans (abs_re_le_norm w)])
            ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
            (Real.log_nonneg (by linarith)) (by linarith)
        have hl2 : Real.log (2 * Real.pi) ≤ 8 :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith [Real.pi_lt_four])
        have hl3 : 2 / ‖w‖ ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
        exact Real.exp_le_exp.mpr (by linarith)
      have hcos : ‖Complex.cos (↑Real.pi * w / 2)‖ ≤ Real.exp (2 * ‖w‖) :=
        (norm_cos_le_exp_norm _).trans (Real.exp_le_exp.mpr (by
          rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_ofNat]
          nlinarith [Real.pi_lt_four, norm_nonneg w]))
      have hζw : ‖_root_.riemannZeta w‖ ≤ 3 * ‖w‖ := by
        have hbd := ExplicitPrimeAbundancy.norm_riemannZeta_le_of_re_pos (by linarith) hw1
        have hinv : ‖w - 1‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀
          (by rw [show w - 1 = -z by dsimp [w]; ring, norm_neg]; linarith)
        have hdiv : ‖w‖ / w.re ≤ 2 * ‖w‖ :=
          (div_le_div_of_nonneg_left (norm_nonneg w) (by norm_num) hw_re).trans_eq (by ring)
        linarith
      have hw2_exp : 6 * ‖w‖ ^ 2 ≤ Real.exp (‖w‖ ^ 2 + 5) :=
        (mul_le_mul (by linarith [Real.add_one_le_exp (5 : ℝ)] : (6 : ℝ) ≤ Real.exp 5)
          ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (by positivity)
          (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, add_comm])
      calc ‖-w * (2 * ((2 : ℂ) * ↑Real.pi) ^ (-w) * Gamma w *
              Complex.cos (↑Real.pi * w / 2) * _root_.riemannZeta w)‖
          = 2 * ‖w‖ * ‖((2 : ℂ) * ↑Real.pi) ^ (-w)‖ * ‖Gamma w‖ *
              ‖Complex.cos (↑Real.pi * w / 2)‖ * ‖_root_.riemannZeta w‖ := by
            simp only [norm_mul, norm_neg, norm_ofNat]; ring
        _ ≤ 2 * ‖w‖ * 1 * Real.exp (‖w‖ ^ 2 + 8) * Real.exp (2 * ‖w‖) * (3 * ‖w‖) := by gcongr
        _ = 6 * ‖w‖ ^ 2 * Real.exp (‖w‖ ^ 2 + 8) * Real.exp (2 * ‖w‖) := by ring
        _ ≤ Real.exp (‖w‖ ^ 2 + 5) * Real.exp (‖w‖ ^ 2 + 8) * Real.exp (2 * ‖w‖) := by gcongr
        _ = Real.exp (2 * ‖w‖ ^ 2 + 2 * ‖w‖ + 13) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (‖z‖ ^ 3) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖z‖])

/-- **The Riemann zeta function belongs to the extended Selberg class $\mathcal{S}^\sharp$.** -/
theorem isExtendedSelbergClass_riemannZeta : riemannZeta.IsExtendedSelbergClass where
  conductor_pos := isSelbergClass_riemannZeta.conductor_pos
  gammaScale_pos := isSelbergClass_riemannZeta.gammaScale_pos
  gammaShift_re_nonneg := isSelbergClass_riemannZeta.gammaShift_re_nonneg
  rootNumber_norm := isSelbergClass_riemannZeta.rootNumber_norm
  coeff_ne_zero := ⟨1, le_rfl, by simp⟩
  dirichlet_summable := isSelbergClass_riemannZeta.dirichlet_summable
  dirichlet_eq := isSelbergClass_riemannZeta.dirichlet_eq
  differentiableAt_of_ne_one _ hs := by
    rw [funext riemannZeta_funVal]; exact differentiableAt_riemannZeta hs
  entire_finiteOrder := ⟨riemannZeta₁, differentiable_riemannZeta₁, isFiniteOrder_riemannZeta₁,
    fun s hs ↦ by rw [riemannZeta_poleOrder, pow_one, riemannZeta_funVal,
      riemannZeta_eq_inv_sub_mul hs, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_mul]⟩
  phi_functionalEquation := isSelbergClass_riemannZeta.phi_functionalEquation

theorem not_isExtendedSelbergClass_identicallyZero :
    ¬ identicallyZero.IsExtendedSelbergClass := fun h ↦ by
  obtain ⟨n, hn1, hnc⟩ := h.coeff_ne_zero
  have habs : LSeries.abscissaOfAbsConv identicallyZero.coeff < ⊤ :=
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx ↦
      h.dirichlet_summable x (by simpa using hx)).trans_lt (EReal.coe_lt_top 1)
  have hl0 (x : ℝ) : LSeriesSummable 0 (x : ℂ) := by
    have ht : LSeries.term 0 (x : ℂ) = 0 := funext fun _ ↦ by simp [LSeries.term]
    rw [LSeriesSummable, ht]; exact summable_zero
  have habs0 : LSeries.abscissaOfAbsConv (0 : ℕ → ℂ) < ⊤ :=
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x _ ↦ hl0 x).trans_lt
      (EReal.coe_lt_top 1)
  have hev : (fun x : ℝ ↦ LSeries identicallyZero.coeff x) =ᶠ[atTop] fun x ↦ LSeries 0 x := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    rw [h.dirichlet_eq x (by simpa using hx), identicallyZero_funVal, LSeries_zero, Pi.zero_apply]
  exact hnc (LSeries.eq_of_LSeries_eventually_eq habs habs0 hev (by omega))

/-- There exists a `SelbergLFunction` outside the extended Selberg class. -/
theorem exists_not_isExtendedSelbergClass :
    ∃ F : SelbergLFunction, ¬ F.IsExtendedSelbergClass :=
  ⟨identicallyZero, not_isExtendedSelbergClass_identicallyZero⟩
end SelbergClass.SelbergLFunction
