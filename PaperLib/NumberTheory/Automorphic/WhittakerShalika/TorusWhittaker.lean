/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.WhittakerShalika.RadicalFourier
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Global Whittaker Integrals and Multidimensional Torus Haar Instantiations

Building on `PaperLib.NumberTheory.Automorphic.WhittakerShalika.RadicalFourier` and following
Shalika (1974, *Ann. of Math.* 100, 171--193) and Piatetski-Shapiro (1979, *Proc. Sympos. Pure
Math.* 33.1, 209--212), this module defines the global Whittaker integral
(`Automorphic.CuspidalUnfolding.whittakerIntegral`), establishes its linearity, left
$(U, \psi_U)$-character equivariance, and representative-independent unipotent coset terms
(`Automorphic.CuspidalUnfolding.whittakerCosetTerm`), packages global Fourier--Whittaker expansions
(`Automorphic.CuspidalUnfolding.CuspidalWhittakerExpansion`), and constructs unconditional
Haar--Fourier mirabolic steps (`Automorphic.CuspidalUnfolding.torusMirabolicStep`) on the compact
torus $(\mathbb{R} / \mathbb{Z})^{m+1}$ (`Fin (m + 1) → AddCircle (1 : ℝ)`) in every rank $m \ge 0$.

## Main declarations

- `Automorphic.CuspidalUnfolding.whittakerIntegral`,
  `Automorphic.CuspidalUnfolding.whittakerIntegral_add`,
  `Automorphic.CuspidalUnfolding.whittakerIntegral_smul`,
  `Automorphic.CuspidalUnfolding.whittakerIntegral_sub`,
  `Automorphic.CuspidalUnfolding.whittakerIntegral_translate_of_measurePreserving`,
  `Automorphic.CuspidalUnfolding.whittakerIntegral_invariant_of_trivial_char`
- `Automorphic.CuspidalUnfolding.whittakerCosetTerm`,
  `Automorphic.CuspidalUnfolding.whittakerIntegral_levi_eq_of_rightRel`,
  `Automorphic.CuspidalUnfolding.whittakerCosetTerm_mk_eq`,
  `Automorphic.CuspidalUnfolding.CuspidalWhittakerExpansion`,
  `Automorphic.CuspidalUnfolding.toCuspidalWhittakerExpansion`
- `Automorphic.CuspidalUnfolding.integral_fourier_haarAddCircle`,
  `Automorphic.CuspidalUnfolding.torusHaarMeasure`,
  `Automorphic.CuspidalUnfolding.torusChar`,
  `Automorphic.CuspidalUnfolding.integral_torusChar`,
  `Automorphic.CuspidalUnfolding.measurePreserving_zmatAddEquiv`,
  `Automorphic.CuspidalUnfolding.TorusMirabolicGroup`,
  `Automorphic.CuspidalUnfolding.torusMirabolicStep`
-/

public section

open MeasureTheory Measure

namespace PaperLib.Automorphic.CuspidalUnfolding

/-! ### 1. Global Whittaker Integral, Transformation Law, and Coset Expansion Structure -/

private theorem star_mul_self_of_unit_norm {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, Complex.conj_mul', hz, Complex.ofReal_one, one_pow]

section GlobalWhittaker

variable {G : Type*} (U_quot : Type*) [MeasurableSpace U_quot]

/-- Global Whittaker integral $W_\varphi(g) = \int_{U_{\mathrm{quot}}} \varphi(u \cdot g)
\overline{\psi_U(u)}\, d\mu_U(u)$ over a measurable unipotent quotient `U_quot`. -/
@[expose] noncomputable def whittakerIntegral (μU : Measure U_quot) (uAct : U_quot → G → G)
    (ψU : U_quot → ℂ) (φ : G → ℂ) (g : G) : ℂ :=
  ∫ u, φ (uAct u g) * star (ψU u) ∂μU

/-- Definitional unfolding of `whittakerIntegral`. -/
theorem whittakerIntegral_def (μU : Measure U_quot) (uAct : U_quot → G → G)
    (ψU : U_quot → ℂ) (φ : G → ℂ) (g : G) :
    whittakerIntegral U_quot μU uAct ψU φ g = ∫ u, φ (uAct u g) * star (ψU u) ∂μU := rfl

/-- The global Whittaker integral of the zero function vanishes identically. -/
@[simp, grind =]
theorem whittakerIntegral_zero (μU : Measure U_quot) (uAct : U_quot → G → G)
    (ψU : U_quot → ℂ) (g : G) :
    whittakerIntegral U_quot μU uAct ψU (0 : G → ℂ) g = 0 := by simp [whittakerIntegral_def]

/-- Negation linearity of `whittakerIntegral`. -/
@[simp, grind =]
theorem whittakerIntegral_neg (μU : Measure U_quot) (uAct : U_quot → G → G)
    (ψU : U_quot → ℂ) (φ : G → ℂ) (g : G) :
    whittakerIntegral U_quot μU uAct ψU (-φ) g = -whittakerIntegral U_quot μU uAct ψU φ g := by
  simp [whittakerIntegral_def, integral_neg]

/-- Complex scalar linearity of `whittakerIntegral`. -/
theorem whittakerIntegral_smul (μU : Measure U_quot) (uAct : U_quot → G → G)
    (ψU : U_quot → ℂ) (c : ℂ) (φ : G → ℂ) (g : G) :
    whittakerIntegral U_quot μU uAct ψU (c • φ) g =
      c * whittakerIntegral U_quot μU uAct ψU φ g := by
  rw [whittakerIntegral_def, whittakerIntegral_def]
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

/-- Additivity of `whittakerIntegral` for integrable Whittaker integrands. -/
theorem whittakerIntegral_add (μU : Measure U_quot) (uAct : U_quot → G → G) (ψU : U_quot → ℂ)
    {φ₁ φ₂ : G → ℂ} {g : G}
    (h₁ : Integrable (fun u ↦ φ₁ (uAct u g) * star (ψU u)) μU)
    (h₂ : Integrable (fun u ↦ φ₂ (uAct u g) * star (ψU u)) μU) :
    whittakerIntegral U_quot μU uAct ψU (φ₁ + φ₂) g =
      whittakerIntegral U_quot μU uAct ψU φ₁ g + whittakerIntegral U_quot μU uAct ψU φ₂ g := by
  rw [whittakerIntegral_def, whittakerIntegral_def, whittakerIntegral_def, ← integral_add h₁ h₂]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [add_mul])

/-- Subtractivity of `whittakerIntegral` for integrable Whittaker integrands. -/
theorem whittakerIntegral_sub (μU : Measure U_quot) (uAct : U_quot → G → G) (ψU : U_quot → ℂ)
    {φ₁ φ₂ : G → ℂ} {g : G}
    (h₁ : Integrable (fun u ↦ φ₁ (uAct u g) * star (ψU u)) μU)
    (h₂ : Integrable (fun u ↦ φ₂ (uAct u g) * star (ψU u)) μU) :
    whittakerIntegral U_quot μU uAct ψU (φ₁ - φ₂) g =
      whittakerIntegral U_quot μU uAct ψU φ₁ g - whittakerIntegral U_quot μU uAct ψU φ₂ g := by
  rw [whittakerIntegral_def, whittakerIntegral_def, whittakerIntegral_def, ← integral_sub h₁ h₂]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [sub_mul])

/-- Left `(U, ψ_U)`-Whittaker transformation law under `μU`-preserving measurable translation. -/
theorem whittakerIntegral_translate_of_measurePreserving (μU : Measure U_quot)
    (uAct : U_quot → G → G) (ψU : U_quot → ℂ) (φ : G → ℂ) {g g' : G}
    (τ : U_quot ≃ᵐ U_quot) (hmp : MeasurePreserving τ μU μU)
    (hAct : ∀ u : U_quot, uAct u g' = uAct (τ u) g)
    {c₀ : ℂ} (hnorm : ‖c₀‖ = 1) (hψ : ∀ u : U_quot, ψU (τ u) = c₀ * ψU u) :
    whittakerIntegral U_quot μU uAct ψU φ g' =
      c₀ * whittakerIntegral U_quot μU uAct ψU φ g := by
  rw [whittakerIntegral_def, whittakerIntegral_def]
  have hunit : star c₀ * c₀ = 1 := star_mul_self_of_unit_norm hnorm
  have hpoint : ∀ u : U_quot,
      φ (uAct u g') * star (ψU u) = c₀ * (φ (uAct (τ u) g) * star (ψU (τ u))) := by
    intro u
    rw [hAct u, hψ u, star_mul]
    calc
      φ (uAct (τ u) g) * star (ψU u)
        = φ (uAct (τ u) g) * (star (ψU u) * (star c₀ * c₀)) := by rw [hunit, mul_one]
      _ = c₀ * (φ (uAct (τ u) g) * (star (ψU u) * star c₀)) := by ring
  simp_rw [hpoint, integral_const_mul]
  congr 1
  exact hmp.integral_comp' fun w ↦ φ (uAct w g) * star (ψU w)

/-- Left `U(F)`-invariance of `whittakerIntegral` when `ψU` is invariant under `τ`. -/
theorem whittakerIntegral_invariant_of_trivial_char (μU : Measure U_quot)
    (uAct : U_quot → G → G) (ψU : U_quot → ℂ) (φ : G → ℂ) {g g' : G}
    (τ : U_quot ≃ᵐ U_quot) (hmp : MeasurePreserving τ μU μU)
    (hAct : ∀ u : U_quot, uAct u g' = uAct (τ u) g) (hψ : ∀ u : U_quot, ψU (τ u) = ψU u) :
    whittakerIntegral U_quot μU uAct ψU φ g' = whittakerIntegral U_quot μU uAct ψU φ g := by
  simpa using whittakerIntegral_translate_of_measurePreserving U_quot μU uAct ψU φ τ hmp hAct
    norm_one (fun u ↦ by rw [hψ u, one_mul])

end GlobalWhittaker

section WhittakerCoset

variable {n : ℕ} {R G : Type*} [CommRing R] [Group G]
  (U_quot : Type*) [MeasurableSpace U_quot]

/-- Right-coset term $W_\varphi(\mathrm{levi}(\gamma_c) g)$ indexed by
$c \in U_n(R) \backslash \mathrm{GL}_n(R)$. -/
@[expose] noncomputable def whittakerCosetTerm (μU : Measure U_quot) (uAct : U_quot → G → G)
    (ψU : U_quot → ℂ) (levi : Matrix.GeneralLinearGroup (Fin n) R →* G) (φ : G → ℂ)
    (c : Quotient (QuotientGroup.rightRel (upperUnipotentSubgroup n R))) (g : G) : ℂ :=
  whittakerIntegral U_quot μU uAct ψU φ (levi (Quotient.out c) * g)

/-- Definitional unfolding of `whittakerCosetTerm`. -/
theorem whittakerCosetTerm_def (μU : Measure U_quot) (uAct : U_quot → G → G)
    (ψU : U_quot → ℂ) (levi : Matrix.GeneralLinearGroup (Fin n) R →* G) (φ : G → ℂ)
    (c : Quotient (QuotientGroup.rightRel (upperUnipotentSubgroup n R))) (g : G) :
    whittakerCosetTerm U_quot μU uAct ψU levi φ c g =
      whittakerIntegral U_quot μU uAct ψU φ (levi (Quotient.out c) * g) := rfl

/-- Well-definedness of `γ ↦ whittakerIntegral ... φ (levi γ * g)` on right cosets of
`upperUnipotentSubgroup n R` when `W_φ` is left `U_n(R)`-invariant. -/
theorem whittakerIntegral_levi_eq_of_rightRel (μU : Measure U_quot) (uAct : U_quot → G → G)
    (ψU : U_quot → ℂ) (levi : Matrix.GeneralLinearGroup (Fin n) R →* G) {φ : G → ℂ}
    (hUnip : ∀ u ∈ upperUnipotentSubgroup n R, ∀ g : G,
      whittakerIntegral U_quot μU uAct ψU φ (levi u * g) =
        whittakerIntegral U_quot μU uAct ψU φ g)
    {γ₁ γ₂ : Matrix.GeneralLinearGroup (Fin n) R}
    (hrel : QuotientGroup.rightRel (upperUnipotentSubgroup n R) γ₁ γ₂) (g : G) :
    whittakerIntegral U_quot μU uAct ψU φ (levi γ₁ * g) =
      whittakerIntegral U_quot μU uAct ψU φ (levi γ₂ * g) := by
  rw [QuotientGroup.rightRel_apply] at hrel
  have hfac : γ₂ = (γ₂ * γ₁⁻¹) * γ₁ := by group
  symm
  rw [hfac, map_mul, mul_assoc]
  exact hUnip (γ₂ * γ₁⁻¹) hrel (levi γ₁ * g)

/-- Representative-independence of `whittakerCosetTerm` on `Quotient.mk'' γ`. -/
theorem whittakerCosetTerm_mk_eq (μU : Measure U_quot) (uAct : U_quot → G → G)
    (ψU : U_quot → ℂ) (levi : Matrix.GeneralLinearGroup (Fin n) R →* G) {φ : G → ℂ}
    (hUnip : ∀ u ∈ upperUnipotentSubgroup n R, ∀ g : G,
      whittakerIntegral U_quot μU uAct ψU φ (levi u * g) =
        whittakerIntegral U_quot μU uAct ψU φ g)
    (γ : Matrix.GeneralLinearGroup (Fin n) R) (g : G) :
    whittakerCosetTerm U_quot μU uAct ψU levi φ (Quotient.mk'' γ) g =
      whittakerIntegral U_quot μU uAct ψU φ (levi γ * g) := by
  rw [whittakerCosetTerm_def]
  apply whittakerIntegral_levi_eq_of_rightRel U_quot μU uAct ψU levi hUnip
  exact Quotient.exact' (Quotient.out_eq' (Quotient.mk'' γ))

end WhittakerCoset

/-- Structure packaging the Piatetski-Shapiro--Shalika Fourier--Whittaker expansion on a
`ℂ`-submodule `cuspSpace` of cusp forms on `G` with Levi subgroup `GL_n(R)` and unipotent
quotient `U_quot`. -/
structure CuspidalWhittakerExpansion (n : ℕ) (R G U_quot : Type*) [CommRing R] [Group G]
    [MeasurableSpace U_quot] where
  /-- Probability Haar measure on `U_quot`. -/
  μU : Measure U_quot
  /-- Total mass `1` on `U_quot`. -/
  isProbabilityMeasure_μU : IsProbabilityMeasure μU
  /-- Left unipotent action of `U_quot` on `G`. -/
  uAct : U_quot → G → G
  /-- Generic complex character on `U_quot`. -/
  ψU : U_quot → ℂ
  /-- Embedded rank-`n` Levi subgroup `GL_n(R) →* G`. -/
  levi : Matrix.GeneralLinearGroup (Fin n) R →* G
  /-- `ℂ`-submodule of cusp forms admitting the Fourier--Whittaker expansion. -/
  cuspSpace : Submodule ℂ (G → ℂ)
  /-- Integrability of the Whittaker integrand for every cusp form in `cuspSpace`. -/
  integrable_whittaker :
    ∀ φ ∈ cuspSpace, ∀ g : G, Integrable (fun u ↦ φ (uAct u g) * star (ψU u)) μU
  /-- Left `U_n(R)`-invariance of the Whittaker function for every cusp form in `cuspSpace`. -/
  whittaker_levi_unipotent :
    ∀ φ ∈ cuspSpace, ∀ u ∈ upperUnipotentSubgroup n R, ∀ g : G,
      whittakerIntegral U_quot μU uAct ψU φ (levi u * g) =
        whittakerIntegral U_quot μU uAct ψU φ g
  /-- Pointwise Fourier--Whittaker `HasSum` expansion over `U_n(R) \ GL_n(R)`. -/
  hasSum_whittaker :
    ∀ φ ∈ cuspSpace, ∀ g : G,
      HasSum (fun c ↦ whittakerCosetTerm U_quot μU uAct ψU levi φ c g) (φ g)

/-- Whittaker function associated to a `CuspidalWhittakerExpansion`. -/
@[expose] noncomputable def whittakerOfExpansion {n : ℕ} {R G U_quot : Type*} [CommRing R] [Group G]
    [MeasurableSpace U_quot] (E : CuspidalWhittakerExpansion n R G U_quot)
    (φ : G → ℂ) : G → ℂ :=
  whittakerIntegral U_quot E.μU E.uAct E.ψU φ

/-- Definitional unfolding of `whittakerOfExpansion`. -/
theorem whittakerOfExpansion_def {n : ℕ} {R G U_quot : Type*} [CommRing R] [Group G]
    [MeasurableSpace U_quot] (E : CuspidalWhittakerExpansion n R G U_quot)
    (φ : G → ℂ) (g : G) :
    whittakerOfExpansion E φ g = whittakerIntegral U_quot E.μU E.uAct E.ψU φ g := rfl

/-- Canonical promotion of a rank-$1$ (`m = 0`, $\mathrm{GL}_2$) `MirabolicFourierStep` over a field
`F` into a `CuspidalWhittakerExpansion` on any cuspidal `ℂ`-submodule satisfying radical Fourier
inversion. -/
@[expose] noncomputable def toCuspidalWhittakerExpansion {F G Q : Type*} [Field F] [Group G]
    [AddCommGroup Q] [MeasurableSpace Q] (D : MirabolicFourierStep 0 F G Q)
    (S : Submodule ℂ (G → ℂ))
    (hLevi : ∀ φ ∈ S, IsLeviInvariant D φ) (hCusp : ∀ φ ∈ S, IsRadicalCuspidal D φ)
    (hInt : ∀ φ ∈ S, ∀ g : G,
      Integrable (fun v ↦ φ (D.radTranslate v g) * star (D.charPair (Pi.single 0 1) v)) D.μ)
    (hInv : ∀ φ ∈ S, ∀ g : G, HasSum (fun ξ : Fin 1 → F ↦ radicalFourierCoeff D φ ξ g) (φ g)) :
    CuspidalWhittakerExpansion 1 F G (Fin 1 → Q) where
  μU := D.μ
  isProbabilityMeasure_μU := D.isProbabilityMeasure_μ
  uAct := D.radTranslate
  ψU := D.charPair (Pi.single 0 1)
  levi := D.levi
  cuspSpace := S
  integrable_whittaker := hInt
  whittaker_levi_unipotent φ hφ _ hu g :=
    stepGenericCoeff_levi_mirabolic D (hLevi φ hφ) (upperUnipotent_le_mirabolic 0 F hu) g
  hasSum_whittaker φ hφ g := by
    have hstep := mirabolic_single_step_coset_hasSum D (hLevi φ hφ) (hCusp φ hφ) g (hInv φ hφ g)
    have hsubEq : mirabolicSubgroup 0 F = upperUnipotentSubgroup 1 F := by
      refine le_antisymm (fun p hp ↦ ?_) (upperUnipotent_le_mirabolic 0 F)
      rw [mem_mirabolicSubgroup_iff_row_last] at hp
      refine ⟨fun i ↦ ?_, fun _ _ hij ↦ by omega⟩
      rw [Fin.eq_zero i]
      simpa using congrFun hp 0
    let e : Quotient (QuotientGroup.rightRel (upperUnipotentSubgroup 1 F)) ≃
        Quotient (QuotientGroup.rightRel (mirabolicSubgroup 0 F)) :=
      { toFun := Quotient.map' id fun a b hab ↦ by
          rw [QuotientGroup.rightRel_apply] at hab ⊢
          rwa [hsubEq]
        invFun := Quotient.map' id fun a b hab ↦ by
          rw [QuotientGroup.rightRel_apply] at hab ⊢
          rwa [← hsubEq]
        left_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
        right_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl }
    refine (e.hasSum_iff.mpr hstep).congr_fun fun c ↦ ?_
    change stepGenericCoeff D φ (D.levi (Quotient.out c) * g) =
      stepGenericCoeff D φ (D.levi (Quotient.out (e c)) * g)
    apply stepGenericCoeff_levi_eq_of_rightRel D (hLevi φ hφ)
    induction c using Quotient.inductionOn' with
    | h γ =>
      let qγ : Quotient (QuotientGroup.rightRel (upperUnipotentSubgroup 1 F)) := Quotient.mk'' γ
      have h1 : QuotientGroup.rightRel (mirabolicSubgroup 0 F) (Quotient.out (e qγ)) γ :=
        Quotient.exact' (Quotient.out_eq' (Quotient.mk'' γ))
      have h2 : QuotientGroup.rightRel (upperUnipotentSubgroup 1 F) (Quotient.out qγ) γ :=
        Quotient.exact' (Quotient.out_eq' qγ)
      rw [QuotientGroup.rightRel_apply] at h1 h2 ⊢
      have h2m : γ * (Quotient.out qγ)⁻¹ ∈ mirabolicSubgroup 0 F :=
        upperUnipotent_le_mirabolic 0 F h2
      have hprod := (mirabolicSubgroup 0 F).mul_mem ((mirabolicSubgroup 0 F).inv_mem h1) h2m
      have hrew : (γ * (Quotient.out (e qγ))⁻¹)⁻¹ * (γ * (Quotient.out qγ)⁻¹) =
          Quotient.out (e qγ) * (Quotient.out qγ)⁻¹ := by group
      rwa [hrew] at hprod

/-- Definitional cuspidal submodule projection of `toCuspidalWhittakerExpansion`. -/
theorem toCuspidalWhittakerExpansion_def {F G Q : Type*} [Field F] [Group G]
    [AddCommGroup Q] [MeasurableSpace Q] (D : MirabolicFourierStep 0 F G Q)
    (S : Submodule ℂ (G → ℂ))
    (hLevi : ∀ φ ∈ S, IsLeviInvariant D φ) (hCusp : ∀ φ ∈ S, IsRadicalCuspidal D φ)
    (hInt : ∀ φ ∈ S, ∀ g : G,
      Integrable (fun v ↦ φ (D.radTranslate v g) * star (D.charPair (Pi.single 0 1) v)) D.μ)
    (hInv : ∀ φ ∈ S, ∀ g : G, HasSum (fun ξ : Fin 1 → F ↦ radicalFourierCoeff D φ ξ g) (φ g)) :
    (toCuspidalWhittakerExpansion D S hLevi hCusp hInt hInv).cuspSpace = S := rfl

/-! ### 2. Torus Haar Measure, Character Orthogonality, and Semidirect Mirabolic Step -/

/-- Exact Haar integral of exponential characters on `AddCircle (1 : ℝ)`: `1` at `k = 0` and `0`
for all `k ≠ 0`. -/
theorem integral_fourier_haarAddCircle (k : ℤ) :
    (∫ x : AddCircle (1 : ℝ), (fourier k x : ℂ) ∂AddCircle.haarAddCircle) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (fourier_add_half_inv_index hk one_pos)

/-- Normalized product Haar probability measure on `Fin (m + 1) → AddCircle (1 : ℝ)`. -/
@[expose] noncomputable def torusHaarMeasure (m : ℕ) : Measure (Fin (m + 1) → AddCircle (1 : ℝ)) :=
  Measure.pi fun _ : Fin (m + 1) ↦ (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))

/-- Definitional unfolding of `torusHaarMeasure`. -/
theorem torusHaarMeasure_def (m : ℕ) :
    torusHaarMeasure m =
      Measure.pi fun _ : Fin (m + 1) ↦ (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) :=
  rfl

/-- `torusHaarMeasure m` is a probability measure. -/
instance instIsProbabilityMeasureTorusHaarMeasure (m : ℕ) :
    IsProbabilityMeasure (torusHaarMeasure m) := by
  rw [torusHaarMeasure_def]
  infer_instance

/-- `torusHaarMeasure m` is a left/right-invariant additive Haar measure. -/
instance instIsAddHaarMeasureTorusHaarMeasure (m : ℕ) :
    IsAddHaarMeasure (torusHaarMeasure m) := by
  rw [torusHaarMeasure_def]
  infer_instance

/-- Exponential character $\chi_k(v) = \prod_{i=0}^{m} e^{2\pi i k_i v_i}$ on
`Fin (m + 1) → AddCircle (1 : ℝ)`. -/
@[expose] noncomputable def torusChar {m : ℕ} (k : Fin (m + 1) → ℤ)
    (v : Fin (m + 1) → AddCircle (1 : ℝ)) : ℂ :=
  ∏ i : Fin (m + 1), (fourier (k i) (v i) : ℂ)

/-- Definitional unfolding of `torusChar`. -/
theorem torusChar_def {m : ℕ} (k : Fin (m + 1) → ℤ) (v : Fin (m + 1) → AddCircle (1 : ℝ)) :
    torusChar k v = ∏ i : Fin (m + 1), (fourier (k i) (v i) : ℂ) := rfl

/-- Representation of `torusChar` via `AddCircle.toCircle` of $\sum_i k_i \bullet v_i$. -/
theorem torusChar_eq_toCircle_sum {m : ℕ} (k : Fin (m + 1) → ℤ)
    (v : Fin (m + 1) → AddCircle (1 : ℝ)) :
    torusChar k v = (AddCircle.toCircle (∑ i : Fin (m + 1), k i • v i) : ℂ) := by
  rw [torusChar_def]
  have hgen : ∀ s : Finset (Fin (m + 1)),
      (∏ i ∈ s, (fourier (k i) (v i) : ℂ)) = (AddCircle.toCircle (∑ i ∈ s, k i • v i) : ℂ) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, fourier_apply, AddCircle.toCircle_add,
        Circle.coe_mul]
  exact hgen Finset.univ

/-- The zero character `torusChar 0` is identically `1`. -/
@[simp, grind =]
theorem torusChar_zero {m : ℕ} (v : Fin (m + 1) → AddCircle (1 : ℝ)) :
    torusChar 0 v = 1 := by simp [torusChar_eq_toCircle_sum]

/-- Additivity of `torusChar` in the torus coordinate. -/
theorem torusChar_add_right {m : ℕ} (k : Fin (m + 1) → ℤ)
    (u v : Fin (m + 1) → AddCircle (1 : ℝ)) :
    torusChar k (u + v) = torusChar k u * torusChar k v := by
  simp [torusChar_eq_toCircle_sum, smul_add, Finset.sum_add_distrib, AddCircle.toCircle_add]

/-- Conjugate-product law `torusChar k₁ v * star (torusChar k₂ v) = torusChar (k₁ - k₂) v`. -/
theorem torusChar_sub_left {m : ℕ} (k₁ k₂ : Fin (m + 1) → ℤ)
    (v : Fin (m + 1) → AddCircle (1 : ℝ)) :
    torusChar k₁ v * star (torusChar k₂ v) = torusChar (k₁ - k₂) v := by
  rw [torusChar_eq_toCircle_sum, torusChar_eq_toCircle_sum, torusChar_eq_toCircle_sum,
    Complex.star_def, ← Circle.coe_inv_eq_conj, ← AddCircle.toCircle_neg, ← Circle.coe_mul,
    ← AddCircle.toCircle_add]
  congr 2
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.sub_apply, sub_smul, sub_eq_add_neg]

/-- Exact multidimensional Haar character orthogonality on `Fin (m + 1) → AddCircle (1 : ℝ)`. -/
theorem integral_torusChar {m : ℕ} (k : Fin (m + 1) → ℤ) :
    (∫ v, torusChar k v ∂torusHaarMeasure m) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hk
    let u₀ : Fin (m + 1) → AddCircle (1 : ℝ) := Pi.single i₀ ↑((1 : ℝ) / 2 / (k i₀))
    have hneg : ∀ v, torusChar k (v + u₀) = -torusChar k v := by
      intro v
      rw [torusChar_def, torusChar_def, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i₀),
        ← Finset.prod_erase_mul Finset.univ (fun i ↦ (fourier (k i) (v i) : ℂ))
          (Finset.mem_univ i₀)]
      have hrest : ∏ i ∈ Finset.univ.erase i₀, (fourier (k i) ((v + u₀) i) : ℂ) =
          ∏ i ∈ Finset.univ.erase i₀, (fourier (k i) (v i) : ℂ) :=
        Finset.prod_congr rfl fun i hi ↦ by
          simp [u₀, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
      have hlast : (fourier (k i₀) ((v + u₀) i₀) : ℂ) = -(fourier (k i₀) (v i₀) : ℂ) := by
        simp only [Pi.add_apply, u₀, Pi.single_eq_same]
        exact fourier_add_half_inv_index hi₀ one_pos (v i₀)
      rw [hrest, hlast, mul_neg]
    exact integral_eq_zero_of_add_right_eq_neg (μ := torusHaarMeasure m) hneg

/-- Linear action of an integer matrix `A : Matrix (Fin n) (Fin n) ℤ` on `Fin n → Q`. -/
@[expose] def zmatAct {n : ℕ} {Q : Type*} [AddCommGroup Q]
    (A : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → Q) : Fin n → Q :=
  fun i ↦ ∑ j : Fin n, A i j • v j

/-- Definitional coordinate formula for `zmatAct`. -/
theorem zmatAct_def {n : ℕ} {Q : Type*} [AddCommGroup Q]
    (A : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → Q) (i : Fin n) :
    zmatAct A v i = ∑ j : Fin n, A i j • v j := rfl

/-- Identity integer matrix acts trivially via `zmatAct`. -/
@[simp, grind =]
theorem zmatAct_one {n : ℕ} {Q : Type*} [AddCommGroup Q] (v : Fin n → Q) :
    zmatAct 1 v = v := by
  ext i
  simp [zmatAct_def, Matrix.one_apply]

/-- Additivity of `zmatAct` in the vector argument. -/
theorem zmatAct_add {n : ℕ} {Q : Type*} [AddCommGroup Q]
    (A : Matrix (Fin n) (Fin n) ℤ) (u v : Fin n → Q) :
    zmatAct A (u + v) = zmatAct A u + zmatAct A v := by
  ext i
  simp [zmatAct_def, smul_add, Finset.sum_add_distrib]

/-- Zero preservation `zmatAct A 0 = 0`. -/
@[simp, grind =]
theorem zmatAct_zero {n : ℕ} {Q : Type*} [AddCommGroup Q]
    (A : Matrix (Fin n) (Fin n) ℤ) : zmatAct A (0 : Fin n → Q) = 0 := by
  ext i
  simp [zmatAct_def]

/-- Matrix multiplication compatibility `zmatAct (A * B) v = zmatAct A (zmatAct B v)`. -/
theorem zmatAct_mul {n : ℕ} {Q : Type*} [AddCommGroup Q]
    (A B : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → Q) :
    zmatAct (A * B) v = zmatAct A (zmatAct B v) := by
  ext i
  simp only [zmatAct_def, Matrix.mul_apply]
  calc
    ∑ j : Fin n, (∑ r : Fin n, A i r * B r j) • v j
      = ∑ j : Fin n, ∑ r : Fin n, A i r • (B r j • v j) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun r _ ↦ mul_smul (A i r) (B r j) (v j)
    _ = ∑ r : Fin n, ∑ j : Fin n, A i r • (B r j • v j) := Finset.sum_comm
    _ = ∑ r : Fin n, A i r • ∑ j : Fin n, B r j • v j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum.symm

/-- Additive equivalence of `Fin n → Q` induced by `γ ∈ GL_n(ℤ)`. -/
@[expose] def zmatAddEquiv {n : ℕ} {Q : Type*} [AddCommGroup Q]
    (γ : Matrix.GeneralLinearGroup (Fin n) ℤ) : (Fin n → Q) ≃+ (Fin n → Q) where
  toFun := zmatAct γ.val
  invFun := zmatAct (γ⁻¹).val
  left_inv v := by rw [← zmatAct_mul, Units.inv_mul, zmatAct_one]
  right_inv v := by rw [← zmatAct_mul, Units.mul_inv, zmatAct_one]
  map_add' := zmatAct_add γ.val

/-- Definitional action of `zmatAddEquiv`. -/
theorem zmatAddEquiv_def {n : ℕ} {Q : Type*} [AddCommGroup Q]
    (γ : Matrix.GeneralLinearGroup (Fin n) ℤ) (v : Fin n → Q) :
    zmatAddEquiv γ v = zmatAct γ.val v := rfl

/-- Unimodular integer matrices `γ ∈ GL_{m+1}(ℤ)` preserve `torusHaarMeasure m`. -/
theorem measurePreserving_zmatAddEquiv (m : ℕ)
    (γ : Matrix.GeneralLinearGroup (Fin (m + 1)) ℤ) :
    MeasurePreserving (zmatAddEquiv γ) (torusHaarMeasure m) (torusHaarMeasure m) := by
  have hcont : Continuous (zmatAddEquiv (Q := AddCircle (1 : ℝ)) γ) := by
    change Continuous fun v : Fin (m + 1) → AddCircle (1 : ℝ) ↦
      fun i ↦ ∑ j : Fin (m + 1), γ.val i j • v j
    fun_prop
  exact (zmatAddEquiv (Q := AddCircle (1 : ℝ)) γ).toAddMonoidHom.measurePreserving
    hcont (zmatAddEquiv γ).surjective rfl

/-- Semidirect mirabolic torus group
$\mathrm{GL}_{m+1}(\mathbb{Z}) \ltimes (\mathbb{R}/\mathbb{Z})^{m+1}$ supporting unconditional
Haar--Fourier mirabolic steps in every rank $m \ge 0$. -/
@[ext]
structure TorusMirabolicGroup (m : ℕ) where
  /-- Levi component in `GL_{m+1}(ℤ)`. -/
  mat : Matrix.GeneralLinearGroup (Fin (m + 1)) ℤ
  /-- Radical torus component in `(AddCircle (1 : ℝ))^{m+1}`. -/
  rad : Fin (m + 1) → AddCircle (1 : ℝ)

/-- Semidirect group structure on `TorusMirabolicGroup m`. -/
instance instGroupTorusMirabolicGroup (m : ℕ) : Group (TorusMirabolicGroup m) where
  one := ⟨1, 0⟩
  mul g₁ g₂ := ⟨g₁.mat * g₂.mat, g₁.rad + zmatAct g₁.mat.val g₂.rad⟩
  inv g := ⟨g.mat⁻¹, -zmatAct (g.mat⁻¹).val g.rad⟩
  mul_assoc g₁ g₂ g₃ := by
    refine TorusMirabolicGroup.ext (mul_assoc g₁.mat g₂.mat g₃.mat) ?_
    change (g₁.rad + zmatAct g₁.mat.val g₂.rad) + zmatAct (g₁.mat * g₂.mat).val g₃.rad =
      g₁.rad + zmatAct g₁.mat.val (g₂.rad + zmatAct g₂.mat.val g₃.rad)
    rw [zmatAct_add, Units.val_mul, zmatAct_mul, add_assoc]
  one_mul g := by
    refine TorusMirabolicGroup.ext (one_mul g.mat) ?_
    change (0 : Fin (m + 1) → AddCircle (1 : ℝ)) + zmatAct 1 g.rad = g.rad
    rw [zero_add, zmatAct_one]
  mul_one g := by
    refine TorusMirabolicGroup.ext (mul_one g.mat) ?_
    change g.rad + zmatAct g.mat.val 0 = g.rad
    rw [zmatAct_zero, add_zero]
  inv_mul_cancel g := by
    refine TorusMirabolicGroup.ext (inv_mul_cancel g.mat) ?_
    exact neg_add_cancel (zmatAct (g.mat⁻¹).val g.rad)

/-- Unconditional `MirabolicFourierStep` on `AddCircle (1 : ℝ)` for every rank `m : ℕ`. -/
@[expose] noncomputable def torusMirabolicStep (m : ℕ) :
    MirabolicFourierStep m ℤ (TorusMirabolicGroup m) (AddCircle (1 : ℝ)) where
  levi :=
    { toFun := fun γ ↦ ⟨γ, 0⟩
      map_one' := rfl
      map_mul' := fun γ₁ _ ↦ TorusMirabolicGroup.ext rfl (by
        change (0 : Fin (m + 1) → AddCircle (1 : ℝ)) = 0 + zmatAct γ₁.val 0
        rw [zmatAct_zero, add_zero]) }
  radTranslate u g := ⟨g.mat, u + g.rad⟩
  radEquiv := zmatAddEquiv
  μ := torusHaarMeasure m
  isProbabilityMeasure_μ := inferInstance
  measurable_add_right u := measurable_add_const u
  measurePreserving_add_right u := measurePreserving_add_right (torusHaarMeasure m) u
  measurable_radEquiv γ := by
    have hcont : Continuous (zmatAddEquiv (Q := AddCircle (1 : ℝ)) γ) := by
      change Continuous fun v : Fin (m + 1) → AddCircle (1 : ℝ) ↦
        fun i ↦ ∑ j : Fin (m + 1), γ.val i j • v j
      fun_prop
    exact hcont.measurable
  measurePreserving_radEquiv := measurePreserving_zmatAddEquiv m
  radTranslate_zero g := TorusMirabolicGroup.ext rfl (zero_add g.rad)
  radTranslate_add u v g := TorusMirabolicGroup.ext rfl (add_assoc u v g.rad)
  radEquiv_one := by
    ext v i
    change zmatAct 1 v i = v i
    rw [zmatAct_one]
  radEquiv_mul γ₁ γ₂ := by
    ext v i
    change zmatAct (γ₁.val * γ₂.val) v i = zmatAct γ₁.val (zmatAct γ₂.val v) i
    rw [zmatAct_mul]
  radTranslate_levi_comm γ u g := TorusMirabolicGroup.ext rfl (by
    change zmatAct γ.val u + (0 + zmatAct γ.val g.rad) = 0 + zmatAct γ.val (u + g.rad)
    rw [zero_add, zero_add, zmatAct_add])
  charPair := torusChar
  charPair_zero_left := torusChar_zero
  charPair_add_right := torusChar_add_right
  norm_charPair k v := by
    rw [torusChar_eq_toCircle_sum]
    exact Circle.norm_coe _
  charPair_radEquiv k γ v := by
    rw [torusChar_eq_toCircle_sum, torusChar_eq_toCircle_sum]
    congr 2
    simp only [zmatAddEquiv_def, zmatAct_def, Matrix.vecMul, dotProduct]
    calc
      ∑ i : Fin (m + 1), k i • ∑ j : Fin (m + 1), γ.val i j • v j
        = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (k i * γ.val i j) • v j :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ (mul_smul (k i) (γ.val i j) (v j)).symm
      _ = ∑ j : Fin (m + 1), ∑ i : Fin (m + 1), (k i * γ.val i j) • v j := Finset.sum_comm
      _ = ∑ j : Fin (m + 1), (∑ i : Fin (m + 1), k i * γ.val i j) • v j :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_smul.symm

/-- Definitional measure of `torusMirabolicStep`. -/
theorem torusMirabolicStep_def (m : ℕ) : (torusMirabolicStep m).μ = torusHaarMeasure m := rfl

end PaperLib.Automorphic.CuspidalUnfolding
