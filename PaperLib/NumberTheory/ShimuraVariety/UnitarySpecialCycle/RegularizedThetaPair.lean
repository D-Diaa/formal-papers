/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.MockModular
public import PaperLib.NumberTheory.ShimuraVariety.BhkryThetaLift.BorcherdsGreenPair
public import TauCeti.NumberTheory.ModularForms.Petersson.Basic
public import TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harmonic Weak Maass Splittings, `ξ`-Cusp Shadows, and Regularized Petersson Pairings

This module develops the analytic framework for Bruinier–Funke and Bruinier–Yang regularized
Petersson pairings of harmonic weak Maass forms on the Poincaré upper half-plane `ℍ`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Harmonic weak Maass splitting (`HasHarmonicMaassSplitting`) and `ξ_k`-cusp shadows
   (`HasCuspXiImage`)**: Formalizes the holomorphic/non-holomorphic splitting `f = f⁺ + f⁻` of a
   weight-`k` harmonic weak Maass form (`ModularForm.IsHarmonicWeakMaassForm`), proves closure
   under addition and `ℂ`-scaling, shows that `ModularForm.xiOperator k` annihilates `f⁺` and
   depends only on `f⁻`, realizes `ξ_k(f)` as a canonical weight-`2 - k` cusp form (`CuspForm`),
   proves uniqueness and conjugate-linearity of `ξ_k`-images, and verifies the non-trivial
   weight-`2` splitting of Ramanujan's completed Eisenstein series `E₂*` with `ξ_2(E₂*) = 3 / π`.
2. **Truncated fundamental domains and regularized Petersson pairings (`truncatedFd`,
   `truncatedPeterssonPair`, `regPeterssonTrunc`, `HasRegPeterssonPair`, `regPeterssonPair`)**:
   Defines the height-`T` truncated standard fundamental domain `{τ ∈ fd | Im τ ≤ T}`, proves
   measurability, finite volume, and tail-splitting identities, proves Lebesgue dominated
   convergence of `truncatedPeterssonPair k T f g` to `UpperHalfPlane.peterssonInner k fd f g`
   for any `fd`-integrable pair (specializing unconditionally to cusp forms and modular forms),
   and establishes sesquilinearity, Hermitian symmetry, and uniqueness of the regularized
   constant-term extraction limit as `T → ∞`.
3. **Principal-part Fourier pairing (`principalPartPairing`, `principalPartPoly`,
   `holFourierPoly`) and Bruinier–Funke Stokes pairing identity**: Proves exact height-independent
   horizontal Fourier orthogonality
   `horizontalFourierCoeff (principalPartPoly S cPlus * holFourierPoly M b) 0 y =
   ∑_{m ∈ S} c⁺(m) b(m)`
   for every `y : ℝ` and `S ⊆ M`, deduces the Bruinier–Funke / Bruinier–Yang Stokes pairing
   identity relating `⟨h, ξ_k(f)⟩_Pet` to the finite principal-part Fourier pairing, and proves
   exact vanishing (Borcherds' obstruction relation) for weakly holomorphic forms (`f⁻ = 0`).

## Main definitions

* `HasHarmonicMaassSplitting`: holomorphic/non-holomorphic splitting `f = f⁺ + f⁻` of a weight-`k`
  harmonic weak Maass form for `Γ ≤ SL(2, ℤ)`.
* `HasCuspXiImage`: realization of `ξ_k(f)` as a canonical `CuspForm (Γ.map (mapGL ℝ)) (2 - k)`.
* `truncatedFd`, `cuspTailFd`: height-`T` truncated standard fundamental domain and cusp tail.
* `truncatedPeterssonPair`, `regPeterssonTrunc`, `HasRegPeterssonPair`, `regPeterssonPair`:
  truncated and regularized Petersson pairings via height-`T` constant-term extraction.
* `principalPartPairing`, `principalPartPoly`, `holFourierPoly`: finite principal-part Fourier
  pairing and polar / holomorphic Fourier polynomials.

## Main results

* `hasHarmonicMaassSplitting_of_mockModularCompletion`,
  `hasHarmonicMaassSplitting_of_modularForm`, `xiOperator_eq_nonHolomorphicPart`,
  `xiOperator_eq_zero_of_holomorphic_splitting`, `hasCuspXiImage_unique`,
  `xiOperator_E2Star_eq`, `hasHarmonicMaassSplitting_E2Star`.
* `truncatedPeterssonPair_eq_sub_tail`, `tendsto_truncatedPeterssonPair_of_integrable`,
  `hasRegPeterssonPair_of_cuspForm_left`, `hasRegPeterssonPair_of_cuspForm_right`,
  `hasRegPeterssonPair_add_right`, `hasRegPeterssonPair_smul_left`,
  `hasRegPeterssonPair_smul_right`, `hasRegPeterssonPair_conj_symm`.
* `horizontalFourierCoeff_principalPartPoly_mul_holFourierPoly`,
  `bruinierFunke_stokes_pairing_identity`, `bruinierFunke_pairing_vanishes_of_holomorphic`.

## References

* J. H. Bruinier and J. Funke, *On two geometric theta lifts*, Duke Math. J. **125** (2004),
  no. 1, 45–90.
* J. H. Bruinier and T. Yang, *Faltings heights of CM cycles and derivatives of L-functions*,
  Invent. Math. **177** (2009), 631–681.
* R. E. Borcherds, *Automorphic forms with singularities on Grassmannians*, Invent. Math. **132**
  (1998), no. 3, 491–562.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.

## Tags

harmonic weak Maass form, xi operator, cusp form shadow, regularized Petersson pairing,
truncated fundamental domain, principal part pairing, Bruinier-Funke, Bruinier-Yang
-/

public noncomputable section

open Complex Filter Finset Matrix Matrix.SpecialLinearGroup MeasureTheory ModularForm
  ModularGroup Set UpperHalfPlane
open PaperLib.NumberTheory.ShimuraVariety.BhkryThetaLift
open scoped BigOperators ComplexConjugate ContDiff Manifold MatrixGroups ModularForm Real Topology

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.RegularizedThetaPair

private lemma horizontalFourierCoeff_zero_def (f : ℂ → ℂ) (y : ℝ) :
    horizontalFourierCoeff f 0 y =
      ∫ x in (0 : ℝ)..1, f ((x : ℂ) + (y : ℂ) * Complex.I) := by
  change (∫ x in (0 : ℝ)..1,
      f ((x : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((0 : ℕ) : ℂ) * (x : ℂ)))) = _
  simp

/-! ### Section 1: Harmonic Weak Maass Splittings (`f = f⁺ + f⁻`) and `ξ_k`-Cusp Shadows -/

section HarmonicMaassSplitting

/-- A weight-`k` harmonic weak Maass form `f` for `Γ ≤ SL(2, ℤ)` admits a **holomorphic /
non-holomorphic splitting** `f = fPlus + fMinus` if `f` satisfies `IsHarmonicWeakMaassForm Γ k f`,
`fPlus` is holomorphic on `ℍ`, and `fMinus` is real `C²` on `ℍ`. -/
@[expose]
def HasHarmonicMaassSplitting (Γ : Subgroup SL(2, ℤ)) (k : ℤ)
    (f fPlus fMinus : ℍ → ℂ) : Prop :=
  f = fPlus + fMinus ∧ IsHarmonicWeakMaassForm Γ k f ∧
    IsHolomorphicOnUpperHalfPlane fPlus ∧ IsC2OnUpperHalfPlane fMinus

/-- A function `f : ℍ → ℂ` has **cuspidal `ξ_k`-shadow** `g : CuspForm (Γ.map (mapGL ℝ)) (2 - k)`
if `ModularForm.xiOperator k f τ = g τ` for every `τ : ℍ`. -/
@[expose]
def HasCuspXiImage (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (f : ℍ → ℂ)
    (g : CuspForm (Γ.map (mapGL ℝ)) (2 - k)) : Prop :=
  ∀ τ : ℍ, ModularForm.xiOperator k f τ = g τ

theorem hasHarmonicMaassSplitting_iff (Γ : Subgroup SL(2, ℤ)) (k : ℤ)
    (f fPlus fMinus : ℍ → ℂ) :
    HasHarmonicMaassSplitting Γ k f fPlus fMinus ↔
      f = fPlus + fMinus ∧ IsHarmonicWeakMaassForm Γ k f ∧
        IsHolomorphicOnUpperHalfPlane fPlus ∧ IsC2OnUpperHalfPlane fMinus :=
  Iff.rfl

theorem hasCuspXiImage_iff (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (f : ℍ → ℂ)
    (g : CuspForm (Γ.map (mapGL ℝ)) (2 - k)) :
    HasCuspXiImage Γ k f g ↔ ∀ τ : ℍ, ModularForm.xiOperator k f τ = g τ :=
  Iff.rfl

/-- Every `IsMockModularCompletion Γ k fPlus fMinus` furnishes a canonical harmonic weak Maass
splitting for `fPlus + fMinus`. -/
theorem hasHarmonicMaassSplitting_of_mockModularCompletion {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    {fPlus fMinus : ℍ → ℂ} (h : IsMockModularCompletion Γ k fPlus fMinus) :
    HasHarmonicMaassSplitting Γ k (fPlus + fMinus) fPlus fMinus := by
  obtain ⟨hhol, hc2, hmaass, _⟩ := (isMockModularCompletion_iff Γ k fPlus fMinus).mp h
  exact ⟨rfl, hmaass, hhol, hc2⟩

/-- Every holomorphic `ModularForm (Γ.map (mapGL ℝ)) k` has a pure holomorphic Maass splitting
with `f⁻ = 0` and vanishing cuspidal shadow `ξ_k(f) = 0`. -/
theorem hasHarmonicMaassSplitting_of_modularForm {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    (f : ModularForm (Γ.map (mapGL ℝ)) k) :
    HasHarmonicMaassSplitting Γ k (⇑f) (⇑f) 0 ∧ HasCuspXiImage Γ k (⇑f) 0 := by
  have hf_hol : IsHolomorphicOnUpperHalfPlane (⇑f) :=
    (isHolomorphicOnUpperHalfPlane_iff _).mpr f.holo'
  refine ⟨⟨(add_zero _).symm, isHarmonicWeakMaassForm_of_modularForm f, hf_hol,
    (isC2OnUpperHalfPlane_iff _).mpr contDiffOn_const⟩, fun τ ↦ ?_⟩
  simpa using xiOperator_eq_zero_of_holomorphic k hf_hol τ

/-- Closure of `HasHarmonicMaassSplitting` under addition. -/
theorem hasHarmonicMaassSplitting_add {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    {f₁ fPlus₁ fMinus₁ f₂ fPlus₂ fMinus₂ : ℍ → ℂ}
    (h₁ : HasHarmonicMaassSplitting Γ k f₁ fPlus₁ fMinus₁)
    (h₂ : HasHarmonicMaassSplitting Γ k f₂ fPlus₂ fMinus₂) :
    HasHarmonicMaassSplitting Γ k (f₁ + f₂) (fPlus₁ + fPlus₂) (fMinus₁ + fMinus₂) := by
  refine ⟨?_, h₁.2.1.add h₂.2.1, ?_, ?_⟩
  · rw [h₁.1, h₂.1]
    abel
  · exact (isHolomorphicOnUpperHalfPlane_iff _).mpr <|
      ((isHolomorphicOnUpperHalfPlane_iff _).mp h₁.2.2.1).add
        ((isHolomorphicOnUpperHalfPlane_iff _).mp h₂.2.2.1)
  · exact (isC2OnUpperHalfPlane_iff _).mpr <|
      ((isC2OnUpperHalfPlane_iff _).mp h₁.2.2.2).add ((isC2OnUpperHalfPlane_iff _).mp h₂.2.2.2)

/-- Closure of `HasHarmonicMaassSplitting` under `ℂ`-scalar multiplication. -/
theorem hasHarmonicMaassSplitting_smul {Γ : Subgroup SL(2, ℤ)} {k : ℤ} (c : ℂ)
    {f fPlus fMinus : ℍ → ℂ} (h : HasHarmonicMaassSplitting Γ k f fPlus fMinus) :
    HasHarmonicMaassSplitting Γ k (c • f) (c • fPlus) (c • fMinus) := by
  refine ⟨?_, h.2.1.smul c, ?_, ?_⟩
  · rw [h.1, smul_add]
  · exact (isHolomorphicOnUpperHalfPlane_iff _).mpr <|
      ((isHolomorphicOnUpperHalfPlane_iff _).mp h.2.2.1).const_smul c
  · exact (isC2OnUpperHalfPlane_iff _).mpr <|
      contDiffOn_const.smul ((isC2OnUpperHalfPlane_iff _).mp h.2.2.2)

/-- **Holomorphic Annihilation under `ξ_k`**: for any harmonic weak Maass splitting
`f = f⁺ + f⁻`, `ξ_k(f)` depends exclusively on the non-holomorphic part `f⁻`. -/
theorem xiOperator_eq_nonHolomorphicPart {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    {f fPlus fMinus : ℍ → ℂ} (h : HasHarmonicMaassSplitting Γ k f fPlus fMinus) (τ : ℍ) :
    ModularForm.xiOperator k f τ = ModularForm.xiOperator k fMinus τ := by
  rw [h.1, xiOperator_add k h.2.2.1.isC1 h.2.2.2.isC1 τ,
    xiOperator_eq_zero_of_holomorphic k h.2.2.1 τ, zero_add]

/-- **Weakly Holomorphic / Holomorphic Vanishing**: if `f⁻ = 0` in a harmonic weak Maass splitting,
then `ξ_k(f) = 0` identically as a cusp form of dual weight `2 - k`. -/
theorem xiOperator_eq_zero_of_holomorphic_splitting {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    {f fPlus : ℍ → ℂ} (h : HasHarmonicMaassSplitting Γ k f fPlus 0) :
    HasCuspXiImage Γ k f 0 := fun τ ↦ by
  rw [xiOperator_eq_nonHolomorphicPart h τ, xiOperator_zero]
  rfl

/-- Additivity of cuspidal `ξ_k`-shadows on `C¹` functions. -/
theorem hasCuspXiImage_add {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f₁ f₂ : ℍ → ℂ}
    {g₁ g₂ : CuspForm (Γ.map (mapGL ℝ)) (2 - k)}
    (hf₁ : IsC1OnUpperHalfPlane f₁) (hf₂ : IsC1OnUpperHalfPlane f₂)
    (h₁ : HasCuspXiImage Γ k f₁ g₁) (h₂ : HasCuspXiImage Γ k f₂ g₂) :
    HasCuspXiImage Γ k (f₁ + f₂) (g₁ + g₂) := fun τ ↦ by
  rw [xiOperator_add k hf₁ hf₂ τ, h₁ τ, h₂ τ]
  rfl

/-- Conjugate-linearity of cuspidal `ξ_k`-shadows: `ξ_k(c • f) = conj(c) • ξ_k(f)`. -/
theorem hasCuspXiImage_smul {Γ : Subgroup SL(2, ℤ)} {k : ℤ} (c : ℂ) {f : ℍ → ℂ}
    {g : CuspForm (Γ.map (mapGL ℝ)) (2 - k)} (hf : IsC1OnUpperHalfPlane f)
    (h : HasCuspXiImage Γ k f g) :
    HasCuspXiImage Γ k (c • f) (star c • g) := fun τ ↦ by
  rw [xiOperator_smul k c hf τ, h τ]
  rfl

/-- **Uniqueness of the `ξ_k`-Cusp Shadow**: any two cusp forms realizing `ξ_k(f)` are equal. -/
theorem hasCuspXiImage_unique {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ}
    {g₁ g₂ : CuspForm (Γ.map (mapGL ℝ)) (2 - k)}
    (h₁ : HasCuspXiImage Γ k f g₁) (h₂ : HasCuspXiImage Γ k f g₂) :
    g₁ = g₂ := by
  ext τ
  exact (h₁ τ).symm.trans (h₂ τ)

/-- **Exact Weight-`2` Shadow Evaluation of `E₂*`**: `ξ_2(E₂*)(τ) = 3 / π` for every `τ : ℍ`. -/
theorem xiOperator_E2Star_eq (τ : ℍ) :
    ModularForm.xiOperator 2 ModularForm.E2Star τ = 3 / (Real.pi : ℂ) := by
  have hE2_hol : IsHolomorphicOnUpperHalfPlane EisensteinSeries.E2 :=
    isMockModularForm_E2.isHolomorphic
  have hE2_c2 : IsC2OnUpperHalfPlane EisensteinSeries.E2 := hE2_hol.isC2
  have hE2Star_c2 : IsC2OnUpperHalfPlane ModularForm.E2Star :=
    ((isHarmonicWeakMaassForm_iff _ _ _).mp isHarmonicWeakMaassForm_E2Star).1
  let fNeg : ℍ → ℂ := fun z : ℍ ↦ -(3 / (Real.pi : ℂ)) * (z.im : ℂ) ^ (1 - (2 : ℤ))
  have hfNeg_eq : fNeg = ModularForm.E2Star - EisensteinSeries.E2 := by
    ext z
    simp only [fNeg, Pi.sub_apply, ModularForm.E2Star_apply, show (1 - (2 : ℤ) : ℤ) = -1 by ring,
      _root_.zpow_neg_one]
    ring
  have hfNeg_c2 : IsC2OnUpperHalfPlane fNeg := by
    rw [hfNeg_eq]
    exact (isC2OnUpperHalfPlane_iff _).mpr <|
      ((isC2OnUpperHalfPlane_iff _).mp hE2Star_c2).sub ((isC2OnUpperHalfPlane_iff _).mp hE2_c2)
  have hsplit : ModularForm.E2Star = EisensteinSeries.E2 + fNeg := by
    ext z
    simp only [Pi.add_apply, hfNeg_eq, Pi.sub_apply]
    ring
  have hinv_c1 : IsC1OnUpperHalfPlane (fun z : ℍ ↦ (z.im : ℂ) ^ (1 - (2 : ℤ))) := by
    have hsmul : (fun z : ℍ ↦ (z.im : ℂ) ^ (1 - (2 : ℤ))) =
        (-((Real.pi : ℂ) / 3)) • fNeg := by
      ext z
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      simp only [Pi.smul_apply, smul_eq_mul, fNeg]
      field_simp [hpi]
    rw [hsmul]
    exact ((isC2OnUpperHalfPlane_iff _).mpr <|
      contDiffOn_const.smul ((isC2OnUpperHalfPlane_iff _).mp hfNeg_c2)).isC1
  have hfNeg_smul : fNeg = (-(3 / (Real.pi : ℂ))) • (fun z : ℍ ↦ (z.im : ℂ) ^ (1 - (2 : ℤ))) := by
    ext z; rfl
  rw [hsplit, xiOperator_add 2 hE2_hol.isC1 hfNeg_c2.isC1 τ,
    xiOperator_eq_zero_of_holomorphic 2 hE2_hol τ, zero_add,
    hfNeg_smul, xiOperator_smul 2 (-(3 / (Real.pi : ℂ))) hinv_c1 τ, xiOperator_im_zpow 2 τ]
  simp only [star_neg, star_div₀, Complex.star_def, map_ofNat, Complex.conj_ofReal]
  norm_num

/-- **Canonical Weight-`2` Harmonic Weak Maass Splitting of `E₂*`**:
`E₂*(τ) = E₂(τ) + (-3 / (π Im τ))` with `ξ_2(E₂*)(τ) = 3 / π`. -/
theorem hasHarmonicMaassSplitting_E2Star :
    HasHarmonicMaassSplitting ⊤ 2 ModularForm.E2Star EisensteinSeries.E2
        (fun τ : ℍ ↦ -(3 / (Real.pi : ℂ)) * ((τ.im : ℂ))⁻¹) ∧
      ∀ τ : ℍ, ModularForm.xiOperator 2 ModularForm.E2Star τ = 3 / (Real.pi : ℂ) := by
  have hE2_hol : IsHolomorphicOnUpperHalfPlane EisensteinSeries.E2 :=
    isMockModularForm_E2.isHolomorphic
  have hsub_eq : (fun τ : ℍ ↦ -(3 / (Real.pi : ℂ)) * ((τ.im : ℂ))⁻¹) =
      ModularForm.E2Star - EisensteinSeries.E2 := by
    ext τ
    simp only [Pi.sub_apply, ModularForm.E2Star_apply]
    ring
  refine ⟨⟨?_, isHarmonicWeakMaassForm_E2Star, hE2_hol, ?_⟩, xiOperator_E2Star_eq⟩
  · ext τ
    simp [ModularForm.E2Star_apply, sub_eq_add_neg]
  · rw [hsub_eq]
    have hE2Star_c2 : IsC2OnUpperHalfPlane ModularForm.E2Star :=
      ((isHarmonicWeakMaassForm_iff _ _ _).mp isHarmonicWeakMaassForm_E2Star).1
    exact (isC2OnUpperHalfPlane_iff _).mpr <|
      ((isC2OnUpperHalfPlane_iff _).mp hE2Star_c2).sub
        ((isC2OnUpperHalfPlane_iff _).mp hE2_hol.isC2)

end HarmonicMaassSplitting

/-! ### Section 2: Truncated Fundamental Domain & Regularized Petersson Pairing -/

section RegularizedPetersson

/-- Height-`T` truncated standard fundamental domain `𝒟_T = {τ ∈ fd | Im τ ≤ T}`. -/
@[expose]
def truncatedFd (T : ℝ) : Set ℍ :=
  {τ : ℍ | τ ∈ ModularGroup.fd ∧ τ.im ≤ T}

/-- Height-`T` cusp tail `{τ ∈ fd | T < Im τ}` complementary to `truncatedFd T` inside `fd`. -/
@[expose]
def cuspTailFd (T : ℝ) : Set ℍ :=
  {τ : ℍ | τ ∈ ModularGroup.fd ∧ T < τ.im}

theorem truncatedFd_subset_fd (T : ℝ) : truncatedFd T ⊆ ModularGroup.fd :=
  fun _ h ↦ h.1

theorem cuspTailFd_subset_fd (T : ℝ) : cuspTailFd T ⊆ ModularGroup.fd :=
  fun _ h ↦ h.1

theorem truncatedFd_mono {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) : truncatedFd T₁ ⊆ truncatedFd T₂ :=
  fun _ hτ ↦ ⟨hτ.1, le_trans hτ.2 h⟩

theorem truncatedFd_union_cuspTailFd (T : ℝ) :
    truncatedFd T ∪ cuspTailFd T = ModularGroup.fd := by
  ext τ
  simp only [Set.mem_union, truncatedFd, cuspTailFd, Set.mem_ofPred_eq]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    rcases le_or_gt τ.im T with hle | hgt
    · exact Or.inl ⟨h, hle⟩
    · exact Or.inr ⟨h, hgt⟩

theorem disjoint_truncatedFd_cuspTailFd (T : ℝ) :
    Disjoint (truncatedFd T) (cuspTailFd T) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ not_lt_of_ge h₁.2 h₂.2

theorem measurableSet_truncatedFd (T : ℝ) : MeasurableSet (truncatedFd T) := by
  have him : Measurable (fun τ : ℍ ↦ τ.im) :=
    (Complex.continuous_im.comp UpperHalfPlane.continuous_coe).measurable
  exact ModularGroup.isClosed_fd.measurableSet.inter (measurableSet_le him measurable_const)

theorem measurableSet_cuspTailFd (T : ℝ) : MeasurableSet (cuspTailFd T) := by
  have him : Measurable (fun τ : ℍ ↦ τ.im) :=
    (Complex.continuous_im.comp UpperHalfPlane.continuous_coe).measurable
  exact ModularGroup.isClosed_fd.measurableSet.inter (measurableSet_lt measurable_const him)

theorem volume_truncatedFd_lt_top (T : ℝ) :
    (volume : Measure ℍ) (truncatedFd T) < ⊤ :=
  lt_of_le_of_lt (measure_mono (truncatedFd_subset_fd T)) ModularGroup.volume_fd_lt_top

/-- Weight-`k` Petersson inner pairing integrated over the truncated fundamental domain
`truncatedFd T`. -/
@[expose]
def truncatedPeterssonPair (k : ℤ) (T : ℝ) (f g : ℍ → ℂ) : ℂ :=
  UpperHalfPlane.peterssonInner k (truncatedFd T) f g

@[simp]
theorem truncatedPeterssonPair_zero_left (k : ℤ) (T : ℝ) (g : ℍ → ℂ) :
    truncatedPeterssonPair k T 0 g = 0 :=
  UpperHalfPlane.peterssonInner_zero_left k (truncatedFd T) g

@[simp]
theorem truncatedPeterssonPair_zero_right (k : ℤ) (T : ℝ) (f : ℍ → ℂ) :
    truncatedPeterssonPair k T f 0 = 0 :=
  UpperHalfPlane.peterssonInner_zero_right k (truncatedFd T) f

@[simp]
theorem truncatedPeterssonPair_conj_symm (k : ℤ) (T : ℝ) (f g : ℍ → ℂ) :
    conj (truncatedPeterssonPair k T g f) = truncatedPeterssonPair k T f g :=
  UpperHalfPlane.peterssonInner_conj_symm k (truncatedFd T) f g

@[simp]
theorem truncatedPeterssonPair_smul_left (k : ℤ) (T : ℝ) (c : ℂ) (f g : ℍ → ℂ) :
    truncatedPeterssonPair k T (c • f) g = conj c * truncatedPeterssonPair k T f g :=
  UpperHalfPlane.peterssonInner_smul_left k (truncatedFd T) c f g

@[simp]
theorem truncatedPeterssonPair_smul_right (k : ℤ) (T : ℝ) (c : ℂ) (f g : ℍ → ℂ) :
    truncatedPeterssonPair k T f (c • g) = c * truncatedPeterssonPair k T f g :=
  UpperHalfPlane.peterssonInner_smul_right k (truncatedFd T) c f g

/-- Exact truncation-plus-tail decomposition on `ModularGroup.fd`:
`⟨f, g⟩_{𝒟_T} = ⟨f, g⟩_𝒟 - ⟨f, g⟩_{𝒟 \ 𝒟_T}` whenever `petersson k f g` is integrable on `fd`. -/
theorem truncatedPeterssonPair_eq_sub_tail {k : ℤ} {f g : ℍ → ℂ} (T : ℝ)
    (hint : IntegrableOn (UpperHalfPlane.petersson k f g) ModularGroup.fd (volume : Measure ℍ)) :
    truncatedPeterssonPair k T f g =
      UpperHalfPlane.peterssonInner k ModularGroup.fd f g -
        UpperHalfPlane.peterssonInner k (cuspTailFd T) f g := by
  have h1 : IntegrableOn (UpperHalfPlane.petersson k f g) (truncatedFd T) (volume : Measure ℍ) :=
    hint.mono_set (truncatedFd_subset_fd T)
  have h2 : IntegrableOn (UpperHalfPlane.petersson k f g) (cuspTailFd T) (volume : Measure ℍ) :=
    hint.mono_set (cuspTailFd_subset_fd T)
  have hunion :
      UpperHalfPlane.peterssonInner k ModularGroup.fd f g =
        truncatedPeterssonPair k T f g + UpperHalfPlane.peterssonInner k (cuspTailFd T) f g := by
    rw [truncatedPeterssonPair, UpperHalfPlane.peterssonInner_def,
      UpperHalfPlane.peterssonInner_def, UpperHalfPlane.peterssonInner_def,
      ← truncatedFd_union_cuspTailFd T,
      setIntegral_union (disjoint_truncatedFd_cuspTailFd T) (measurableSet_cuspTailFd T) h1 h2]
  linear_combination -hunion

/-- **Dominated Convergence of Truncated Petersson Pairings**: for any functions `f, g : ℍ → ℂ`
whose weight-`k` Petersson integrand is integrable on `ModularGroup.fd`,
`truncatedPeterssonPair k T f g → UpperHalfPlane.peterssonInner k ModularGroup.fd f g` as `T → ∞`.
-/
theorem tendsto_truncatedPeterssonPair_of_integrable {k : ℤ} {f g : ℍ → ℂ}
    (hint : IntegrableOn (UpperHalfPlane.petersson k f g) ModularGroup.fd (volume : Measure ℍ)) :
    Tendsto (fun T : ℝ ↦ truncatedPeterssonPair k T f g) atTop
      (𝓝 (UpperHalfPlane.peterssonInner k ModularGroup.fd f g)) := by
  have him : Measurable (fun τ : ℍ ↦ τ.im) :=
    (Complex.continuous_im.comp UpperHalfPlane.continuous_coe).measurable
  have hfun : (fun T : ℝ ↦ truncatedPeterssonPair k T f g) =
      fun T : ℝ ↦
        ∫ τ in ModularGroup.fd,
          Set.indicator {z : ℍ | z.im ≤ T} (UpperHalfPlane.petersson k f g) τ := by
    ext T
    rw [truncatedPeterssonPair, UpperHalfPlane.peterssonInner_def,
      MeasureTheory.setIntegral_indicator (measurableSet_le him measurable_const)]
    rfl
  rw [hfun, UpperHalfPlane.peterssonInner_def]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun τ : ℍ ↦ ‖UpperHalfPlane.petersson k f g τ‖) ?_ ?_ hint.norm ?_
  · exact Eventually.of_forall fun T ↦
      hint.aestronglyMeasurable.indicator (measurableSet_le him measurable_const)
  · refine Eventually.of_forall fun T ↦ ae_of_all _ fun τ ↦ ?_
    by_cases hτ : τ ∈ {z : ℍ | z.im ≤ T}
    · simp [Set.indicator_of_mem hτ]
    · simp [Set.indicator_of_notMem hτ]
  · refine ae_of_all _ fun τ ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop τ.im] with T hT
    exact (Set.indicator_of_mem (show τ ∈ {z : ℍ | z.im ≤ T} from hT) _).symm

/-- Regularized height-`T` truncated Petersson pairing after subtracting a cusp-growth
counterterm `counterterm T`: `⟨f, g⟩_{𝒟_T} - counterterm T`. -/
@[expose]
def regPeterssonTrunc (k : ℤ) (f g : ℍ → ℂ) (counterterm : ℝ → ℂ) (T : ℝ) : ℂ :=
  truncatedPeterssonPair k T f g - counterterm T

/-- Convergence predicate for the **regularized Petersson pairing**: `HasRegPeterssonPair k f g
counterterm val` asserts that `truncatedPeterssonPair k T f g - counterterm T → val` as `T → ∞`. -/
@[expose]
def HasRegPeterssonPair (k : ℤ) (f g : ℍ → ℂ) (counterterm : ℝ → ℂ) (val : ℂ) : Prop :=
  Tendsto (regPeterssonTrunc k f g counterterm) atTop (𝓝 val)

/-- The **regularized Petersson pairing** `⟨f, g⟩^{reg}` defined via constant-term extraction as
the `T → ∞` limit of `regPeterssonTrunc k f g counterterm T`. -/
@[expose]
def regPeterssonPair (k : ℤ) (f g : ℍ → ℂ) (counterterm : ℝ → ℂ) : ℂ :=
  limUnder atTop (regPeterssonTrunc k f g counterterm)

theorem hasRegPeterssonPair_iff (k : ℤ) (f g : ℍ → ℂ) (counterterm : ℝ → ℂ) (val : ℂ) :
    HasRegPeterssonPair k f g counterterm val ↔
      Tendsto (regPeterssonTrunc k f g counterterm) atTop (𝓝 val) :=
  Iff.rfl

@[simp]
theorem regPeterssonTrunc_zero (k : ℤ) (f g : ℍ → ℂ) (T : ℝ) :
    regPeterssonTrunc k f g 0 T = truncatedPeterssonPair k T f g := by
  simp [regPeterssonTrunc]

theorem hasRegPeterssonPair_zero_iff (k : ℤ) (f g : ℍ → ℂ) (val : ℂ) :
    HasRegPeterssonPair k f g 0 val ↔
      Tendsto (fun T : ℝ ↦ truncatedPeterssonPair k T f g) atTop (𝓝 val) := by
  have hfun : regPeterssonTrunc k f g 0 = fun T : ℝ ↦ truncatedPeterssonPair k T f g := by
    ext T
    exact regPeterssonTrunc_zero k f g T
  rw [HasRegPeterssonPair, hfun]

/-- Uniqueness of the regularized Petersson pairing limit. -/
theorem hasRegPeterssonPair_unique {k : ℤ} {f g : ℍ → ℂ} {counterterm : ℝ → ℂ} {v₁ v₂ : ℂ}
    (h₁ : HasRegPeterssonPair k f g counterterm v₁)
    (h₂ : HasRegPeterssonPair k f g counterterm v₂) :
    v₁ = v₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Evaluation of `regPeterssonPair` from a convergence witness `HasRegPeterssonPair`. -/
theorem regPeterssonPair_eq_of_hasRegPeterssonPair {k : ℤ} {f g : ℍ → ℂ} {counterterm : ℝ → ℂ}
    {val : ℂ} (h : HasRegPeterssonPair k f g counterterm val) :
    regPeterssonPair k f g counterterm = val :=
  h.limUnder_eq

/-- **Compatibility with Classical Petersson Pairing (Left Cusp Form)**: for `f ∈ S_k(Γ)` and
`g ∈ M_k(Γ)` on an arithmetic subgroup `Γ`, the zero-counterterm regularized pairing converges to
and equals `UpperHalfPlane.peterssonInner k ModularGroup.fd f g`. -/
theorem hasRegPeterssonPair_of_cuspForm_left {F F' : Type*} [FunLike F ℍ ℂ] [FunLike F' ℍ ℂ]
    (k : ℤ) (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    [CuspFormClass F Γ k] [ModularFormClass F' Γ k] (f : F) (g : F') :
    HasRegPeterssonPair k (⇑f) (⇑g) 0 (UpperHalfPlane.peterssonInner k ModularGroup.fd (⇑f) (⇑g)) ∧
      regPeterssonPair k (⇑f) (⇑g) 0 =
        UpperHalfPlane.peterssonInner k ModularGroup.fd (⇑f) (⇑g) := by
  have ht : HasRegPeterssonPair k (⇑f) (⇑g) 0
      (UpperHalfPlane.peterssonInner k ModularGroup.fd (⇑f) (⇑g)) :=
    (hasRegPeterssonPair_zero_iff k (⇑f) (⇑g) _).mpr <|
      tendsto_truncatedPeterssonPair_of_integrable
        (UpperHalfPlane.integrableOn_petersson_fd_left k Γ f g)
  exact ⟨ht, regPeterssonPair_eq_of_hasRegPeterssonPair ht⟩

/-- **Compatibility with Classical Petersson Pairing (Right Cusp Form)**: for `f ∈ M_k(Γ)` and
`g ∈ S_k(Γ)` on an arithmetic subgroup `Γ`, the zero-counterterm regularized pairing converges to
and equals `UpperHalfPlane.peterssonInner k ModularGroup.fd f g`. -/
theorem hasRegPeterssonPair_of_cuspForm_right {F F' : Type*} [FunLike F ℍ ℂ] [FunLike F' ℍ ℂ]
    (k : ℤ) (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    [ModularFormClass F Γ k] [CuspFormClass F' Γ k] (f : F) (g : F') :
    HasRegPeterssonPair k (⇑f) (⇑g) 0 (UpperHalfPlane.peterssonInner k ModularGroup.fd (⇑f) (⇑g)) ∧
      regPeterssonPair k (⇑f) (⇑g) 0 =
        UpperHalfPlane.peterssonInner k ModularGroup.fd (⇑f) (⇑g) := by
  have ht : HasRegPeterssonPair k (⇑f) (⇑g) 0
      (UpperHalfPlane.peterssonInner k ModularGroup.fd (⇑f) (⇑g)) :=
    (hasRegPeterssonPair_zero_iff k (⇑f) (⇑g) _).mpr <|
      tendsto_truncatedPeterssonPair_of_integrable
        (UpperHalfPlane.integrableOn_petersson_fd_right k Γ f g)
  exact ⟨ht, regPeterssonPair_eq_of_hasRegPeterssonPair ht⟩

/-- Additivity of `HasRegPeterssonPair` in the second argument. -/
theorem hasRegPeterssonPair_add_right {k : ℤ} {f g₁ g₂ : ℍ → ℂ} {c₁ c₂ : ℝ → ℂ} {v₁ v₂ : ℂ}
    (hint₁ : ∀ T : ℝ,
      IntegrableOn (UpperHalfPlane.petersson k f g₁) (truncatedFd T) (volume : Measure ℍ))
    (hint₂ : ∀ T : ℝ,
      IntegrableOn (UpperHalfPlane.petersson k f g₂) (truncatedFd T) (volume : Measure ℍ))
    (h₁ : HasRegPeterssonPair k f g₁ c₁ v₁) (h₂ : HasRegPeterssonPair k f g₂ c₂ v₂) :
    HasRegPeterssonPair k f (g₁ + g₂) (c₁ + c₂) (v₁ + v₂) := by
  have hfun : regPeterssonTrunc k f (g₁ + g₂) (c₁ + c₂) =
      fun T : ℝ ↦ regPeterssonTrunc k f g₁ c₁ T + regPeterssonTrunc k f g₂ c₂ T := by
    ext T
    simp only [regPeterssonTrunc, truncatedPeterssonPair, Pi.add_apply,
      UpperHalfPlane.peterssonInner_add_right k (truncatedFd T) f g₁ g₂ (hint₁ T) (hint₂ T)]
    ring
  rw [HasRegPeterssonPair, hfun]
  exact h₁.add h₂

/-- Conjugate-scalar homogeneity of `HasRegPeterssonPair` in the left argument. -/
theorem hasRegPeterssonPair_smul_left {k : ℤ} (a : ℂ) {f g : ℍ → ℂ} {c : ℝ → ℂ} {v : ℂ}
    (h : HasRegPeterssonPair k f g c v) :
    HasRegPeterssonPair k (a • f) g (conj a • c) (conj a * v) := by
  have hfun : regPeterssonTrunc k (a • f) g (conj a • c) =
      fun T : ℝ ↦ conj a * regPeterssonTrunc k f g c T := by
    ext T
    simp only [regPeterssonTrunc, truncatedPeterssonPair_smul_left, Pi.smul_apply, smul_eq_mul]
    ring
  rw [HasRegPeterssonPair, hfun]
  exact h.const_mul (conj a)

/-- Scalar homogeneity of `HasRegPeterssonPair` in the right argument. -/
theorem hasRegPeterssonPair_smul_right {k : ℤ} (a : ℂ) {f g : ℍ → ℂ} {c : ℝ → ℂ} {v : ℂ}
    (h : HasRegPeterssonPair k f g c v) :
    HasRegPeterssonPair k f (a • g) (a • c) (a * v) := by
  have hfun : regPeterssonTrunc k f (a • g) (a • c) =
      fun T : ℝ ↦ a * regPeterssonTrunc k f g c T := by
    ext T
    simp only [regPeterssonTrunc, truncatedPeterssonPair_smul_right, Pi.smul_apply, smul_eq_mul]
    ring
  rw [HasRegPeterssonPair, hfun]
  exact h.const_mul a

/-- Hermitian symmetry of `HasRegPeterssonPair`. -/
theorem hasRegPeterssonPair_conj_symm {k : ℤ} {f g : ℍ → ℂ} {c : ℝ → ℂ} {v : ℂ}
    (h : HasRegPeterssonPair k g f c v) :
    HasRegPeterssonPair k f g (fun T ↦ conj (c T)) (conj v) := by
  have hfun : regPeterssonTrunc k f g (fun T ↦ conj (c T)) =
      fun T : ℝ ↦ conj (regPeterssonTrunc k g f c T) := by
    ext T
    simp only [regPeterssonTrunc, map_sub, truncatedPeterssonPair_conj_symm]
  rw [HasRegPeterssonPair, hfun]
  exact (Complex.continuous_conj.tendsto v).comp h

end RegularizedPetersson

/-! ### Section 3: Principal-Part Fourier Pairing and Bruinier–Funke Stokes Identity -/

section PrincipalPartPairing

/-- Finite principal-part bilinear Fourier pairing `{g, f} = ∑_{m ∈ S} c⁺(m) b(m)` between the
principal-part coefficients `c⁺(m)` (at polar exponent `-m`) of `f⁺` and the Fourier coefficients
`b(m)` of `g`. -/
@[expose]
def principalPartPairing (S : Finset ℕ) (cPlus b : ℕ → ℂ) : ℂ :=
  ∑ m ∈ S, cPlus m * b m

theorem principalPartPairing_eq_sum (S : Finset ℕ) (cPlus b : ℕ → ℂ) :
    principalPartPairing S cPlus b = ∑ m ∈ S, cPlus m * b m :=
  rfl

@[simp]
theorem principalPartPairing_empty (cPlus b : ℕ → ℂ) :
    principalPartPairing ∅ cPlus b = 0 := by
  simp [principalPartPairing]

theorem principalPartPairing_add_left (S : Finset ℕ) (c₁ c₂ b : ℕ → ℂ) :
    principalPartPairing S (c₁ + c₂) b =
      principalPartPairing S c₁ b + principalPartPairing S c₂ b := by
  simp only [principalPartPairing, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem principalPartPairing_add_right (S : Finset ℕ) (cPlus b₁ b₂ : ℕ → ℂ) :
    principalPartPairing S cPlus (b₁ + b₂) =
      principalPartPairing S cPlus b₁ + principalPartPairing S cPlus b₂ := by
  simp only [principalPartPairing, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem principalPartPairing_smul_left (S : Finset ℕ) (a : ℂ) (cPlus b : ℕ → ℂ) :
    principalPartPairing S (a • cPlus) b = a * principalPartPairing S cPlus b := by
  simp only [principalPartPairing, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem principalPartPairing_smul_right (S : Finset ℕ) (a : ℂ) (cPlus b : ℕ → ℂ) :
    principalPartPairing S cPlus (a • b) = a * principalPartPairing S cPlus b := by
  simp only [principalPartPairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Finite polar Laurent polynomial `P(z) = ∑_{m ∈ S} c⁺(m) exp(-2π i m z)` representing the
principal part of the holomorphic part `f⁺` of a harmonic weak Maass form. -/
@[expose]
def principalPartPoly (S : Finset ℕ) (cPlus : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ m ∈ S, cPlus m * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * z))

/-- Finite non-negative Fourier polynomial `H(z) = ∑_{n ∈ M} b(n) exp(2π i n z)` representing a
holomorphic or Eisenstein `q`-series truncation. -/
@[expose]
def holFourierPoly (M : Finset ℕ) (b : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ n ∈ M, b n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * z)

theorem principalPartPoly_apply (S : Finset ℕ) (cPlus : ℕ → ℂ) (z : ℂ) :
    principalPartPoly S cPlus z =
      ∑ m ∈ S, cPlus m * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * z)) :=
  rfl

theorem holFourierPoly_apply (M : Finset ℕ) (b : ℕ → ℂ) (z : ℂ) :
    holFourierPoly M b z =
      ∑ n ∈ M, b n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * z) :=
  rfl

@[simp]
theorem principalPartPoly_empty (cPlus : ℕ → ℂ) (z : ℂ) :
    principalPartPoly ∅ cPlus z = 0 := by
  simp [principalPartPoly]

@[simp]
theorem holFourierPoly_empty (b : ℕ → ℂ) (z : ℂ) :
    holFourierPoly ∅ b z = 0 := by
  simp [holFourierPoly]

/-- **Exact Height-Independent Constant-Term Fourier Orthogonality**:
for any finite supports `S ⊆ M` and EVERY height `y : ℝ`, the `0`-th horizontal Fourier mode on
`[0, 1]` of `principalPartPoly S cPlus * holFourierPoly M b` equals `principalPartPairing S cPlus b`
identically, independent of `y`. -/
theorem horizontalFourierCoeff_principalPartPoly_mul_holFourierPoly
    {S M : Finset ℕ} (hSM : S ⊆ M) (cPlus b : ℕ → ℂ) (y : ℝ) :
    horizontalFourierCoeff (fun z : ℂ ↦ principalPartPoly S cPlus z * holFourierPoly M b z) 0 y =
      principalPartPairing S cPlus b := by
  rw [horizontalFourierCoeff_zero_def]
  have hprod :
      (fun x : ℝ ↦
          principalPartPoly S cPlus ((x : ℂ) + (y : ℂ) * Complex.I) *
            holFourierPoly M b ((x : ℂ) + (y : ℂ) * Complex.I)) =
        fun x : ℝ ↦
          ∑ m ∈ S, ∑ n ∈ M,
            (cPlus m * b n *
                Complex.exp (2 * (Real.pi : ℂ) * (((m : ℂ) - (n : ℂ)) * (y : ℂ)))) *
              (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ)) *
                Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)))) := by
    funext x
    unfold principalPartPoly holFourierPoly
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    have hexp :
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
              ((x : ℂ) + (y : ℂ) * Complex.I))) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
              ((x : ℂ) + (y : ℂ) * Complex.I)) =
          Complex.exp (2 * (Real.pi : ℂ) * (((m : ℂ) - (n : ℂ)) * (y : ℂ))) *
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ)) *
              Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)))) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(2 * (Real.pi : ℂ) * ((m : ℂ) - (n : ℂ)) * (y : ℂ)) * hI2
    calc (cPlus m * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
              ((x : ℂ) + (y : ℂ) * Complex.I)))) *
            (b n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
              ((x : ℂ) + (y : ℂ) * Complex.I)))
        = (cPlus m * b n) *
            (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
                ((x : ℂ) + (y : ℂ) * Complex.I))) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
                ((x : ℂ) + (y : ℂ) * Complex.I))) := by ring
      _ = (cPlus m * b n) *
            (Complex.exp (2 * (Real.pi : ℂ) * (((m : ℂ) - (n : ℂ)) * (y : ℂ))) *
              (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ)) *
                Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ))))) := by
            rw [hexp]
      _ = _ := by ring
  rw [hprod, intervalIntegral.integral_finsetSum]
  · unfold principalPartPairing
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [intervalIntegral.integral_finsetSum]
    · have hinner : ∀ n ∈ M,
          (∫ x in (0 : ℝ)..1,
              (cPlus m * b n *
                  Complex.exp (2 * (Real.pi : ℂ) * (((m : ℂ) - (n : ℂ)) * (y : ℂ)))) *
                (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ)) *
                  Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ))))) =
            if n = m then cPlus m * b m else 0 := fun n _ ↦ by
        rw [intervalIntegral.integral_const_mul, integral_cexp_two_pi_I_mul_sub n m]
        by_cases hnm : n = m
        · subst hnm
          simp
        · simp [hnm]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' M m]
      simp [hSM hm]
    · intro n _
      exact (Continuous.intervalIntegrable (by fun_prop) 0 1)
  · intro m _
    exact (Continuous.intervalIntegrable (by fun_prop) 0 1)

/-- **Bruinier–Funke / Bruinier–Yang Stokes Regularized Pairing Identity**:
for a weight-`k` harmonic weak Maass form `f = f⁺ + f⁻` with cuspidal shadow
`g_xi : CuspForm 𝒮ℒ (2 - k)` and a holomorphic modular form `h : ModularForm 𝒮ℒ (2 - k)`,
whenever the truncated Stokes boundary formula equates `⟨h, ξ_k(f)⟩_{𝒟_T}` with the horizontal
constant term of `principalPartPoly S cPlus * holFourierPoly M b` plus a vanishing boundary tail
`err T → 0`, the shadow `g_xi` is determined by `f⁻` and the full Petersson pairing `⟨h, g_xi⟩_𝒟`
equals `principalPartPairing S cPlus b`. -/
theorem bruinierFunke_stokes_pairing_identity {k : ℤ} {f fPlus fMinus : ℍ → ℂ}
    {g_xi : CuspForm ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) (2 - k)}
    {h : ModularForm ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) (2 - k)}
    (hsplit : HasHarmonicMaassSplitting ⊤ k f fPlus fMinus)
    (hxi : HasCuspXiImage ⊤ k f g_xi)
    {S M : Finset ℕ} (hSM : S ⊆ M) (cPlus b : ℕ → ℂ) (err : ℝ → ℂ)
    (herr : Tendsto err atTop (𝓝 0))
    (hstokes : ∀ᶠ T : ℝ in atTop,
      truncatedPeterssonPair (2 - k) T (⇑h) (ModularForm.xiOperator k f) =
        horizontalFourierCoeff
          (fun z : ℂ ↦ principalPartPoly S cPlus z * holFourierPoly M b z) 0 T + err T) :
    HasCuspXiImage ⊤ k fMinus g_xi ∧
      UpperHalfPlane.peterssonInner (2 - k) ModularGroup.fd (⇑h) (⇑g_xi) =
        principalPartPairing S cPlus b := by
  have hxi_minus : HasCuspXiImage ⊤ k fMinus g_xi := fun τ ↦
    (xiOperator_eq_nonHolomorphicPart hsplit τ).symm.trans (hxi τ)
  have hxi_eq : ModularForm.xiOperator k f = (⇑g_xi : ℍ → ℂ) := funext hxi
  have hpet := (hasRegPeterssonPair_of_cuspForm_right (2 - k)
    ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) h g_xi).1
  have hlhs : Tendsto (fun T : ℝ ↦ truncatedPeterssonPair (2 - k) T (⇑h) (⇑g_xi)) atTop
      (𝓝 (UpperHalfPlane.peterssonInner (2 - k) ModularGroup.fd (⇑h) (⇑g_xi))) :=
    (hasRegPeterssonPair_zero_iff (2 - k) (⇑h) (⇑g_xi) _).mp hpet
  have hrhs : Tendsto (fun T : ℝ ↦ truncatedPeterssonPair (2 - k) T (⇑h) (⇑g_xi)) atTop
      (𝓝 (principalPartPairing S cPlus b)) := by
    have hconst : Tendsto (fun T : ℝ ↦ principalPartPairing S cPlus b + err T) atTop
        (𝓝 (principalPartPairing S cPlus b)) := by
      simpa using tendsto_const_nhds.add herr
    refine hconst.congr' ?_
    filter_upwards [hstokes] with T hT
    rw [← hxi_eq, hT, horizontalFourierCoeff_principalPartPoly_mul_holFourierPoly hSM cPlus b T]
  exact ⟨hxi_minus, tendsto_nhds_unique hlhs hrhs⟩

/-- **Weakly Holomorphic Obstruction Vanishing (Borcherds' Obstruction Theorem)**:
under the hypotheses of `bruinierFunke_stokes_pairing_identity`, if `f` is holomorphic (`f⁻ = 0`),
then `g_xi = 0` and the principal-part Fourier pairing `principalPartPairing S cPlus b` vanishes
identically. -/
theorem bruinierFunke_pairing_vanishes_of_holomorphic {k : ℤ} {f fPlus : ℍ → ℂ}
    {g_xi : CuspForm ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) (2 - k)}
    {h : ModularForm ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) (2 - k)}
    (hsplit : HasHarmonicMaassSplitting ⊤ k f fPlus 0)
    (hxi : HasCuspXiImage ⊤ k f g_xi)
    {S M : Finset ℕ} (hSM : S ⊆ M) (cPlus b : ℕ → ℂ) (err : ℝ → ℂ)
    (herr : Tendsto err atTop (𝓝 0))
    (hstokes : ∀ᶠ T : ℝ in atTop,
      truncatedPeterssonPair (2 - k) T (⇑h) (ModularForm.xiOperator k f) =
        horizontalFourierCoeff
          (fun z : ℂ ↦ principalPartPoly S cPlus z * holFourierPoly M b z) 0 T + err T) :
    g_xi = 0 ∧ principalPartPairing S cPlus b = 0 := by
  have hg0 : g_xi = 0 :=
    hasCuspXiImage_unique hxi (xiOperator_eq_zero_of_holomorphic_splitting hsplit)
  have hid := (bruinierFunke_stokes_pairing_identity hsplit hxi hSM cPlus b err herr hstokes).2
  rw [hg0] at hid
  simp only [FunLike.coe_zero, UpperHalfPlane.peterssonInner_zero_right] at hid
  exact ⟨hg0, hid.symm⟩

end PrincipalPartPairing

/-! ### Section 4: Closed Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete witness 1: Ramanujan's completed weight-`2` harmonic weak Maass form `E₂*` admits a
genuine non-holomorphic splitting with `ξ_2(E₂*) = 3 / π ≠ 0`, and height-independent horizontal
constant-term extraction on `S = {0, 1, 2}` recovers `c⁺(0) b(0) + c⁺(1) b(1) + c⁺(2) b(2)` for
every `y : ℝ`. -/
private example :
    HasHarmonicMaassSplitting ⊤ 2 ModularForm.E2Star EisensteinSeries.E2
        (fun τ : ℍ ↦ -(3 / (Real.pi : ℂ)) * ((τ.im : ℂ))⁻¹) ∧
      ModularForm.xiOperator 2 ModularForm.E2Star UpperHalfPlane.I = 3 / (Real.pi : ℂ) ∧
      ∀ (cPlus b : ℕ → ℂ) (y : ℝ),
        horizontalFourierCoeff
          (fun z : ℂ ↦ principalPartPoly {0, 1, 2} cPlus z * holFourierPoly {0, 1, 2} b z) 0 y =
          cPlus 0 * b 0 + cPlus 1 * b 1 + cPlus 2 * b 2 := by
  refine ⟨hasHarmonicMaassSplitting_E2Star.1, xiOperator_E2Star_eq UpperHalfPlane.I, ?_⟩
  intro cPlus b y
  rw [horizontalFourierCoeff_principalPartPoly_mul_holFourierPoly Finset.Subset.rfl cPlus b y,
    principalPartPairing]
  simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
  ring

/-- Concrete witness 2: on `SL(2, ℤ)` with the weight-`12` cusp form `CuspForm.discriminant` (`Δ`),
the zero-counterterm regularized Petersson pairing converges to and equals
`UpperHalfPlane.peterssonInner 12 ModularGroup.fd Δ Δ` with non-negative real part. -/
private example :
    HasRegPeterssonPair 12 (⇑CuspForm.discriminant) (⇑CuspForm.discriminant) 0
        (UpperHalfPlane.peterssonInner 12 ModularGroup.fd
          (⇑CuspForm.discriminant) (⇑CuspForm.discriminant)) ∧
      0 ≤ (regPeterssonPair 12 (⇑CuspForm.discriminant) (⇑CuspForm.discriminant) 0).re := by
  have h := hasRegPeterssonPair_of_cuspForm_left 12 𝒮ℒ CuspForm.discriminant CuspForm.discriminant
  refine ⟨h.1, ?_⟩
  rw [h.2]
  exact UpperHalfPlane.peterssonInner_self_re_nonneg 12 ModularGroup.fd (⇑CuspForm.discriminant)

end ConcreteWitnesses

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.RegularizedThetaPair
