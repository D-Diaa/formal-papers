/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.AdelicFourier
public import PaperLib.NumberTheory.AdelicTheta.ModulatedHardySobolev
public import PaperLib.NumberTheory.AdelicTheta.UnramifiedCharacter
public import PaperLib.NumberTheory.AdelicTheta.ThetaEstimates
public import PaperLib.NumberTheory.AdelicTheta.WeilUnfolding

import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Character-Homogeneous (`ω`-Homogeneous) Global Adelic Theta Functions: Foundations

For a number field `K`, a global adelic Schwartz–Bruhat function `f : AdelicSchwartz K`, a
continuous unitary character `ω : NormOneChar K` of the compact norm-one idele class group
`C_K¹ = IdeleClassGroup.normOne K`, and a Haar measure `μ₁` on `C_K¹`, this module establishes
under standard Lean axioms:

1. **Scoped Borel and second-countability instances** on `IdeleGroup (𝓞 K) K`,
   `IdeleNormOne K`, `IdeleClassGroup (𝓞 K) K`, and `IdeleClassGroup.normOne K`.
2. **Character orthogonality and unitary extensions**: `normOneCharDelta`, compact Haar
   orthogonality `integral_normOneChar_eq`, and canonical extension `normOneCharExtendToUnitary`
   from `C_K¹` to `C_K`.
3. **Definition, homogeneity, and Weil unfolding of `adelicThetaChar`**:
   `adelicThetaChar μ₁ ω f c = ∫ h : C_K¹, adelicTheta f (h * c) * ω(h) ∂μ₁`,
   left `ω`-homogeneity `adelicThetaChar_mul_left_inv`, right action equivariance
   `adelicThetaChar_mulAction`, and unfolding `adelicThetaChar_eq_integral_ideleNormOne`.
4. **Global functional equation** (`adelicThetaChar_functional_eq`):
   `Φ_{K,ω}(f)(c) - (‖c‖⁻¹ · μ₁(C_K¹) · f̂(0) - μ₁(C_K¹) · f(0)) · δ_ω`
   `= ‖c‖⁻¹ · Φ_{K,ω⁻¹}(f̂)(c⁻¹)`.

## Main declarations

* `NumberField.AdelicTheta.Global.normOneCharDelta` and
  `NumberField.AdelicTheta.Global.integral_normOneChar_eq`: character orthogonality on `C_K¹`.
* `NumberField.AdelicTheta.Global.ideleClassNormOneProj` and
  `NumberField.AdelicTheta.Global.normOneCharExtendToUnitary`: canonical projection `C_K →ₜ* C_K¹`
  and unitary character extension `C_K →ₜ* Circle`.
* `NumberField.AdelicTheta.Global.adelicThetaChar` and
  `NumberField.AdelicTheta.Global.adelicThetaCharLM`: the `ω`-homogeneous global adelic theta map.
* `NumberField.AdelicTheta.Global.adelicThetaChar_mul_left_inv`,
  `NumberField.AdelicTheta.Global.adelicThetaChar_eq_integral_ideleNormOne`, and
  `NumberField.AdelicTheta.Global.adelicThetaChar_functional_eq`: `ω`-homogeneity, Weil unfolding
  over `IdeleNormOne K`, and global functional equation.

## Source correspondence

* Textbook references: J. T. Tate, *Fourier analysis in number fields, and Hecke's zeta-functions*
  (1950); A. Weil, *Basic Number Theory* (Springer, 1974), Ch. VII §§5–6.
* Blueprint labels: `def:character-theta:borel`, `prop:character-theta:orthogonality-extension`,
  `def:character-theta:def`, `thm:character-theta:homog-unfold`,
  `thm:character-theta:functional-eq`.
-/

public section
noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory Measure Module NumberField
  NumberField.InfinitePlace NumberField.mixedEmbedding Set TauCeti.GlobalNumberFields
  TauCeti.NumberField.mixedEmbedding Topology
open scoped ENNReal NNReal Real SchwartzMap nonZeroDivisors NumberField.AdeleRing
  NumberField.AdelicTheta.Global

namespace NumberField.AdelicTheta.Global

/-! ### 1. Borel Measurable Spaces on `IdeleGroup`, `IdeleClassGroup`, and `normOne` -/

section BorelInstances

variable (K : Type*) [Field K] [NumberField K]

/-- The Borel measurable space on `IdeleGroup (𝓞 K) K`. -/
scoped instance instMeasurableSpaceIdeleGroup : MeasurableSpace (IdeleGroup (𝓞 K) K) :=
  borel (IdeleGroup (𝓞 K) K)

/-- `IdeleGroup (𝓞 K) K` is a Borel space with respect to its scoped measurable space. -/
scoped instance instBorelSpaceIdeleGroup : BorelSpace (IdeleGroup (𝓞 K) K) := ⟨rfl⟩

/-- The Borel measurable space on `IdeleNormOne K`. -/
scoped instance instMeasurableSpaceIdeleNormOne : MeasurableSpace (IdeleNormOne K) :=
  borel (IdeleNormOne K)

/-- `IdeleNormOne K` is a Borel space with respect to its scoped measurable space. -/
scoped instance instBorelSpaceIdeleNormOne : BorelSpace (IdeleNormOne K) := ⟨rfl⟩

/-- The Borel measurable space on `IdeleClassGroup (𝓞 K) K`. -/
scoped instance instMeasurableSpaceIdeleClassGroup :
    MeasurableSpace (IdeleClassGroup (𝓞 K) K) :=
  borel (IdeleClassGroup (𝓞 K) K)

/-- `IdeleClassGroup (𝓞 K) K` is a Borel space with respect to its scoped measurable space. -/
scoped instance instBorelSpaceIdeleClassGroup : BorelSpace (IdeleClassGroup (𝓞 K) K) := ⟨rfl⟩

/-- The Borel measurable space on the compact norm-one idele class group
`IdeleClassGroup.normOne K`. -/
scoped instance instMeasurableSpaceIdeleClassNormOne :
    MeasurableSpace (IdeleClassGroup.normOne K) :=
  borel (IdeleClassGroup.normOne K)

/-- `IdeleClassGroup.normOne K` is a Borel space with respect to its scoped measurable space. -/
scoped instance instBorelSpaceIdeleClassNormOne :
    BorelSpace (IdeleClassGroup.normOne K) := ⟨rfl⟩

/-- The norm-one idele group `IdeleNormOne K` is second countable, as a subspace of the
second-countable idele group. -/
scoped instance instSecondCountableTopologyIdeleNormOne :
    SecondCountableTopology (IdeleNormOne K) :=
  let _ : SecondCountableTopology (IdeleGroup (𝓞 K) K) :=
    instSecondCountableTopologyIdeleGroup K
  Topology.IsInducing.subtypeVal.secondCountableTopology

/-- The compact norm-one idele class group `IdeleClassGroup.normOne K` is second countable. -/
scoped instance instSecondCountableTopologyIdeleClassNormOne :
    SecondCountableTopology (IdeleClassGroup.normOne K) :=
  let _ : SecondCountableTopology (IdeleClassGroup (𝓞 K) K) :=
    instSecondCountableTopologyIdeleClassGroup K
  Topology.IsInducing.subtypeVal.secondCountableTopology

end BorelInstances

/-! ### 2. Character Orthogonality on `IdeleClassGroup.normOne K` and Character Extension -/

section CharacterOrthogonality

variable {K : Type*} [Field K] [NumberField K]

/-- The Kronecker delta `δ_ω` for a continuous unitary character `ω : NormOneChar K`:
`1` if `ω = 1` and `0` if `ω ≠ 1`. -/
def normOneCharDelta (ω : NormOneChar K) : ℂ :=
  @ite ℂ (ω = 1) (Classical.propDecidable _) 1 0

/-- Definitional expansion of `normOneCharDelta`. -/
theorem normOneCharDelta_def (ω : NormOneChar K) :
    normOneCharDelta ω = @ite ℂ (ω = 1) (Classical.propDecidable _) 1 0 := by
  rw [normOneCharDelta]

/-- `normOneCharDelta` evaluates to `1` on the trivial character. -/
@[simp]
theorem normOneCharDelta_one : normOneCharDelta (1 : NormOneChar K) = 1 := by
  simp [normOneCharDelta]

/-- `normOneCharDelta` vanishes on nontrivial characters. -/
theorem normOneCharDelta_of_ne_one {ω : NormOneChar K} (hω : ω ≠ 1) :
    normOneCharDelta ω = 0 := by
  simp [normOneCharDelta, hω]

/-- **Character orthogonality on the compact group `IdeleClassGroup.normOne K`**:
for any Haar measure `μ₁` on `IdeleClassGroup.normOne K`,
`∫ h, (ω h : ℂ) ∂μ₁ = (μ₁ univ).toReal * normOneCharDelta ω`. -/
theorem integral_normOneChar_eq (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) :
    ∫ h : IdeleClassGroup.normOne K, (ω h : ℂ) ∂μ₁ =
      ((μ₁ Set.univ).toReal : ℂ) * normOneCharDelta ω := by
  classical
  by_cases hω : ω = 1
  · subst hω
    have h1 : ∀ h : IdeleClassGroup.normOne K, ((1 : NormOneChar K) h : ℂ) = 1 := fun _ ↦ rfl
    simp only [h1, normOneCharDelta_one, mul_one]
    rw [integral_const, Measure.real_def, Complex.real_smul, mul_one]
  · rw [normOneCharDelta_of_ne_one hω, mul_zero]
    have hex : ∃ h₀ : IdeleClassGroup.normOne K, (ω h₀ : ℂ) ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hω
      ext h
      exact hall h
    obtain ⟨h₀, hh₀⟩ := hex
    set I : ℂ := ∫ h : IdeleClassGroup.normOne K, (ω h : ℂ) ∂μ₁
    have hshift : (ω h₀ : ℂ) * I = I := by
      dsimp only [I]
      rw [← integral_const_mul]
      have hfun : (fun h : IdeleClassGroup.normOne K ↦ (ω h₀ : ℂ) * (ω h : ℂ)) =
          fun h ↦ (ω (h₀ * h) : ℂ) := by
        ext h
        rw [map_mul, Circle.coe_mul]
      rw [hfun]
      exact integral_mul_left_eq_self (fun h ↦ (ω h : ℂ)) h₀
    exact (mul_eq_zero.mp (show ((ω h₀ : ℂ) - 1) * I = 0 by
      linear_combination hshift)).resolve_left (sub_ne_zero.mpr hh₀)

private lemma ideleClassModulated_ker_mem_normOne (c : IdeleClassGroup (𝓞 K) K) :
    ((ideleClassModulated K).kerProdEquiv c).1.1 ∈ IdeleClassGroup.normOne K := by
  rw [← ideleClassModulated_normOneSubgroup K]
  exact ((ideleClassModulated K).kerProdEquiv c).1.2

variable (K) in
/-- The continuous projection `IdeleClassGroup (𝓞 K) K →ₜ* IdeleClassGroup.normOne K`
splitting off the canonical radial section `radialIdeleClassSection K`. -/
def ideleClassNormOneProj :
    IdeleClassGroup (𝓞 K) K →ₜ* IdeleClassGroup.normOne K where
  toFun c := ⟨((ideleClassModulated K).kerProdEquiv c).1.1,
    ideleClassModulated_ker_mem_normOne c⟩
  map_one' := Subtype.ext (by simp)
  map_mul' c₁ c₂ := Subtype.ext (by simp)
  continuous_toFun :=
    (continuous_subtype_val.comp
      (continuous_fst.comp (ideleClassModulated K).kerProdEquiv.continuous)).subtype_mk _

/-- Coercion of `ideleClassNormOneProj K c` to `IdeleClassGroup (𝓞 K) K`. -/
@[simp]
theorem coe_ideleClassNormOneProj (c : IdeleClassGroup (𝓞 K) K) :
    (ideleClassNormOneProj K c : IdeleClassGroup (𝓞 K) K) =
      ((ideleClassModulated K).kerProdEquiv c).1.1 := by
  rw [ideleClassNormOneProj]
  rfl

/-- Canonical extension of a character `ω : NormOneChar K` to a continuous unitary character of
`IdeleClassGroup (𝓞 K) K` trivial on `radialIdeleClassSection K`. -/
def normOneCharExtendToUnitary (ω : NormOneChar K) : UnitaryIdeleClassChar K :=
  ω.comp (ideleClassNormOneProj K)

/-- Pointwise evaluation of `normOneCharExtendToUnitary ω` via `ideleClassNormOneProj K`. -/
theorem normOneCharExtendToUnitary_def (ω : NormOneChar K) (c : IdeleClassGroup (𝓞 K) K) :
    normOneCharExtendToUnitary ω c = ω (ideleClassNormOneProj K c) := by
  rw [normOneCharExtendToUnitary]
  rfl

/-- The canonical unitary extension `normOneCharExtendToUnitary ω` restricts to `ω` on
`IdeleClassGroup.normOne K`. -/
@[simp]
theorem normOneCharExtendToUnitary_apply_coe (ω : NormOneChar K)
    (h : IdeleClassGroup.normOne K) :
    normOneCharExtendToUnitary ω h.1 = ω h := by
  rw [normOneCharExtendToUnitary]
  change ω (ideleClassNormOneProj K h.1) = ω h
  congr 1
  apply Subtype.ext
  change ((ideleClassModulated K).kerProdEquiv h.1).1.1 = h.1
  rw [ModulatedLCAGroup.coe_kerProdEquiv_fst, ideleClassModulated_norm,
    IdeleClassGroup.mem_normOne_iff.mp h.2, map_one, inv_one, mul_one]

/-- The canonical unitary extension `normOneCharExtendToUnitary ω` is trivial on
`radialIdeleClassSection K`. -/
@[simp]
theorem normOneCharExtendToUnitary_radialIdeleClassSection (ω : NormOneChar K) (t : ℝ≥0ˣ) :
    normOneCharExtendToUnitary ω (radialIdeleClassSection K t) = 1 := by
  rw [normOneCharExtendToUnitary]
  change ω (ideleClassNormOneProj K (radialIdeleClassSection K t)) = 1
  have h1 : ideleClassNormOneProj K (radialIdeleClassSection K t) = 1 := by
    apply Subtype.ext
    change ((ideleClassModulated K).kerProdEquiv (radialIdeleClassSection K t)).1.1 = 1
    rw [ModulatedLCAGroup.coe_kerProdEquiv_fst, ideleClassModulated_norm,
      ideleClassNorm_radialIdeleClassSection, ideleClassModulated_sectionHom, mul_inv_cancel]
  rw [h1, map_one]

/-- Every continuous unitary character `ω : NormOneChar K` extends to a continuous unitary
character `χ : UnitaryIdeleClassChar K` of the full idele class group. -/
theorem NormOneChar.exists_unitary_extension (ω : NormOneChar K) :
    ∃ χ : UnitaryIdeleClassChar K, ∀ h : IdeleClassGroup.normOne K, χ h.1 = ω h :=
  ⟨normOneCharExtendToUnitary ω, normOneCharExtendToUnitary_apply_coe ω⟩

end CharacterOrthogonality

/-! ### 3. Definition, Homogeneity, and Weil Unfolding of `adelicThetaChar` -/

section BasicCharTheta

variable {K : Type*} [Field K] [NumberField K]

/-- The `ω`-homogeneous global adelic theta function on `IdeleClassGroup (𝓞 K) K`:
`Φ_{K,ω}(f)(c) = ∫ h : C_K¹, adelicTheta f (h * c) * ω(h) ∂μ₁`. -/
def adelicThetaChar (μ₁ : Measure (IdeleClassGroup.normOne K)) (ω : NormOneChar K)
    (f : AdelicSchwartz K) (c : IdeleClassGroup (𝓞 K) K) : ℂ :=
  ∫ h : IdeleClassGroup.normOne K, adelicTheta f (h.1 * c) * (ω h : ℂ) ∂μ₁

/-- Definitional integral formula for `adelicThetaChar μ₁ ω f c`. -/
theorem adelicThetaChar_def (μ₁ : Measure (IdeleClassGroup.normOne K)) (ω : NormOneChar K)
    (f : AdelicSchwartz K) (c : IdeleClassGroup (𝓞 K) K) :
    adelicThetaChar μ₁ ω f c =
      ∫ h : IdeleClassGroup.normOne K, adelicTheta f (h.1 * c) * (ω h : ℂ) ∂μ₁ := by
  rw [adelicThetaChar]

/-- Continuity of the integrand `h ↦ adelicTheta f (h * c) * ω(h)` on `C_K¹`. -/
theorem continuous_adelicThetaChar_integrand (ω : NormOneChar K) (f : AdelicSchwartz K)
    (c : IdeleClassGroup (𝓞 K) K) :
    Continuous (fun h : IdeleClassGroup.normOne K ↦ adelicTheta f (h.1 * c) * (ω h : ℂ)) :=
  ((continuous_adelicTheta f).comp (continuous_subtype_val.mul continuous_const)).mul
    (continuous_subtype_val.comp ω.continuous)

/-- Integrability of the integrand `h ↦ adelicTheta f (h * c) * ω(h)` on the compact group `C_K¹`
with respect to any Haar measure `μ₁`. -/
theorem integrable_adelicThetaChar_integrand (μ₁ : Measure (IdeleClassGroup.normOne K))
    [μ₁.IsHaarMeasure] (ω : NormOneChar K) (f : AdelicSchwartz K)
    (c : IdeleClassGroup (𝓞 K) K) :
    Integrable
      (fun h : IdeleClassGroup.normOne K ↦ adelicTheta f (h.1 * c) * (ω h : ℂ)) μ₁ :=
  (continuous_adelicThetaChar_integrand ω f c).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- `adelicThetaChar μ₁ ω` maps `0` to `0`. -/
@[simp]
theorem adelicThetaChar_zero (μ₁ : Measure (IdeleClassGroup.normOne K)) (ω : NormOneChar K) :
    adelicThetaChar μ₁ ω (0 : AdelicSchwartz K) = 0 := by
  ext c
  simp [adelicThetaChar]

/-- `adelicThetaChar μ₁ ω` preserves addition. -/
@[simp]
theorem adelicThetaChar_add (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) (f₁ f₂ : AdelicSchwartz K) :
    adelicThetaChar μ₁ ω (f₁ + f₂) =
      adelicThetaChar μ₁ ω f₁ + adelicThetaChar μ₁ ω f₂ := by
  ext c
  simp only [Pi.add_apply, adelicThetaChar_def, adelicTheta_add, Pi.add_apply, add_mul]
  exact integral_add (integrable_adelicThetaChar_integrand μ₁ ω f₁ c)
    (integrable_adelicThetaChar_integrand μ₁ ω f₂ c)

/-- `adelicThetaChar μ₁ ω` preserves negation. -/
@[simp]
theorem adelicThetaChar_neg (μ₁ : Measure (IdeleClassGroup.normOne K)) (ω : NormOneChar K)
    (f : AdelicSchwartz K) :
    adelicThetaChar μ₁ ω (-f) = -adelicThetaChar μ₁ ω f := by
  ext c
  simp [adelicThetaChar, integral_neg]

/-- `adelicThetaChar μ₁ ω` commutes with complex scalar multiplication. -/
@[simp]
theorem adelicThetaChar_smul (μ₁ : Measure (IdeleClassGroup.normOne K)) (ω : NormOneChar K)
    (a : ℂ) (f : AdelicSchwartz K) :
    adelicThetaChar μ₁ ω (a • f) = a • adelicThetaChar μ₁ ω f := by
  ext c
  simp only [Pi.smul_apply, smul_eq_mul, adelicThetaChar_def, adelicTheta_smul, mul_assoc]
  exact integral_const_mul a _

variable (K) in
/-- The `ω`-homogeneous global adelic theta map as a `ℂ`-linear map
`AdelicSchwartz K →ₗ[ℂ] (IdeleClassGroup (𝓞 K) K → ℂ)`. -/
def adelicThetaCharLM (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) : AdelicSchwartz K →ₗ[ℂ] (IdeleClassGroup (𝓞 K) K → ℂ) where
  toFun := adelicThetaChar μ₁ ω
  map_add' := adelicThetaChar_add μ₁ ω
  map_smul' := adelicThetaChar_smul μ₁ ω

/-- **`ω`-Homogeneity under left translation by `C_K¹`** (inverse convention):
`adelicThetaChar μ₁ ω f (h₀⁻¹ * c) = ω h₀ * adelicThetaChar μ₁ ω f c`. -/
theorem adelicThetaChar_mul_left_inv (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) (f : AdelicSchwartz K) (h₀ : IdeleClassGroup.normOne K)
    (c : IdeleClassGroup (𝓞 K) K) :
    adelicThetaChar μ₁ ω f (h₀.1⁻¹ * c) = (ω h₀ : ℂ) * adelicThetaChar μ₁ ω f c := by
  rw [adelicThetaChar_def, adelicThetaChar_def, ← integral_const_mul]
  have hshift := integral_mul_left_eq_self (μ := μ₁)
    (fun h : IdeleClassGroup.normOne K ↦ adelicTheta f (h.1 * (h₀.1⁻¹ * c)) * (ω h : ℂ)) h₀
  rw [← hshift]
  refine integral_congr_ae (Eventually.of_forall fun h ↦ ?_)
  dsimp only
  have hmul : ((h₀ * h : IdeleClassGroup.normOne K) : IdeleClassGroup (𝓞 K) K) * (h₀.1⁻¹ * c) =
      h.1 * c := by
    rw [Subgroup.coe_mul, mul_comm h₀.1 h.1, mul_assoc, mul_inv_cancel_left]
  rw [hmul, map_mul, Circle.coe_mul]
  ring

/-- **`ω`-Homogeneity under left translation by `C_K¹`**:
`adelicThetaChar μ₁ ω f (h₀ * c) = (ω h₀)⁻¹ * adelicThetaChar μ₁ ω f c`. -/
theorem adelicThetaChar_mul_left (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) (f : AdelicSchwartz K) (h₀ : IdeleClassGroup.normOne K)
    (c : IdeleClassGroup (𝓞 K) K) :
    adelicThetaChar μ₁ ω f (h₀.1 * c) = ((ω h₀ : ℂ)⁻¹) * adelicThetaChar μ₁ ω f c := by
  have h := adelicThetaChar_mul_left_inv μ₁ ω f h₀⁻¹ c
  have hinv : ((h₀⁻¹ : IdeleClassGroup.normOne K) : IdeleClassGroup (𝓞 K) K)⁻¹ = h₀.1 := by
    simp
  rw [hinv, map_inv, Circle.coe_inv] at h
  exact h

/-- Right action equivariance of `adelicThetaChar`:
`adelicThetaChar μ₁ ω (f.mulAction g) c = adelicThetaChar μ₁ ω f (c * g)`. -/
theorem adelicThetaChar_mulAction (μ₁ : Measure (IdeleClassGroup.normOne K)) (ω : NormOneChar K)
    (f : AdelicSchwartz K) (c : IdeleClassGroup (𝓞 K) K) (g : IdeleGroup (𝓞 K) K) :
    adelicThetaChar μ₁ ω (f.mulAction g) c =
      adelicThetaChar μ₁ ω f (c * (g : IdeleClassGroup (𝓞 K) K)) := by
  rw [adelicThetaChar_def, adelicThetaChar_def]
  refine integral_congr_ae (Eventually.of_forall fun h ↦ ?_)
  dsimp only
  rw [adelicTheta_mulAction, mul_assoc]

/-- **Weil Unfolding Identity for `adelicThetaChar`** (on `IdeleGroup (𝓞 K) K`):
for any continuous unitary character `χ : UnitaryIdeleClassChar K` extending `ω`, the function
`z ↦ f (z * g) * χ(z)` is integrable on `GL₁(𝔸_K)¹` with respect to `weilHaarMeasure K μ₁`, and
`∫ z : IdeleNormOne K, f (z * g) * χ(z) ∂(weilHaarMeasure K μ₁) = adelicThetaChar μ₁ ω f g`. -/
theorem adelicThetaChar_eq_integral_ideleNormOne
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) (χ : UnitaryIdeleClassChar K)
    (hχω : ∀ h : IdeleClassGroup.normOne K, χ h.1 = ω h)
    (f : AdelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    Integrable (fun z : IdeleNormOne K ↦
        f ((z.1 : AdeleRing (𝓞 K) K) * (g : AdeleRing (𝓞 K) K)) *
          (χ (z.1 : IdeleClassGroup (𝓞 K) K) : ℂ))
      (weilHaarMeasure K μ₁) ∧
    adelicThetaChar μ₁ ω f (g : IdeleClassGroup (𝓞 K) K) =
      ∫ z : IdeleNormOne K,
        f ((z.1 : AdeleRing (𝓞 K) K) * (g : AdeleRing (𝓞 K) K)) *
          (χ (z.1 : IdeleClassGroup (𝓞 K) K) : ℂ) ∂(weilHaarMeasure K μ₁) := by
  let F : IdeleNormOne K → ℂ := fun z ↦
    f ((z.1 : AdeleRing (𝓞 K) K) * (g : AdeleRing (𝓞 K) K)) *
      (χ (z.1 : IdeleClassGroup (𝓞 K) K) : ℂ)
  have hF_cont : Continuous F :=
    (f.continuous.comp
      ((Units.continuous_val.comp continuous_subtype_val).mul continuous_const)).mul
        (continuous_subtype_val.comp (χ.continuous.comp
          (QuotientGroup.continuous_mk.comp continuous_subtype_val)))
  have hF_meas : Measurable F := hF_cont.measurable
  obtain ⟨W₁, hW₁_comp, hW₁_sub⟩ := exists_isCompact_superset_torsionFundSet K
  let W : Set (IdeleGroup (𝓞 K) K) := (fun z : IdeleNormOne K ↦ z.1 * g) '' W₁
  have hW_comp : IsCompact W :=
    hW₁_comp.image (continuous_subtype_val.mul continuous_const)
  obtain ⟨M, hMsum, hMnn, hMle⟩ := exists_uniform_summable_majorant_of_isCompact
    (AdelicSchwartz.isBounded_singleton f) hW_comp
  have htsum_bound (h : IdeleClassGroup.normOne K) :
      orbitSum (fun z ↦ ‖F z‖ₑ) h ≤ ENNReal.ofReal (∑' x : Kˣ, M x) := by
    obtain ⟨z₀, hz₀⟩ := normOneProj_surjective K h
    have hne : {x : Kˣ | principalToNormOne K x * z₀ ∈ torsionFundSet K}.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hcard := natCard_orbitHits_torsionFundSet K z₀
      rw [hemp, Nat.card_eq_fintype_card, Fintype.card_eq_zero] at hcard
      exact NumberField.Units.torsionOrder_ne_zero K hcard.symm
    obtain ⟨x₀, hx₀⟩ := hne
    let z₁ : IdeleNormOne K := principalToNormOne K x₀ * z₀
    have hz₁_proj : normOneProj K z₁ = h := by
      rw [← hz₀]
      change normOneProj K (principalToNormOne K x₀ * z₀) = normOneProj K z₀
      rw [map_mul]
      have h1 : normOneProj K (principalToNormOne K x₀) = 1 := by
        apply Subtype.ext
        rw [coe_normOneProj, coe_principalToNormOne, OneMemClass.coe_one,
          QuotientGroup.eq_one_iff]
        exact ⟨x₀, rfl⟩
      rw [h1, one_mul]
    rw [← hz₁_proj, orbitSum_normOneProj]
    have hterm (x : Kˣ) : ‖F (principalToNormOne K x * z₁)‖ₑ ≤ ENNReal.ofReal (M x) := by
      have hnorm : ‖F (principalToNormOne K x * z₁)‖ ≤ M x := by
        dsimp only [F]
        rw [norm_mul, Circle.norm_coe, mul_one]
        have harg : (((principalToNormOne K x * z₁ : IdeleNormOne K) : IdeleGroup (𝓞 K) K) :
              AdeleRing (𝓞 K) K) * (g : AdeleRing (𝓞 K) K) =
            algebraMap K (AdeleRing (𝓞 K) K) (x : K) *
              ((z₁.1 * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) := by
          rw [Subgroup.coe_mul, coe_principalToNormOne, Units.val_mul, Units.val_mul,
            IdeleGroup.val_unitEmbedding_apply, mul_assoc]
        rw [harg]
        exact hMle f rfl (z₁.1 * g) ⟨z₁, hW₁_sub hx₀, rfl⟩ x
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hnorm
    calc ∑' x : Kˣ, ‖F (principalToNormOne K x * z₁)‖ₑ
        ≤ ∑' x : Kˣ, ENNReal.ofReal (M x) := tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' x : Kˣ, M x) := (ENNReal.ofReal_tsum_of_nonneg hMnn hMsum).symm
  have hfin : ∫⁻ h : IdeleClassGroup.normOne K, orbitSum (fun z ↦ ‖F z‖ₑ) h ∂μ₁ < ⊤ := by
    calc ∫⁻ h : IdeleClassGroup.normOne K, orbitSum (fun z ↦ ‖F z‖ₑ) h ∂μ₁
        ≤ ∫⁻ _h : IdeleClassGroup.normOne K, ENNReal.ofReal (∑' x : Kˣ, M x) ∂μ₁ :=
          lintegral_mono htsum_bound
      _ = ENNReal.ofReal (∑' x : Kˣ, M x) * μ₁ Set.univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₁ Set.univ)
  have hInt : Integrable F (weilHaarMeasure K μ₁) :=
    integrable_of_lintegral_orbitSum_enorm_lt_top K μ₁ hF_meas hfin
  let G : IdeleClassGroup.normOne K → ℂ := fun h ↦
    adelicTheta f (h.1 * (g : IdeleClassGroup (𝓞 K) K)) * (ω h : ℂ)
  have hG (z : IdeleNormOne K) :
      G (normOneProj K z) = ∑' x : Kˣ, F (principalToNormOne K x * z) := by
    dsimp only [G]
    rw [coe_normOneProj, ← QuotientGroup.mk_mul, adelicTheta_mk, adelicThetaIdele_def,
      ← tsum_mul_right]
    refine tsum_congr fun x ↦ ?_
    dsimp only [F]
    have harg : algebraMap K (AdeleRing (𝓞 K) K) (x : K) *
          ((z.1 * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) =
        (((principalToNormOne K x * z : IdeleNormOne K) : IdeleGroup (𝓞 K) K) :
          AdeleRing (𝓞 K) K) * (g : AdeleRing (𝓞 K) K) := by
      rw [Subgroup.coe_mul, coe_principalToNormOne, Units.val_mul, Units.val_mul,
        IdeleGroup.val_unitEmbedding_apply, mul_assoc]
    have hchi : (χ (((principalToNormOne K x * z : IdeleNormOne K) : IdeleGroup (𝓞 K) K) :
          IdeleClassGroup (𝓞 K) K) : ℂ) = (ω (normOneProj K z) : ℂ) := by
      have hq : (((principalToNormOne K x * z : IdeleNormOne K) : IdeleGroup (𝓞 K) K) :
            IdeleClassGroup (𝓞 K) K) = (normOneProj K z).1 := by
        rw [Subgroup.coe_mul, coe_principalToNormOne, coe_normOneProj, QuotientGroup.mk_mul]
        have h1 : (IdeleGroup.unitEmbedding (𝓞 K) K x : IdeleClassGroup (𝓞 K) K) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩
        rw [h1, one_mul]
      rw [hq, hχω]
    rw [harg, hchi]
  have hunfold := (integral_weilUnfolding_of_eq K (G := G) μ₁ hF_meas hInt hG).2
  exact ⟨hInt, by rw [adelicThetaChar_def]; exact hunfold.symm⟩

end BasicCharTheta

/-! ### 4. Global Functional Equation for `adelicThetaChar` -/

section FunctionalEquation

variable {K : Type*} [Field K] [NumberField K]

/-- **Global Functional Equation for `ω`-Homogeneous Adelic Theta Functions**:
for any Haar measure `μ₁` on `IdeleClassGroup.normOne K`, any `ω : NormOneChar K`, any
`f : AdelicSchwartz K`, and any `c : IdeleClassGroup (𝓞 K) K`,
`Φ_{K,ω}(f)(c) - (‖c‖⁻¹ · μ₁(C_K¹) · f̂(0) - μ₁(C_K¹) · f(0)) · δ_ω =
  ‖c‖⁻¹ · Φ_{K,ω⁻¹}(f̂)(c⁻¹)`. -/
theorem adelicThetaChar_functional_eq
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) (f : AdelicSchwartz K) (c : IdeleClassGroup (𝓞 K) K) :
    adelicThetaChar μ₁ ω f c -
        ((((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * ((μ₁ Set.univ).toReal : ℂ) *
            adelicFourier f 0 -
          ((μ₁ Set.univ).toReal : ℂ) * f 0) * normOneCharDelta ω =
      (((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) *
        adelicThetaChar μ₁ ω⁻¹ (adelicFourier f) c⁻¹ := by
  have : μ₁.IsInvInvariant := Measure.isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure μ₁
  let A : ℂ := (((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * adelicFourier f 0 - f 0
  have hpt (h : IdeleClassGroup.normOne K) :
      adelicTheta f (h.1 * c) * (ω h : ℂ) - A * (ω h : ℂ) =
        (((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) *
          (adelicTheta (adelicFourier f) (h.1⁻¹ * c⁻¹) * ((ω⁻¹) h⁻¹ : ℂ)) := by
    have hnorm : ideleClassNorm (h.1 * c) = ideleClassNorm c := by
      rw [map_mul, IdeleClassGroup.mem_normOne_iff.mp h.2, one_mul]
    have hfe := adelicTheta_functional_eq f (h.1 * c)
    rw [hnorm, mul_inv_rev, mul_comm c⁻¹ h.1⁻¹] at hfe
    have hom : ((ω⁻¹) h⁻¹ : ℂ) = (ω h : ℂ) := by
      change (ω h⁻¹ : ℂ)⁻¹ = (ω h : ℂ)
      rw [map_inv, Circle.coe_inv, inv_inv]
    rw [hom, ← sub_mul, hfe]
    ring
  have hInt1 := integrable_adelicThetaChar_integrand μ₁ ω f c
  have hInt2 : Integrable (fun h : IdeleClassGroup.normOne K ↦ A * (ω h : ℂ)) μ₁ :=
    (continuous_const.mul
      (continuous_subtype_val.comp ω.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_sub :
      ∫ h : IdeleClassGroup.normOne K,
          (adelicTheta f (h.1 * c) * (ω h : ℂ) - A * (ω h : ℂ)) ∂μ₁ =
        adelicThetaChar μ₁ ω f c - A * (((μ₁ Set.univ).toReal : ℂ) * normOneCharDelta ω) := by
    rw [integral_sub hInt1 hInt2, integral_const_mul, integral_normOneChar_eq μ₁ ω,
      ← adelicThetaChar_def]
  have hint_rhs :
      ∫ h : IdeleClassGroup.normOne K,
          (((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) *
            (adelicTheta (adelicFourier f) (h.1⁻¹ * c⁻¹) * ((ω⁻¹) h⁻¹ : ℂ)) ∂μ₁ =
        (((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) *
          adelicThetaChar μ₁ ω⁻¹ (adelicFourier f) c⁻¹ := by
    rw [integral_const_mul, adelicThetaChar_def]
    congr 1
    have hinv := integral_inv_eq_self
      (fun h : IdeleClassGroup.normOne K ↦
        adelicTheta (adelicFourier f) (h.1 * c⁻¹) * ((ω⁻¹) h : ℂ))
      μ₁
    simpa only [Subgroup.coe_inv] using hinv
  have heq :
      ∫ h : IdeleClassGroup.normOne K,
          (adelicTheta f (h.1 * c) * (ω h : ℂ) - A * (ω h : ℂ)) ∂μ₁ =
        ∫ h : IdeleClassGroup.normOne K,
          (((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) *
            (adelicTheta (adelicFourier f) (h.1⁻¹ * c⁻¹) * ((ω⁻¹) h⁻¹ : ℂ)) ∂μ₁ :=
    integral_congr_ae (Eventually.of_forall hpt)
  rw [hint_sub, hint_rhs] at heq
  rw [← heq]
  dsimp only [A]
  ring

end FunctionalEquation

end NumberField.AdelicTheta.Global
