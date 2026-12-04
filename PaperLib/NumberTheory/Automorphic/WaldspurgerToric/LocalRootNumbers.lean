module

public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.Algebra.Quaternion.SplittingCriterion
public import TauCeti.NumberTheory.HilbertSymbol.Archimedean
public import TauCeti.NumberTheory.HilbertSymbol.Basic
public import TauCeti.NumberTheory.LocalField.TotallyRamified
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.NumberTheory.LocalField.UnitsDecomposition
public import TauCeti.NumberTheory.LocalField.Unramified.Basic

/-!
# Local Root-Number Sign Calculus and Saito–Tunnell Hasse Invariant Selection

For an irreducible admissible representation $\pi$ of $\mathrm{GL}_2(F)$ over a local field $F$, a
quadratic $F$-algebra $E / F$, and a character $\chi : E^\times \to \mathbb{C}^\times$ satisfying
$\omega_\pi \cdot \chi|_{F^\times} = 1$, Tunnell (1983) and Saito (1993) proved that
`Hom_{Eˣ}(π_B, χ⁻¹)` is nonzero precisely on the quaternion algebra `B / F` whose Hasse invariant
satisfies `ε(1/2, π_E ⊗ χ) = χ(-1) · inv(B)` with respect to a trace additive character
`ψ_E = ψ_F ∘ Tr_{E/F}` (Tate 1979; Yuan–Zhang–Zhang 2013, §1.2.1). This module develops the local
root-number sign calculus in `Automorphic.LocalHasse` and compares it against
`TauCeti.hilbertSymbol` across principal series, non-archimedean Steinberg twists (inert, ramified,
and split), and archimedean discrete series, together with `saitoTunnellTargetInv` and concrete
sharpness witnesses for both hypotheses.

## Main declarations

- `Automorphic.LocalHasse.char_neg_one_sq` (`char_neg_one_sq`),
  `Automorphic.LocalHasse.char_neg_one_eq_one_or_neg_one` (`char_neg_one_eq_one_or_neg_one`),
  `Automorphic.LocalHasse.inv_apply_neg_one` (`inv_apply_neg_one`),
  `Automorphic.LocalHasse.charAtNegOne`, `Automorphic.LocalHasse.charSign`,
  `Automorphic.LocalHasse.coe_charSign_eq`
- `Automorphic.LocalHasse.TateRootFactor`, `Automorphic.LocalHasse.unramifiedTateRootFactor`,
  `Automorphic.LocalHasse.ramifiedQuadraticTateRootFactor`,
  `Automorphic.LocalHasse.archimedeanTateRootFactor`
- `Automorphic.LocalHasse.normUnitsHom`, `Automorphic.LocalHasse.principalBaseChangeChar`,
  `Automorphic.LocalHasse.principalBaseChangeChar_star_eq_inv`,
  `Automorphic.LocalHasse.principalBaseChangeEps_eq_charAtNegOne`,
  `Automorphic.LocalHasse.principalBaseChangeEps_eq_charAtNegOne_mul_hilbertSymbol`
- `Automorphic.LocalHasse.steinbergMonodromyFactor`,
  `Automorphic.LocalHasse.steinbergBaseChangeEps`,
  `Automorphic.LocalHasse.steinbergBaseChangeEps_dichotomy`,
  `Automorphic.LocalHasse.splitSteinbergBaseChangeEps_eq_one`
- `Automorphic.LocalHasse.tateComplexEps`, `Automorphic.LocalHasse.discreteSeriesRootNumber`,
  `Automorphic.LocalHasse.archimedeanDiscreteRootNumber`
- `Automorphic.LocalHasse.saitoTunnellTargetInv`, `Automorphic.LocalHasse.saitoTunnell_inv_iff`,
  `Automorphic.LocalHasse.nonTraceTateEps_principal_ne_charAtNegOne`,
  `Automorphic.LocalHasse.noncompatible_principalBaseChangeEps_depends_on_chars`
-/

@[expose] public noncomputable section

open ValuativeRel
open scoped Quaternion QuadraticAlgebra

namespace Automorphic.LocalHasse

private abbrev charCommGroupBridge {G₀ : Type*} [Monoid G₀] : CommGroup (G₀ →* ℂˣ) :=
  let _ : CommGroup ℂˣ := inferInstance
  inferInstance
attribute [local instance] charCommGroupBridge


private theorem one_ne_neg_one_complexUnits : (1 : ℂˣ) ≠ (-1 : ℂˣ) := by
  intro h
  have hval := congrArg (fun u : ℂˣ => (u : ℂ)) h
  norm_num at hval

/-! ### 1. Character Sign Parity at `-1` and Sign Homomorphism -/

section CharParity

variable {E : Type*} [CommRing E]

private theorem neg_one_units_sq : (-1 : Eˣ) ^ 2 = 1 := by rw [sq, neg_mul_neg, one_mul]

/-- Every multiplicative character `χ : Eˣ →* ℂˣ` satisfies `(χ (-1)) ^ 2 = 1`. -/
theorem char_neg_one_sq (χ : Eˣ →* ℂˣ) : (χ (-1)) ^ 2 = 1 := by
  rw [← map_pow, neg_one_units_sq, map_one]

/-- Coerced to `ℂ`, `(χ (-1) : ℂ) ^ 2 = 1`. -/
theorem char_neg_one_coe_sq (χ : Eˣ →* ℂˣ) : ((χ (-1) : ℂˣ) : ℂ) ^ 2 = 1 := by
  simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
    congrArg (fun u : ℂˣ => (u : ℂ)) (char_neg_one_sq χ)

/-- In `ℂˣ`, `χ (-1)` is either `1` or `-1`. -/
theorem char_neg_one_units_eq_one_or_neg_one (χ : Eˣ →* ℂˣ) : χ (-1) = 1 ∨ χ (-1) = -1 := by
  rcases sq_eq_one_iff.mp (char_neg_one_coe_sq χ) with h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext (by simpa only [Units.val_neg, Units.val_one] using h))

/-- Coerced to `ℂ`, `χ (-1)` is either `1` or `-1`. -/
theorem char_neg_one_eq_one_or_neg_one (χ : Eˣ →* ℂˣ) :
    ((χ (-1) : ℂˣ) : ℂ) = 1 ∨ ((χ (-1) : ℂˣ) : ℂ) = -1 :=
  sq_eq_one_iff.mp (char_neg_one_coe_sq χ)

/-- Inverting `χ` preserves its evaluation at `-1`. -/
theorem inv_apply_neg_one (χ : Eˣ →* ℂˣ) : (χ⁻¹) (-1) = χ (-1) :=
  inv_eq_of_mul_eq_one_right (by simpa only [sq] using char_neg_one_sq χ)

/-- Evaluation of `χ : Eˣ →* ℂˣ` at `-1 ∈ Eˣ`, viewed in `ℂ`. -/
def charAtNegOne (χ : Eˣ →* ℂˣ) : ℂ := (χ (-1) : ℂ)

/-- Defining formula for `charAtNegOne`. -/
theorem charAtNegOne_def (χ : Eˣ →* ℂˣ) : charAtNegOne χ = (χ (-1) : ℂ) := rfl

/-- The trivial character evaluates to `1` at `-1`. -/
@[simp]
theorem charAtNegOne_one : charAtNegOne (1 : Eˣ →* ℂˣ) = 1 := by simp [charAtNegOne_def]

/-- `charAtNegOne` is multiplicative in the character. -/
theorem charAtNegOne_mul (χ₁ χ₂ : Eˣ →* ℂˣ) :
    charAtNegOne (χ₁ * χ₂) = charAtNegOne χ₁ * charAtNegOne χ₂ := by simp [charAtNegOne_def]

/-- `charAtNegOne` is invariant under character inversion. -/
@[simp]
theorem charAtNegOne_inv (χ : Eˣ →* ℂˣ) : charAtNegOne χ⁻¹ = charAtNegOne χ := by
  rw [charAtNegOne_def, charAtNegOne_def, inv_apply_neg_one]

/-- The complex sign `charAtNegOne χ` squares to `1`. -/
theorem charAtNegOne_sq (χ : Eˣ →* ℂˣ) : (charAtNegOne χ) ^ 2 = 1 := char_neg_one_coe_sq χ

/-- Dichotomy `charAtNegOne χ ∈ {1, -1}` in `ℂ`. -/
theorem charAtNegOne_eq_one_or_neg_one (χ : Eˣ →* ℂˣ) :
    charAtNegOne χ = 1 ∨ charAtNegOne χ = -1 := char_neg_one_eq_one_or_neg_one χ

/-- Canonical `ℤˣ`-valued parity sign of `χ : Eˣ →* ℂˣ` at `-1`. -/
def charSign (χ : Eˣ →* ℂˣ) : ℤˣ := by
  classical
  exact if χ (-1) = 1 then 1 else -1

/-- `charSign χ = 1` if and only if `χ (-1) = 1`. -/
theorem charSign_eq_one_iff (χ : Eˣ →* ℂˣ) : charSign χ = 1 ↔ χ (-1) = 1 := by
  classical
  dsimp only [charSign]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- `charSign χ = -1` if and only if `χ (-1) = -1`. -/
theorem charSign_eq_neg_one_iff (χ : Eˣ →* ℂˣ) : charSign χ = -1 ↔ χ (-1) = -1 := by
  classical
  dsimp only [charSign]
  rcases char_neg_one_units_eq_one_or_neg_one χ with h | h
  · simp [h]
  · simp [h, one_ne_neg_one_complexUnits.symm]

/-- Casting `charSign χ : ℤˣ` through `ℤ` to `ℂ` recovers `χ (-1)` identically. -/
theorem coe_charSign_eq (χ : Eˣ →* ℂˣ) :
    (((charSign χ : ℤˣ) : ℤ) : ℂ) = ((χ (-1) : ℂˣ) : ℂ) := by
  classical
  dsimp only [charSign]
  rcases char_neg_one_units_eq_one_or_neg_one χ with h | h
  · simp [h]
  · simp [h, one_ne_neg_one_complexUnits.symm]

/-- `charSign` of the trivial character is `1`. -/
@[simp]
theorem charSign_one : charSign (1 : Eˣ →* ℂˣ) = 1 := by
  classical
  simp [charSign]

/-- `charSign` is multiplicative across products of characters. -/
theorem charSign_mul (χ₁ χ₂ : Eˣ →* ℂˣ) :
    charSign (χ₁ * χ₂) = charSign χ₁ * charSign χ₂ := by
  apply Units.ext
  apply Int.cast_injective (α := ℂ)
  rw [Units.val_mul, Int.cast_mul, coe_charSign_eq, coe_charSign_eq, coe_charSign_eq]
  simp

/-- `charSign` is invariant under character inversion. -/
@[simp]
theorem charSign_inv (χ : Eˣ →* ℂˣ) : charSign χ⁻¹ = charSign χ := by
  classical
  dsimp only [charSign]
  rw [inv_apply_neg_one]

variable (E) in
/-- `charSign` bundled as a group homomorphism `(Eˣ →* ℂˣ) →* ℤˣ`. -/
def charSignHom : (Eˣ →* ℂˣ) →* ℤˣ where
  toFun := charSign
  map_one' := charSign_one
  map_mul' := charSign_mul

/-- Any character of `Eˣ` trivial on the image of `Fˣ` takes the value `1` at `-1`. -/
theorem char_neg_one_eq_one_of_trivial_on_base {F : Type*} [CommRing F] [Algebra F E]
    {χ : Eˣ →* ℂˣ} (htriv : ∀ c : Fˣ, χ (Units.map (algebraMap F E : F →* E) c) = 1) :
    χ (-1) = 1 := by
  have hmap : Units.map (algebraMap F E : F →* E) (-1 : Fˣ) = (-1 : Eˣ) := Units.ext (by simp)
  rw [← hmap]
  exact htriv (-1)

/-- Any character of `Eˣ` trivial on `Fˣ` has even parity sign `charSign χ = 1`. -/
theorem charSign_eq_one_of_trivial_on_base {F : Type*} [CommRing F] [Algebra F E]
    {χ : Eˣ →* ℂˣ} (htriv : ∀ c : Fˣ, χ (Units.map (algebraMap F E : F →* E) c) = 1) :
    charSign χ = 1 :=
  (charSign_eq_one_iff χ).mpr (char_neg_one_eq_one_of_trivial_on_base htriv)

end CharParity

/-! ### 2. Quadratic-Algebra Conjugation, Norm Homomorphism, and `TateRootFactor` -/

section TateFramework

/-- Galois conjugation `z ↦ star z` as a multiplicative automorphism of
`(QuadraticAlgebra F d 0)ˣ`. -/
def starUnitsMulEquiv {F : Type*} [CommRing F] {d : F} :
    (QuadraticAlgebra F d 0)ˣ ≃* (QuadraticAlgebra F d 0)ˣ where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_mul' := star_mul'

/-- `starUnitsMulEquiv` acts as `star` on units of `QuadraticAlgebra F d 0`. -/
@[simp]
theorem starUnitsMulEquiv_apply {F : Type*} [CommRing F] {d : F}
    (z : (QuadraticAlgebra F d 0)ˣ) : starUnitsMulEquiv z = star z := rfl

private theorem star_neg_one_units {F : Type*} [CommRing F] {d : F} :
    star (-1 : (QuadraticAlgebra F d 0)ˣ) = -1 := Units.ext (by simp)

/-- The quadratic-algebra norm restricted to units, `(QuadraticAlgebra F d 0)ˣ →* Fˣ`. -/
def normUnitsHom {F : Type*} [CommRing F] {d : F} : (QuadraticAlgebra F d 0)ˣ →* Fˣ :=
  Units.map (QuadraticAlgebra.norm (R := F) (a := d) (b := 0))

/-- Coercing `normUnitsHom z` to `F` yields `(z : QuadraticAlgebra F d 0).norm`. -/
theorem coe_normUnitsHom {F : Type*} [CommRing F] {d : F} (z : (QuadraticAlgebra F d 0)ˣ) :
    ((normUnitsHom z : Fˣ) : F) = (z : QuadraticAlgebra F d 0).norm := rfl

/-- `normUnitsHom` sends `-1` to `1` because `norm(-1) = (-1)^2 = 1`. -/
@[simp]
theorem normUnitsHom_neg_one {F : Type*} [CommRing F] {d : F} :
    normUnitsHom (-1 : (QuadraticAlgebra F d 0)ˣ) = 1 :=
  Units.ext (by simp [coe_normUnitsHom])

/-- `normUnitsHom` is invariant under Galois conjugation `star`. -/
@[simp]
theorem normUnitsHom_star {F : Type*} [CommRing F] {d : F} (z : (QuadraticAlgebra F d 0)ˣ) :
    normUnitsHom (star z) = normUnitsHom z :=
  Units.ext (QuadraticAlgebra.norm_star (z : QuadraticAlgebra F d 0))

/-- On embedded base units `c ∈ Fˣ`, `normUnitsHom` equals `c ^ 2`. -/
theorem normUnitsHom_algebraMap {F : Type*} [CommRing F] {d : F} (c : Fˣ) :
    normUnitsHom
        (Units.map (algebraMap F (QuadraticAlgebra F d 0) : F →* QuadraticAlgebra F d 0) c) =
      c ^ 2 :=
  Units.ext (by simp [coe_normUnitsHom, sq])

/-- Fundamental unit identity `z * star z = algebraMap (normUnitsHom z)`. -/
theorem mul_star_eq_unitsMap_normUnitsHom {F : Type*} [CommRing F] {d : F}
    (z : (QuadraticAlgebra F d 0)ˣ) :
    z * star z =
      Units.map (algebraMap F (QuadraticAlgebra F d 0) : F →* QuadraticAlgebra F d 0)
        (normUnitsHom z) :=
  Units.ext (QuadraticAlgebra.algebraMap_norm_eq_mul_star (z : QuadraticAlgebra F d 0)).symm

/-- A local Tate $\varepsilon$-factor on `E = QuadraticAlgebra F d 0` normalized by a trace
additive character $\psi_E = \psi_F \circ \mathrm{Tr}_{E/F}$ (Tate 1979, §3.2), satisfying ONLY
Tate's functional-equation duality and trace-character Galois invariance. -/
structure TateRootFactor (F : Type*) [CommRing F] (d : F) where
  /-- Central root-number value $\varepsilon(1/2, \xi, \psi_E) \in \mathbb{C}^\times$. -/
  eps : ((QuadraticAlgebra F d 0)ˣ →* ℂˣ) → ℂˣ
  /-- Tate functional-equation duality $\varepsilon(\xi)\,\varepsilon(\xi^{-1}) = \xi(-1)$. -/
  mul_inv_eq_at_neg_one : ∀ ξ, eps ξ * eps ξ⁻¹ = ξ (-1)
  /-- Galois invariance $\varepsilon(\xi \circ \sigma) = \varepsilon(\xi)$ for trace characters. -/
  galois_invariant : ∀ ξ, eps (ξ.comp starUnitsMulEquiv.toMonoidHom) = eps ξ

/-- In any `TateRootFactor`, the root number of a quadratic character squares to `ξ (-1)`. -/
theorem TateRootFactor.eps_sq_of_inv_eq {F : Type*} [CommRing F] {d : F}
    (T : TateRootFactor F d) {ξ : (QuadraticAlgebra F d 0)ˣ →* ℂˣ} (hξ : ξ⁻¹ = ξ) :
    (T.eps ξ) ^ 2 = ξ (-1) := by rw [sq, ← T.mul_inv_eq_at_neg_one ξ, hξ]

/-- In any `TateRootFactor`, the root number of the trivial character squares to `1`. -/
theorem TateRootFactor.eps_one_sq {F : Type*} [CommRing F] {d : F} (T : TateRootFactor F d) :
    (T.eps 1) ^ 2 = 1 := by simpa using T.eps_sq_of_inv_eq (ξ := 1) inv_one

/-- Core pairing lemma: whenever `ξ₂ ∘ σ = ξ₁⁻¹`, any `TateRootFactor` satisfies
`ε(ξ₁) · ε(ξ₂) = ξ₁(-1)`. -/
theorem TateRootFactor.mul_eq_at_neg_one_of_comp_star_eq_inv {F : Type*} [CommRing F] {d : F}
    (T : TateRootFactor F d) {ξ₁ ξ₂ : (QuadraticAlgebra F d 0)ˣ →* ℂˣ}
    (hdual : ξ₂.comp starUnitsMulEquiv.toMonoidHom = ξ₁⁻¹) :
    T.eps ξ₁ * T.eps ξ₂ = ξ₁ (-1) := by
  rw [← T.galois_invariant ξ₂, hdual]
  exact T.mul_inv_eq_at_neg_one ξ₁

/-- Every character `χ` of `(QuadraticAlgebra F d 0)ˣ` trivial on `Fˣ` has `(T.eps χ) ^ 2 = 1`. -/
theorem TateRootFactor.eps_sq_eq_one_of_trivial_on_base {F : Type*} [CommRing F] {d : F}
    (T : TateRootFactor F d) {χ : (QuadraticAlgebra F d 0)ˣ →* ℂˣ}
    (htriv : ∀ c : Fˣ,
      χ (Units.map (algebraMap F (QuadraticAlgebra F d 0) : F →* QuadraticAlgebra F d 0) c) = 1) :
    (T.eps χ) ^ 2 = 1 := by
  have hstar : χ.comp starUnitsMulEquiv.toMonoidHom = χ⁻¹ := by
    apply MonoidHom.ext
    intro z
    apply eq_inv_of_mul_eq_one_right
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, starUnitsMulEquiv_apply, ← map_mul,
      mul_star_eq_unitsMap_normUnitsHom]
    exact htriv (normUnitsHom z)
  rw [sq, T.mul_eq_at_neg_one_of_comp_star_eq_inv hstar,
    char_neg_one_eq_one_of_trivial_on_base htriv]

/-- The imaginary unit `i` as an element of `ℂˣ`. -/
def unitI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

/-- In `ℂˣ`, `unitI ^ 2 = -1`. -/
theorem unitI_sq : unitI ^ 2 = -1 := Units.ext (by simp [unitI, Complex.I_sq])

/-- In `ℂˣ`, `unitI ^ 4 = 1`. -/
theorem unitI_pow_four : unitI ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, unitI_sq]
  exact Units.ext (by norm_num)

/-- Concrete `TateRootFactor` #1: canonical unramified Gauss-sign root factor over `(F, d)`. -/
def unramifiedTateRootFactor (F : Type*) [CommRing F] (d : F) : TateRootFactor F d where
  eps ξ := by
    classical
    exact if ξ (-1) = 1 then 1 else unitI
  mul_inv_eq_at_neg_one ξ := by
    classical
    rw [inv_apply_neg_one]
    rcases char_neg_one_units_eq_one_or_neg_one ξ with h | h
    · simp [h]
    · simp [h, one_ne_neg_one_complexUnits.symm, ← sq, unitI_sq]
  galois_invariant ξ := by
    classical
    have hneg : (ξ.comp starUnitsMulEquiv.toMonoidHom) (-1) = ξ (-1) := by
      simp [star_neg_one_units]
    simp only [hneg]

/-- Concrete rational Gaussian unramified root factor on `ℚ(i) = QuadraticAlgebra ℚ (-1) 0`. -/
def ratGaussUnramifiedRootFactor : TateRootFactor ℚ (-1) :=
  unramifiedTateRootFactor ℚ (-1)

/-- Concrete `TateRootFactor` #2: ramified quadratic Gauss-sign root factor over `(F, d)`. -/
def ramifiedQuadraticTateRootFactor (F : Type*) [CommRing F] (d : F) : TateRootFactor F d where
  eps ξ := by
    classical
    exact if ξ (-1) = 1 then
      if ξ⁻¹ = ξ ∧ ξ.comp starUnitsMulEquiv.toMonoidHom = ξ ∧ ξ ≠ 1 then -1 else 1
    else unitI
  mul_inv_eq_at_neg_one ξ := by
    classical
    rw [inv_apply_neg_one]
    rcases char_neg_one_units_eq_one_or_neg_one ξ with h | h
    · have hcond :
          (ξ⁻¹⁻¹ = ξ⁻¹ ∧ ξ⁻¹.comp starUnitsMulEquiv.toMonoidHom = ξ⁻¹ ∧ ξ⁻¹ ≠ 1) ↔
            (ξ⁻¹ = ξ ∧ ξ.comp starUnitsMulEquiv.toMonoidHom = ξ ∧ ξ ≠ 1) := by
        refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩
        · have hinv : ξ⁻¹ = ξ := by simpa using h1.symm
          rw [hinv] at h2 h3
          exact ⟨hinv, h2, h3⟩
        · rw [h1]
          exact ⟨h1, h2, h3⟩
      simp only [h, ↓reduceIte, hcond]
      split_ifs
      · exact Units.ext (by norm_num)
      · exact mul_one 1
    · simp [h, one_ne_neg_one_complexUnits.symm, ← sq, unitI_sq]
  galois_invariant ξ := by
    classical
    set ξ' := ξ.comp starUnitsMulEquiv.toMonoidHom
    have hstar_invol : ξ'.comp starUnitsMulEquiv.toMonoidHom = ξ := by
      apply MonoidHom.ext
      intro z
      simp [ξ']
    have hneg : ξ' (-1) = ξ (-1) := by simp [ξ', star_neg_one_units]
    have hcond :
        (ξ'⁻¹ = ξ' ∧ ξ'.comp starUnitsMulEquiv.toMonoidHom = ξ' ∧ ξ' ≠ 1) ↔
          (ξ⁻¹ = ξ ∧ ξ' = ξ ∧ ξ ≠ 1) := by
      rw [hstar_invol]
      refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩
      · rw [← h2] at h1 h3 ⊢
        exact ⟨h1, rfl, h3⟩
      · rw [h2]
        exact ⟨h1, rfl, h3⟩
    simp only [hneg, hcond]

/-- Explicit `ℝ`-algebra isomorphism `QuadraticAlgebra ℝ (-1) 0 ≃ₐ[ℝ] ℂ` (`⟨x, y⟩ ↦ x + y i`). -/
def complexQuadAlgEquiv : QuadraticAlgebra ℝ (-1) 0 ≃ₐ[ℝ] ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * Complex.I
  invFun w := ⟨w.re, w.im⟩
  left_inv z := QuadraticAlgebra.ext (by simp) (by simp)
  right_inv w := Complex.ext (by simp) (by simp)
  map_mul' z₁ z₂ :=
    Complex.ext
      (by
        simp
        ring)
      (by simp)
  map_add' z₁ z₂ := Complex.ext (by simp) (by simp)
  commutes' r := Complex.ext (by simp) (by simp)

/-- `complexQuadAlgEquiv` intertwines `QuadraticAlgebra` conjugation with complex conjugation. -/
theorem complexQuadAlgEquiv_star (z : QuadraticAlgebra ℝ (-1) 0) :
    complexQuadAlgEquiv (star z) = star (complexQuadAlgEquiv z) :=
  Complex.ext (by simp [complexQuadAlgEquiv]) (by simp [complexQuadAlgEquiv])

/-- Multiplicative equivalence `(QuadraticAlgebra ℝ (-1) 0)ˣ ≃* ℂˣ` via `complexQuadAlgEquiv`. -/
def complexQuadUnitsEquiv : (QuadraticAlgebra ℝ (-1) 0)ˣ ≃* ℂˣ :=
  Units.mapEquiv complexQuadAlgEquiv.toMulEquiv

/-- Radial-projection homomorphism `w ↦ w / ‖w‖` from `ℂˣ` onto the unit circle in `ℂˣ`. -/
def unitCirclePhaseHom : ℂˣ →* ℂˣ where
  toFun w :=
    Units.mk0 ((w : ℂ) / (‖(w : ℂ)‖ : ℂ))
      (div_ne_zero w.ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr w.ne_zero)))
  map_one' := Units.ext (by simp)
  map_mul' w₁ w₂ := Units.ext (by simp [div_mul_div_comm])

/-- Complex conjugation inverts `unitCirclePhaseHom`. -/
theorem unitCirclePhaseHom_star (w : ℂˣ) :
    unitCirclePhaseHom (star w) = (unitCirclePhaseHom w)⁻¹ := by
  apply Units.ext
  have hw : (‖(w : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr w.ne_zero)
  have hmul : ((w : ℂ) / (‖(w : ℂ)‖ : ℂ)) * (star (w : ℂ) / (‖(w : ℂ)‖ : ℂ)) = 1 := by
    rw [div_mul_div_comm, mul_comm (w : ℂ), Complex.star_def, Complex.conj_mul', ← sq]
    exact div_self (pow_ne_zero 2 hw)
  simpa [unitCirclePhaseHom, norm_star] using eq_inv_of_mul_eq_one_right hmul

/-- `unitCirclePhaseHom` sends `-1 : ℂˣ` to `-1 : ℂˣ`. -/
theorem unitCirclePhaseHom_neg_one : unitCirclePhaseHom (-1 : ℂˣ) = -1 :=
  Units.ext (by simp [unitCirclePhaseHom])

/-- Integer-indexed unitary character $\varphi_n(r e^{i\theta}) = e^{in\theta}$ on
`(QuadraticAlgebra ℝ (-1) 0)ˣ`. -/
def archimedeanChar (n : ℤ) : (QuadraticAlgebra ℝ (-1) 0)ˣ →* ℂˣ where
  toFun z := (unitCirclePhaseHom (complexQuadUnitsEquiv z)) ^ n
  map_one' := by simp
  map_mul' _ _ := by rw [map_mul, map_mul, mul_zpow]

/-- Inverting `archimedeanChar n` negates the weight `n`. -/
theorem archimedeanChar_neg (n : ℤ) : archimedeanChar (-n) = (archimedeanChar n)⁻¹ := by
  apply MonoidHom.ext
  intro z
  simp [archimedeanChar, zpow_neg]

/-- Galois conjugation `star` sends `archimedeanChar n` to `archimedeanChar (-n)`. -/
theorem archimedeanChar_comp_star (n : ℤ) :
    (archimedeanChar n).comp starUnitsMulEquiv.toMonoidHom = archimedeanChar (-n) := by
  apply MonoidHom.ext
  intro z
  have hcs : complexQuadUnitsEquiv (star z) = star (complexQuadUnitsEquiv z) :=
    Units.ext (complexQuadAlgEquiv_star (z : QuadraticAlgebra ℝ (-1) 0))
  change (unitCirclePhaseHom (complexQuadUnitsEquiv (star z))) ^ n =
    (unitCirclePhaseHom (complexQuadUnitsEquiv z)) ^ (-n)
  rw [hcs, unitCirclePhaseHom_star, inv_zpow, zpow_neg]

/-- At `-1`, `archimedeanChar n` evaluates to `(-1) ^ n`. -/
theorem archimedeanChar_neg_one (n : ℤ) : archimedeanChar n (-1) = (-1 : ℂˣ) ^ n := by
  have hc : complexQuadUnitsEquiv (-1) = (-1 : ℂˣ) :=
    Units.ext (by simp [complexQuadUnitsEquiv, complexQuadAlgEquiv])
  change (unitCirclePhaseHom (complexQuadUnitsEquiv (-1))) ^ n = (-1 : ℂˣ) ^ n
  rw [hc, unitCirclePhaseHom_neg_one]

/-- Even-weight characters `archimedeanChar (2 * m)` are trivial on `ℝˣ`. -/
theorem archimedeanChar_even_trivial_on_real (m : ℤ) (c : ℝˣ) :
    archimedeanChar (2 * m)
        (Units.map (algebraMap ℝ (QuadraticAlgebra ℝ (-1) 0) : ℝ →* QuadraticAlgebra ℝ (-1) 0) c) =
      1 := by
  have hsq : ((c : ℂ) / Complex.ofReal (|(c : ℝ)|)) ^ 2 = 1 := by
    rw [div_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]
    exact div_self (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 c.ne_zero))
  have hunit_sq :
      (unitCirclePhaseHom (complexQuadUnitsEquiv
        (Units.map (algebraMap ℝ (QuadraticAlgebra ℝ (-1) 0) : ℝ →* QuadraticAlgebra ℝ (-1) 0)
          c))) ^ (2 : ℤ) = 1 :=
    Units.ext (by
      simpa [unitCirclePhaseHom, complexQuadUnitsEquiv, complexQuadAlgEquiv, Real.norm_eq_abs,
        zpow_two] using hsq)
  change (unitCirclePhaseHom _) ^ (2 * m) = 1
  rw [zpow_mul, hunit_sq, one_zpow]

/-- The family `n ↦ archimedeanChar n` is injective on `ℤ`. -/
theorem archimedeanChar_injective : Function.Injective archimedeanChar := by
  intro m n hmn
  by_contra hne
  set d : ℤ := m - n
  set k : ℕ := d.natAbs
  have hk_pos : 0 < k := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  set θ : ℝ := Real.pi / (2 * (k : ℝ))
  set w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (hw_norm.symm ▸ one_ne_zero)
  set z : (QuadraticAlgebra ℝ (-1) 0)ˣ := complexQuadUnitsEquiv.symm (Units.mk0 w hw_ne)
  have hphase : (unitCirclePhaseHom (complexQuadUnitsEquiv z) : ℂ) = w := by
    simp [z, unitCirclePhaseHom, hw_norm]
  have hpow_k : w ^ k = Complex.I := by
    rw [← Complex.exp_nat_mul]
    have hkc : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hexp : (k : ℂ) * ((θ : ℂ) * Complex.I) = (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast [θ]
      field_simp [hkc]
    rw [hexp, Complex.exp_pi_div_two_mul_I]
  have hd_eq_one : w ^ d = 1 := by
    have hm_eq_hn : (archimedeanChar m z : ℂ) = (archimedeanChar n z : ℂ) := by rw [hmn]
    have hm_val : (archimedeanChar m z : ℂ) = w ^ m := by simp [archimedeanChar, hphase]
    have hn_val : (archimedeanChar n z : ℂ) = w ^ n := by simp [archimedeanChar, hphase]
    rw [hm_val, hn_val] at hm_eq_hn
    rw [show d = m - n from rfl, zpow_sub₀ hw_ne, hm_eq_hn, div_self (zpow_ne_zero n hw_ne)]
  rcases Int.natAbs_eq d with hpos | hneg
  · rw [hpos, zpow_natCast, hpow_k] at hd_eq_one
    have him := congrArg Complex.im hd_eq_one
    norm_num at him
  · rw [hneg, zpow_neg, zpow_natCast, hpow_k] at hd_eq_one
    have him := congrArg Complex.im (inv_eq_one.mp hd_eq_one)
    norm_num at him

private theorem neg_one_zpow_eq_pow_natAbs_units (n : ℤ) :
    (-1 : ℂˣ) ^ n = (-1 : ℂˣ) ^ n.natAbs := by
  rcases Int.natAbs_eq n with h | h
  · conv_lhs => rw [h]
    exact zpow_natCast (-1 : ℂˣ) n.natAbs
  · conv_lhs => rw [h]
    rw [zpow_neg, zpow_natCast]
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_pow, show (-1 : ℂˣ) * (-1 : ℂˣ) = 1 from Units.ext (by norm_num), one_pow]

/-- Concrete `TateRootFactor` #3: Tate's archimedean complex root factor sending $\varphi_n$ to
$i^{|n|}$. -/
def archimedeanTateRootFactor : TateRootFactor ℝ (-1) where
  eps ξ := by
    classical
    exact if h : ∃ n : ℤ, ξ = archimedeanChar n then unitI ^ (Classical.choose h).natAbs
    else if ξ (-1) = 1 then 1 else unitI
  mul_inv_eq_at_neg_one ξ := by
    classical
    by_cases h : ∃ n : ℤ, ξ = archimedeanChar n
    · obtain ⟨n, rfl⟩ := h
      have h1 : ∃ k : ℤ, archimedeanChar n = archimedeanChar k := ⟨n, rfl⟩
      have h2 : ∃ k : ℤ, (archimedeanChar n)⁻¹ = archimedeanChar k :=
        ⟨-n, (archimedeanChar_neg n).symm⟩
      simp only [h1, h2, ↓reduceDIte]
      rw [archimedeanChar_injective (Classical.choose_spec h1).symm,
        archimedeanChar_injective ((archimedeanChar_neg n).trans (Classical.choose_spec h2)).symm,
        Int.natAbs_neg, ← pow_add, ← two_mul, pow_mul, unitI_sq, archimedeanChar_neg_one,
        neg_one_zpow_eq_pow_natAbs_units]
    · have hinv : ¬∃ n : ℤ, ξ⁻¹ = archimedeanChar n := fun ⟨n, hn⟩ =>
        h ⟨-n, by rw [archimedeanChar_neg, ← hn, inv_inv]⟩
      simp only [h, hinv, ↓reduceDIte, inv_apply_neg_one]
      rcases char_neg_one_units_eq_one_or_neg_one ξ with h1 | h1
      · simp [h1]
      · simp [h1, one_ne_neg_one_complexUnits.symm, ← sq, unitI_sq]
  galois_invariant ξ := by
    classical
    by_cases h : ∃ n : ℤ, ξ = archimedeanChar n
    · obtain ⟨n, rfl⟩ := h
      rw [archimedeanChar_comp_star]
      have h1 : ∃ k : ℤ, archimedeanChar (-n) = archimedeanChar k := ⟨-n, rfl⟩
      have h2 : ∃ k : ℤ, archimedeanChar n = archimedeanChar k := ⟨n, rfl⟩
      simp only [h1, h2, ↓reduceDIte]
      rw [archimedeanChar_injective (Classical.choose_spec h1).symm,
        archimedeanChar_injective (Classical.choose_spec h2).symm, Int.natAbs_neg]
    · have hstar : ¬∃ n : ℤ, ξ.comp starUnitsMulEquiv.toMonoidHom = archimedeanChar n := by
        rintro ⟨n, hn⟩
        apply h
        refine ⟨-n, ?_⟩
        have hcomp := congrArg (fun φ : (QuadraticAlgebra ℝ (-1) 0)ˣ →* ℂˣ =>
          φ.comp starUnitsMulEquiv.toMonoidHom) hn
        have hlhs :
            (ξ.comp starUnitsMulEquiv.toMonoidHom).comp starUnitsMulEquiv.toMonoidHom = ξ := by
          apply MonoidHom.ext
          intro z
          simp
        rwa [hlhs, archimedeanChar_comp_star] at hcomp
      have hneg : (ξ.comp starUnitsMulEquiv.toMonoidHom) (-1) = ξ (-1) := by
        simp [star_neg_one_units]
      simp only [hstar, h, ↓reduceDIte, hneg]

/-- On each unitary character `archimedeanChar n`, `archimedeanTateRootFactor` evaluates to
`i ^ |n|`. -/
theorem archimedeanTateRootFactor_eps_archimedeanChar (n : ℤ) :
    archimedeanTateRootFactor.eps (archimedeanChar n) = unitI ^ n.natAbs := by
  classical
  have h : ∃ k : ℤ, archimedeanChar n = archimedeanChar k := ⟨n, rfl⟩
  simp only [archimedeanTateRootFactor, h, ↓reduceDIte]
  rw [archimedeanChar_injective (Classical.choose_spec h).symm]

end TateFramework

/-! ### 3. Unconditional Principal-Series Base-Change Root-Number Theorem -/

section PrincipalSeries

/-- Twisted base-change character $\xi(z) = \mu(\mathrm{Nm}_{E/F}(z)) \cdot \chi(z)$ on
`(QuadraticAlgebra F d 0)ˣ`. -/
def principalBaseChangeChar {F : Type*} [CommRing F] {d : F}
    (μ : Fˣ →* ℂˣ) (χ : (QuadraticAlgebra F d 0)ˣ →* ℂˣ) :
    (QuadraticAlgebra F d 0)ˣ →* ℂˣ := (μ.comp normUnitsHom) * χ

/-- Pointwise evaluation formula for `principalBaseChangeChar`. -/
theorem principalBaseChangeChar_apply {F : Type*} [CommRing F] {d : F}
    (μ : Fˣ →* ℂˣ) (χ : (QuadraticAlgebra F d 0)ˣ →* ℂˣ) (z : (QuadraticAlgebra F d 0)ˣ) :
    principalBaseChangeChar μ χ z = μ (normUnitsHom z) * χ z := rfl

/-- At `-1`, `principalBaseChangeChar μ χ` equals `χ (-1)` since `norm(-1) = 1`. -/
@[simp]
theorem principalBaseChangeChar_neg_one {F : Type*} [CommRing F] {d : F}
    (μ : Fˣ →* ℂˣ) (χ : (QuadraticAlgebra F d 0)ˣ →* ℂˣ) :
    principalBaseChangeChar μ χ (-1) = χ (-1) := by simp [principalBaseChangeChar_apply]

/-- Central-character defect identity:
`ξ₁(z) · ξ₂(star z) = (μ₁ · μ₂ · χ|_{Fˣ})(normUnitsHom z)`. -/
theorem principalBaseChangeChar_mul_star_eq {F : Type*} [CommRing F] {d : F}
    (μ₁ μ₂ : Fˣ →* ℂˣ) (χ : (QuadraticAlgebra F d 0)ˣ →* ℂˣ) (z : (QuadraticAlgebra F d 0)ˣ) :
    principalBaseChangeChar μ₁ χ z * principalBaseChangeChar μ₂ χ (star z) =
      μ₁ (normUnitsHom z) * μ₂ (normUnitsHom z) *
        χ (Units.map (algebraMap F (QuadraticAlgebra F d 0) : F →* QuadraticAlgebra F d 0)
            (normUnitsHom z)) := by
  rw [principalBaseChangeChar_apply, principalBaseChangeChar_apply, normUnitsHom_star,
    ← mul_star_eq_unitsMap_normUnitsHom, map_mul]
  ac_rfl

/-- **Conjugate-duality identity**: under central-character compatibility,
`ξ₂(star z) = (ξ₁ z)⁻¹` for every `z : (QuadraticAlgebra F d 0)ˣ`. -/
theorem principalBaseChangeChar_star_eq_inv {F : Type*} [CommRing F] {d : F}
    {μ₁ μ₂ : Fˣ →* ℂˣ} {χ : (QuadraticAlgebra F d 0)ˣ →* ℂˣ}
    (hcentral : ∀ c : Fˣ, μ₁ c * μ₂ c *
      χ (Units.map (algebraMap F (QuadraticAlgebra F d 0) : F →* QuadraticAlgebra F d 0) c) = 1)
    (z : (QuadraticAlgebra F d 0)ˣ) :
    principalBaseChangeChar μ₂ χ (star z) = (principalBaseChangeChar μ₁ χ z)⁻¹ :=
  eq_inv_of_mul_eq_one_right
    ((principalBaseChangeChar_mul_star_eq μ₁ μ₂ χ z).trans (hcentral (normUnitsHom z)))

/-- Bundled homomorphism form of conjugate-duality: `ξ₂ ∘ σ = ξ₁⁻¹`. -/
theorem principalBaseChangeChar_comp_star_eq_inv {F : Type*} [CommRing F] {d : F}
    {μ₁ μ₂ : Fˣ →* ℂˣ} {χ : (QuadraticAlgebra F d 0)ˣ →* ℂˣ}
    (hcentral : ∀ c : Fˣ, μ₁ c * μ₂ c *
      χ (Units.map (algebraMap F (QuadraticAlgebra F d 0) : F →* QuadraticAlgebra F d 0) c) = 1) :
    (principalBaseChangeChar μ₂ χ).comp starUnitsMulEquiv.toMonoidHom =
      (principalBaseChangeChar μ₁ χ)⁻¹ := by
  apply MonoidHom.ext
  intro z
  exact principalBaseChangeChar_star_eq_inv hcentral z

/-- **Unconditional Principal-Series Root-Number Theorem** (Tunnell 1983; Yuan–Zhang–Zhang 2013,
§1.2.1): for every `TateRootFactor F d` and every compatible `(μ₁, μ₂, χ)`,
`ε(ξ₁) · ε(ξ₂) = χ(-1)`. -/
theorem principalBaseChangeEps_eq_charAtNegOne {F : Type*} [CommRing F] {d : F}
    (T : TateRootFactor F d) {μ₁ μ₂ : Fˣ →* ℂˣ} {χ : (QuadraticAlgebra F d 0)ˣ →* ℂˣ}
    (hcentral : ∀ c : Fˣ, μ₁ c * μ₂ c *
      χ (Units.map (algebraMap F (QuadraticAlgebra F d 0) : F →* QuadraticAlgebra F d 0) c) = 1) :
    T.eps (principalBaseChangeChar μ₁ χ) * T.eps (principalBaseChangeChar μ₂ χ) = χ (-1) := by
  rw [T.mul_eq_at_neg_one_of_comp_star_eq_inv (principalBaseChangeChar_comp_star_eq_inv hcentral),
    principalBaseChangeChar_neg_one]

/-- Saito–Tunnell comparison for principal series over any field `F` with `2` invertible:
`ε(ξ₁) · ε(ξ₂) = χ(-1) · (1, b)_F`, selecting split `M₂(F)` (`inv = +1`). -/
theorem principalBaseChangeEps_eq_charAtNegOne_mul_hilbertSymbol {F : Type*} [Field F]
    [Invertible (2 : F)] {d : F} (T : TateRootFactor F d) {μ₁ μ₂ : Fˣ →* ℂˣ}
    {χ : (QuadraticAlgebra F d 0)ˣ →* ℂˣ}
    (hcentral : ∀ c : Fˣ, μ₁ c * μ₂ c *
      χ (Units.map (algebraMap F (QuadraticAlgebra F d 0) : F →* QuadraticAlgebra F d 0) c) = 1)
    (b : Fˣ) :
    ((T.eps (principalBaseChangeChar μ₁ χ) * T.eps (principalBaseChangeChar μ₂ χ) : ℂˣ) : ℂ) =
      charAtNegOne χ * (((TauCeti.hilbertSymbol (1 : Fˣ) b : ℤˣ) : ℤ) : ℂ) := by
  rw [principalBaseChangeEps_eq_charAtNegOne T hcentral, TauCeti.hilbertSymbol_one_left]
  simp [charAtNegOne_def]

end PrincipalSeries

/-! ### 4. Non-Archimedean Steinberg Twist Root-Number Formula Across All Regimes -/

section Steinberg

section SingleLocalField

variable (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- A character `χ : Lˣ →* ℂˣ` is *unramified* when it vanishes on `𝒪[L]ˣ = unitFiltration L 0`. -/
def IsUnramifiedLocalChar (χ : Lˣ →* ℂˣ) : Prop :=
  ∀ u ∈ TauCeti.unitFiltration L 0, χ u = 1

/-- The trivial character of `Lˣ` is unramified. -/
theorem isUnramifiedLocalChar_one : IsUnramifiedLocalChar L (1 : Lˣ →* ℂˣ) := fun _ _ => rfl

/-- Unramifiedness is preserved under character inversion. -/
theorem isUnramifiedLocalChar_inv_iff (χ : Lˣ →* ℂˣ) :
    IsUnramifiedLocalChar L χ⁻¹ ↔ IsUnramifiedLocalChar L χ :=
  ⟨fun h u hu => inv_eq_one.mp (h u hu), fun h u hu => inv_eq_one.mpr (h u hu)⟩

/-- An unramified character takes the same value at every uniformizer of `L`. -/
theorem IsUnramifiedLocalChar.apply_eq_of_isUniformizer {χ : Lˣ →* ℂˣ}
    (hunram : IsUnramifiedLocalChar L χ) {ϖ₁ ϖ₂ : Lˣ}
    (h₁ : TauCeti.IsUniformizer L ϖ₁) (h₂ : TauCeti.IsUniformizer L ϖ₂) : χ ϖ₁ = χ ϖ₂ := by
  have hmem : ϖ₁ * ϖ₂⁻¹ ∈ TauCeti.unitFiltration L 0 := by
    rw [← TauCeti.ker_normalizedValuation, MonoidHom.mem_ker, map_mul, map_inv,
      (TauCeti.isUniformizer_def ϖ₁).mp h₁, (TauCeti.isUniformizer_def ϖ₂).mp h₂, mul_inv_cancel]
  have hq : χ (ϖ₁ * ϖ₂⁻¹) = 1 := hunram _ hmem
  rw [map_mul, map_inv] at hq
  exact eq_of_mul_inv_eq_one hq

/-- An unramified character with `χ ϖ = 1` at a uniformizer `ϖ` is globally trivial on `Lˣ`. -/
theorem IsUnramifiedLocalChar.eq_one_of_apply_uniformizer_eq_one {χ : Lˣ →* ℂˣ}
    (hunram : IsUnramifiedLocalChar L χ) {ϖ : Lˣ} (hϖ : TauCeti.IsUniformizer L ϖ)
    (hχϖ : χ ϖ = 1) : χ = 1 := by
  apply MonoidHom.ext
  intro z
  set n : ℤ := (TauCeti.normalizedValuation L z).toAdd
  have hu : z * ϖ ^ (-n) ∈ TauCeti.unitFiltration L 0 :=
    TauCeti.mul_zpow_neg_mem_unitFiltration_zero ((TauCeti.isUniformizer_def ϖ).mp hϖ) z
  have hz : z = (z * ϖ ^ (-n)) * ϖ ^ n := by
    rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  rw [hz, map_mul, map_zpow, hunram _ hu, hχϖ, one_zpow, mul_one, MonoidHom.one_apply]

/-- Deligne–Tate monodromy factor $\det(-\mathrm{Frob}_L \mid V_\chi^{I_L})$ of
$\mathrm{St}_L \otimes \chi$ (Tate 1979, (4.1.6)). -/
def steinbergMonodromyFactor (χ : Lˣ →* ℂˣ) : ℂˣ := by
  classical
  exact if IsUnramifiedLocalChar L χ then -χ (Classical.choose (TauCeti.exists_isUniformizer L))
  else 1

/-- Uniformizer-independent evaluation of `steinbergMonodromyFactor` on unramified characters. -/
theorem steinbergMonodromyFactor_of_unramified {χ : Lˣ →* ℂˣ}
    (hunram : IsUnramifiedLocalChar L χ) {ϖ : Lˣ} (hϖ : TauCeti.IsUniformizer L ϖ) :
    steinbergMonodromyFactor L χ = -χ ϖ := by
  classical
  simp only [steinbergMonodromyFactor, hunram, ↓reduceIte, neg_inj]
  exact IsUnramifiedLocalChar.apply_eq_of_isUniformizer L hunram
    (Classical.choose_spec (TauCeti.exists_isUniformizer L)) hϖ

/-- On ramified characters (`¬ IsUnramifiedLocalChar L χ`),
`steinbergMonodromyFactor L χ = 1`. -/
theorem steinbergMonodromyFactor_of_ramified {χ : Lˣ →* ℂˣ}
    (hram : ¬IsUnramifiedLocalChar L χ) : steinbergMonodromyFactor L χ = 1 := by
  classical
  simp [steinbergMonodromyFactor, hram]

/-- Local central root number $\varepsilon(1/2, \mathrm{St}_L \otimes \chi)$ over `L`. -/
def steinbergBaseChangeEps (χ : Lˣ →* ℂˣ) : ℂˣ := χ (-1) * steinbergMonodromyFactor L χ

/-- Untwisted Steinberg root number: $\varepsilon(1/2, \mathrm{St}_L) = -1$. -/
@[simp]
theorem steinbergBaseChangeEps_one : steinbergBaseChangeEps L (1 : Lˣ →* ℂˣ) = -1 := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer L
  rw [steinbergBaseChangeEps,
    steinbergMonodromyFactor_of_unramified L (isUnramifiedLocalChar_one L) hϖ]
  simp

/-- Weil–Deligne factorization relating `steinbergBaseChangeEps` to `TateRootFactor`. -/
theorem steinbergBaseChangeEps_eq_weil_mul_monodromy {F : Type*} [CommRing F] {d : F}
    (T : TateRootFactor F d) (e : QuadraticAlgebra F d 0 ≃+* L) (μ₀ : Fˣ →* ℂˣ)
    {χ : Lˣ →* ℂˣ}
    (htriv : ∀ c : Fˣ, χ (Units.map (e.toMonoidHom.comp
      (algebraMap F (QuadraticAlgebra F d 0) : F →* QuadraticAlgebra F d 0)) c) = 1) :
    let χ' := χ.comp (Units.map e.toMonoidHom)
    steinbergBaseChangeEps L χ =
      T.eps (principalBaseChangeChar μ₀ χ') * T.eps (principalBaseChangeChar μ₀⁻¹ χ') *
        steinbergMonodromyFactor L χ := by
  intro χ'
  have hcentral : ∀ c : Fˣ, μ₀ c * μ₀⁻¹ c *
      χ' (Units.map
        (algebraMap F (QuadraticAlgebra F d 0) : F →* QuadraticAlgebra F d 0) c) = 1 := by
    intro c
    rw [MonoidHom.inv_apply, mul_inv_cancel, one_mul]
    simpa [χ', Units.map_comp] using htriv c
  have hneg : χ' (-1) = χ (-1) := by
    change χ (Units.map e.toMonoidHom (-1)) = χ (-1)
    congr 1
    exact Units.ext (by simp)
  rw [principalBaseChangeEps_eq_charAtNegOne T hcentral, hneg, steinbergBaseChangeEps]

end SingleLocalField

section QuadraticFieldExtension

variable (F E : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
  [Algebra.IsQuadraticExtension F E]

/-- Every quadratic extension `E / F` of non-archimedean local fields is either inert (`e = 1`)
or totally ramified (`e = 2`). -/
theorem quadraticExtension_unramified_or_totallyRamified :
    TauCeti.IsUnramified F E ∨ TauCeti.IsTotallyRamified F E := by
  have hef := TauCeti.ramificationIndex_mul_inertiaDegree (K := F) (L := E)
  rw [Algebra.IsQuadraticExtension.finrank_eq_two F E] at hef
  have he_pos := TauCeti.ramificationIndex_pos (K := F) (L := E)
  have hf_pos := TauCeti.inertiaDegree_pos (K := F) (L := E)
  have hle : TauCeti.ramificationIndex F E ≤ 2 := by nlinarith
  have he12 : TauCeti.ramificationIndex F E = 1 ∨ TauCeti.ramificationIndex F E = 2 := by omega
  rcases he12 with he1 | he2
  · exact Or.inl ((TauCeti.isUnramified_iff_ramificationIndex_eq_one (K := F) (L := E)).mpr he1)
  · refine Or.inr ((TauCeti.isTotallyRamified_iff_ramificationIndex_eq_finrank
      (K := F) (L := E)).mpr ?_)
    rwa [Algebra.IsQuadraticExtension.finrank_eq_two F E]

omit [Algebra.IsQuadraticExtension F E] in
/-- **Inert regime (`e = 1, f = 2`)**: no nontrivial character of `Eˣ` trivial on `Fˣ` is
unramified. -/
theorem not_isUnramifiedLocalChar_of_inert_ne_one (hinert : TauCeti.IsUnramified F E)
    {χ : Eˣ →* ℂˣ} (htriv : ∀ c : Fˣ, χ (Units.map (algebraMap F E : F →* E) c) = 1)
    (hne : χ ≠ 1) : ¬IsUnramifiedLocalChar E χ := by
  intro hunram
  obtain ⟨ϖF, hϖF⟩ := TauCeti.exists_isUniformizer F
  set ϖE : Eˣ := Units.map (algebraMap F E : F →* E) ϖF
  have he1 : TauCeti.ramificationIndex F E = 1 :=
    (TauCeti.isUnramified_iff_ramificationIndex_eq_one (K := F) (L := E)).mp hinert
  have hϖE : TauCeti.IsUniformizer E ϖE := by
    rw [TauCeti.isUniformizer_def]
    have hval := TauCeti.normalizedValuation_algebraMap (K := F) (L := E) ϖF
    rwa [(TauCeti.isUniformizer_def ϖF).mp hϖF, he1, pow_one] at hval
  exact hne (IsUnramifiedLocalChar.eq_one_of_apply_uniformizer_eq_one E hunram hϖE (htriv ϖF))

omit [Algebra.IsQuadraticExtension F E] in
/-- **Inert Steinberg root-number formula**: on an inert quadratic extension `E / F`, every
`χ ≠ 1` with `χ|_{Fˣ} = 1` satisfies `steinbergBaseChangeEps E χ = 1`. -/
theorem steinbergBaseChangeEps_inert_of_ne_one (hinert : TauCeti.IsUnramified F E)
    {χ : Eˣ →* ℂˣ} (htriv : ∀ c : Fˣ, χ (Units.map (algebraMap F E : F →* E) c) = 1)
    (hne : χ ≠ 1) : steinbergBaseChangeEps E χ = 1 := by
  rw [steinbergBaseChangeEps, char_neg_one_eq_one_of_trivial_on_base htriv, one_mul,
    steinbergMonodromyFactor_of_ramified E
      (not_isUnramifiedLocalChar_of_inert_ne_one F E hinert htriv hne)]

/-- **Ramified regime (`e = 2, f = 1`)**: if `E / F` is totally ramified and `χ ≠ 1` is an
unramified character trivial on `Fˣ`, then `χ ϖE = -1` at every uniformizer `ϖE` of `E`. -/
theorem apply_uniformizer_eq_neg_one_of_ramified_unramifiedChar
    (hram_ext : TauCeti.IsTotallyRamified F E) {χ : Eˣ →* ℂˣ}
    (htriv : ∀ c : Fˣ, χ (Units.map (algebraMap F E : F →* E) c) = 1)
    (hne : χ ≠ 1) (hunram : IsUnramifiedLocalChar E χ) {ϖE : Eˣ}
    (hϖE : TauCeti.IsUniformizer E ϖE) : χ ϖE = -1 := by
  obtain ⟨ϖF, hϖF⟩ := TauCeti.exists_isUniformizer F
  set πF_E : Eˣ := Units.map (algebraMap F E : F →* E) ϖF
  have he2 : TauCeti.ramificationIndex F E = 2 := by
    rw [TauCeti.isTotallyRamified_iff_ramificationIndex_eq_finrank (K := F) (L := E)] at hram_ext
    rwa [Algebra.IsQuadraticExtension.finrank_eq_two F E] at hram_ext
  have hval_πF : TauCeti.normalizedValuation E πF_E = Multiplicative.ofAdd (2 : ℤ) := by
    have hval := TauCeti.normalizedValuation_algebraMap (K := F) (L := E) ϖF
    rw [(TauCeti.isUniformizer_def ϖF).mp hϖF, he2] at hval
    exact hval
  have hu : ϖE ^ 2 * πF_E⁻¹ ∈ TauCeti.unitFiltration E 0 := by
    rw [← TauCeti.ker_normalizedValuation, MonoidHom.mem_ker, map_mul, map_pow, map_inv,
      (TauCeti.isUniformizer_def ϖE).mp hϖE, hval_πF]
    rfl
  have hsq : ((χ ϖE : ℂˣ) : ℂ) ^ 2 = 1 := by
    have h1 : (χ ϖE) ^ 2 = 1 := by
      rw [← map_pow, show ϖE ^ 2 = (ϖE ^ 2 * πF_E⁻¹) * πF_E by rw [mul_assoc, inv_mul_cancel,
        mul_one], map_mul, hunram _ hu, one_mul]
      exact htriv ϖF
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun u : ℂˣ => (u : ℂ)) h1
  rcases sq_eq_one_iff.mp hsq with h1 | hneg1
  · exact absurd
      (IsUnramifiedLocalChar.eq_one_of_apply_uniformizer_eq_one E hunram hϖE (Units.ext h1)) hne
  · exact Units.ext (by simpa only [Units.val_neg, Units.val_one] using hneg1)

/-- **Ramified Steinberg root-number formula**: on a totally ramified quadratic extension `E / F`,
every `χ ≠ 1` with `χ|_{Fˣ} = 1` gives `steinbergBaseChangeEps E χ = 1`. -/
theorem steinbergBaseChangeEps_ramified_of_ne_one (hram_ext : TauCeti.IsTotallyRamified F E)
    {χ : Eˣ →* ℂˣ} (htriv : ∀ c : Fˣ, χ (Units.map (algebraMap F E : F →* E) c) = 1)
    (hne : χ ≠ 1) : steinbergBaseChangeEps E χ = 1 := by
  rw [steinbergBaseChangeEps, char_neg_one_eq_one_of_trivial_on_base htriv, one_mul]
  by_cases hunram : IsUnramifiedLocalChar E χ
  · obtain ⟨ϖE, hϖE⟩ := TauCeti.exists_isUniformizer E
    rw [steinbergMonodromyFactor_of_unramified E hunram hϖE,
      apply_uniformizer_eq_neg_one_of_ramified_unramifiedChar F E hram_ext htriv hne hunram hϖE,
      neg_neg]
  · exact steinbergMonodromyFactor_of_ramified E hunram

/-- **Unified Nonsplit Steinberg Twist Theorem**: for every quadratic field extension `E / F` of
non-archimedean local fields and every `χ ≠ 1` trivial on `Fˣ`,
`steinbergBaseChangeEps E χ = 1`. -/
theorem steinbergBaseChangeEps_of_ne_one {χ : Eˣ →* ℂˣ}
    (htriv : ∀ c : Fˣ, χ (Units.map (algebraMap F E : F →* E) c) = 1) (hne : χ ≠ 1) :
    steinbergBaseChangeEps E χ = 1 := by
  rcases quadraticExtension_unramified_or_totallyRamified F E with hinert | hram
  · exact steinbergBaseChangeEps_inert_of_ne_one F E hinert htriv hne
  · exact steinbergBaseChangeEps_ramified_of_ne_one F E hram htriv hne

/-- **Complete Nonsplit Steinberg Dichotomy** (Tunnell 1983; Saito 1993): on any quadratic field
extension `E / F` of non-archimedean local fields and `χ` with `χ|_{Fˣ} = 1`,
`steinbergBaseChangeEps E χ` is `-1` at `χ = 1` and `+1` for all `χ ≠ 1`. -/
theorem steinbergBaseChangeEps_dichotomy {χ : Eˣ →* ℂˣ}
    (htriv : ∀ c : Fˣ, χ (Units.map (algebraMap F E : F →* E) c) = 1) :
    (χ = 1 → steinbergBaseChangeEps E χ = -1) ∧ (χ ≠ 1 → steinbergBaseChangeEps E χ = 1) :=
  ⟨fun h => h ▸ steinbergBaseChangeEps_one E, steinbergBaseChangeEps_of_ne_one F E htriv⟩

/-- On a nonsplit quadratic extension `E / F` with `χ|_{Fˣ} = 1`,
`steinbergBaseChangeEps E χ = -1 ↔ χ = 1`. -/
theorem steinbergBaseChangeEps_eq_neg_one_iff {χ : Eˣ →* ℂˣ}
    (htriv : ∀ c : Fˣ, χ (Units.map (algebraMap F E : F →* E) c) = 1) :
    steinbergBaseChangeEps E χ = -1 ↔ χ = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ steinbergBaseChangeEps_one E⟩
  by_contra hne
  exact one_ne_neg_one_complexUnits ((steinbergBaseChangeEps_of_ne_one F E htriv hne).symm.trans h)

end QuadraticFieldExtension

section SplitSteinberg

variable (F : Type*) [Field F]

/-- First component character `x ↦ χ(x, 1)` of `χ : (F × F)ˣ →* ℂˣ`. -/
def splitLeftChar (χ : (F × F)ˣ →* ℂˣ) : Fˣ →* ℂˣ :=
  χ.comp ((MulEquiv.prodUnits (M := F) (N := F)).symm.toMonoidHom.comp (MonoidHom.inl Fˣ Fˣ))

/-- Second component character `y ↦ χ(1, y)` of `χ : (F × F)ˣ →* ℂˣ`. -/
def splitRightChar (χ : (F × F)ˣ →* ℂˣ) : Fˣ →* ℂˣ :=
  χ.comp ((MulEquiv.prodUnits (M := F) (N := F)).symm.toMonoidHom.comp (MonoidHom.inr Fˣ Fˣ))

/-- When `χ : (F × F)ˣ →* ℂˣ` vanishes on diagonal `Fˣ`,
`splitRightChar F χ = (splitLeftChar F χ)⁻¹`. -/
theorem splitRightChar_eq_inv_of_trivial_on_diag {χ : (F × F)ˣ →* ℂˣ}
    (htriv : ∀ c : Fˣ,
      χ (Units.map (RingHom.prod (RingHom.id F) (RingHom.id F) : F →* F × F) c) = 1) :
    splitRightChar F χ = (splitLeftChar F χ)⁻¹ := by
  apply MonoidHom.ext
  intro c
  apply eq_inv_of_mul_eq_one_right
  dsimp only [splitLeftChar, splitRightChar, MonoidHom.comp_apply]
  rw [← map_mul, ← map_mul]
  have hdiag :
      (MulEquiv.prodUnits (M := F) (N := F)).symm.toMonoidHom
          (MonoidHom.inl Fˣ Fˣ c * MonoidHom.inr Fˣ Fˣ c) =
        Units.map (RingHom.prod (RingHom.id F) (RingHom.id F) : F →* F × F) c := by
    rw [show MonoidHom.inl Fˣ Fˣ c * MonoidHom.inr Fˣ Fˣ c = (c, c) by simp]
    exact Units.ext rfl
  rw [hdiag]
  exact htriv c

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Split Steinberg base-change root number on `E = F × F`. -/
def splitSteinbergBaseChangeEps (χ : (F × F)ˣ →* ℂˣ) : ℂˣ :=
  steinbergBaseChangeEps F (splitLeftChar F χ) * steinbergBaseChangeEps F (splitRightChar F χ)

/-- **Split Steinberg Root-Number Theorem**: on `E = F × F`, every `χ` trivial on diagonal `Fˣ`
(including `χ = 1`) satisfies `splitSteinbergBaseChangeEps F χ = 1`, matching
`inv(M₂(F)) = +1`. -/
theorem splitSteinbergBaseChangeEps_eq_one {χ : (F × F)ˣ →* ℂˣ}
    (htriv : ∀ c : Fˣ,
      χ (Units.map (RingHom.prod (RingHom.id F) (RingHom.id F) : F →* F × F) c) = 1) :
    splitSteinbergBaseChangeEps F χ = 1 := by
  rw [splitSteinbergBaseChangeEps, splitRightChar_eq_inv_of_trivial_on_diag F htriv]
  set η := splitLeftChar F χ
  rw [steinbergBaseChangeEps, steinbergBaseChangeEps, inv_apply_neg_one]
  have hmon : steinbergMonodromyFactor F η * steinbergMonodromyFactor F η⁻¹ = 1 := by
    by_cases hunram : IsUnramifiedLocalChar F η
    · obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer F
      rw [steinbergMonodromyFactor_of_unramified F hunram hϖ,
        steinbergMonodromyFactor_of_unramified F ((isUnramifiedLocalChar_inv_iff F η).mpr hunram)
          hϖ,
        neg_mul_neg]
      exact mul_inv_cancel (η ϖ)
    · rw [steinbergMonodromyFactor_of_ramified F hunram,
        steinbergMonodromyFactor_of_ramified F (mt (isUnramifiedLocalChar_inv_iff F η).mp hunram),
        mul_one]
  calc
    η (-1) * steinbergMonodromyFactor F η * (η (-1) * steinbergMonodromyFactor F η⁻¹) =
        (η (-1)) ^ 2 * (steinbergMonodromyFactor F η * steinbergMonodromyFactor F η⁻¹) := by
      rw [sq]
      ac_rfl
    _ = 1 := by rw [char_neg_one_sq, hmon, mul_one]

end SplitSteinberg

end Steinberg

/-! ### 5. Exact Archimedean Discrete-Series Tate Root-Number Theorem -/

section ArchimedeanDiscreteSeries

/-- Tate's archimedean complex root number
$\varepsilon(1/2, \varphi_n, \psi_{\mathbb{C}}) = i^{|n|}$ (Tate 1979, (3.2.5)). -/
def tateComplexEps (n : ℤ) : ℂ := Complex.I ^ n.natAbs

/-- At weight `0`, `tateComplexEps 0 = 1`. -/
@[simp]
theorem tateComplexEps_zero : tateComplexEps 0 = 1 := by simp [tateComplexEps]

/-- Complex-conjugation Galois invariance `tateComplexEps (-n) = tateComplexEps n`. -/
@[simp]
theorem tateComplexEps_neg (n : ℤ) : tateComplexEps (-n) = tateComplexEps n := by
  simp [tateComplexEps, Int.natAbs_neg]

/-- `tateComplexEps n` agrees with `archimedeanTateRootFactor.eps (archimedeanChar n)` in `ℂ`. -/
theorem tateComplexEps_eq_archimedeanTateRootFactor (n : ℤ) :
    tateComplexEps n = ((archimedeanTateRootFactor.eps (archimedeanChar n) : ℂˣ) : ℂ) := by
  rw [archimedeanTateRootFactor_eps_archimedeanChar, Units.val_pow_eq_pow_val]
  rfl

/-- Tate functional-equation duality: `tateComplexEps n * tateComplexEps (-n) = (-1) ^ n`. -/
theorem tateComplexEps_mul_neg (n : ℤ) :
    tateComplexEps n * tateComplexEps (-n) = (-1 : ℂ) ^ n := by
  rw [tateComplexEps_eq_archimedeanTateRootFactor n,
    tateComplexEps_eq_archimedeanTateRootFactor (-n), archimedeanChar_neg, ← Units.val_mul,
    archimedeanTateRootFactor.mul_inv_eq_at_neg_one, archimedeanChar_neg_one,
    Units.val_zpow_eq_zpow_val]
  simp

/-- Angular evaluation form: `tateComplexEps n * tateComplexEps (-n) = exp(i n π)`. -/
theorem tateComplexEps_mul_neg_eq_exp (n : ℤ) :
    tateComplexEps n * tateComplexEps (-n) = Complex.exp ((n : ℂ) * (Complex.I * Real.pi)) := by
  rw [tateComplexEps_mul_neg, Complex.exp_int_mul, mul_comm Complex.I, Complex.exp_pi_mul_I]

/-- Central root number $\varepsilon(1/2, \mathcal{D}_{2k,\mathbb{C}} \otimes \chi_m)$ of the
weight-$2k$ discrete series $\mathcal{D}_{2k}$ ($k \ge 1$) twisted by $\chi_m$ ($\varphi_{2m}$). -/
def discreteSeriesRootNumber (k : ℕ) (m : ℤ) : ℂ :=
  tateComplexEps (2 * m + (2 * (k : ℤ) - 1)) * tateComplexEps (2 * m - (2 * (k : ℤ) - 1))

/-- Parity symmetry `discreteSeriesRootNumber k (-m) = discreteSeriesRootNumber k m`. -/
@[simp]
theorem discreteSeriesRootNumber_neg (k : ℕ) (m : ℤ) :
    discreteSeriesRootNumber k (-m) = discreteSeriesRootNumber k m := by
  dsimp only [discreteSeriesRootNumber]
  have h1 : 2 * (-m) + (2 * (k : ℤ) - 1) = -(2 * m - (2 * (k : ℤ) - 1)) := by ring
  have h2 : 2 * (-m) - (2 * (k : ℤ) - 1) = -(2 * m + (2 * (k : ℤ) - 1)) := by ring
  rw [h1, h2, tateComplexEps_neg, tateComplexEps_neg, mul_comm]

/-- **Inside the weight window (`|m| < k`)**: `discreteSeriesRootNumber k m = -1`. -/
theorem discreteSeriesRootNumber_of_natAbs_lt {k : ℕ} {m : ℤ} (hk : 1 ≤ k) (hm : m.natAbs < k) :
    discreteSeriesRootNumber k m = -1 := by
  dsimp only [discreteSeriesRootNumber, tateComplexEps]
  rw [← pow_add]
  have hexp :
      (2 * m + (2 * (k : ℤ) - 1)).natAbs + (2 * m - (2 * (k : ℤ) - 1)).natAbs =
        4 * (k - 1) + 2 := by omega
  rw [hexp, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul, Complex.I_sq]

/-- **Definite quaternion selection (`|m| < k`)**: root number equals `(-1, -1)_ℝ = -1`, selecting
Hamilton's definite quaternions `ℍ[ℝ, -1, -1]`. -/
theorem discreteSeriesRootNumber_eq_hilbertSymbol_hamilton {k : ℕ} {m : ℤ}
    (hk : 1 ≤ k) (hm : m.natAbs < k) :
    discreteSeriesRootNumber k m =
      (((TauCeti.hilbertSymbol (-1 : ℝˣ) (-1 : ℝˣ) : ℤˣ) : ℤ) : ℂ) := by
  rw [discreteSeriesRootNumber_of_natAbs_lt hk hm, TauCeti.hilbertSymbol_real]
  simp

/-- **Outside the weight window (`|m| ≥ k`)**: `discreteSeriesRootNumber k m = 1`. -/
theorem discreteSeriesRootNumber_of_le_natAbs {k : ℕ} {m : ℤ} (hk : 1 ≤ k) (hm : k ≤ m.natAbs) :
    discreteSeriesRootNumber k m = 1 := by
  dsimp only [discreteSeriesRootNumber, tateComplexEps]
  rw [← pow_add]
  have hexp :
      (2 * m + (2 * (k : ℤ) - 1)).natAbs + (2 * m - (2 * (k : ℤ) - 1)).natAbs =
        4 * m.natAbs := by omega
  rw [hexp, pow_mul, Complex.I_pow_four, one_pow]

/-- **Indefinite matrix selection (`|m| ≥ k`)**: root number equals `(1, -1)_ℝ = +1`, selecting
`M₂(ℝ)`. -/
theorem discreteSeriesRootNumber_eq_hilbertSymbol_split {k : ℕ} {m : ℤ}
    (hk : 1 ≤ k) (hm : k ≤ m.natAbs) :
    discreteSeriesRootNumber k m =
      (((TauCeti.hilbertSymbol (1 : ℝˣ) (-1 : ℝˣ) : ℤˣ) : ℤ) : ℂ) := by
  rw [discreteSeriesRootNumber_of_le_natAbs hk hm, TauCeti.hilbertSymbol_one_left]
  simp

/-- **Exact Archimedean Discrete-Series Root-Number Dichotomy**. -/
theorem archimedeanDiscreteRootNumber {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    discreteSeriesRootNumber k m = if m.natAbs < k then -1 else 1 := by
  split_ifs with hm
  · exact discreteSeriesRootNumber_of_natAbs_lt hk hm
  · exact discreteSeriesRootNumber_of_le_natAbs hk (Nat.le_of_not_lt hm)

/-- Unified Hilbert-symbol form of `archimedeanDiscreteRootNumber` across all `(k, m)`. -/
theorem archimedeanDiscreteRootNumber_hilbertSymbol {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    discreteSeriesRootNumber k m =
      if m.natAbs < k then (((TauCeti.hilbertSymbol (-1 : ℝˣ) (-1 : ℝˣ) : ℤˣ) : ℤ) : ℂ)
      else (((TauCeti.hilbertSymbol (1 : ℝˣ) (-1 : ℝˣ) : ℤˣ) : ℤ) : ℂ) := by
  split_ifs with hm
  · exact discreteSeriesRootNumber_eq_hilbertSymbol_hamilton hk hm
  · exact discreteSeriesRootNumber_eq_hilbertSymbol_split hk (Nat.le_of_not_lt hm)

/-- Weight-`2` central Heegner point (`k = 1, m = 0`): root number `-1`. -/
theorem discreteSeriesRootNumber_one_zero : discreteSeriesRootNumber 1 0 = -1 :=
  discreteSeriesRootNumber_of_natAbs_lt (Nat.le_refl 1) (by decide)

/-- Weight-`2` first Maass-raising shift (`k = 1, m = 1`): root number `+1`. -/
theorem discreteSeriesRootNumber_one_one : discreteSeriesRootNumber 1 1 = 1 :=
  discreteSeriesRootNumber_of_le_natAbs (Nat.le_refl 1) (by decide)

/-- Weight-`4` interior twist (`k = 2, m = 1`): root number `-1`. -/
theorem discreteSeriesRootNumber_two_one : discreteSeriesRootNumber 2 1 = -1 :=
  discreteSeriesRootNumber_of_natAbs_lt (by decide) (by decide)

/-- Weight-`4` negative interior twist (`k = 2, m = -1`): root number `-1`. -/
theorem discreteSeriesRootNumber_two_neg_one : discreteSeriesRootNumber 2 (-1) = -1 :=
  discreteSeriesRootNumber_of_natAbs_lt (by decide) (by decide)

/-- Weight-`4` boundary twist (`k = 2, m = 2`): root number `+1`. -/
theorem discreteSeriesRootNumber_two_two : discreteSeriesRootNumber 2 2 = 1 :=
  discreteSeriesRootNumber_of_le_natAbs (by decide) (by decide)

/-- Weight-`4` negative boundary twist (`k = 2, m = -2`): root number `+1`. -/
theorem discreteSeriesRootNumber_two_neg_two : discreteSeriesRootNumber 2 (-2) = 1 :=
  discreteSeriesRootNumber_of_le_natAbs (by decide) (by decide)

end ArchimedeanDiscreteSeries

/-! ### 6. Saito–Tunnell Hasse Sign Selector and Sharpness of Both Hypotheses -/

section SaitoTunnellSelector

/-- Target Hasse invariant `inv(B) = χ(-1) · ε(1/2, π_E ⊗ χ) ∈ ℤˣ` selected by Saito–Tunnell. -/
def saitoTunnellTargetInv (ε_val χ_neg_one : ℤˣ) : ℤˣ := χ_neg_one * ε_val

/-- Defining formula for `saitoTunnellTargetInv`. -/
theorem saitoTunnellTargetInv_def (ε_val χ_neg_one : ℤˣ) :
    saitoTunnellTargetInv ε_val χ_neg_one = χ_neg_one * ε_val := rfl

/-- When `χ(-1) = 1`, the target Hasse invariant equals `ε_val`. -/
@[simp]
theorem saitoTunnellTargetInv_one_right (ε_val : ℤˣ) :
    saitoTunnellTargetInv ε_val 1 = ε_val := one_mul ε_val

/-- When `ε_val = χ_neg_one`, the target Hasse invariant is `1` (`M₂(F)`). -/
@[simp]
theorem saitoTunnellTargetInv_self (u : ℤˣ) : saitoTunnellTargetInv u u = 1 :=
  Int.units_mul_self u

/-- `saitoTunnellTargetInv` is an involution in its first argument for fixed `χ_neg_one`. -/
@[simp]
theorem saitoTunnellTargetInv_involutive (ε_val χ_neg_one : ℤˣ) :
    saitoTunnellTargetInv (saitoTunnellTargetInv ε_val χ_neg_one) χ_neg_one = ε_val := by
  rw [saitoTunnellTargetInv_def, saitoTunnellTargetInv_def, ← mul_assoc,
    Int.units_mul_self, one_mul]

/-- **Saito–Tunnell Sign-Selection Equivalence**:
`ε_val = χ_neg_one * inv_B ↔ inv_B = saitoTunnellTargetInv ε_val χ_neg_one`. -/
theorem saitoTunnell_inv_iff (ε_val χ_neg_one inv_B : ℤˣ) :
    ε_val = χ_neg_one * inv_B ↔ inv_B = saitoTunnellTargetInv ε_val χ_neg_one := by
  rw [saitoTunnellTargetInv_def]
  exact ⟨fun h => by rw [h, ← mul_assoc, Int.units_mul_self, one_mul],
    fun h => by rw [h, ← mul_assoc, Int.units_mul_self, one_mul]⟩

/-- Unique Hasse-invariant selection in `ℤˣ`. -/
theorem existsUnique_saitoTunnell_inv (ε_val χ_neg_one : ℤˣ) :
    ∃! inv_B : ℤˣ, ε_val = χ_neg_one * inv_B :=
  ⟨saitoTunnellTargetInv ε_val χ_neg_one, (saitoTunnell_inv_iff _ _ _).mpr rfl,
    fun _ hy => (saitoTunnell_inv_iff _ _ _).mp hy⟩

/-- Exclusive dichotomy between `inv(M₂(F)) = +1` and `inv(D) = -1`. -/
theorem saitoTunnell_split_xor_division (ε_val χ_neg_one : ℤˣ) :
    (ε_val = χ_neg_one * (1 : ℤˣ) ∧ ε_val ≠ χ_neg_one * (-1 : ℤˣ)) ∨
      (ε_val = χ_neg_one * (-1 : ℤˣ) ∧ ε_val ≠ χ_neg_one * (1 : ℤˣ)) := by
  rcases Int.units_eq_one_or (saitoTunnellTargetInv ε_val χ_neg_one) with h1 | hneg1
  · exact Or.inl ⟨(saitoTunnell_inv_iff _ _ _).mpr h1.symm,
      fun hc => absurd (((saitoTunnell_inv_iff _ _ _).mp hc).trans h1) (by decide)⟩
  · exact Or.inr ⟨(saitoTunnell_inv_iff _ _ _).mpr hneg1.symm,
      fun hc => absurd (((saitoTunnell_inv_iff _ _ _).mp hc).trans hneg1) (by decide)⟩

/-- Quaternion splitting vs. division selection via `TauCeti.hilbertSymbol`. -/
theorem saitoTunnell_quaternion_dichotomy {F : Type*} [Field F] [Invertible (2 : F)]
    (a b : Fˣ) (ε_val χ_neg_one : ℤˣ)
    (hmatch : ε_val = χ_neg_one * TauCeti.hilbertSymbol a b) :
    (saitoTunnellTargetInv ε_val χ_neg_one = 1 ↔
        Nonempty (ℍ[F, (a : F), (b : F)] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F)) ∧
      (saitoTunnellTargetInv ε_val χ_neg_one = -1 ↔
        ∀ x : ℍ[F, (a : F), (b : F)], x ≠ 0 → IsUnit x) := by
  have hinv : TauCeti.hilbertSymbol a b = saitoTunnellTargetInv ε_val χ_neg_one :=
    (saitoTunnell_inv_iff _ _ _).mp hmatch
  rw [← hinv, TauCeti.hilbertSymbol_eq_one_iff_nonempty_algEquiv_matrix,
    TauCeti.hilbertSymbol_eq_neg_one_iff_forall_isUnit]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Anti-Galois sharpness: if `ε` satisfies Tate duality while `ε(ξ₂ ∘ σ) = -ε(ξ₂)`, then
`ε(ξ₁) · ε(ξ₂) = -χ(-1) ≠ χ(-1)`. -/
theorem principalBaseChangeEps_neg_of_antiGalois {F : Type*} [CommRing F] {d : F}
    (ε : ((QuadraticAlgebra F d 0)ˣ →* ℂˣ) → ℂˣ)
    (hduality : ∀ ξ, ε ξ * ε ξ⁻¹ = ξ (-1))
    {μ₁ μ₂ : Fˣ →* ℂˣ} {χ : (QuadraticAlgebra F d 0)ˣ →* ℂˣ}
    (hcentral : ∀ c : Fˣ, μ₁ c * μ₂ c *
      χ (Units.map (algebraMap F (QuadraticAlgebra F d 0) : F →* QuadraticAlgebra F d 0) c) = 1)
    (hanti : ε ((principalBaseChangeChar μ₂ χ).comp starUnitsMulEquiv.toMonoidHom) =
      -ε (principalBaseChangeChar μ₂ χ)) :
    ε (principalBaseChangeChar μ₁ χ) * ε (principalBaseChangeChar μ₂ χ) = -χ (-1) ∧
      ε (principalBaseChangeChar μ₁ χ) * ε (principalBaseChangeChar μ₂ χ) ≠ χ (-1) := by
  have hprod : ε (principalBaseChangeChar μ₁ χ) * ε (principalBaseChangeChar μ₂ χ) = -χ (-1) := by
    have hneg_eq : ε (principalBaseChangeChar μ₂ χ) =
        -ε ((principalBaseChangeChar μ₂ χ).comp starUnitsMulEquiv.toMonoidHom) := by
      rw [hanti, neg_neg]
    rw [hneg_eq, mul_neg, principalBaseChangeChar_comp_star_eq_inv hcentral, hduality,
      principalBaseChangeChar_neg_one]
  refine ⟨hprod, fun heq => ?_⟩
  have hval := congrArg (fun u : ℂˣ => (u : ℂ)) (hprod.symm.trans heq)
  simp only [Units.val_neg] at hval
  exact (χ (-1)).ne_zero (by linear_combination -hval / 2)

/-- Concrete non-trace root-number assignment on `(QuadraticAlgebra ℝ (-1) 0)ˣ`. -/
def nonTraceTateEps (ξ : (QuadraticAlgebra ℝ (-1) 0)ˣ →* ℂˣ) : ℂˣ := by
  classical
  exact if h : ∃ n : ℤ, ξ = archimedeanChar n then
    let n := Classical.choose h
    if 0 < n then unitI * unitI ^ n.natAbs
    else if n < 0 then (-unitI) * unitI ^ n.natAbs
    else 1
  else archimedeanTateRootFactor.eps ξ

private theorem nonTraceTateEps_archimedeanChar (n : ℤ) :
    nonTraceTateEps (archimedeanChar n) =
      if 0 < n then unitI * unitI ^ n.natAbs
      else if n < 0 then (-unitI) * unitI ^ n.natAbs else 1 := by
  classical
  have h : ∃ k : ℤ, archimedeanChar n = archimedeanChar k := ⟨n, rfl⟩
  simp only [nonTraceTateEps, h, ↓reduceDIte]
  rw [archimedeanChar_injective (Classical.choose_spec h).symm]

/-- `nonTraceTateEps` satisfies Tate functional-equation duality globally for all `ξ`. -/
theorem nonTraceTateEps_mul_inv (ξ : (QuadraticAlgebra ℝ (-1) 0)ˣ →* ℂˣ) :
    nonTraceTateEps ξ * nonTraceTateEps ξ⁻¹ = ξ (-1) := by
  classical
  by_cases h : ∃ n : ℤ, ξ = archimedeanChar n
  · obtain ⟨n, rfl⟩ := h
    rw [← archimedeanChar_neg, nonTraceTateEps_archimedeanChar, nonTraceTateEps_archimedeanChar]
    have hi_cancel : unitI * (-unitI) = 1 := by rw [mul_neg, ← sq, unitI_sq, neg_neg]
    rcases lt_trichotomy 0 n with hpos | rfl | hneg
    · have hneg_n : -n < 0 := neg_lt_zero.mpr hpos
      simp only [hpos, not_lt.mpr hneg_n.le, hneg_n, ↓reduceIte, Int.natAbs_neg]
      calc
        unitI * unitI ^ n.natAbs * (-unitI * unitI ^ n.natAbs) =
            (unitI * -unitI) * (unitI ^ n.natAbs * unitI ^ n.natAbs) := by ac_rfl
        _ = (archimedeanChar n) (-1) := by
          rw [hi_cancel, one_mul, ← pow_add, ← two_mul, pow_mul, unitI_sq,
            archimedeanChar_neg_one, neg_one_zpow_eq_pow_natAbs_units]
    · simp [archimedeanChar_neg_one]
    · have hpos_neg : 0 < -n := neg_pos.mpr hneg
      simp only [not_lt.mpr hneg.le, hneg, hpos_neg, ↓reduceIte, Int.natAbs_neg]
      calc
        -unitI * unitI ^ n.natAbs * (unitI * unitI ^ n.natAbs) =
            (unitI * -unitI) * (unitI ^ n.natAbs * unitI ^ n.natAbs) := by ac_rfl
        _ = (archimedeanChar n) (-1) := by
          rw [hi_cancel, one_mul, ← pow_add, ← two_mul, pow_mul, unitI_sq,
            archimedeanChar_neg_one, neg_one_zpow_eq_pow_natAbs_units]
  · have hinv : ¬∃ n : ℤ, ξ⁻¹ = archimedeanChar n := fun ⟨n, hn⟩ =>
      h ⟨-n, by rw [archimedeanChar_neg, ← hn, inv_inv]⟩
    simp only [nonTraceTateEps, h, hinv, ↓reduceDIte]
    exact archimedeanTateRootFactor.mul_inv_eq_at_neg_one ξ

/-- Concrete sharpness witness for trace-character Galois invariance on `E = ℂ`. -/
theorem nonTraceTateEps_principal_ne_charAtNegOne :
    let χ := archimedeanChar 2
    let ξ₁ := principalBaseChangeChar (1 : ℝˣ →* ℂˣ) χ
    let ξ₂ := principalBaseChangeChar (1 : ℝˣ →* ℂˣ) χ
    (∀ c : ℝˣ, (1 : ℝˣ →* ℂˣ) c * (1 : ℝˣ →* ℂˣ) c *
        χ (Units.map (algebraMap ℝ (QuadraticAlgebra ℝ (-1) 0) :
            ℝ →* QuadraticAlgebra ℝ (-1) 0) c) = 1) ∧
      nonTraceTateEps (ξ₂.comp starUnitsMulEquiv.toMonoidHom) = -nonTraceTateEps ξ₂ ∧
      nonTraceTateEps ξ₁ * nonTraceTateEps ξ₂ = -χ (-1) ∧
      nonTraceTateEps ξ₁ * nonTraceTateEps ξ₂ ≠ χ (-1) := by
  intro χ ξ₁ ξ₂
  have hcentral : ∀ c : ℝˣ, (1 : ℝˣ →* ℂˣ) c * (1 : ℝˣ →* ℂˣ) c *
      χ (Units.map (algebraMap ℝ (QuadraticAlgebra ℝ (-1) 0) :
          ℝ →* QuadraticAlgebra ℝ (-1) 0) c) = 1 :=
    fun c => by simpa [χ] using archimedeanChar_even_trivial_on_real 1 c
  have hξ₂_eq : ξ₂ = archimedeanChar 2 := by
    apply MonoidHom.ext
    intro z
    simp [ξ₂, χ, principalBaseChangeChar_apply]
  have hanti : nonTraceTateEps (ξ₂.comp starUnitsMulEquiv.toMonoidHom) = -nonTraceTateEps ξ₂ := by
    rw [hξ₂_eq, archimedeanChar_comp_star, nonTraceTateEps_archimedeanChar,
      nonTraceTateEps_archimedeanChar]
    simp [neg_mul]
  obtain ⟨hprod, hne⟩ :=
    principalBaseChangeEps_neg_of_antiGalois nonTraceTateEps nonTraceTateEps_mul_inv hcentral hanti
  exact ⟨hcentral, hanti, hprod, hne⟩

/-- Failure criterion for conjugate-duality: `ξ₂(star z) ≠ (ξ₁ z)⁻¹` iff
`(μ₁ · μ₂ · χ|_{Fˣ})(normUnitsHom z) ≠ 1`. -/
theorem principalBaseChangeChar_star_ne_inv_iff {F : Type*} [CommRing F] {d : F}
    (μ₁ μ₂ : Fˣ →* ℂˣ) (χ : (QuadraticAlgebra F d 0)ˣ →* ℂˣ) (z : (QuadraticAlgebra F d 0)ˣ) :
    principalBaseChangeChar μ₂ χ (star z) ≠ (principalBaseChangeChar μ₁ χ z)⁻¹ ↔
      μ₁ (normUnitsHom z) * μ₂ (normUnitsHom z) *
        χ (Units.map (algebraMap F (QuadraticAlgebra F d 0) : F →* QuadraticAlgebra F d 0)
            (normUnitsHom z)) ≠ 1 := by
  rw [← principalBaseChangeChar_mul_star_eq]
  exact ⟨fun hne hmul => hne (eq_inv_of_mul_eq_one_right hmul),
    fun hne heq => hne (by rw [heq, mul_inv_cancel])⟩

/-- Real sign character `sgn : ℝˣ →* ℂˣ` (`+1` on `(0, ∞)` and `-1` on `(-∞, 0)`). -/
def signRealChar : ℝˣ →* ℂˣ where
  toFun c := by
    classical
    exact if 0 < (c : ℝ) then 1 else -1
  map_one' := by
    classical
    simp
  map_mul' a b := by
    classical
    rw [Units.val_mul]
    rcases lt_or_gt_of_ne a.ne_zero with ha | ha
    · rcases lt_or_gt_of_ne b.ne_zero with hb | hb
      · simp [mul_pos_of_neg_of_neg ha hb, not_lt.mpr ha.le, not_lt.mpr hb.le]
      · simp [not_lt.mpr (mul_neg_of_neg_of_pos ha hb).le, not_lt.mpr ha.le, hb]
    · rcases lt_or_gt_of_ne b.ne_zero with hb | hb
      · simp [not_lt.mpr (mul_neg_of_pos_of_neg ha hb).le, ha, not_lt.mpr hb.le]
      · simp [mul_pos ha hb, ha, hb]

/-- Generator unit `ω = ⟨0, 1⟩` of `QuadraticAlgebra ℝ 1 0`, with `norm(ω) = -1`. -/
def splitRealGenUnit : (QuadraticAlgebra ℝ 1 0)ˣ where
  val := ⟨0, 1⟩
  inv := ⟨0, 1⟩
  val_inv := QuadraticAlgebra.ext (by simp) (by simp)
  inv_val := QuadraticAlgebra.ext (by simp) (by simp)

/-- Concrete sharpness witness for central-character compatibility on `QuadraticAlgebra ℝ 1 0`. -/
theorem noncompatible_principalBaseChangeEps_depends_on_chars :
    let T : TateRootFactor ℝ 1 := ramifiedQuadraticTateRootFactor ℝ 1
    let χ : (QuadraticAlgebra ℝ 1 0)ˣ →* ℂˣ := 1
    let ξ₁ := principalBaseChangeChar signRealChar χ
    let ξ₂ := principalBaseChangeChar (1 : ℝˣ →* ℂˣ) χ
    let ξ₁' := principalBaseChangeChar (1 : ℝˣ →* ℂˣ) χ
    let ξ₂' := principalBaseChangeChar (1 : ℝˣ →* ℂˣ) χ
    signRealChar (-1 : ℝˣ) * (1 : ℝˣ →* ℂˣ) (-1 : ℝˣ) *
        χ (Units.map (algebraMap ℝ (QuadraticAlgebra ℝ 1 0) : ℝ →* QuadraticAlgebra ℝ 1 0)
            (-1 : ℝˣ)) ≠ 1 ∧
      ξ₂ (star splitRealGenUnit) ≠ (ξ₁ splitRealGenUnit)⁻¹ ∧
      T.eps ξ₁ * T.eps ξ₂ = -1 ∧
      T.eps ξ₁ * T.eps ξ₂ ≠ χ (-1) ∧
      T.eps ξ₁ * T.eps ξ₂ ≠ T.eps ξ₁' * T.eps ξ₂' := by
  classical
  intro T χ ξ₁ ξ₂ ξ₁' ξ₂'
  have hnorm_gen : normUnitsHom splitRealGenUnit = (-1 : ℝˣ) :=
    Units.ext (by simp [coe_normUnitsHom, splitRealGenUnit, QuadraticAlgebra.norm_def])
  have hsgn_neg : signRealChar (-1 : ℝˣ) = -1 := by simp [signRealChar]
  have hfail : signRealChar (-1 : ℝˣ) * (1 : ℝˣ →* ℂˣ) (-1 : ℝˣ) *
      χ (Units.map (algebraMap ℝ (QuadraticAlgebra ℝ 1 0) : ℝ →* QuadraticAlgebra ℝ 1 0)
          (-1 : ℝˣ)) ≠ 1 := by
    simp [hsgn_neg, χ, one_ne_neg_one_complexUnits.symm]
  have hstar_ne : ξ₂ (star splitRealGenUnit) ≠ (ξ₁ splitRealGenUnit)⁻¹ :=
    (principalBaseChangeChar_star_ne_inv_iff _ _ _ _).mpr (hnorm_gen.symm ▸ hfail)
  have hξ₁_ne_one : ξ₁ ≠ 1 := by
    intro heq
    have hval := congrArg (fun φ : (QuadraticAlgebra ℝ 1 0)ˣ →* ℂˣ => φ splitRealGenUnit) heq
    simp [ξ₁, χ, principalBaseChangeChar_apply, hnorm_gen, hsgn_neg,
      one_ne_neg_one_complexUnits.symm] at hval
  have hξ₁_inv : ξ₁⁻¹ = ξ₁ := by
    apply MonoidHom.ext
    intro z
    simp only [ξ₁, χ, MonoidHom.inv_apply, principalBaseChangeChar_apply, MonoidHom.one_apply,
      mul_one, signRealChar, MonoidHom.coe_mk, OneHom.coe_mk]
    split_ifs
    · exact inv_one
    · exact Units.ext (by norm_num)
  have hξ₁_star : ξ₁.comp starUnitsMulEquiv.toMonoidHom = ξ₁ := by
    apply MonoidHom.ext
    intro z
    simp [ξ₁, χ, principalBaseChangeChar_apply]
  have hξ₁_even : ξ₁ (-1) = 1 := by simp [ξ₁, χ]
  have heps_ξ₁ : T.eps ξ₁ = -1 := by
    dsimp only [T, ramifiedQuadraticTateRootFactor]
    split_ifs with hc
    · rfl
    · exact absurd ⟨hξ₁_inv, hξ₁_star, hξ₁_ne_one⟩ hc
  have hξ₂_eq_one : ξ₂ = 1 := by
    apply MonoidHom.ext
    intro z
    simp [ξ₂, χ, principalBaseChangeChar_apply]
  have heps_one : T.eps 1 = 1 := by simp [T, ramifiedQuadraticTateRootFactor]
  have hprod : T.eps ξ₁ * T.eps ξ₂ = -1 := by rw [heps_ξ₁, hξ₂_eq_one, heps_one, mul_one]
  have hprod' : T.eps ξ₁' * T.eps ξ₂' = 1 := by
    have h1 : ξ₁' = 1 := hξ₂_eq_one
    have h2 : ξ₂' = 1 := hξ₂_eq_one
    rw [h1, h2, heps_one, mul_one]
  refine ⟨hfail, hstar_ne, hprod, by simp [hprod, χ, one_ne_neg_one_complexUnits.symm], ?_⟩
  rw [hprod, hprod']
  exact one_ne_neg_one_complexUnits.symm

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Unramified quadratic Frobenius-sign character `z ↦ (-1) ^ v₂(z)` on `ℚ_[2]ˣ`. -/
def padicTwoFrobSignChar : ℚ_[2]ˣ →* ℂˣ where
  toFun z := (-1 : ℂˣ) ^ (TauCeti.normalizedValuation ℚ_[2] z).toAdd
  map_one' := by simp
  map_mul' a b := by rw [map_mul, toAdd_mul, zpow_add]

/-- Concrete ground witness #1: the trivial character of `ℚ_[2]ˣ` is unramified. -/
theorem isUnramifiedLocalChar_padicTwo_one :
    IsUnramifiedLocalChar ℚ_[2] (1 : ℚ_[2]ˣ →* ℂˣ) :=
  isUnramifiedLocalChar_one ℚ_[2]

/-- Concrete ground witness #2: `padicTwoFrobSignChar` on `ℚ_[2]ˣ` is unramified. -/
theorem isUnramifiedLocalChar_padicTwoFrobSignChar :
    IsUnramifiedLocalChar ℚ_[2] padicTwoFrobSignChar := by
  intro u hu
  rw [← TauCeti.ker_normalizedValuation, MonoidHom.mem_ker] at hu
  change (-1 : ℂˣ) ^ (TauCeti.normalizedValuation ℚ_[2] u).toAdd = 1
  rw [hu]
  rfl

end SaitoTunnellSelector

end Automorphic.LocalHasse
