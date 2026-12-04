module

public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Reflection
public import PaperLib.NumberTheory.ClassNumberOne.RealQuadraticGauss
public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite

import TauCeti.NumberTheory.BinaryQuadraticForm.Basic
import TauCeti.NumberTheory.BinaryQuadraticForm.Content
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Basic
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Proper
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Class
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Composition
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Narrow.Class
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Narrow.Composition
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Narrow.Equivalence
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.PicEquivalence
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers
import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.NarrowClassGroup
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Norm.NegOne
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.OfSquarefree
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Binary Quadratic Forms, Picard Groups, and Narrow Class Groups

This module bridges the form-ideal correspondence for integral binary quadratic forms (`TauCeti`)
with the Picard group `Pic`, the narrow Picard group `NarrowPic`, and real quadratic narrow class
groups (`NumberField.NarrowClassGroup`, `NumberField.IsRealQuadraticClassNumberOneRadicand`)
under standard Lean axioms:

1. **Generator and ideal bridge**: norm (`a * c`), trace (`-b`), conjugate sum
   `f.idealGenerator D + f.reflected.idealGenerator D = QuadraticAlgebra.omega`, carrier coincidence
   between `orderIdeal` and `fractionalIdeal`, unit-ideal identification for `principalForm`, and
   integrality of elements in `orderIdeal` and `fractionalIdeal`.
2. **Principal, opposite, and ambiguous forms**: `principalForm_mapsTo_trivialPicClass` (plus
   positive-definite, narrow, and `IsUnit f.a` generalizations), `oppositeForm_mapsTo_invPicClass`
   (plus positive-definite, narrow, and negation analogues), the predicate `IsAmbiguousProperForm`
   with `SL(2, ℤ)` and reflection invariance, boundary criteria (`b = 0`, `b = a`, `a = c`,
   `principalForm`), and the two-torsion equivalences `ambiguousForm_twoTorsion_picClass` and
   `ambiguousForm_twoTorsion_narrowPicClass`.
3. **Oriented ideals and narrow-to-wide compatibility**:
   `orientedIdeal_narrowPicard_signCompat`, positive-leading equality and negative-leading `√D`
   scaling of `orientedInvertibleFractionalIdeal`, positive-norm scaling of
   `orientedIdealChangeFactor`, and the `(-f).narrowPicClass` reflection-twist formula.
4. **Real quadratic radicands and narrow-to-wide index dichotomy**:
   `squarefreeRadicand_fundamentalDiscriminant` (with positivity, congruence modulo `4`,
   nonsquareness, and maximal-order identification),
   `realQuadratic_narrowClassGroup_index_dichotomy`
   (`Nat.card (MonoidHom.ker toClassGroup) ∈ {1, 2}` and `h⁺ = h` vs `h⁺ = 2 h` via units of norm
   `-1`), negative-Pell criterion `b² - d a² = -1 → h⁺ = h`, and
   `realQuadratic_classOne_narrowDichotomy`.
5. **Concrete non-vacuity and sharpness witnesses**: explicit certifications at `d = 2` (`h⁺ = 1`
   via `1 + √2`), `d = 5` (`h⁺ = 1` via `(1 + √5) / 2`), `d = 3` (`∀ u, N(u) ≠ -1` and
   `h⁺ = 2 h`), discriminant `-20` (`⟨1, 0, 5⟩` trivial vs `⟨2, 2, 3⟩` nontrivial 2-torsion),
   discriminant `-23` (`⟨2, 1, 3⟩` non-ambiguous), and negative-leading `⟨-1, 0, 2⟩` of
   discriminant `8`.
-/

public section

open QuadraticAlgebra FractionalIdeal Polynomial
open scoped MatrixGroups nonZeroDivisors NumberField

namespace NumberTheory.BinaryQuadFormPicardInterop

open TauCeti
open TauCeti.BinaryQuadraticForm
open TauCeti.GlobalNumberFields

/-- The square-root generator `ω = √D` is nonzero in `QuadraticAlgebra ℚ (D : ℚ) 0`. -/
theorem omega_ne_zero (D : ℤ) :
    (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (D : ℚ) 0) ≠ 0 := by
  intro h
  have hi := congrArg QuadraticAlgebra.im h
  simp at hi

/-- The square-root generator `ω = √D` packaged as a unit of `QuadraticAlgebra ℚ (D : ℚ) 0` for
nonsquare discriminant `D`. -/
noncomputable def omegaUnit (D : ℤ) [Fact (¬ IsSquare D)] :
    (QuadraticAlgebra ℚ (D : ℚ) 0)ˣ :=
  Units.mk0 QuadraticAlgebra.omega (omega_ne_zero D)

/-- Coercion of `omegaUnit D` to `QuadraticAlgebra ℚ (D : ℚ) 0` is `QuadraticAlgebra.omega`. -/
@[simp] theorem coe_omegaUnit (D : ℤ) [Fact (¬ IsSquare D)] :
    (omegaUnit D : QuadraticAlgebra ℚ (D : ℚ) 0) = QuadraticAlgebra.omega :=
  Units.val_mk0 _

/-! ### 1. Generator and Ideal Bridge -/

section GeneratorBridge

variable (f : BinaryQuadraticForm ℤ) (D : ℤ)

/-- The `QuadraticAlgebra.norm` of the second ideal generator `(-b + √D) / 2` is `a * c`. -/
@[simp] theorem idealGenerator_norm (hf : f.discrim = D) :
    QuadraticAlgebra.norm (f.idealGenerator D) = (f.a : ℚ) * (f.c : ℚ) := by
  have hd : (f.b : ℚ) ^ 2 - 4 * (f.a : ℚ) * (f.c : ℚ) = (D : ℚ) := by exact_mod_cast hf
  simp only [QuadraticAlgebra.norm_def, idealGenerator_re, idealGenerator_im]
  linear_combination hd / 4

/-- The rational field norm of the second ideal generator `(-b + √D) / 2` is `a * c`. -/
theorem algebra_norm_idealGenerator [Fact (¬ IsSquare D)] (hf : f.discrim = D) :
    Algebra.norm ℚ (f.idealGenerator D) = (f.a : ℚ) * (f.c : ℚ) := by
  rw [Algebra.norm_quadraticAlgebra_apply, idealGenerator_norm f D hf]

/-- The `QuadraticAlgebra.trace` of the second ideal generator `(-b + √D) / 2` is `-b`. -/
@[simp] theorem idealGenerator_trace :
    QuadraticAlgebra.trace (f.idealGenerator D) = -(f.b : ℚ) := by
  simp only [QuadraticAlgebra.trace_def, idealGenerator_re, idealGenerator_im]
  ring

/-- The rational field trace of the second ideal generator `(-b + √D) / 2` is `-b`. -/
theorem algebra_trace_idealGenerator [Fact (¬ IsSquare D)] :
    Algebra.trace ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) (f.idealGenerator D) = -(f.b : ℚ) := by
  rw [Algebra.trace_quadraticAlgebra_apply, idealGenerator_trace]

/-- The second ideal generators of `f` and `f.reflected` sum to `√D = QuadraticAlgebra.omega`. -/
@[simp] theorem idealGenerator_add_reflected :
    f.idealGenerator D + f.reflected.idealGenerator D = QuadraticAlgebra.omega := by
  ext <;> simp [idealGenerator_re, idealGenerator_im, reflected_b] <;> ring

/-- Conjugating `f.idealGenerator D` produces `-f.reflected.idealGenerator D`. -/
@[simp] theorem star_idealGenerator_eq_neg_reflected :
    star (f.idealGenerator D) = -f.reflected.idealGenerator D := by
  ext <;> simp [idealGenerator_re, idealGenerator_im, reflected_b]; ring

/-- The product of `f.idealGenerator D` and `f.reflected.idealGenerator D` is `-a * c`. -/
theorem idealGenerator_mul_reflected (hf : f.discrim = D) :
    f.idealGenerator D * f.reflected.idealGenerator D =
      -((f.a : QuadraticAlgebra ℚ (D : ℚ) 0) * f.c) := by
  rw [mul_comm, idealGenerator_reflected_mul_idealGenerator hf]

/-- The second ideal generator of `-f` coincides with that of `f.reflected`. -/
@[simp] theorem idealGenerator_neg_form :
    (-f).idealGenerator D = f.reflected.idealGenerator D := by
  ext <;> simp [idealGenerator_re, idealGenerator_im, neg_b, reflected_b]

/-- Membership in `f.fractionalIdeal D hf` coincides with membership in `f.orderIdeal D hf`. -/
theorem mem_fractionalIdeal_iff_mem_orderIdeal [Fact (¬ IsSquare D)] (hf : f.discrim = D)
    (z : QuadraticAlgebra ℚ (D : ℚ) 0) :
    z ∈ f.fractionalIdeal D hf ↔ z ∈ f.orderIdeal D hf := by
  rw [mem_fractionalIdeal_iff, mem_orderIdeal_iff]

/-- Set-level coincidence of `f.fractionalIdeal D hf` and `f.orderIdeal D hf`. -/
theorem fractionalIdeal_coe_eq_orderIdeal [Fact (¬ IsSquare D)] (hf : f.discrim = D) :
    (f.fractionalIdeal D hf : Set (QuadraticAlgebra ℚ (D : ℚ) 0)) =
      (f.orderIdeal D hf : Set (QuadraticAlgebra ℚ (D : ℚ) 0)) :=
  coe_fractionalIdeal f D hf

/-- Characterization of `orderIdeal` membership as a `ℤ`-linear combination of `a` and
`idealGenerator`. -/
theorem orderIdeal_mem_iff_span (hf : f.discrim = D) (z : QuadraticAlgebra ℚ (D : ℚ) 0) :
    z ∈ f.orderIdeal D hf ↔
      ∃ m n : ℤ, m • (f.a : QuadraticAlgebra ℚ (D : ℚ) 0) + n • f.idealGenerator D = z :=
  mem_orderIdeal_iff f D hf z

/-- The fractional ideal attached to `principalForm D` is the unit ideal `1`. -/
@[simp] theorem fractionalIdeal_principalForm_eq_one [Fact (¬ IsSquare D)]
    (hf : (principalForm D).discrim = D) :
    (principalForm D).fractionalIdeal D hf = 1 :=
  fractionalIdeal_eq_one_of_isUnit_a (principalForm D) D hf (by simp [principalForm_a])

/-- The `ℤ`-restriction of `(principalForm D).orderIdeal` equals the quadratic order `O_D`. -/
theorem orderIdeal_principalForm_eq_order (hf : (principalForm D).discrim = D) :
    ((principalForm D).orderIdeal D hf).restrictScalars ℤ =
      (TauCeti.QuadraticOrder.toSubalgebra D
        (hf ▸ (principalForm D).discrim_emod_four_eq_zero_or_one)).toSubmodule := by
  apply le_antisymm (orderIdeal_le_order (principalForm D) D hf)
  intro z hz
  rw [Submodule.restrictScalars_mem]
  have hz' : z ∈ TauCeti.QuadraticOrder.toSubalgebra D
      (hf ▸ (principalForm D).discrim_emod_four_eq_zero_or_one) := hz
  have h1 : (1 : QuadraticAlgebra ℚ (D : ℚ) 0) ∈ (principalForm D).orderIdeal D hf := by
    simpa [principalForm_a] using a_mem_orderIdeal (principalForm D) D hf
  have hsmul := Submodule.smul_mem ((principalForm D).orderIdeal D hf) ⟨z, hz'⟩ h1
  simpa [Algebra.smul_def, Subalgebra.algebraMap_eq] using hsmul

/-- Every element of `f.orderIdeal D hf` belongs to the quadratic order `O_D`. -/
theorem mem_order_of_mem_orderIdeal (hf : f.discrim = D) {z : QuadraticAlgebra ℚ (D : ℚ) 0}
    (hz : z ∈ f.orderIdeal D hf) :
    z ∈ TauCeti.QuadraticOrder.toSubalgebra D (hf ▸ f.discrim_emod_four_eq_zero_or_one) :=
  orderIdeal_le_order f D hf hz

/-- The second ideal generator `(-b + √D) / 2` is integral over `ℤ` whenever `f.discrim = D`. -/
theorem idealGenerator_isIntegral (hf : f.discrim = D) :
    IsIntegral ℤ (f.idealGenerator D) :=
  TauCeti.QuadraticOrder.isIntegral D (hf ▸ f.discrim_emod_four_eq_zero_or_one)
    ⟨f.idealGenerator D, idealGenerator_mem_order f D hf⟩

/-- The second ideal generator belongs to the number-field quadratic order `O_D`. -/
theorem idealGenerator_mem_numberFieldOrder [Fact (¬ IsSquare D)] (hf : f.discrim = D) :
    f.idealGenerator D ∈
      (TauCeti.QuadraticOrder.numberFieldOrder D
        (hf ▸ f.discrim_emod_four_eq_zero_or_one)).toSubalgebra := by
  rw [TauCeti.QuadraticOrder.numberFieldOrder_toSubalgebra]
  exact idealGenerator_mem_order f D hf

/-- Every element of `f.orderIdeal D hf` is integral over `ℤ`. -/
theorem isIntegral_of_mem_orderIdeal (hf : f.discrim = D) {z : QuadraticAlgebra ℚ (D : ℚ) 0}
    (hz : z ∈ f.orderIdeal D hf) : IsIntegral ℤ z :=
  TauCeti.QuadraticOrder.isIntegral D (hf ▸ f.discrim_emod_four_eq_zero_or_one)
    ⟨z, mem_order_of_mem_orderIdeal f D hf hz⟩

/-- Every element of `f.fractionalIdeal D hf` is integral over `ℤ`. -/
theorem isIntegral_of_mem_fractionalIdeal [Fact (¬ IsSquare D)] (hf : f.discrim = D)
    {z : QuadraticAlgebra ℚ (D : ℚ) 0} (hz : z ∈ f.fractionalIdeal D hf) : IsIntegral ℤ z :=
  isIntegral_of_mem_orderIdeal f D hf ((mem_fractionalIdeal_iff_mem_orderIdeal f D hf z).mp hz)

end GeneratorBridge

/-! ### 2. Principal, Opposite, and Ambiguous Forms -/

section PrincipalOppositeAmbiguous

/-- Negating a binary quadratic form preserves its discriminant. -/
@[simp] theorem discrim_neg_form (f : BinaryQuadraticForm ℤ) : (-f).discrim = f.discrim := by
  simp only [discrim_def, _root_.discrim, neg_a, neg_b, neg_c]
  ring

/-- Negating an integral binary quadratic form preserves primitivity. -/
@[simp] theorem isPrimitive_neg_form_iff (f : BinaryQuadraticForm ℤ) :
    (-f).IsPrimitive ↔ f.IsPrimitive := by
  rw [isPrimitive_iff, isPrimitive_iff, content_neg]

/-- The fractional ideal of `-f` equals the fractional ideal of the reflected form `f.reflected`. -/
theorem fractionalIdeal_neg_form {f : BinaryQuadraticForm ℤ} {D : ℤ} [Fact (¬ IsSquare D)]
    (hf : f.discrim = D) :
    (-f).fractionalIdeal D ((discrim_neg_form f).trans hf) =
      f.reflected.fractionalIdeal D (f.discrim_reflected.trans hf) := by
  apply le_antisymm
  · rw [fractionalIdeal_le_iff]
    refine ⟨?_, ?_⟩
    · have ha := a_mem_fractionalIdeal f.reflected D (f.discrim_reflected.trans hf)
      rw [reflected_a] at ha
      simpa only [neg_a, Int.cast_neg, ← FractionalIdeal.mem_coeToSubmodule] using
        neg_mem (FractionalIdeal.mem_coeToSubmodule.mpr ha)
    · rw [idealGenerator_neg_form]
      exact idealGenerator_mem_fractionalIdeal f.reflected D (f.discrim_reflected.trans hf)
  · rw [fractionalIdeal_le_iff]
    refine ⟨?_, ?_⟩
    · have ha := a_mem_fractionalIdeal (-f) D ((discrim_neg_form f).trans hf)
      rw [neg_a, Int.cast_neg] at ha
      simpa only [reflected_a, neg_neg, ← FractionalIdeal.mem_coeToSubmodule] using
        neg_mem (FractionalIdeal.mem_coeToSubmodule.mpr ha)
    · rw [← idealGenerator_neg_form]
      exact idealGenerator_mem_fractionalIdeal (-f) D ((discrim_neg_form f).trans hf)

/-- The invertible fractional ideal of `-f` equals that of `f.reflected`. -/
theorem invertibleFractionalIdeal_neg_form {f : BinaryQuadraticForm ℤ} {D : ℤ}
    [Fact (¬ IsSquare D)] (hf : f.discrim = D) (hprim : f.IsPrimitive) :
    (-f).invertibleFractionalIdeal D ((discrim_neg_form f).trans hf)
        ((isPrimitive_neg_form_iff f).mpr hprim) =
      f.reflected.invertibleFractionalIdeal D (f.discrim_reflected.trans hf)
        (f.isPrimitive_reflected_iff.mpr hprim) := by
  apply Units.ext
  rw [coe_invertibleFractionalIdeal, coe_invertibleFractionalIdeal]
  exact fractionalIdeal_neg_form hf

/-- **Principal form maps to the trivial Picard class**: for any nonsquare discriminant `D`,
`principalForm D` represents the identity element of `Pic (O_D)`. -/
theorem principalForm_mapsTo_trivialPicClass {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] :
    picClass D hD ⟨principalForm D, principalForm_mem_primitiveForms hD⟩ = 1 :=
  picClass_principalForm D hD

/-- Positive-definite specialization: `principalForm (-n)` represents `1` under
`posDefProperClassToPic`. -/
theorem principalForm_mapsTo_trivialPicClass_posDef (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    posDefProperClassToPic n hn
        (Quotient.mk _ ⟨principalForm (-n), principalForm_mem_posDef_inf_primitiveForms n hn⟩) =
      1 :=
  posDefProperClassToPic_principalForm n hn

/-- The form-ideal map `posDefProperClassToPic` on positive definite primitive classes of
discriminant `-n` is bijective. -/
theorem posDefProperClassToPic_bijective (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    Function.Bijective (posDefProperClassToPic n hn) :=
  ⟨posDefProperClassToPic_injective n hn, posDefProperClassToPic_surjective n hn⟩

/-- Narrow specialization: `principalForm D` represents the identity element of
`NarrowPic (O_D)`. -/
theorem principalForm_mapsTo_trivialNarrowPicClass {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] :
    (principalForm D).narrowPicClass D (discrim_principalForm hD) (isPrimitive_principalForm D) =
      1 :=
  narrowPicClass_principalForm (discrim_principalForm hD) (isPrimitive_principalForm D)

/-- Proper-class narrow specialization: the proper class of `principalForm D` maps to `1` under
`properClassToNarrowPic`. -/
theorem principalForm_properClassToNarrowPic_eq_one {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] :
    properClassToNarrowPic D hD
        (Quotient.mk'' ⟨principalForm D, principalForm_mem_primitiveForms hD⟩) =
      1 :=
  properClassToNarrowPic_principalForm D hD

/-- Equivalence form of `principalForm_properClassToNarrowPic_eq_one` for positive discriminant. -/
theorem principalForm_properClassEquivNarrowPic_eq_one {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (hpos : 0 < D) :
    properClassEquivNarrowPic D hD hpos
        (Quotient.mk'' ⟨principalForm D, principalForm_mem_primitiveForms hD⟩) =
      1 := by
  rw [properClassEquivNarrowPic_apply]
  exact principalForm_properClassToNarrowPic_eq_one hD

/-- Generalization of `principalForm_mapsTo_trivialPicClass`: any primitive form whose leading
coefficient is a unit (`±1`) maps to `1` in `Pic (O_D)`. -/
theorem isUnit_a_mapsTo_trivialPicClass {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] {f : primitiveForms D}
    (ha : IsUnit (f : BinaryQuadraticForm ℤ).a) :
    picClass D hD f = 1 :=
  picClass_eq_one_of_isUnit_a D hD ha

/-- Any primitive form with leading coefficient `1` maps to `1` in `NarrowPic (O_D)`. -/
theorem a_eq_one_mapsTo_trivialNarrowPicClass {D : ℤ} [Fact (¬ IsSquare D)]
    {f : BinaryQuadraticForm ℤ} (hf : f.discrim = D) (hprim : f.IsPrimitive) (ha : f.a = 1) :
    f.narrowPicClass D hf hprim = 1 := by
  rw [narrowPicClass_def, orientedInvertibleFractionalIdeal_of_a_pos f D hf hprim (by omega),
    invertibleFractionalIdeal_eq_one_of_isUnit_a f D hf hprim (by simp [ha]), map_one]

/-- A primitive form with leading coefficient `-1` maps in `NarrowPic (O_D)` to the principal
narrow class of `√D = QuadraticAlgebra.omega`. -/
theorem a_eq_neg_one_narrowPicClass {D : ℤ} [Fact (¬ IsSquare D)]
    {f : BinaryQuadraticForm ℤ} (hf : f.discrim = D) (hprim : f.IsPrimitive) (ha : f.a = -1) :
    f.narrowPicClass D hf hprim =
      NarrowPic.mkPrincipal
        (TauCeti.QuadraticOrder.numberFieldOrder D (hf ▸ f.discrim_emod_four_eq_zero_or_one))
        (omegaUnit D) := by
  have hsign : f.idealSignFactor D = omegaUnit D :=
    Units.ext (by rw [coe_idealSignFactor_of_not_a_pos f D (by omega), coe_omegaUnit])
  rw [narrowPicClass_def, orientedInvertibleFractionalIdeal_def,
    invertibleFractionalIdeal_eq_one_of_isUnit_a f D hf hprim (by simp [ha]), mul_one, hsign,
    ← NarrowPic.mkPrincipal_apply]

/-- **Opposite form maps to the inverse Picard class**: for any primitive form `f` of nonsquare
discriminant `D`, `f.reflected` represents `(picClass D hD f)⁻¹`. -/
theorem oppositeForm_mapsTo_invPicClass {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] {f : BinaryQuadraticForm ℤ} (hf : f.discrim = D)
    (hprim : f.IsPrimitive) :
    picClass D hD ⟨f.reflected, (mem_primitiveForms D _).mpr
        ⟨f.discrim_reflected.trans hf, f.isPrimitive_reflected_iff.mpr hprim⟩⟩ =
      (picClass D hD ⟨f, (mem_primitiveForms D f).mpr ⟨hf, hprim⟩⟩)⁻¹ :=
  picClass_reflected hD hf hprim

/-- Positive-definite specialization: the opposite form represents the inverse class under
`posDefProperClassToPic`. -/
theorem oppositeForm_mapsTo_invPicClass_posDef (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) (f : ↥(posDef n ⊓ primitiveForms (-n))) :
    posDefProperClassToPic n hn (Quotient.mk _ ⟨(f : BinaryQuadraticForm ℤ).reflected,
        reflected_mem_posDef_inf_primitiveForms_iff.mpr f.2⟩) =
      (posDefProperClassToPic n hn (Quotient.mk _ f))⁻¹ :=
  posDefProperClassToPic_mk_eq_inv_of_eq_reflected n hn rfl

/-- Narrow specialization: the opposite form `f.reflected` represents `(f.narrowPicClass)⁻¹` in
`NarrowPic (O_D)`. -/
theorem oppositeForm_mapsTo_invNarrowPicClass {D : ℤ} [Fact (¬ IsSquare D)]
    {f : BinaryQuadraticForm ℤ} (hf : f.discrim = D) (hprim : f.IsPrimitive) :
    f.reflected.narrowPicClass D (f.discrim_reflected.trans hf)
        (f.isPrimitive_reflected_iff.mpr hprim) =
      (f.narrowPicClass D hf hprim)⁻¹ :=
  narrowPicClass_reflected hf hprim

/-- Proper-class narrow specialization: the proper class of `f.reflected` maps to the inverse of
the proper class of `f` under `properClassToNarrowPic`. -/
theorem oppositeForm_properClassToNarrowPic_eq_inv {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (f : primitiveForms D) :
    properClassToNarrowPic D hD (Quotient.mk'' ⟨(f : BinaryQuadraticForm ℤ).reflected,
        (mem_primitiveForms D _).mpr
          ⟨(f : BinaryQuadraticForm ℤ).discrim_reflected.trans
            ((mem_primitiveForms D f.val).mp f.property).1,
            (f : BinaryQuadraticForm ℤ).isPrimitive_reflected_iff.mpr
            ((mem_primitiveForms D f.val).mp f.property).2⟩⟩) =
      (properClassToNarrowPic D hD (Quotient.mk'' f))⁻¹ :=
  properClassToNarrowPic_mk_eq_inv_of_eq_reflected hD rfl

/-- Negating a primitive form inverts its Picard class in `Pic (O_D)`. -/
theorem negForm_mapsTo_invPicClass {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] {f : BinaryQuadraticForm ℤ} (hf : f.discrim = D)
    (hprim : f.IsPrimitive) :
    picClass D hD ⟨-f, (mem_primitiveForms D _).mpr
        ⟨(discrim_neg_form f).trans hf, (isPrimitive_neg_form_iff f).mpr hprim⟩⟩ =
      (picClass D hD ⟨f, (mem_primitiveForms D f).mpr ⟨hf, hprim⟩⟩)⁻¹ := by
  rw [← oppositeForm_mapsTo_invPicClass hD hf hprim, picClass_def, picClass_def]
  exact congrArg _ (invertibleFractionalIdeal_neg_form hf hprim)

/-- An integral binary quadratic form `f` is **ambiguous** (properly equivalent to its opposite
form) if there exists `γ ∈ SL(2, ℤ)` such that `f = γ • f.reflected`. -/
def IsAmbiguousProperForm (f : BinaryQuadraticForm ℤ) : Prop :=
  ∃ γ : SL(2, ℤ), f = γ • f.reflected

/-- Definitional unfolding of `IsAmbiguousProperForm`. -/
theorem isAmbiguousProperForm_def (f : BinaryQuadraticForm ℤ) :
    IsAmbiguousProperForm f ↔ ∃ γ : SL(2, ℤ), f = γ • f.reflected :=
  Iff.rfl

/-- Ambiguity is invariant under the left proper-equivalence action of `SL(2, ℤ)`. -/
@[simp] theorem isAmbiguousProperForm_smul (γ : SL(2, ℤ)) (f : BinaryQuadraticForm ℤ) :
    IsAmbiguousProperForm (γ • f) ↔ IsAmbiguousProperForm f := by
  constructor
  · rintro ⟨δ, hδ⟩
    refine ⟨γ⁻¹ * δ * Matrix.SpecialLinearGroup.conjJ γ, ?_⟩
    rw [mul_smul, mul_smul, ← reflected_smul, ← hδ, inv_smul_smul]
  · rintro ⟨δ, hδ⟩
    refine ⟨γ * δ * (Matrix.SpecialLinearGroup.conjJ γ)⁻¹, ?_⟩
    rw [mul_smul, mul_smul, reflected_smul, inv_smul_smul, ← hδ]

/-- Ambiguity is invariant under reflection `f ↦ f.reflected`. -/
@[simp] theorem isAmbiguousProperForm_reflected (f : BinaryQuadraticForm ℤ) :
    IsAmbiguousProperForm f.reflected ↔ IsAmbiguousProperForm f := by
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨γ⁻¹, Eq.symm ?_⟩
    rw [inv_smul_eq_iff]; rw [reflected_reflected] at hγ; exact hγ
  · rintro ⟨γ, hγ⟩
    refine ⟨γ⁻¹, Eq.symm ?_⟩
    rw [inv_smul_eq_iff, reflected_reflected]; exact hγ

/-- A form with vanishing middle coefficient (`b = 0`) is ambiguous (`1 • f.reflected = f`). -/
theorem isAmbiguousProperForm_of_b_eq_zero {f : BinaryQuadraticForm ℤ} (hb : f.b = 0) :
    IsAmbiguousProperForm f :=
  ⟨1, by ext <;> simp [hb]⟩

/-- A form with `b = a` is ambiguous (`ModularGroup.T⁻¹ • f.reflected = f`). -/
theorem isAmbiguousProperForm_of_b_eq_a {f : BinaryQuadraticForm ℤ} (hba : f.b = f.a) :
    IsAmbiguousProperForm f :=
  ⟨ModularGroup.T⁻¹, Eq.symm (by rw [inv_smul_eq_iff, T_smul]; ext <;> simp [hba]; ring)⟩

/-- A form with `b = -a` is ambiguous (`ModularGroup.T • f.reflected = f`). -/
theorem isAmbiguousProperForm_of_b_eq_neg_a {f : BinaryQuadraticForm ℤ} (hba : f.b = -f.a) :
    IsAmbiguousProperForm f :=
  ⟨ModularGroup.T, by rw [T_smul]; ext <;> simp [hba]; ring⟩

/-- A form with equal outer coefficients (`a = c`) is ambiguous
(`ModularGroup.S • f.reflected = f`). -/
theorem isAmbiguousProperForm_of_a_eq_c {f : BinaryQuadraticForm ℤ} (hac : f.a = f.c) :
    IsAmbiguousProperForm f :=
  ⟨ModularGroup.S, by rw [S_smul]; ext <;> simp [hac]⟩

/-- Every principal binary quadratic form `principalForm D` is ambiguous. -/
theorem isAmbiguousProperForm_principalForm (D : ℤ) :
    IsAmbiguousProperForm (principalForm D) := by
  rcases Int.emod_two_eq_zero_or_one D with h0 | h1
  · exact isAmbiguousProperForm_of_b_eq_zero (by rw [principalForm_b, h0])
  · exact isAmbiguousProperForm_of_b_eq_a (by rw [principalForm_b, principalForm_a, h1])

/-- **Ambiguous forms and `2`-torsion in `Pic`**: for a negative nonsquare discriminant `D < 0`
and a primitive form `f` with `0 < f.a`, `f` is ambiguous if and only if its Picard class is
`2`-torsion (`picClass ... ^ 2 = 1`). -/
theorem ambiguousForm_twoTorsion_picClass {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (hneg : D < 0) {f : BinaryQuadraticForm ℤ} (hf : f.discrim = D)
    (hprim : f.IsPrimitive) (ha : 0 < f.a) :
    IsAmbiguousProperForm f ↔
      picClass D hD ⟨f, (mem_primitiveForms D f).mpr ⟨hf, hprim⟩⟩ ^ 2 = 1 :=
  exists_eq_smul_reflected_iff_picClass_sq_eq_one hD hneg hf hprim ha

/-- Positive-definite proper-class version of `ambiguousForm_twoTorsion_picClass`. -/
theorem ambiguousForm_twoTorsion_posDefProperClass (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) (f : ↥(posDef n ⊓ primitiveForms (-n))) :
    IsAmbiguousProperForm (f : BinaryQuadraticForm ℤ) ↔
      posDefProperClassToPic n hn (Quotient.mk _ f) ^ 2 = 1 := by
  obtain ⟨hfD, hfa, hfp⟩ := (mem_posDef_inf_primitiveForms n).mp f.2
  have hneg : (-n : ℤ) < 0 := by simpa using NeZero.pos n
  rw [posDefProperClassToPic_mk]
  exact ambiguousForm_twoTorsion_picClass hn hneg hfD hfp hfa

/-- **Ambiguous forms and `2`-torsion in `NarrowPic`**: for a positive nonsquare discriminant
`0 < D` and a primitive form `f` of discriminant `D`, `f` is ambiguous if and only if its
oriented narrow class is `2`-torsion (`f.narrowPicClass D hf hprim ^ 2 = 1`). -/
theorem ambiguousForm_twoTorsion_narrowPicClass {D : ℤ} [Fact (¬ IsSquare D)] (hpos : 0 < D)
    {f : BinaryQuadraticForm ℤ} (hf : f.discrim = D) (hprim : f.IsPrimitive) :
    IsAmbiguousProperForm f ↔ f.narrowPicClass D hf hprim ^ 2 = 1 :=
  exists_eq_smul_reflected_iff_narrowPicClass_sq_eq_one hpos hf hprim

/-- Proper-class narrow version of `ambiguousForm_twoTorsion_narrowPicClass`. -/
theorem ambiguousForm_twoTorsion_properClassToNarrowPic {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (hpos : 0 < D) (f : primitiveForms D) :
    IsAmbiguousProperForm (f : BinaryQuadraticForm ℤ) ↔
      properClassToNarrowPic D hD (Quotient.mk'' f) ^ 2 = 1 := by
  obtain ⟨hfD, hfp⟩ := (mem_primitiveForms D f.val).mp f.property
  rw [properClassToNarrowPic_mk]
  exact ambiguousForm_twoTorsion_narrowPicClass hpos hfD hfp

end PrincipalOppositeAmbiguous

/-! ### 3. Oriented Ideals and Narrow-to-Wide Compatibility -/

section NarrowWideCompat

/-- **Narrow-to-wide compatibility of the oriented form-ideal map**: forgetting positivity along
`O.narrowToPic` sends `f.narrowPicClass D hf hprim` to `picClass D hD ⟨f, ...⟩` for every
nonsquare discriminant `D`, regardless of the sign of `f.a`. -/
theorem orientedIdeal_narrowPicard_signCompat {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] {f : BinaryQuadraticForm ℤ} (hf : f.discrim = D)
    (hprim : f.IsPrimitive) :
    (TauCeti.QuadraticOrder.numberFieldOrder D hD).narrowToPic
        (f.narrowPicClass D hf hprim) =
      picClass D hD ⟨f, (mem_primitiveForms D f).mpr ⟨hf, hprim⟩⟩ := by
  rw [narrowPicClass_def, NumberFieldOrder.narrowToPic_mk,
    orientedInvertibleFractionalIdeal_def, map_mul, ClassGroup.mk_toPrincipalIdeal, one_mul,
    picClass_def]

/-- Compatibility of `properClassToNarrowPic` with `narrowToPic` and `picClass`. -/
theorem properClassToNarrowPic_narrowToPic_compat {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (f : primitiveForms D) :
    (TauCeti.QuadraticOrder.numberFieldOrder D hD).narrowToPic
        (properClassToNarrowPic D hD (Quotient.mk'' f)) =
      picClass D hD f := by
  obtain ⟨hf, hprim⟩ := (mem_primitiveForms D f.val).mp f.property
  rw [properClassToNarrowPic_mk]
  exact orientedIdeal_narrowPicard_signCompat hD hf hprim

/-- For a positive-leading primitive form, `orientedInvertibleFractionalIdeal` agrees identically
with `invertibleFractionalIdeal`. -/
theorem orientedIdeal_of_a_pos_eq {D : ℤ} [Fact (¬ IsSquare D)] {f : BinaryQuadraticForm ℤ}
    (hf : f.discrim = D) (hprim : f.IsPrimitive) (ha : 0 < f.a) :
    f.orientedInvertibleFractionalIdeal D hf hprim = f.invertibleFractionalIdeal D hf hprim :=
  orientedInvertibleFractionalIdeal_of_a_pos f D hf hprim ha

/-- For a negative-leading primitive form, the fractional ideal underlying
`orientedInvertibleFractionalIdeal` is `√D` times `f.fractionalIdeal D hf`. -/
theorem orientedIdeal_of_a_neg_eq_omega_mul {D : ℤ} [Fact (¬ IsSquare D)]
    {f : BinaryQuadraticForm ℤ} (hf : f.discrim = D) (hprim : f.IsPrimitive) (ha : f.a < 0) :
    (f.orientedInvertibleFractionalIdeal D hf hprim).val =
      FractionalIdeal.spanSingleton _ (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (D : ℚ) 0) *
        f.fractionalIdeal D hf :=
  coe_orientedInvertibleFractionalIdeal_of_a_neg f D hf hprim ha

/-- Group-level `√D`-scaling identity for `orientedInvertibleFractionalIdeal` when `f.a < 0`. -/
theorem orientedInvertibleFractionalIdeal_of_a_neg {D : ℤ} [Fact (¬ IsSquare D)]
    {f : BinaryQuadraticForm ℤ} (hf : f.discrim = D) (hprim : f.IsPrimitive) (ha : f.a < 0) :
    f.orientedInvertibleFractionalIdeal D hf hprim =
      toPrincipalIdeal _ _ (omegaUnit D) * f.invertibleFractionalIdeal D hf hprim := by
  apply Units.ext
  rw [orientedIdeal_of_a_neg_eq_omega_mul hf hprim ha, Units.val_mul, coe_toPrincipalIdeal,
    coe_invertibleFractionalIdeal]
  rfl

/-- Every proper change of variables scales the oriented ideal by a positive-norm element. -/
theorem orientedIdealChangeFactor_norm_pos {D : ℤ} [Fact (¬ IsSquare D)]
    (f : BinaryQuadraticForm ℤ) (hf : f.discrim = D) (γ : SL(2, ℤ)) :
    0 < Algebra.norm ℚ (f.orientedIdealChangeFactor D hf γ : QuadraticAlgebra ℚ (D : ℚ) 0) :=
  norm_orientedIdealChangeFactor_pos f D hf γ

/-- Negating a primitive form inverts its narrow Picard class and twists it by the principal
narrow class `[√D]⁺`. -/
theorem narrowPicClass_negForm_eq_mkPrincipal_omega_mul_inv {D : ℤ} [Fact (¬ IsSquare D)]
    {f : BinaryQuadraticForm ℤ} (hf : f.discrim = D) (hprim : f.IsPrimitive) :
    (-f).narrowPicClass D ((discrim_neg_form f).trans hf)
        ((isPrimitive_neg_form_iff f).mpr hprim) =
      NarrowPic.mkPrincipal
          (TauCeti.QuadraticOrder.numberFieldOrder D (hf ▸ f.discrim_emod_four_eq_zero_or_one))
          (omegaUnit D) *
        (f.narrowPicClass D hf hprim)⁻¹ := by
  let O := TauCeti.QuadraticOrder.numberFieldOrder D (hf ▸ f.discrim_emod_four_eq_zero_or_one)
  have hneg_a : (-f).a = -f.a := neg_a f
  have hfa_ne : f.a ≠ 0 := a_ne_zero_of_not_isSquare_discrim (hf ▸ Fact.out)
  rw [← oppositeForm_mapsTo_invNarrowPicClass hf hprim, narrowPicClass_def, narrowPicClass_def,
    orientedInvertibleFractionalIdeal_def, orientedInvertibleFractionalIdeal_def,
    invertibleFractionalIdeal_neg_form hf hprim, map_mul, map_mul]
  have hmk : NarrowPic.mk O (toPrincipalIdeal O.toSubalgebra (QuadraticAlgebra ℚ (D : ℚ) 0)
        ((-f).idealSignFactor D)) =
      NarrowPic.mkPrincipal O (omegaUnit D) *
        NarrowPic.mk O (toPrincipalIdeal O.toSubalgebra (QuadraticAlgebra ℚ (D : ℚ) 0)
          (f.reflected.idealSignFactor D)) := by
    by_cases ha : 0 < f.a
    · have h1 : (-f).idealSignFactor D = omegaUnit D :=
        Units.ext (by rw [coe_idealSignFactor_of_not_a_pos (-f) D (by omega), coe_omegaUnit])
      have h2 : f.reflected.idealSignFactor D = 1 :=
        idealSignFactor_of_a_pos f.reflected D (by simpa [reflected_a] using ha)
      rw [h1, h2, map_one, map_one, mul_one, NarrowPic.mkPrincipal_apply]
    · have h1 : (-f).idealSignFactor D = 1 := idealSignFactor_of_a_pos (-f) D (by omega)
      have h2 : f.reflected.idealSignFactor D = omegaUnit D := Units.ext <| by
        rw [coe_idealSignFactor_of_not_a_pos f.reflected D (by simpa [reflected_a] using ha),
          coe_omegaUnit]
      rw [h1, h2, map_one, map_one, ← NarrowPic.mkPrincipal_apply, ← sq, NarrowPic.mkPrincipal_sq]
  rw [hmk, mul_assoc]

/-- For negative nonsquare discriminant `D < 0`, negating a primitive form simply inverts its
narrow Picard class (since `N(√D) = -D > 0` makes `[√D]⁺ = 1`). -/
theorem narrowPicClass_negForm_of_discr_neg {D : ℤ} [Fact (¬ IsSquare D)] (hneg : D < 0)
    {f : BinaryQuadraticForm ℤ} (hf : f.discrim = D) (hprim : f.IsPrimitive) :
    (-f).narrowPicClass D ((discrim_neg_form f).trans hf)
        ((isPrimitive_neg_form_iff f).mpr hprim) =
      (f.narrowPicClass D hf hprim)⁻¹ := by
  let O := TauCeti.QuadraticOrder.numberFieldOrder D (hf ▸ f.discrim_emod_four_eq_zero_or_one)
  have hωpos : 0 < Algebra.norm ℚ (omegaUnit D : QuadraticAlgebra ℚ (D : ℚ) 0) := by
    have hDQ : (D : ℚ) < 0 := by exact_mod_cast hneg
    simp only [coe_omegaUnit, Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def,
      re_omega, im_omega]
    linarith
  have htriv : NarrowPic.mkPrincipal O (omegaUnit D) = 1 :=
    NarrowPic.mkPrincipal_eq_one_of_norm_pos O (QuadraticAlgebra.finrank_eq_two (D : ℚ) 0) hωpos
  rw [narrowPicClass_negForm_eq_mkPrincipal_omega_mul_inv hf hprim, htriv, one_mul]

end NarrowWideCompat

/-! ### 4. Real Quadratic Radicands and Exact Narrow-to-Wide Index Dichotomy -/

section RealQuadraticNarrowDichotomy

/-- For squarefree `d : ℕ` with `[Fact (¬ IsSquare (d : ℤ))]`, the discriminant of `ℚ(√d)` is `d`
if `d ≡ 1 (mod 4)` and `4 d` otherwise. -/
theorem squarefreeRadicand_discr_eq {d : ℕ} (hsf : Squarefree d) [Fact (¬ IsSquare (d : ℤ))] :
    NumberField.discr (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) =
      if (d : ℤ) % 4 = 1 then (d : ℤ) else 4 * (d : ℤ) := by
  have hsf_int : Squarefree (d : ℤ) := Int.squarefree_natCast.mpr hsf
  split_ifs with hmod
  · exact QuadraticAlgebra.discr_eq_of_mod_four_eq_one hsf_int hmod
  · exact QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hsf_int hmod

/-- The field discriminant of `ℚ(√d)` for squarefree `d` is a fundamental discriminant. -/
theorem squarefreeRadicand_isFundamentalDiscr {d : ℕ} (hsf : Squarefree d)
    [Fact (¬ IsSquare (d : ℤ))] :
    Int.IsFundamentalDiscr (NumberField.discr (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0)) := by
  have hsf_int : Squarefree (d : ℤ) := Int.squarefree_natCast.mpr hsf
  rw [squarefreeRadicand_discr_eq hsf,
    ← TauCeti.Multiquadratic.fundamentalDiscriminant_def (d : ℤ)]
  exact TauCeti.Multiquadratic.isFundamentalDiscr_fundamentalDiscriminant hsf_int

/-- The field discriminant of `ℚ(√d)` is strictly positive for squarefree `d ≥ 2`. -/
theorem squarefreeRadicand_discr_pos {d : ℕ} (hd : 2 ≤ d) (hsf : Squarefree d)
    [Fact (¬ IsSquare (d : ℤ))] :
    0 < NumberField.discr (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) := by
  rw [squarefreeRadicand_discr_eq hsf]
  split_ifs <;> omega

/-- The field discriminant of `ℚ(√d)` is congruent to `0` or `1` modulo `4`. -/
theorem squarefreeRadicand_discr_emod_four {d : ℕ} (hsf : Squarefree d)
    [Fact (¬ IsSquare (d : ℤ))] :
    NumberField.discr (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) % 4 = 0 ∨
      NumberField.discr (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) % 4 = 1 := by
  rw [squarefreeRadicand_discr_eq hsf]
  split_ifs with hmod
  · exact Or.inr hmod
  · exact Or.inl (by omega)

/-- The field discriminant of `ℚ(√d)` for squarefree `d ≥ 2` is not a square in `ℤ`. -/
theorem squarefreeRadicand_discr_not_isSquare {d : ℕ} (hd : 2 ≤ d) (hsf : Squarefree d)
    [Fact (¬ IsSquare (d : ℤ))] :
    ¬ IsSquare (NumberField.discr (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0)) := by
  have hns : ¬ IsSquare (d : ℤ) :=
    NumberField.not_isSquare_intCast_of_two_le_of_squarefree hd hsf
  rw [squarefreeRadicand_discr_eq hsf]
  split_ifs
  · exact hns
  · rintro ⟨r, hr⟩
    have h2 : (2 : ℤ) ∣ r := by
      have h2sq : (2 : ℤ) ∣ r * r := ⟨2 * (d : ℤ), by linarith⟩
      exact (Int.prime_two.dvd_or_dvd h2sq).elim id id
    rcases h2 with ⟨k, rfl⟩
    exact hns ⟨k, by linarith⟩

/-- **Fundamental discriminant characterization for squarefree real quadratic radicands**: for
squarefree `d ≥ 2`, the discriminant of `ℚ(√d)` equals `d` when `d ≡ 1 (mod 4)` and `4 d`
otherwise, is strictly positive, is congruent to `0` or `1` modulo `4`, and is nonsquare. -/
theorem squarefreeRadicand_fundamentalDiscriminant {d : ℕ} (hd : 2 ≤ d) (hsf : Squarefree d)
    [Fact (¬ IsSquare (d : ℤ))] :
    NumberField.discr (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) =
        (if (d : ℤ) % 4 = 1 then (d : ℤ) else 4 * (d : ℤ)) ∧
      0 < NumberField.discr (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) ∧
      (NumberField.discr (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) % 4 = 0 ∨
        NumberField.discr (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) % 4 = 1) ∧
      ¬ IsSquare (NumberField.discr (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0)) :=
  ⟨squarefreeRadicand_discr_eq hsf, squarefreeRadicand_discr_pos hd hsf,
    squarefreeRadicand_discr_emod_four hsf, squarefreeRadicand_discr_not_isSquare hd hsf⟩

/-- For squarefree `d`, the quadratic order of discriminant `D = discr ℚ(√d)` is the maximal
order of `QuadraticAlgebra ℚ (D : ℚ) 0`. -/
theorem squarefreeRadicand_numberFieldOrder_eq_maximal {d : ℕ} (hsf : Squarefree d)
    [Fact (¬ IsSquare (d : ℤ))]
    [Fact (¬ IsSquare (NumberField.discr (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0)))] :
    TauCeti.QuadraticOrder.numberFieldOrder
        (NumberField.discr (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0))
        (squarefreeRadicand_discr_emod_four hsf) =
      maximalNumberFieldOrder
        (QuadraticAlgebra ℚ ((NumberField.discr (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) : ℤ) : ℚ)
          0) :=
  (TauCeti.QuadraticOrder.numberFieldOrder_eq_maximal_iff _ _).mpr
    (squarefreeRadicand_isFundamentalDiscr hsf)

/-- **Exact `[Cl⁺(K) : Cl(K)] ∈ {1, 2}` dichotomy for real quadratic fields**: for any quadratic
number field `K` (`[K : ℚ] = 2`) with positive discriminant `0 < NumberField.discr K`, the kernel
of `Cl⁺(K) → Cl(K)` has order in `{1, 2}`, `h⁺(K) = h(K)` if and only if `𝓞 K` contains a unit of
norm `-1`, and `h⁺(K) = 2 h(K)` if and only if no unit of `𝓞 K` has norm `-1`. -/
theorem realQuadratic_narrowClassGroup_index_dichotomy (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hpos : 0 < NumberField.discr K) :
    Nat.card (MonoidHom.ker (NumberField.NarrowClassGroup.toClassGroup (K := K))) ∈
        ({1, 2} : Set ℕ) ∧
      (Nat.card (NumberField.NarrowClassGroup K) = NumberField.classNumber K ↔
        ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ ((u : 𝓞 K) : K) = -1) ∧
      (Nat.card (NumberField.NarrowClassGroup K) = 2 * NumberField.classNumber K ↔
        ∀ u : (𝓞 K)ˣ, Algebra.norm ℚ ((u : 𝓞 K) : K) ≠ -1) := by
  obtain ⟨θ, d, hmin, hgen, hsf⟩ := NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  have hdpos : 0 < d := by
    have hdiscr := TauCeti.Multiquadratic.discr_eq_fundamentalDiscriminant hmin hgen hsf
    rw [hdiscr, TauCeti.Multiquadratic.fundamentalDiscriminant_def] at hpos
    split_ifs at hpos <;> omega
  have hker_le : Nat.card (MonoidHom.ker (NumberField.NarrowClassGroup.toClassGroup (K := K))) ≤
      2 := NumberField.card_ker_toClassGroup_le_two hK
  have hker_pos : 0 <
      Nat.card (MonoidHom.ker (NumberField.NarrowClassGroup.toClassGroup (K := K))) :=
    Nat.card_pos
  have hker_mem : Nat.card (MonoidHom.ker (NumberField.NarrowClassGroup.toClassGroup (K := K))) ∈
      ({1, 2} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hcl_eq : Nat.card (NumberField.NarrowClassGroup K) = NumberField.classNumber K ↔
      ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ ((u : 𝓞 K) : K) = -1 := by
    simpa [NumberField.classNumber] using
      NumberField.NarrowClassGroup.card_eq_card_classGroup_iff_exists_norm_eq_neg_one hmin hgen
        hdpos
  have hcl_two : Nat.card (NumberField.NarrowClassGroup K) = 2 * NumberField.classNumber K ↔
      ∀ u : (𝓞 K)ˣ, Algebra.norm ℚ ((u : 𝓞 K) : K) ≠ -1 := by
    constructor
    · intro htwo u hu
      have heq : Nat.card (NumberField.NarrowClassGroup K) = NumberField.classNumber K :=
        hcl_eq.mpr ⟨u, hu⟩
      have hcl_pos : 0 < NumberField.classNumber K := by
        rw [NumberField.classNumber]
        exact Fintype.card_pos
      omega
    · intro hno
      open TauCeti.NumberField.NarrowClassGroup in
      have hcard :=
        card_eq_two_mul_card_classGroup_of_forall_norm_ne_neg_one hmin hgen hdpos hno
      simpa [NumberField.classNumber] using hcard
  exact ⟨hker_mem, hcl_eq, hcl_two⟩

/-- Specialization of `realQuadratic_narrowClassGroup_index_dichotomy` to `ℚ(√d)` for a
squarefree radicand `d ≥ 2`. -/
theorem radicand_narrowClassGroup_index_dichotomy {d : ℕ} (hd : 2 ≤ d) (hsf : Squarefree d)
    [Fact (¬ IsSquare (d : ℤ))] :
    Nat.card (MonoidHom.ker
        (NumberField.NarrowClassGroup.toClassGroup (K := QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0))) ∈
        ({1, 2} : Set ℕ) ∧
      (Nat.card (NumberField.NarrowClassGroup (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0)) =
          NumberField.classNumber (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) ↔
        ∃ u : (𝓞 (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0))ˣ,
          Algebra.norm ℚ ((u : 𝓞 (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0)) :
            QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) = -1) ∧
      (Nat.card (NumberField.NarrowClassGroup (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0)) =
          2 * NumberField.classNumber (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) ↔
        ∀ u : (𝓞 (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0))ˣ,
          Algebra.norm ℚ ((u : 𝓞 (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0)) :
            QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) ≠ -1) :=
  realQuadratic_narrowClassGroup_index_dichotomy (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0)
    (QuadraticAlgebra.finrank_eq_two ((d : ℤ) : ℚ) 0) (squarefreeRadicand_discr_pos hd hsf)

/-- **Negative-Pell criterion**: any integer solution of `b² - d a² = -1` for squarefree `d ≥ 2`
supplies a unit of norm `-1` in `𝓞 (ℚ(√d))` and forces `h⁺(ℚ(√d)) = h(ℚ(√d))`. -/
theorem negativePell_narrowClassGroup_eq_classGroup {d : ℕ} (hd : 2 ≤ d) (hsf : Squarefree d)
    [Fact (¬ IsSquare (d : ℤ))] {a b : ℤ} (hab : b ^ 2 - (d : ℤ) * a ^ 2 = -1) :
    Nat.card (NumberField.NarrowClassGroup (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0)) =
      NumberField.classNumber (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) := by
  have hu := NumberField.exists_norm_eq_neg_one_of_sq_sub_mul_sq_eq_neg_one
    (QuadraticAlgebra.minpoly_integralSqrt_omega (d := (d : ℤ)))
    (QuadraticAlgebra.adjoin_integralSqrt_omega (d := (d : ℤ))) hab
  exact (radicand_narrowClassGroup_index_dichotomy hd hsf).2.1.mpr hu

/-- In `ℚ(√d)`, a unit of norm `-1` scales every nonzero element to a totally positive element. -/
theorem radicand_exists_unit_isTotallyPositive_smul_of_norm_eq_neg_one (d : ℕ)
    [Fact (¬ IsSquare (d : ℤ))] {u : (𝓞 (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0))ˣ}
    (hu : Algebra.norm ℚ ((u : 𝓞 (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0)) :
      QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) = -1)
    {x : QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0} (hx : x ≠ 0) :
    ∃ v : (𝓞 (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0))ˣ, NumberField.IsTotallyPositive (v • x) :=
  NumberField.exists_unit_isTotallyPositive_smul_of_norm_eq_neg_one
    (QuadraticAlgebra.minpoly_integralSqrt_omega (d := (d : ℤ)))
    (QuadraticAlgebra.adjoin_integralSqrt_omega (d := (d : ℤ))) hu hx

/-- **Class-number-one narrow dichotomy**: for any real quadratic class-number-one radicand `d`
(`IsRealQuadraticClassNumberOneRadicand d`), the narrow class number `h⁺(ℚ(√d))` equals `1` if
and only if `𝓞 (ℚ(√d))` contains a unit of norm `-1`, equals `2` if and only if no unit has norm
`-1`, and always lies in `{1, 2}`. -/
theorem realQuadratic_classOne_narrowDichotomy {d : ℕ}
    (hd : NumberField.IsRealQuadraticClassNumberOneRadicand d)
    [Fact (¬ IsSquare (d : ℤ))] :
    (Nat.card (NumberField.NarrowClassGroup (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0)) = 1 ↔
      ∃ u : (𝓞 (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0))ˣ,
        Algebra.norm ℚ ((u : 𝓞 (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0)) :
          QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) = -1) ∧
    (Nat.card (NumberField.NarrowClassGroup (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0)) = 2 ↔
      ∀ u : (𝓞 (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0))ˣ,
        Algebra.norm ℚ ((u : 𝓞 (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0)) :
          QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) ≠ -1) ∧
    (Nat.card (NumberField.NarrowClassGroup (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0)) = 1 ∨
      Nat.card (NumberField.NarrowClassGroup (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0)) = 2) := by
  obtain ⟨hd2, hsf, hcl⟩ := (NumberField.isRealQuadraticClassNumberOneRadicand_iff d).mp hd
  obtain ⟨-, heq, htwo⟩ := radicand_narrowClassGroup_index_dichotomy hd2 hsf
  rw [hcl] at heq htwo
  rw [mul_one] at htwo
  refine ⟨heq, htwo, ?_⟩
  by_cases hu : ∃ u : (𝓞 (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0))ˣ,
      Algebra.norm ℚ ((u : 𝓞 (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0)) :
        QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) = -1
  · exact Or.inl (heq.mpr hu)
  · exact Or.inr (htwo.mpr (by push Not at hu; exact hu))

end RealQuadraticNarrowDichotomy

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses

/-- Concrete witness `d = 2`: `ℚ(√2)` has class number `1`, contains the norm-`-1` unit `1 + √2`,
and has narrow class number `h⁺(ℚ(√2)) = 1`. -/
theorem witness_realQuadratic_two_narrowClassNumber_eq_one :
    NumberField.IsRealQuadraticClassNumberOneRadicand 2 ∧
      ∀ [Fact (¬ IsSquare ((2 : ℕ) : ℤ))],
        (∃ u : (𝓞 (QuadraticAlgebra ℚ (((2 : ℕ) : ℤ) : ℚ) 0))ˣ,
          Algebra.norm ℚ ((u : 𝓞 (QuadraticAlgebra ℚ (((2 : ℕ) : ℤ) : ℚ) 0)) :
            QuadraticAlgebra ℚ (((2 : ℕ) : ℤ) : ℚ) 0) = -1) ∧
        Nat.card (NumberField.NarrowClassGroup (QuadraticAlgebra ℚ (((2 : ℕ) : ℤ) : ℚ) 0)) =
          1 := by
  refine ⟨NumberField.isRealQuadraticClassNumberOneRadicand_two, @fun _ ↦ ?_⟩
  have hu := NumberField.exists_norm_eq_neg_one_of_sq_sub_mul_sq_eq_neg_one
    (QuadraticAlgebra.minpoly_integralSqrt_omega (d := ((2 : ℕ) : ℤ)))
    (QuadraticAlgebra.adjoin_integralSqrt_omega (d := ((2 : ℕ) : ℤ)))
    (a := 1) (b := 1) (by norm_num)
  exact ⟨hu, (realQuadratic_classOne_narrowDichotomy
    NumberField.isRealQuadraticClassNumberOneRadicand_two).1.mpr hu⟩

/-- Concrete witness `d = 5`: `ℚ(√5)` has class number `1`, contains the fundamental unit
`(1 + √5) / 2` of norm `-1`, and has narrow class number `h⁺(ℚ(√5)) = 1`. -/
theorem witness_realQuadratic_five_narrowClassNumber_eq_one :
    NumberField.IsRealQuadraticClassNumberOneRadicand 5 ∧
      ∀ [Fact (¬ IsSquare ((5 : ℕ) : ℤ))],
        (∃ u : (𝓞 (QuadraticAlgebra ℚ (((5 : ℕ) : ℤ) : ℚ) 0))ˣ,
          Algebra.norm ℚ ((u : 𝓞 (QuadraticAlgebra ℚ (((5 : ℕ) : ℤ) : ℚ) 0)) :
            QuadraticAlgebra ℚ (((5 : ℕ) : ℤ) : ℚ) 0) = -1) ∧
        Nat.card (NumberField.NarrowClassGroup (QuadraticAlgebra ℚ (((5 : ℕ) : ℤ) : ℚ) 0)) =
          1 := by
  refine ⟨NumberField.isRealQuadraticClassNumberOneRadicand_five, @fun _ ↦ ?_⟩
  have hsf5 : Squarefree ((5 : ℕ) : ℤ) := Int.squarefree_natCast.mpr Nat.prime_five.squarefree
  have hd4 : ((5 : ℕ) : ℤ) % 4 = 1 := by decide
  let e := QuadraticAlgebra.ringOfIntegersEquivHalf hsf5 hd4
  let φ : QuadraticAlgebra ℤ ((((5 : ℕ) : ℤ) - 1) / 4) 1 := QuadraticAlgebra.omega
  let ψ : QuadraticAlgebra ℤ ((((5 : ℕ) : ℤ) - 1) / 4) 1 := ⟨-1, 1⟩
  have hmul : φ * ψ = 1 := by ext <;> simp [φ, ψ]
  let u := Units.mkOfMulEqOne (e.symm φ) (e.symm ψ) (by rw [← map_mul, hmul, map_one])
  have hnorm_int : Algebra.norm ℤ (u : 𝓞 (QuadraticAlgebra ℚ (((5 : ℕ) : ℤ) : ℚ) 0)) = -1 := by
    change Algebra.norm ℤ (e.symm φ) = -1
    rw [QuadraticAlgebra.norm_ringOfIntegersEquivHalf_symm hsf5 hd4 φ]
    norm_num [φ]
  have hu : ∃ u : (𝓞 (QuadraticAlgebra ℚ (((5 : ℕ) : ℤ) : ℚ) 0))ˣ,
      Algebra.norm ℚ ((u : 𝓞 (QuadraticAlgebra ℚ (((5 : ℕ) : ℤ) : ℚ) 0)) :
        QuadraticAlgebra ℚ (((5 : ℕ) : ℤ) : ℚ) 0) = -1 :=
    ⟨u, by rw [← Algebra.coe_norm_int, hnorm_int]; norm_num⟩
  exact ⟨hu, (realQuadratic_classOne_narrowDichotomy
    NumberField.isRealQuadraticClassNumberOneRadicand_five).1.mpr hu⟩

/-- Concrete sharpness witness `d = 3`: `3` is squarefree and no unit of `𝓞 (ℚ(√3))` has norm
`-1`, so `h⁺(ℚ(√3)) = 2 h(ℚ(√3))`. -/
theorem witness_realQuadratic_three_narrowClassNumber_eq_two_mul :
    Squarefree (3 : ℕ) ∧
      ∀ [Fact (¬ IsSquare ((3 : ℕ) : ℤ))],
        (∀ u : (𝓞 (QuadraticAlgebra ℚ (((3 : ℕ) : ℤ) : ℚ) 0))ˣ,
          Algebra.norm ℚ ((u : 𝓞 (QuadraticAlgebra ℚ (((3 : ℕ) : ℤ) : ℚ) 0)) :
            QuadraticAlgebra ℚ (((3 : ℕ) : ℤ) : ℚ) 0) ≠ -1) ∧
        Nat.card (NumberField.NarrowClassGroup (QuadraticAlgebra ℚ (((3 : ℕ) : ℤ) : ℚ) 0)) =
          2 * NumberField.classNumber (QuadraticAlgebra ℚ (((3 : ℕ) : ℤ) : ℚ) 0) := by
  have hsf3 : Squarefree (3 : ℕ) := Nat.prime_three.squarefree
  refine ⟨hsf3, @fun _ ↦ ?_⟩
  have hno : ∀ u : (𝓞 (QuadraticAlgebra ℚ (((3 : ℕ) : ℤ) : ℚ) 0))ˣ,
      Algebra.norm ℚ ((u : 𝓞 (QuadraticAlgebra ℚ (((3 : ℕ) : ℤ) : ℚ) 0)) :
        QuadraticAlgebra ℚ (((3 : ℕ) : ℤ) : ℚ) 0) ≠ -1 := fun u ↦
    TauCeti.NumberField.norm_ne_neg_one_of_mod_four_eq_three_of_dvd
      (QuadraticAlgebra.minpoly_integralSqrt_omega (d := ((3 : ℕ) : ℤ)))
      (QuadraticAlgebra.adjoin_integralSqrt_omega (d := ((3 : ℕ) : ℤ)))
      (Int.squarefree_natCast.mpr hsf3) (p := 3) (by decide) dvd_rfl (u : 𝓞 _)
  exact ⟨hno, (radicand_narrowClassGroup_index_dichotomy (d := 3) (by decide) hsf3).2.2.mpr hno⟩

/-- Concrete ambiguous witness at discriminant `-20`: the principal form `⟨1, 0, 5⟩` is primitive,
ambiguous, and maps to `1` in `Pic (O_{-20})`. -/
theorem witness_ambiguous_principal_negTwenty :
    let f : BinaryQuadraticForm ℤ := ⟨1, 0, 5⟩
    f.discrim = -20 ∧ f.IsPrimitive ∧ IsAmbiguousProperForm f ∧
      ∀ [Fact (¬ IsSquare (-20 : ℤ))],
        picClass (-20) (Or.inl rfl)
            ⟨f, (mem_primitiveForms (-20) f).mpr ⟨by decide, by
              rw [isPrimitive_iff, content_def]; decide⟩⟩ = 1 := by
  intro f
  exact ⟨by decide, by rw [isPrimitive_iff, content_def]; decide,
    isAmbiguousProperForm_of_b_eq_zero rfl,
    @fun _ ↦ isUnit_a_mapsTo_trivialPicClass (Or.inl rfl) (by simp [f])⟩

/-- Concrete nontrivial `2`-torsion witness at discriminant `-20`: `⟨2, 2, 3⟩` is primitive,
ambiguous (`b = a`), satisfies `picClass ^ 2 = 1`, and is not trivial in `Pic (O_{-20})`. -/
theorem witness_ambiguous_nontrivial_negTwenty :
    let f : BinaryQuadraticForm ℤ := ⟨2, 2, 3⟩
    f.discrim = -20 ∧ f.IsPrimitive ∧ 0 < f.a ∧ IsAmbiguousProperForm f ∧
      ∀ [Fact (¬ IsSquare (-20 : ℤ))],
        let c := picClass (-20) (Or.inl rfl)
          ⟨f, (mem_primitiveForms (-20) f).mpr ⟨by decide, by
            rw [isPrimitive_iff, content_def]; decide⟩⟩
        c ^ 2 = 1 ∧ c ≠ 1 := by
  intro f
  have hdisc : f.discrim = -20 := by decide
  have hprim : f.IsPrimitive := by rw [isPrimitive_iff, content_def]; decide
  have ha : 0 < f.a := by decide
  have hamb : IsAmbiguousProperForm f := isAmbiguousProperForm_of_b_eq_a rfl
  refine ⟨hdisc, hprim, ha, hamb, @fun _ ↦ ?_⟩
  refine ⟨(ambiguousForm_twoTorsion_picClass (Or.inl rfl) (by decide) hdisc hprim ha).mp hamb,
    fun h1 ↦ ?_⟩
  let g : BinaryQuadraticForm ℤ := ⟨1, 0, 5⟩
  have hg1 : picClass (-20) (Or.inl rfl) ⟨g, (mem_primitiveForms (-20) g).mpr
      ⟨by decide, by rw [isPrimitive_iff, content_def]; decide⟩⟩ = 1 :=
    isUnit_a_mapsTo_trivialPicClass (Or.inl rfl) (by simp [g])
  obtain ⟨γ, hγ⟩ := (picClass_eq_picClass_iff_of_neg (-20) (Or.inl rfl) (by decide)
    (by decide : 0 < g.a) ha).mp (hg1.trans h1.symm)
  have hγa := congrArg (fun q : primitiveForms (-20) ↦ (q : BinaryQuadraticForm ℤ).a) hγ
  simp only [SubMulAction.val_smul, smul_a, g, f] at hγa
  have hsq_eq : (γ 1 1) ^ 2 + 5 * (γ 1 0) ^ 2 = 2 := by linarith
  by_cases hr : γ 1 0 = 0
  · rw [hr] at hsq_eq
    have hle : γ 1 1 ≤ 1 ∨ 2 ≤ γ 1 1 := by omega
    have hge : γ 1 1 ≤ -2 ∨ -1 ≤ γ 1 1 := by omega
    rcases hle with h1 | h2 <;> rcases hge with hm2 | hm1 <;> nlinarith
  · have hrcases : γ 1 0 ≤ -1 ∨ 1 ≤ γ 1 0 := by omega
    have hr2 : 1 ≤ (γ 1 0) ^ 2 := by rcases hrcases with h | h <;> nlinarith
    nlinarith [sq_nonneg (γ 1 1)]

/-- Concrete non-ambiguous witness at discriminant `-23`: `⟨2, 1, 3⟩` is primitive with positive
leading coefficient, is not ambiguous, and has `picClass ^ 2 ≠ 1` in `Pic (O_{-23})`. -/
theorem witness_nonAmbiguous_negTwentyThree :
    let f : BinaryQuadraticForm ℤ := ⟨2, 1, 3⟩
    f.discrim = -23 ∧ f.IsPrimitive ∧ 0 < f.a ∧ ¬ IsAmbiguousProperForm f ∧
      ∀ [Fact (¬ IsSquare (-23 : ℤ))],
        picClass (-23) (Or.inr rfl)
            ⟨f, (mem_primitiveForms (-23) f).mpr ⟨by decide, by
              rw [isPrimitive_iff, content_def]; decide⟩⟩ ^ 2 ≠ 1 := by
  intro f
  have hdisc : f.discrim = -23 := by decide
  have hprim : f.IsPrimitive := by rw [isPrimitive_iff, content_def]; decide
  have ha : 0 < f.a := by decide
  have hnot : ¬ IsAmbiguousProperForm f := by
    rintro ⟨γ, hγ⟩
    have ha_eq := congrArg BinaryQuadraticForm.a hγ
    have hb_eq := congrArg BinaryQuadraticForm.b hγ
    simp only [smul_a, smul_b, reflected_a, reflected_b, reflected_c, f] at ha_eq hb_eq
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact γ.2
    have hcomp : (4 * γ 1 1 + γ 1 0) ^ 2 + 23 * (γ 1 0) ^ 2 = 16 := by linarith
    have hr0 : γ 1 0 = 0 := by
      by_contra hr
      have hrcases : γ 1 0 ≤ -1 ∨ 1 ≤ γ 1 0 := by omega
      have hr2 : 1 ≤ (γ 1 0) ^ 2 := by rcases hrcases with h | h <;> nlinarith
      nlinarith [sq_nonneg (4 * γ 1 1 + γ 1 0)]
    rw [hr0] at hdet hb_eq
    have hprod : γ 0 0 * γ 1 1 = 1 := by linarith
    rw [hprod] at hb_eq
    have hk : 4 * (γ 0 1 * γ 1 1) = -2 := by linarith
    omega
  exact ⟨hdisc, hprim, ha, hnot, @fun _ ↦
    mt (ambiguousForm_twoTorsion_picClass (Or.inr rfl) (by decide) hdisc hprim ha).mpr hnot⟩

/-- Concrete negative-leading oriented ideal witness at discriminant `8`: `f = ⟨-1, 0, 2⟩` has
orientation factor `√8 = QuadraticAlgebra.omega`, norm `-8`, positive-norm change factor under
`γ = !![0, 1; -1, 1] ∈ SL(2, ℤ)`, and trivial narrow Picard class. -/
theorem witness_negativeLeading_eight :
    let f : BinaryQuadraticForm ℤ := ⟨-1, 0, 2⟩
    let γ : SL(2, ℤ) := ⟨!![0, 1; -1, 1], by decide⟩
    f.discrim = 8 ∧ f.IsPrimitive ∧ f.a < 0 ∧ (γ • f).a = 1 ∧
      ∀ [Fact (¬ IsSquare (8 : ℤ))],
        (f.idealSignFactor 8 : QuadraticAlgebra ℚ (8 : ℚ) 0) = QuadraticAlgebra.omega ∧
        Algebra.norm ℚ (f.idealSignFactor 8 : QuadraticAlgebra ℚ (8 : ℚ) 0) = -8 ∧
        (f.orientedInvertibleFractionalIdeal 8 (by decide)
            (by rw [isPrimitive_iff, content_def]; decide)).val =
          FractionalIdeal.spanSingleton _ (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (8 : ℚ) 0) *
            f.fractionalIdeal 8 (by decide) ∧
        0 < Algebra.norm ℚ (f.orientedIdealChangeFactor 8 (by decide) γ :
          QuadraticAlgebra ℚ (8 : ℚ) 0) ∧
        f.narrowPicClass 8 (by decide) (by rw [isPrimitive_iff, content_def]; decide) = 1 := by
  intro f γ
  have hdisc : f.discrim = 8 := by decide
  have hprim : f.IsPrimitive := by rw [isPrimitive_iff, content_def]; decide
  have hneg : f.a < 0 := by decide
  have hγa : (γ • f).a = 1 := by rw [smul_a]; decide
  refine ⟨hdisc, hprim, hneg, hγa, @fun _ ↦
    ⟨coe_idealSignFactor_of_not_a_pos f 8 (by decide), by rw [norm_idealSignFactor]; simp [f],
      orientedIdeal_of_a_neg_eq_omega_mul hdisc hprim hneg,
      orientedIdealChangeFactor_norm_pos f hdisc γ, ?_⟩⟩
  rw [← narrowPicClass_smul f 8 hdisc hprim γ]
  exact a_eq_one_mapsTo_trivialNarrowPicClass ((discrim_smul γ f).trans hdisc)
    ((isPrimitive_smul_iff f γ).mpr hprim) hγa

end ConcreteWitnesses

end NumberTheory.BinaryQuadFormPicardInterop
