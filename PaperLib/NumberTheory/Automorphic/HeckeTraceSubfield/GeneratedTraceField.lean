/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import Mathlib.RingTheory.RamificationInertia.Basic

import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hecke Eigenvalue Coefficient Subfields, Integral Trace Descent, and Prime-Power Contraction

Given an ambient number field `K : IntermediateField ℚ (AlgebraicClosure ℚ)`, a prime/index locus
`L : ℕ → Prop`, and an integral Hecke trace sequence `T : ℕ → 𝓞 K`, this module constructs the
minimal subfield `generatedCoeffField L T ≤ K` generated over `ℚ` by the values `{T(q) : q ∈ L}`,
descends `T` canonically to an integral trace sequence `descendIntegralTrace L T` valued in
`𝓞 (generatedCoeffField L T)`, and establishes exact Dedekind prime-power contraction formulas
along the ring-of-integers inclusion `𝓞 (generatedCoeffField L T) ↪ 𝓞 K`, following Shimura
(*Introduction to the Arithmetic Theory of Automorphic Functions*, 1971, Chapter 3), Ribet
(*Invent. Math.* **34**, 1976), Neukirch (*Algebraic Number Theory*, 1999, Chapter I, §8), and
Bellaïche and Chenevier (*Astérisque* **324**, 2009, Chapter 7), unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Generated Hecke Coefficient Field and Degree Bounds**: defines `generatedCoeffField L T` via
   `IntermediateField.adjoin ℚ`, proves `generatedCoeffField_le : generatedCoeffField L T ≤ K`,
   establishes automatic finite-dimensionality `FiniteDimensional ℚ (generatedCoeffField L T)` and
   `NumberField (generatedCoeffField L T)` whenever `[FiniteDimensional ℚ K]`, and proves both the
   multiplicative tower identity and `Module.finrank ℚ (generatedCoeffField L T) ≤
   Module.finrank ℚ K`.
2. **Integral Trace Descent and Exact Self-Generation**: constructs `descendIntegralTrace L T :
   ℕ → 𝓞 (generatedCoeffField L T)` taking `(T q)` on `L q` (via integral closure of `ℤ` in
   `generatedCoeffField L T`) and `0` outside `L`, proves exact compatibility in both `𝓞 K` and
   `AlgebraicClosure ℚ` on `L`, and proves exact self-generation
   `generatedCoeffField L (descendIntegralTrace L T) = generatedCoeffField L T`.
3. **Height-One Prime Contraction and Exact Ceiling Ramification Law**: for any height-one prime
   `𝔭 : HeightOneSpectrum (𝓞 K)` lying above a rational prime `ℓ` (`(ℓ : 𝓞 K) ∈ 𝔭.asIdeal`),
   constructs `contractHeightOnePrime L T 𝔭 hℓ : HeightOneSpectrum (𝓞 (generatedCoeffField L T))`
   via `Ideal.comap`, bounds its ramification index by `1 ≤ e(𝔭 / 𝔭₀) ≤ [K : K₀]`, and proves the
   exact Dedekind ideal-power contraction identity
   `(𝔭.asIdeal ^ m).comap (ringOfIntegersInclusion L T) =
   (contractHeightOnePrime L T 𝔭 hℓ).asIdeal ^ ((m + e - 1) / e)` together with unramified
   (`e = 1`) exact power preservation and `e * m`-multiplied exact contraction.
4. **Sharpness of Ramification Division (`ℤ ⊆ ℤ[i]` at `(1 + i)² ∩ ℤ`)**: proves on the Gaussian
   integers `ℤ[i]` that `(Ideal.span {1 + i} ^ 2).comap (algebraMap ℤ ℤ[i]) = Ideal.span {2} ≠
   Ideal.span {2} ^ 2`, demonstrating that dividing the congruence exponent by the ramification
   index is indispensable in ramified extensions.

## Main definitions

All public declarations live in `PaperLib.NumberTheory.Automorphic.HeckeTraceSubfield`:
* `generatedCoeffField`, `coeffFieldInclusion`, `ringOfIntegersInclusion`: the generated Hecke
  coefficient subfield `ℚ({T(q) : L q}) ≤ K` and its canonical field and ring-of-integers
  inclusions into `K` and `𝓞 K`.
* `descendIntegralTrace`: canonical descent of `T : ℕ → 𝓞 K` to `ℕ → 𝓞 (generatedCoeffField L T)`.
* `contractHeightOnePrime`, `contractRamificationIdx`: contraction of a height-one prime `𝔭` of
  `𝓞 K` above `(ℓ)` to `𝓞 (generatedCoeffField L T)` and its relative ramification index.

## Main results

* `generatedCoeffField_le`, `generatedCoeffField_le_iff`, `finrank_generatedCoeffField_le`,
  `finrank_generatedCoeffField_dvd`: subfield inclusion and `ℚ`-dimension bounds.
* `ringOfIntegersInclusion_descendIntegralTrace`, `algebraMap_descendIntegralTrace_eq`,
  `adjoin_descendIntegralTrace_eq`, `generatedCoeffField_descendIntegralTrace`: exact compatibility
  and self-generation of the descended integral trace sequence.
* `comap_pow_asIdeal_eq_pow_ceil_div`, `comap_pow_asIdeal_of_ramificationIdx_one`,
  `comap_pow_mul_ramificationIdx_eq`, `comap_pow_contractHeightOnePrime_eq`,
  `mem_pow_contractHeightOnePrime_iff`, `comap_pow_contractHeightOnePrime_of_ramificationIdx_one`,
  `contractRamificationIdx_pos`, `contractRamificationIdx_le_finrank`: exact Dedekind ideal-power
  contraction laws and ramification index bounds.
* `gaussianInt_comap_span_one_add_i_sq`, `gaussianInt_comap_span_one_add_i_sq_ne_span_two_sq`:
  sharpness counterexample in `ℤ ⊆ ℤ[i]` at the ramified prime `2 = -i(1 + i)²`.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions* (1971), Publications
  of the Mathematical Society of Japan **11**, Princeton University Press, Chapter 3, MR0314766,
  Zbl 0221.10029.
* K. A. Ribet, *A modular construction of unramified p-extensions of Q(mu_p)* (1976), Invent. Math.
  **34**, 151–162, doi:10.1007/BF01403065, MR0419403, Zbl 0335.12003.
* J. Neukirch, *Algebraic Number Theory* (1999), Grundlehren der mathematischen Wissenschaften
  **322**, Springer, Chapter I, §8, doi:10.1007/978-3-662-03983-0, MR1697859.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups* (2009),
  Astérisque **324**, Société Mathématique de France, Chapter 7, ISBN 978-2-85629-264-8,
  MR2656025, Zbl 1192.11035.
-/

public section

open IsDedekindDomain NumberField
open scoped BigOperators NumberField nonZeroDivisors

namespace PaperLib.NumberTheory.Automorphic.HeckeTraceSubfield

/-! ### 1. Generated Hecke Coefficient Subfield and Finite-Dimensionality -/

section GeneratedCoeffField

/-- Given an ambient subfield `K : IntermediateField ℚ (AlgebraicClosure ℚ)`, a locus
`L : ℕ → Prop`, and an integral trace sequence `T : ℕ → 𝓞 K`, `generatedCoeffField L T` is the
intermediate field `ℚ({T(q) : L q}) ≤ AlgebraicClosure ℚ` generated over `ℚ` by the trace values on
`L`. -/
@[expose] noncomputable def generatedCoeffField
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K) :
    IntermediateField ℚ (AlgebraicClosure ℚ) :=
  IntermediateField.adjoin ℚ
    (Set.range fun q : {q : ℕ // L q} ↦
      algebraMap K (AlgebraicClosure ℚ) (algebraMap (𝓞 K) K (T q.1)))

/-- Every trace value `T(q)` at an index `q` satisfying `L q` belongs to `generatedCoeffField L T`
inside `AlgebraicClosure ℚ`. -/
theorem mem_generatedCoeffField_of_locus
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    {q : ℕ} (hq : L q) :
    algebraMap K (AlgebraicClosure ℚ) (algebraMap (𝓞 K) K (T q)) ∈ generatedCoeffField L T :=
  IntermediateField.subset_adjoin ℚ _ ⟨⟨q, hq⟩, rfl⟩

/-- Universal characterization of `generatedCoeffField L T ≤ E` for any intermediate field
`E : IntermediateField ℚ (AlgebraicClosure ℚ)`. -/
theorem generatedCoeffField_le_iff
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    (E : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    generatedCoeffField L T ≤ E ↔
      ∀ q : ℕ, L q →
        algebraMap K (AlgebraicClosure ℚ) (algebraMap (𝓞 K) K (T q)) ∈ E := by
  rw [generatedCoeffField, IntermediateField.adjoin_le_iff]
  constructor
  · intro h q hq
    exact h ⟨⟨q, hq⟩, rfl⟩
  · rintro h _ ⟨⟨q, hq⟩, rfl⟩
    exact h q hq

/-- The generated coefficient field `generatedCoeffField L T` is contained in the ambient field
`K`. -/
theorem generatedCoeffField_le
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K) :
    generatedCoeffField L T ≤ K :=
  (generatedCoeffField_le_iff L T K).mpr fun q _ ↦ (algebraMap (𝓞 K) K (T q)).2

/-- Monotonicity of `generatedCoeffField` with respect to the locus `L`. -/
theorem generatedCoeffField_mono_locus
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {L₁ L₂ : ℕ → Prop}
    (hL : ∀ q, L₁ q → L₂ q) (T : ℕ → 𝓞 K) :
    generatedCoeffField L₁ T ≤ generatedCoeffField L₂ T := by
  rw [generatedCoeffField, IntermediateField.adjoin_le_iff]
  rintro x ⟨⟨q, hq⟩, rfl⟩
  exact mem_generatedCoeffField_of_locus L₂ T (hL q hq)

/-- When the locus `L` is empty, `generatedCoeffField L T` is the prime rational subfield `⊥`. -/
theorem generatedCoeffField_eq_bot_of_isEmpty
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {L : ℕ → Prop}
    (hL : ∀ q, ¬ L q) (T : ℕ → 𝓞 K) :
    generatedCoeffField L T = ⊥ := by
  rw [generatedCoeffField]
  have hempty :
      (Set.range fun q : {q : ℕ // L q} ↦
        algebraMap K (AlgebraicClosure ℚ) (algebraMap (𝓞 K) K (T q.1))) = ∅ := by
    ext x
    simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨q, hq⟩, _⟩
    exact hL q hq
  rw [hempty, IntermediateField.adjoin_empty]

/-- Canonical `ℚ`-algebra inclusion of `generatedCoeffField L T` into the ambient field `K`. -/
@[expose] noncomputable def coeffFieldInclusion
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K) :
    generatedCoeffField L T →ₐ[ℚ] K :=
  IntermediateField.inclusion (generatedCoeffField_le L T)

/-- The canonical field inclusion `coeffFieldInclusion L T` is injective. -/
theorem coeffFieldInclusion_injective
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K) :
    Function.Injective (coeffFieldInclusion L T) :=
  (coeffFieldInclusion L T).injective

/-- Compatibility of `coeffFieldInclusion L T` with the embeddings into `AlgebraicClosure ℚ`. -/
theorem algebraMap_coeffFieldInclusion
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    (x : generatedCoeffField L T) :
    algebraMap K (AlgebraicClosure ℚ) (coeffFieldInclusion L T x) =
      algebraMap (generatedCoeffField L T) (AlgebraicClosure ℚ) x :=
  rfl

/-- Every finite-dimensional intermediate field of `AlgebraicClosure ℚ` over `ℚ` is a
`NumberField`. -/
theorem numberField_of_finiteDimensional
    (E : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ E] :
    NumberField E :=
  { to_charZero := inferInstance
    to_finiteDimensional := inferInstance }

/-- Automatic finite-dimensionality of `generatedCoeffField L T` over `ℚ` when `K` is
finite-dimensional over `ℚ`. -/
instance instFiniteDimensionalGeneratedCoeffField
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [FiniteDimensional ℚ K]
    (L : ℕ → Prop) (T : ℕ → 𝓞 K) :
    FiniteDimensional ℚ (generatedCoeffField L T) :=
  Module.Finite.of_injective (coeffFieldInclusion L T).toLinearMap
    (coeffFieldInclusion_injective L T)

/-- Automatic `NumberField` instance on `generatedCoeffField L T` when `[FiniteDimensional ℚ K]`. -/
instance instNumberFieldGeneratedCoeffField
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [FiniteDimensional ℚ K]
    (L : ℕ → Prop) (T : ℕ → 𝓞 K) :
    NumberField (generatedCoeffField L T) :=
  numberField_of_finiteDimensional (generatedCoeffField L T)

/-- The `ℚ`-dimension of `generatedCoeffField L T` divides `Module.finrank ℚ K`. -/
theorem finrank_generatedCoeffField_dvd
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [FiniteDimensional ℚ K]
    (L : ℕ → Prop) (T : ℕ → 𝓞 K) :
    Module.finrank ℚ (generatedCoeffField L T) ∣ Module.finrank ℚ K := by
  let _ : Algebra (generatedCoeffField L T) K := (coeffFieldInclusion L T).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ (generatedCoeffField L T) K :=
    IsScalarTower.of_algebraMap_eq fun q ↦ ((coeffFieldInclusion L T).commutes q).symm
  exact ⟨Module.finrank (generatedCoeffField L T) K,
    (Module.finrank_mul_finrank ℚ (generatedCoeffField L T) K).symm⟩

/-- The `ℚ`-dimension of `generatedCoeffField L T` never exceeds `Module.finrank ℚ K`. -/
theorem finrank_generatedCoeffField_le
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [FiniteDimensional ℚ K]
    (L : ℕ → Prop) (T : ℕ → 𝓞 K) :
    Module.finrank ℚ (generatedCoeffField L T) ≤ Module.finrank ℚ K :=
  Nat.le_of_dvd Module.finrank_pos (finrank_generatedCoeffField_dvd L T)

end GeneratedCoeffField

/-! ### 2. Ring-of-Integers Inclusion, Integral Trace Descent, and Self-Generation -/

section DescendIntegralTrace

/-- Canonical ring homomorphism `𝓞 (generatedCoeffField L T) →+* 𝓞 K` induced by restricting
`coeffFieldInclusion L T` to rings of integers. -/
@[expose] noncomputable def ringOfIntegersInclusion
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K) :
    𝓞 (generatedCoeffField L T) →+* 𝓞 K :=
  RingOfIntegers.mapRingHom (coeffFieldInclusion L T).toRingHom

/-- Compatibility of `ringOfIntegersInclusion L T` with `coeffFieldInclusion L T`. -/
@[simp]
theorem coe_ringOfIntegersInclusion
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    (x : 𝓞 (generatedCoeffField L T)) :
    algebraMap (𝓞 K) K (ringOfIntegersInclusion L T x) =
      coeffFieldInclusion L T (algebraMap (𝓞 (generatedCoeffField L T)) _ x) :=
  rfl

/-- Compatibility of `ringOfIntegersInclusion L T` with the ambient `AlgebraicClosure ℚ`
embeddings. -/
theorem algebraMap_ringOfIntegersInclusion
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    (x : 𝓞 (generatedCoeffField L T)) :
    algebraMap K (AlgebraicClosure ℚ) (algebraMap (𝓞 K) K (ringOfIntegersInclusion L T x)) =
      algebraMap (generatedCoeffField L T) (AlgebraicClosure ℚ)
        (algebraMap (𝓞 (generatedCoeffField L T)) (generatedCoeffField L T) x) :=
  rfl

/-- The ring-of-integers inclusion `ringOfIntegersInclusion L T` is injective. -/
theorem ringOfIntegersInclusion_injective
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K) :
    Function.Injective (ringOfIntegersInclusion L T) := by
  intro x y hxy
  apply RingOfIntegers.ext
  apply coeffFieldInclusion_injective L T
  exact congrArg (algebraMap (𝓞 K) K) hxy

/-- Every trace value `T(q)` on the locus `L` is integral over `ℤ` when viewed in
`generatedCoeffField L T`. -/
theorem isIntegral_trace_in_generatedCoeffField
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    {q : ℕ} (hq : L q) :
    IsIntegral ℤ
      (⟨algebraMap K (AlgebraicClosure ℚ) (algebraMap (𝓞 K) K (T q)),
        mem_generatedCoeffField_of_locus L T hq⟩ : generatedCoeffField L T) := by
  have hintK : IsIntegral ℤ (algebraMap (𝓞 K) K (T q)) := RingOfIntegers.isIntegral_coe (T q)
  have heq :
      coeffFieldInclusion L T
        ⟨algebraMap K (AlgebraicClosure ℚ) (algebraMap (𝓞 K) K (T q)),
          mem_generatedCoeffField_of_locus L T hq⟩ =
        algebraMap (𝓞 K) K (T q) := by
    ext
    rfl
  rw [← heq] at hintK
  exact (isIntegral_algHom_iff ((coeffFieldInclusion L T).restrictScalars ℤ)
    (coeffFieldInclusion_injective L T)).mp hintK

/-- Canonical descent of an integral trace sequence `T : ℕ → 𝓞 K` to the ring of integers
`𝓞 (generatedCoeffField L T)`: equals `T(q)` (viewed in `𝓞 (generatedCoeffField L T)` by
integrality over `ℤ`) when `L q` holds, and `0` when `¬ L q`. -/
@[expose] noncomputable def descendIntegralTrace
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K) (q : ℕ) :
    𝓞 (generatedCoeffField L T) :=
  @dite _ (L q) (Classical.dec (L q))
    (fun hq ↦
      ⟨⟨algebraMap K (AlgebraicClosure ℚ) (algebraMap (𝓞 K) K (T q)),
        mem_generatedCoeffField_of_locus L T hq⟩,
        isIntegral_trace_in_generatedCoeffField L T hq⟩)
    (fun _ ↦ 0)

/-- Outside the locus `L`, `descendIntegralTrace L T` vanishes. -/
theorem descendIntegralTrace_of_not_locus
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    {q : ℕ} (hq : ¬ L q) :
    descendIntegralTrace L T q = 0 := by
  unfold descendIntegralTrace
  cases Classical.dec (L q) with
  | isFalse _ => rfl
  | isTrue h => exact False.elim (hq h)

/-- On the locus `L`, `ringOfIntegersInclusion L T` maps `descendIntegralTrace L T q` back to
`T q` in `𝓞 K`. -/
@[simp]
theorem ringOfIntegersInclusion_descendIntegralTrace
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    {q : ℕ} (hq : L q) :
    ringOfIntegersInclusion L T (descendIntegralTrace L T q) = T q := by
  unfold descendIntegralTrace
  cases Classical.dec (L q) with
  | isFalse h => exact False.elim (h hq)
  | isTrue _ =>
      ext
      rfl

/-- Exact `AlgebraicClosure ℚ`-value compatibility of `descendIntegralTrace L T` on the locus
`L`. -/
theorem algebraMap_descendIntegralTrace_eq
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    {q : ℕ} (hq : L q) :
    algebraMap (generatedCoeffField L T) (AlgebraicClosure ℚ)
        (algebraMap (𝓞 (generatedCoeffField L T)) (generatedCoeffField L T)
          (descendIntegralTrace L T q)) =
      algebraMap K (AlgebraicClosure ℚ) (algebraMap (𝓞 K) K (T q)) := by
  rw [← algebraMap_ringOfIntegersInclusion L T,
    ringOfIntegersInclusion_descendIntegralTrace L T hq]

/-- **Exact Self-Generation of `descendIntegralTrace`**: adjoining the `AlgebraicClosure ℚ`-images
of `descendIntegralTrace L T` over `{q : ℕ // L q}` recovers `generatedCoeffField L T` on the
nose. -/
theorem adjoin_descendIntegralTrace_eq
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K) :
    IntermediateField.adjoin ℚ
        (Set.range fun q : {q : ℕ // L q} ↦
          algebraMap (generatedCoeffField L T) (AlgebraicClosure ℚ)
            (algebraMap (𝓞 (generatedCoeffField L T)) (generatedCoeffField L T)
              (descendIntegralTrace L T q.1))) =
      generatedCoeffField L T := by
  have hfun :
      (fun q : {q : ℕ // L q} ↦
        algebraMap (generatedCoeffField L T) (AlgebraicClosure ℚ)
          (algebraMap (𝓞 (generatedCoeffField L T)) (generatedCoeffField L T)
            (descendIntegralTrace L T q.1))) =
      (fun q : {q : ℕ // L q} ↦
        algebraMap K (AlgebraicClosure ℚ) (algebraMap (𝓞 K) K (T q.1))) := by
    funext q
    exact algebraMap_descendIntegralTrace_eq L T q.2
  rw [hfun, ← generatedCoeffField]

/-- Idempotence of `generatedCoeffField` under `descendIntegralTrace`. -/
@[simp]
theorem generatedCoeffField_descendIntegralTrace
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K) :
    generatedCoeffField L (descendIntegralTrace L T) = generatedCoeffField L T :=
  adjoin_descendIntegralTrace_eq L T

end DescendIntegralTrace

/-! ### 3. Height-One Prime Contraction and Exact Ceiling Ramification Formula -/

section PrimePowerContraction

/-- General Dedekind domain ceiling ideal-power contraction law: for an injective torsion-free
extension of Dedekind domains `A → B` and a height-one prime `w` of `B` lying over a height-one
prime `v` of `A` with ramification index `e = w.asIdeal.ramificationIdx A`, contracting `w ^ m` to
`A` yields `v ^ ⌈m / e⌉ = v ^ ((m + e - 1) / e)`. -/
theorem comap_pow_asIdeal_eq_pow_ceil_div
    {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.IsTorsionFree A B]
    (v : HeightOneSpectrum A) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]
    (m : ℕ) :
    (w.asIdeal ^ m).comap (algebraMap A B) =
      v.asIdeal ^ ((m + w.asIdeal.ramificationIdx A - 1) / w.asIdeal.ramificationIdx A) := by
  set e := w.asIdeal.ramificationIdx A
  have he_pos : 0 < e := Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot
  ext x
  rcases eq_or_ne x 0 with rfl | hne
  · simp
  · rw [Ideal.mem_comap, ← w.intValuation_le_pow_iff_mem, ← v.intValuation_le_pow_iff_mem,
      ← HeightOneSpectrum.intValuation_liesOver v w x]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, v.intValuation x = WithZero.exp (-(k : ℤ)) := by
      rw [v.intValuation_if_neg hne]
      exact ⟨(Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {x})).factors, rfl⟩
    rw [hk, ← WithZero.exp_nsmul, WithZero.exp_le_exp, WithZero.exp_le_exp, smul_neg,
      nsmul_eq_mul, neg_le_neg_iff, neg_le_neg_iff]
    norm_cast
    change m ≤ e * k ↔ (m + e - 1) / e ≤ k
    constructor
    · intro hmk
      have hle : m + e - 1 ≤ (e - 1) + e * k := by omega
      have hdiv := Nat.div_le_div_right (c := e) hle
      rwa [Nat.add_mul_div_left _ _ he_pos,
        Nat.div_eq_of_lt (by omega : e - 1 < e), zero_add] at hdiv
    · intro hdiv
      have hmul : e * ((m + e - 1) / e) ≤ e * k := Nat.mul_le_mul_left e hdiv
      have hmod : (m + e - 1) % e < e := Nat.mod_lt _ he_pos
      have hdecomp : e * ((m + e - 1) / e) + (m + e - 1) % e = m + e - 1 :=
        Nat.div_add_mod (m + e - 1) e
      omega

/-- Unramified (`ramificationIdx = 1`) Dedekind prime-power contraction preserves exponents
exactly: `(w ^ m).comap (algebraMap A B) = v ^ m`. -/
theorem comap_pow_asIdeal_of_ramificationIdx_one
    {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.IsTorsionFree A B]
    (v : HeightOneSpectrum A) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]
    (hunr : w.asIdeal.ramificationIdx A = 1) (m : ℕ) :
    (w.asIdeal ^ m).comap (algebraMap A B) = v.asIdeal ^ m := by
  rw [comap_pow_asIdeal_eq_pow_ceil_div v w m, hunr, Nat.add_sub_cancel, Nat.div_one]

/-- Multiplying the upstairs exponent by the ramification index `e = w.asIdeal.ramificationIdx A`
contracts on the nose to `v ^ m`: `(w ^ (e * m)).comap (algebraMap A B) = v ^ m`. -/
theorem comap_pow_mul_ramificationIdx_eq
    {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.IsTorsionFree A B]
    (v : HeightOneSpectrum A) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]
    (m : ℕ) :
    (w.asIdeal ^ (w.asIdeal.ramificationIdx A * m)).comap (algebraMap A B) = v.asIdeal ^ m := by
  have he_pos : 0 < w.asIdeal.ramificationIdx A :=
    Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot
  rw [comap_pow_asIdeal_eq_pow_ceil_div v w]
  congr 1
  have hdiv :
      (w.asIdeal.ramificationIdx A * m + w.asIdeal.ramificationIdx A - 1) /
        w.asIdeal.ramificationIdx A = m := by
    rcases m with _ | m'
    · simp [Nat.div_eq_of_lt (by omega : w.asIdeal.ramificationIdx A - 1 <
        w.asIdeal.ramificationIdx A)]
    · have hrew :
          w.asIdeal.ramificationIdx A * (m' + 1) + w.asIdeal.ramificationIdx A - 1 =
            (w.asIdeal.ramificationIdx A - 1) + w.asIdeal.ramificationIdx A * (m' + 1) := by
        omega
      rw [hrew, Nat.add_mul_div_left _ _ he_pos,
        Nat.div_eq_of_lt (by omega : w.asIdeal.ramificationIdx A - 1 <
          w.asIdeal.ramificationIdx A), zero_add]
  exact hdiv

/-- Contraction of a height-one prime `𝔭 : HeightOneSpectrum (𝓞 K)` lying above a rational prime
`ℓ` (`[Fact ℓ.Prime]`, `(ℓ : 𝓞 K) ∈ 𝔭.asIdeal`) to a height-one prime of
`𝓞 (generatedCoeffField L T)` along `ringOfIntegersInclusion L T`. -/
@[expose] noncomputable def contractHeightOnePrime
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    (𝔭 : HeightOneSpectrum (𝓞 K)) {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (h𝔭ℓ : (ℓ : 𝓞 K) ∈ 𝔭.asIdeal) :
    HeightOneSpectrum (𝓞 (generatedCoeffField L T)) where
  asIdeal := 𝔭.asIdeal.comap (ringOfIntegersInclusion L T)
  isPrime := 𝔭.isPrime.comap (ringOfIntegersInclusion L T)
  ne_bot := by
    intro hbot
    have hmem : (ℓ : 𝓞 (generatedCoeffField L T)) ∈
        𝔭.asIdeal.comap (ringOfIntegersInclusion L T) := by
      rw [Ideal.mem_comap, map_natCast]
      exact h𝔭ℓ
    rw [hbot, Ideal.mem_bot] at hmem
    exact Nat.cast_ne_zero.mpr hℓ.out.ne_zero hmem

/-- Definitional characterization of the underlying ideal of `contractHeightOnePrime`. -/
@[simp]
theorem contractHeightOnePrime_asIdeal
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    (𝔭 : HeightOneSpectrum (𝓞 K)) {ℓ : ℕ} [Fact ℓ.Prime]
    (h𝔭ℓ : (ℓ : 𝓞 K) ∈ 𝔭.asIdeal) :
    (contractHeightOnePrime L T 𝔭 h𝔭ℓ).asIdeal =
      𝔭.asIdeal.comap (ringOfIntegersInclusion L T) :=
  rfl

/-- The contracted prime `contractHeightOnePrime L T 𝔭 h𝔭ℓ` continues to contain `(ℓ)`. -/
theorem natCast_mem_contractHeightOnePrime
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    (𝔭 : HeightOneSpectrum (𝓞 K)) {ℓ : ℕ} [Fact ℓ.Prime]
    (h𝔭ℓ : (ℓ : 𝓞 K) ∈ 𝔭.asIdeal) :
    (ℓ : 𝓞 (generatedCoeffField L T)) ∈ (contractHeightOnePrime L T 𝔭 h𝔭ℓ).asIdeal := by
  rw [contractHeightOnePrime_asIdeal, Ideal.mem_comap, map_natCast]
  exact h𝔭ℓ

/-- Relative ramification index `e(𝔭 / 𝔭₀)` of `𝔭` over its contraction to
`𝓞 (generatedCoeffField L T)`. -/
@[expose] noncomputable def contractRamificationIdx
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    (𝔭 : HeightOneSpectrum (𝓞 K)) : ℕ :=
  let _ : Algebra (generatedCoeffField L T) K := (coeffFieldInclusion L T).toRingHom.toAlgebra
  𝔭.asIdeal.ramificationIdx (𝓞 (generatedCoeffField L T))

/-- Strict positivity `1 ≤ e(𝔭 / 𝔭₀)` of `contractRamificationIdx` when `[FiniteDimensional ℚ K]`
and `𝔭` lies above a rational prime `ℓ`. -/
theorem contractRamificationIdx_pos
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [FiniteDimensional ℚ K]
    (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    (𝔭 : HeightOneSpectrum (𝓞 K)) {ℓ : ℕ} [Fact ℓ.Prime]
    (h𝔭ℓ : (ℓ : 𝓞 K) ∈ 𝔭.asIdeal) :
    0 < contractRamificationIdx L T 𝔭 := by
  have _ : NumberField K := numberField_of_finiteDimensional K
  let _ : Algebra (generatedCoeffField L T) K := (coeffFieldInclusion L T).toRingHom.toAlgebra
  let 𝔭₀ := contractHeightOnePrime L T 𝔭 h𝔭ℓ
  have _ : 𝔭.asIdeal.LiesOver 𝔭₀.asIdeal := ⟨rfl⟩
  exact Ideal.ramificationIdx_pos_of_isDedekindDomain' 𝔭.asIdeal 𝔭₀.ne_bot

/-- Relative degree bound `e(𝔭 / 𝔭₀) ≤ [K : generatedCoeffField L T]` (and hence
`e(𝔭 / 𝔭₀) ≤ [K : ℚ]`) for the ramification index of `𝔭` over `contractHeightOnePrime`. -/
theorem contractRamificationIdx_le_relFinrank
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [FiniteDimensional ℚ K]
    (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    (𝔭 : HeightOneSpectrum (𝓞 K)) {ℓ : ℕ} [Fact ℓ.Prime]
    (h𝔭ℓ : (ℓ : 𝓞 K) ∈ 𝔭.asIdeal) :
    let _ : Algebra (generatedCoeffField L T) K := (coeffFieldInclusion L T).toRingHom.toAlgebra
    contractRamificationIdx L T 𝔭 ≤ Module.finrank (generatedCoeffField L T) K := by
  have _ : NumberField K := numberField_of_finiteDimensional K
  let K₀ := generatedCoeffField L T
  let _ : Algebra K₀ K := (coeffFieldInclusion L T).toRingHom.toAlgebra
  let 𝔭₀ := contractHeightOnePrime L T 𝔭 h𝔭ℓ
  have hlo : 𝔭.asIdeal.LiesOver 𝔭₀.asIdeal := ⟨rfl⟩
  have _ : Fintype (𝔭₀.asIdeal.primesOver (𝓞 K)) := Fintype.ofFinite _
  have hsum := Ideal.sum_ramification_inertia_eq_finrank 𝔭₀.asIdeal (𝓞 K)
  have hmem : (⟨𝔭.asIdeal, ⟨𝔭.isPrime, hlo⟩⟩ : 𝔭₀.asIdeal.primesOver (𝓞 K)) ∈ Finset.univ :=
    Finset.mem_univ _
  have hine : 0 < 𝔭.asIdeal.inertiaDeg (𝓞 K₀) := 𝔭.asIdeal.inertiaDeg_pos (𝓞 K₀)
  have hterm :
      𝔭.asIdeal.ramificationIdx (𝓞 K₀) ≤
        ∑ q : 𝔭₀.asIdeal.primesOver (𝓞 K),
          q.1.ramificationIdx (𝓞 K₀) * q.1.inertiaDeg (𝓞 K₀) := by
    let termFn : 𝔭₀.asIdeal.primesOver (𝓞 K) → ℕ :=
      fun q ↦ q.1.ramificationIdx (𝓞 K₀) * q.1.inertiaDeg (𝓞 K₀)
    calc 𝔭.asIdeal.ramificationIdx (𝓞 K₀)
        ≤ termFn ⟨𝔭.asIdeal, ⟨𝔭.isPrime, hlo⟩⟩ :=
          Nat.le_mul_of_pos_right _ hine
      _ ≤ ∑ q : 𝔭₀.asIdeal.primesOver (𝓞 K), termFn q :=
          Finset.single_le_sum (f := termFn) (fun _ _ ↦ Nat.zero_le _) hmem
  rw [hsum] at hterm
  have _ : IsScalarTower (𝓞 K₀) K₀ K :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hfin : Module.finrank K₀ K = Module.finrank (𝓞 K₀) (𝓞 K) :=
    IsFractionRing.finrank_eq (𝓞 K₀) K₀ (𝓞 K) K
  dsimp only
  change contractRamificationIdx L T 𝔭 ≤ Module.finrank K₀ K
  rw [hfin]
  exact hterm

/-- Absolute degree bound `contractRamificationIdx L T 𝔭 ≤ Module.finrank ℚ K`. -/
theorem contractRamificationIdx_le_finrank
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [FiniteDimensional ℚ K]
    (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    (𝔭 : HeightOneSpectrum (𝓞 K)) {ℓ : ℕ} [Fact ℓ.Prime]
    (h𝔭ℓ : (ℓ : 𝓞 K) ∈ 𝔭.asIdeal) :
    contractRamificationIdx L T 𝔭 ≤ Module.finrank ℚ K := by
  have _ : NumberField K := numberField_of_finiteDimensional K
  let K₀ := generatedCoeffField L T
  let _ : Algebra K₀ K := (coeffFieldInclusion L T).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K₀ K :=
    IsScalarTower.of_algebraMap_eq fun q ↦ ((coeffFieldInclusion L T).commutes q).symm
  have hrel := contractRamificationIdx_le_relFinrank L T 𝔭 h𝔭ℓ
  have hmul := Module.finrank_mul_finrank ℚ K₀ K
  have hpos : 0 < Module.finrank ℚ K₀ := Module.finrank_pos
  calc contractRamificationIdx L T 𝔭
      ≤ Module.finrank K₀ K := hrel
    _ ≤ Module.finrank ℚ K₀ * Module.finrank K₀ K := Nat.le_mul_of_pos_left _ hpos
    _ = Module.finrank ℚ K := hmul

/-- **Exact Ceiling Prime-Power Contraction to `generatedCoeffField L T`**: for every `m : ℕ`,
contracting `𝔭.asIdeal ^ m` along `ringOfIntegersInclusion L T` equals
`(contractHeightOnePrime L T 𝔭 h𝔭ℓ).asIdeal ^ ((m + e - 1) / e)`, where
`e = contractRamificationIdx L T 𝔭`. -/
theorem comap_pow_contractHeightOnePrime_eq
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [FiniteDimensional ℚ K]
    (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    (𝔭 : HeightOneSpectrum (𝓞 K)) {ℓ : ℕ} [Fact ℓ.Prime]
    (h𝔭ℓ : (ℓ : 𝓞 K) ∈ 𝔭.asIdeal) (m : ℕ) :
    (𝔭.asIdeal ^ m).comap (ringOfIntegersInclusion L T) =
      (contractHeightOnePrime L T 𝔭 h𝔭ℓ).asIdeal ^
        ((m + contractRamificationIdx L T 𝔭 - 1) / contractRamificationIdx L T 𝔭) := by
  have _ : NumberField K := numberField_of_finiteDimensional K
  let _ : Algebra (generatedCoeffField L T) K := (coeffFieldInclusion L T).toRingHom.toAlgebra
  let 𝔭₀ := contractHeightOnePrime L T 𝔭 h𝔭ℓ
  have _ : 𝔭.asIdeal.LiesOver 𝔭₀.asIdeal := ⟨rfl⟩
  exact comap_pow_asIdeal_eq_pow_ceil_div 𝔭₀ 𝔭 m

/-- Elementwise prime-power congruence descent criterion: for `x : 𝓞 (generatedCoeffField L T)`,
`ringOfIntegersInclusion L T x ∈ 𝔭.asIdeal ^ m` if and only if
`x ∈ (contractHeightOnePrime L T 𝔭 h𝔭ℓ).asIdeal ^ ((m + e - 1) / e)`. -/
theorem mem_pow_contractHeightOnePrime_iff
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [FiniteDimensional ℚ K]
    (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    (𝔭 : HeightOneSpectrum (𝓞 K)) {ℓ : ℕ} [Fact ℓ.Prime]
    (h𝔭ℓ : (ℓ : 𝓞 K) ∈ 𝔭.asIdeal) (m : ℕ)
    (x : 𝓞 (generatedCoeffField L T)) :
    ringOfIntegersInclusion L T x ∈ 𝔭.asIdeal ^ m ↔
      x ∈ (contractHeightOnePrime L T 𝔭 h𝔭ℓ).asIdeal ^
        ((m + contractRamificationIdx L T 𝔭 - 1) / contractRamificationIdx L T 𝔭) := by
  rw [← comap_pow_contractHeightOnePrime_eq L T 𝔭 h𝔭ℓ m, Ideal.mem_comap]

/-- Polynomial trace-congruence descent on the locus `L`: for any integer polynomial
`P : Polynomial ℤ` (for instance `X - (p ^ (2 * e) + p ^ e + 1)` in reducible Eisenstein
congruences) and `p` satisfying `L p`, `P(T p) ∈ 𝔭.asIdeal ^ m` in `𝓞 K` if and only if
`P(descendIntegralTrace L T p) ∈ 𝔭₀.asIdeal ^ ((m + e_ram - 1) / e_ram)` in
`𝓞 (generatedCoeffField L T)`. -/
theorem aeval_descendIntegralTrace_mem_pow_iff
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [FiniteDimensional ℚ K]
    (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    (𝔭 : HeightOneSpectrum (𝓞 K)) {ℓ : ℕ} [Fact ℓ.Prime]
    (h𝔭ℓ : (ℓ : 𝓞 K) ∈ 𝔭.asIdeal) (m : ℕ)
    {p : ℕ} (hp : L p) (P : Polynomial ℤ) :
    Polynomial.aeval (T p) P ∈ 𝔭.asIdeal ^ m ↔
      Polynomial.aeval (descendIntegralTrace L T p) P ∈
        (contractHeightOnePrime L T 𝔭 h𝔭ℓ).asIdeal ^
          ((m + contractRamificationIdx L T 𝔭 - 1) / contractRamificationIdx L T 𝔭) := by
  rw [← mem_pow_contractHeightOnePrime_iff L T 𝔭 h𝔭ℓ m]
  have hmap :
      ringOfIntegersInclusion L T (Polynomial.aeval (descendIntegralTrace L T p) P) =
        Polynomial.aeval (T p) P := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
      ringOfIntegersInclusion_descendIntegralTrace L T hp,
      Subsingleton.elim ((ringOfIntegersInclusion L T).comp (algebraMap ℤ _))
        (algebraMap ℤ (𝓞 K))]
  rw [hmap]

/-- Unramified (`contractRamificationIdx L T 𝔭 = 1`) prime-power contraction to
`generatedCoeffField L T` preserves the exponent `m` without loss. -/
theorem comap_pow_contractHeightOnePrime_of_ramificationIdx_one
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [FiniteDimensional ℚ K]
    (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    (𝔭 : HeightOneSpectrum (𝓞 K)) {ℓ : ℕ} [Fact ℓ.Prime]
    (h𝔭ℓ : (ℓ : 𝓞 K) ∈ 𝔭.asIdeal)
    (hunr : contractRamificationIdx L T 𝔭 = 1) (m : ℕ) :
    (𝔭.asIdeal ^ m).comap (ringOfIntegersInclusion L T) =
      (contractHeightOnePrime L T 𝔭 h𝔭ℓ).asIdeal ^ m := by
  rw [comap_pow_contractHeightOnePrime_eq L T 𝔭 h𝔭ℓ m, hunr, Nat.add_sub_cancel, Nat.div_one]

/-- Ramification-scaled exact prime-power contraction:
`(𝔭.asIdeal ^ (e_ram * m)).comap (ringOfIntegersInclusion L T) = 𝔭₀.asIdeal ^ m`. -/
theorem comap_pow_mul_contractRamificationIdx_eq
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [FiniteDimensional ℚ K]
    (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    (𝔭 : HeightOneSpectrum (𝓞 K)) {ℓ : ℕ} [Fact ℓ.Prime]
    (h𝔭ℓ : (ℓ : 𝓞 K) ∈ 𝔭.asIdeal) (m : ℕ) :
    (𝔭.asIdeal ^ (contractRamificationIdx L T 𝔭 * m)).comap (ringOfIntegersInclusion L T) =
      (contractHeightOnePrime L T 𝔭 h𝔭ℓ).asIdeal ^ m := by
  have _ : NumberField K := numberField_of_finiteDimensional K
  let _ : Algebra (generatedCoeffField L T) K := (coeffFieldInclusion L T).toRingHom.toAlgebra
  let 𝔭₀ := contractHeightOnePrime L T 𝔭 h𝔭ℓ
  have _ : 𝔭.asIdeal.LiesOver 𝔭₀.asIdeal := ⟨rfl⟩
  exact comap_pow_mul_ramificationIdx_eq 𝔭₀ 𝔭 m

end PrimePowerContraction

/-! ### 4. Sharpness Counterexample (`ℤ ⊆ ℤ[i]` at `(1 + i)² ∩ ℤ = (2) ≠ (2)²`) -/

section RamifiedGaussianSharpness

/-- In the Gaussian integers `ℤ[i]` (`GaussianInt`), contracting `(1 + i)²` along `ℤ ↪ ℤ[i]`
yields `(2)` (`= (2)^⌈2/2⌉`), because `2 = -i * (1 + i)²` whereas `1 ∉ (1 + i)²`. -/
theorem gaussianInt_comap_span_one_add_i_sq :
    (Ideal.span ({(⟨1, 1⟩ : GaussianInt)} : Set GaussianInt) ^ 2).comap
        (algebraMap ℤ GaussianInt) =
      Ideal.span ({(2 : ℤ)} : Set ℤ) := by
  rw [Ideal.span_singleton_pow]
  ext n
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  have hsq : (⟨1, 1⟩ : GaussianInt) ^ 2 = ⟨0, 2⟩ := by decide
  rw [hsq]
  constructor
  · rintro ⟨z, hz⟩
    have hre : (algebraMap ℤ GaussianInt n).re = ((⟨0, 2⟩ : GaussianInt) * z).re :=
      congrArg Zsqrtd.re hz
    have hcast : (algebraMap ℤ GaussianInt n) = ⟨n, 0⟩ := rfl
    rw [hcast] at hre
    simp at hre
    exact ⟨-z.im, by omega⟩
  · rintro ⟨k, rfl⟩
    refine ⟨⟨0, -k⟩, ?_⟩
    ext <;> simp

/-- **Sharpness of Ramification Division (`(1 + i)² ∩ ℤ ≠ (2)²`)**: in the ramified quadratic
extension `ℤ ⊆ ℤ[i]` (`e((1 + i) / (2)) = 2`), contracting `(1 + i)²` to `ℤ` strictly fails to
land in `(2)² = (4)` (specifically `2 ∈ (1 + i)² ∩ ℤ` while `2 ∉ (2)²`), proving that the ceiling
division `⌈m / e⌉` in `comap_pow_asIdeal_eq_pow_ceil_div` cannot be omitted. -/
theorem gaussianInt_comap_span_one_add_i_sq_ne_span_two_sq :
    (Ideal.span ({(⟨1, 1⟩ : GaussianInt)} : Set GaussianInt) ^ 2).comap
        (algebraMap ℤ GaussianInt) ≠
      Ideal.span ({(2 : ℤ)} : Set ℤ) ^ 2 := by
  rw [gaussianInt_comap_span_one_add_i_sq, Ideal.span_singleton_pow]
  intro heq
  have h2 : (2 : ℤ) ∈ Ideal.span ({(2 : ℤ)} : Set ℤ) := Ideal.mem_span_singleton_self 2
  rw [heq, Ideal.mem_span_singleton] at h2
  norm_num at h2

end RamifiedGaussianSharpness

end PaperLib.NumberTheory.Automorphic.HeckeTraceSubfield
