/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Basic

import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.NumberTheory.EffectiveBounds.WorkedExamples
import TauCeti.NumberTheory.Multiquadratic.Three.ClassNumber
import TauCeti.NumberTheory.NumberField.Global.RayClass.ClassNumber
import TauCeti.NumberTheory.NumberField.Global.RayClass.Narrow.Basic
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers

/-!
# Minkowski's Ideal-Norm Bound, Class-Number-One Fields, and the Narrow Class Group Exact Sequence

This module develops three foundational results on ideal class groups and narrow class groups of
number fields, proved completely under standard Lean axioms:

1. **Minkowski's convex-body norm bound and finiteness of the ideal class group**:
   For any number field `K` of degree `n = [K : ℚ]`, with `r₂` complex places and absolute
   discriminant `d_K`, we define the Minkowski constant
   `M_K = (4 / π)^{r₂} · (n! / n^n) · √|d_K|`,
   identify it with the normalized lattice-to-convex-body volume ratio in the canonical mixed
   embedding, and show that every ideal class in `ClassGroup (𝓞 K)` is represented by a nonzero
   integral ideal of absolute norm at most `M_K`. From this bound and the finiteness of ideals of
   a given norm we deduce the finiteness of `ClassGroup (𝓞 K)`, an explicit upper bound on the
   class number `h_K`, and the criterion `M_K < 2 → IsPrincipalIdealRing (𝓞 K)` (and `h_K = 1`).
2. **Explicit class-number-one verifications**:
   Applying the Minkowski criterion `M_K < 2`, we prove `h_K = 1` for `ℚ`, the Gaussian field
   `ℚ(i) = CyclotomicField 4 ℚ`, the Eisenstein field `ℚ(√-3) = CyclotomicField 3 ℚ`, and the real
   quadratic field `ℚ(√2) = AdjoinRoot (X ^ 2 - 2 : ℚ[X])`. For the alternate realization
   `FractionRing GaussianInt` of `ℚ(i)`, we also prove `h_K = 1` directly from `GaussianInt` being
   a PID via `isPrincipalIdealRing_fractionRing_gaussianInt`.
3. **Narrow class group exact sequence and cardinality formula**:
   Extending the canonical `NumberField.NarrowClassGroup K` carrier via the ray-class equivalence
   for the narrow modulus `∞_K` (all real infinite places, trivial finite part), we construct the
   unit signature homomorphism `(𝓞 K)ˣ → ({w // w.IsReal} → ℤˣ)` and the sign-to-narrow-class
   homomorphism `({w // w.IsReal} → ℤˣ) → NumberField.NarrowClassGroup K`, prove exactness at
   every term of the five-term exact sequence
   `1 → (𝓞 K)ˣ⁺ → (𝓞 K)ˣ → {±1}^{r₁} → Cl^+(K) → Cl(K) → 1`,
   identify `im(signToNarrowClass K)` with the principal narrow classes
   `(NumberField.NarrowClassGroup.mkPrincipal).range`, deduce the exact cardinality formula
   `h_K⁺ · |im(sgn)| = 2^{r₁} · h_K`, and compute concrete non-vacuous examples:
   `h_ℚ⁺ = 1`, `Cl^+(K) ≃ Cl(K)` for totally complex fields (hence `h_{ℚ(i)}⁺ = 1`),
   `h_{ℚ(√2)}⁺ = 1` via the norm-`-1` unit `1 + √2`, and `h_{ℚ(√3)}⁺ = 2` since no unit of
   `ℤ[√3]` has norm `-1`.

## Main definitions

* `PaperLib.NumberTheory.ClassGroup.minkowskiClassConstant`: the Minkowski constant `M_K`.
* `PaperLib.NumberTheory.ClassGroup.unitSignatureHom`: signs of integer units at all real places.
* `PaperLib.NumberTheory.ClassGroup.signToNarrowClass`: principal narrow classes of prescribed real
  signs in `NumberField.NarrowClassGroup K`.

## Main results

* `PaperLib.NumberTheory.ClassGroup.exists_integralIdeal_norm_le_minkowski`: Minkowski's ideal-class
  representative bound.
* `PaperLib.NumberTheory.ClassGroup.finite_classGroup_of_minkowskiBound`: finiteness of the ideal
  class group from Minkowski's bound.
* `PaperLib.NumberTheory.ClassGroup.isPrincipalIdealRing_of_minkowskiClassConstant_lt_two`:
  `M_K < 2 → IsPrincipalIdealRing (𝓞 K)`.
* `PaperLib.NumberTheory.ClassGroup.classNumber_rat_eq_one`,
  `PaperLib.NumberTheory.ClassGroup.discr_gaussianField`,
  `PaperLib.NumberTheory.ClassGroup.classNumber_gaussianField_eq_one`,
  `PaperLib.NumberTheory.ClassGroup.classNumber_fractionRing_gaussianInt_eq_one`,
  `PaperLib.NumberTheory.ClassGroup.classNumber_eisensteinField_eq_one`,
  `PaperLib.NumberTheory.ClassGroup.classNumber_sqrtTwoField_eq_one`: explicit `h_K = 1`
  verifications.
* `PaperLib.NumberTheory.ClassGroup.narrowClassGroup_surj_exactSequence`: the full five-term narrow
  class group exact sequence.
* `PaperLib.NumberTheory.ClassGroup.card_narrowClassGroup_mul_card_unitSignature_range`:
  `h_K⁺ · |im(unitSignatureHom K)| = 2^{r₁} · h_K`.
* `PaperLib.NumberTheory.ClassGroup.card_narrowClassGroup_rat_eq_one`,
  `PaperLib.NumberTheory.ClassGroup.card_narrowClassGroup_gaussianField_eq_one`,
  `PaperLib.NumberTheory.ClassGroup.card_narrowClassGroup_sqrtTwo_eq_one`,
  `PaperLib.NumberTheory.ClassGroup.card_narrowClassGroup_sqrtThree_eq_two`: concrete narrow class
  number computations.

## References

* J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften 322,
  Springer (1999), DOI: `10.1007/978-3-662-03983-0`.
* D. A. Marcus, *Number Fields*, Springer (1977), DOI: `10.1007/978-1-4684-9356-6`.
* W. Narkiewicz, *Elementary and Analytic Theory of Algebraic Numbers*, Springer (2004),
  DOI: `10.1007/978-3-662-07001-7`.
* H. Cohen, *A Course in Computational Algebraic Number Theory*, Springer (1993),
  DOI: `10.1007/978-3-662-02945-9`.
-/

open Module NumberField NumberField.InfinitePlace Ideal Polynomial
open scoped NumberField nonZeroDivisors Real

namespace PaperLib.NumberTheory.ClassGroup

public section

/-! ## Section 1: Minkowski's Convex-Body Norm Bound and Ideal-Class Finiteness -/

/-- The Minkowski ideal-class constant of a number field `K`:
`M_K = (4 / π)^{r₂} · (n! / n^n) · √|d_K|`. -/
noncomputable def minkowskiClassConstant (K : Type*) [Field K] [NumberField K] : ℝ :=
  (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K *
    ((Module.finrank ℚ K).factorial : ℝ) /
      ((Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K) *
    Real.sqrt |(NumberField.discr K : ℝ)|

/-- Public unfolding lemma giving the defining formula for `minkowskiClassConstant`
(retained for external API stability since `minkowskiClassConstant` is opaque outside this
module). -/
theorem minkowskiClassConstant_def (K : Type*) [Field K] [NumberField K] :
    minkowskiClassConstant K =
      (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K *
        ((Module.finrank ℚ K).factorial : ℝ) /
          ((Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K) *
        Real.sqrt |(NumberField.discr K : ℝ)| := by
  rw [minkowskiClassConstant]

/-- The Minkowski ideal-class constant is strictly positive for every number field `K`. -/
theorem minkowskiClassConstant_pos (K : Type*) [Field K] [NumberField K] :
    0 < minkowskiClassConstant K := by
  rw [minkowskiClassConstant_def]
  have hfin : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hdiscr : (0 : ℝ) < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  positivity

/-- The Minkowski ideal-class constant equals the normalized ratio of the lattice covolume
`mixedEmbedding.minkowskiBound K 1` to the `L¹`-ball volume factor `convexBodySumFactor K`,
divided by `n^n`. -/
theorem minkowskiClassConstant_eq_mixedEmbedding (K : Type*) [Field K] [NumberField K] :
    minkowskiClassConstant K =
      (NumberField.mixedEmbedding.minkowskiBound K (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) *
        (NumberField.mixedEmbedding.convexBodySumFactor K)⁻¹).toReal /
        ((Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K) := by
  rw [minkowskiClassConstant_def]
  have h_prod :
      (NumberField.mixedEmbedding.minkowskiBound K (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) *
        (NumberField.mixedEmbedding.convexBodySumFactor K)⁻¹).toReal =
      (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K *
        ((Module.finrank ℚ K).factorial : ℝ) *
        Real.sqrt |(NumberField.discr K : ℝ)| := by
    calc
      (NumberField.mixedEmbedding.minkowskiBound K (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) *
          (NumberField.mixedEmbedding.convexBodySumFactor K)⁻¹).toReal
        = (2 : ℝ)⁻¹ ^ nrComplexPlaces K * Real.sqrt ‖NumberField.discr K‖₊ *
            (2 : ℝ) ^ Module.finrank ℚ K *
            ((2 : ℝ) ^ nrRealPlaces K * (Real.pi / 2) ^ nrComplexPlaces K /
              ((Module.finrank ℚ K).factorial : ℝ))⁻¹ := by
          simp_rw [NumberField.mixedEmbedding.minkowskiBound,
            NumberField.mixedEmbedding.convexBodySumFactor,
            NumberField.mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
            NumberField.mixedEmbedding.volume_fundamentalDomain_latticeBasis,
            Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
            ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.coe_toReal,
            ENNReal.toReal_ofNat, NumberField.mixedEmbedding.finrank, mul_assoc]
          simp_rw [NNReal.coe_inv, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div,
            NNReal.coe_real_pi, NNReal.coe_ofNat, NNReal.coe_natCast, Real.coe_sqrt]
      _ = (2 : ℝ) ^ (Module.finrank ℚ K - nrComplexPlaces K - nrRealPlaces K +
            nrComplexPlaces K : ℤ) * Real.sqrt ‖NumberField.discr K‖ *
            ((Module.finrank ℚ K).factorial : ℝ) * Real.pi⁻¹ ^ nrComplexPlaces K := by
          simp_rw [inv_div, div_eq_mul_inv, mul_inv, ← zpow_neg_one, ← zpow_natCast, mul_zpow,
            ← zpow_mul, neg_one_mul, mul_neg_one, neg_neg, coe_nnNorm, sub_eq_add_neg,
            zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
          ring
      _ = (2 : ℝ) ^ (2 * nrComplexPlaces K : ℤ) * Real.sqrt ‖NumberField.discr K‖ *
            ((Module.finrank ℚ K).factorial : ℝ) * Real.pi⁻¹ ^ nrComplexPlaces K := by
          congr 4
          rw [← NumberField.InfinitePlace.card_add_two_mul_card_eq_rank,
            Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          ring
      _ = (4 / Real.pi) ^ nrComplexPlaces K * ((Module.finrank ℚ K).factorial : ℝ) *
            Real.sqrt |(NumberField.discr K : ℝ)| := by
          rw [Int.norm_eq_abs, zpow_mul,
            show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_cast, div_pow, inv_eq_one_div, div_pow, one_pow,
            zpow_natCast]
          ring
  rw [h_prod]
  ring

/-- **Minkowski's ideal-class bound**: every ideal class in `ClassGroup (𝓞 K)` contains a nonzero
integral ideal `I : (Ideal (𝓞 K))⁰` of absolute norm at most `minkowskiClassConstant K`. -/
theorem exists_integralIdeal_norm_le_minkowski {K : Type*} [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) :
    ∃ I : (Ideal (𝓞 K))⁰,
      ClassGroup.mk0 I = C ∧
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ minkowskiClassConstant K := by
  obtain ⟨I, hIC, hInorm⟩ := NumberField.exists_ideal_in_class_of_norm_le C
  refine ⟨I, hIC, ?_⟩
  rw [minkowskiClassConstant_def]
  calc
    (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)
      ≤ (4 / Real.pi) ^ nrComplexPlaces K *
          (((Module.finrank ℚ K).factorial : ℝ) /
            ((Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K) *
            Real.sqrt |(NumberField.discr K : ℝ)|) := by
        simpa [Int.cast_abs] using hInorm
    _ = (4 / Real.pi) ^ nrComplexPlaces K * ((Module.finrank ℚ K).factorial : ℝ) /
          ((Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K) *
          Real.sqrt |(NumberField.discr K : ℝ)| := by
        ring

/-- Variant of `exists_integralIdeal_norm_le_minkowski` returning an explicit ideal
`I : Ideal (𝓞 K)` with `I ≠ ⊥`. -/
theorem exists_ne_bot_ideal_norm_le_minkowski {K : Type*} [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) :
    ∃ (I : Ideal (𝓞 K)) (hI : I ≠ ⊥),
      ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩ = C ∧
        (Ideal.absNorm I : ℝ) ≤ minkowskiClassConstant K := by
  obtain ⟨I, hIC, hInorm⟩ := exists_integralIdeal_norm_le_minkowski C
  refine ⟨I.1, nonZeroDivisors.coe_ne_zero I, ?_, hInorm⟩
  simpa using hIC

/-- Only finitely many nonzero integral ideals of `𝓞 K` have absolute norm at most
`minkowskiClassConstant K`. -/
theorem finite_nonzeroIdeal_absNorm_le_minkowski (K : Type*) [Field K] [NumberField K] :
    {I : (Ideal (𝓞 K))⁰ |
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ minkowskiClassConstant K}.Finite := by
  have hS : {I : Ideal (𝓞 K) | (Ideal.absNorm I : ℝ) ≤ minkowskiClassConstant K}.Finite := by
    have hsub :
        {I : Ideal (𝓞 K) | (Ideal.absNorm I : ℝ) ≤ minkowskiClassConstant K} ⊆
          ⋃ n ∈ Set.Iic ⌊minkowskiClassConstant K⌋₊, {I : Ideal (𝓞 K) | Ideal.absNorm I = n} := by
      intro I hI
      refine Set.mem_iUnion₂.mpr ⟨Ideal.absNorm I, ?_, rfl⟩
      exact Nat.le_floor hI
    refine Set.Finite.subset ?_ hsub
    exact (Set.finite_Iic _).biUnion fun n _ ↦ Ring.HasFiniteQuotients.finite_absNorm_eq n
  exact hS.preimage Subtype.val_injective.injOn

/-- **Finiteness of the ideal class group** deduced directly from Minkowski's bound and the
finiteness of ideals of bounded absolute norm. -/
theorem finite_classGroup_of_minkowskiBound (K : Type*) [Field K] [NumberField K] :
    Finite (ClassGroup (𝓞 K)) := by
  have : Finite {I : (Ideal (𝓞 K))⁰ //
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ minkowskiClassConstant K} :=
    (finite_nonzeroIdeal_absNorm_le_minkowski K).to_subtype
  refine Finite.of_surjective
    (fun I : {I : (Ideal (𝓞 K))⁰ //
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ minkowskiClassConstant K} ↦
      ClassGroup.mk0 I.1) ?_
  intro C
  obtain ⟨I, hIC, hInorm⟩ := exists_integralIdeal_norm_le_minkowski C
  exact ⟨⟨I, hInorm⟩, hIC⟩

/-- The class number of `K` is bounded above by the number of nonzero integral ideals of absolute
norm at most `minkowskiClassConstant K`. -/
theorem classNumber_le_card_idealNorm_le_minkowski (K : Type*) [Field K] [NumberField K] :
    NumberField.classNumber K ≤ (finite_nonzeroIdeal_absNorm_le_minkowski K).toFinset.card := by
  classical
  rw [NumberField.classNumber]
  let S : Finset (Ideal (𝓞 K))⁰ := (finite_nonzeroIdeal_absNorm_le_minkowski K).toFinset
  have hsub : (Finset.univ : Finset (ClassGroup (𝓞 K))) ⊆ S.image ClassGroup.mk0 := by
    intro C _
    obtain ⟨I, hIC, hInorm⟩ := exists_integralIdeal_norm_le_minkowski C
    exact Finset.mem_image.mpr ⟨I, (Set.Finite.mem_toFinset _).mpr hInorm, hIC⟩
  calc
    Fintype.card (ClassGroup (𝓞 K)) = (Finset.univ : Finset (ClassGroup (𝓞 K))).card := rfl
    _ ≤ (S.image ClassGroup.mk0).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le

/-- **Minkowski PID criterion**: if `minkowskiClassConstant K < 2`, then `𝓞 K` is a principal
ideal domain. -/
theorem isPrincipalIdealRing_of_minkowskiClassConstant_lt_two {K : Type*} [Field K] [NumberField K]
    (hM : minkowskiClassConstant K < 2) : IsPrincipalIdealRing (𝓞 K) := by
  rw [← NumberField.classNumber_eq_one_iff, NumberField.classNumber, Fintype.card_eq_one_iff]
  refine ⟨1, fun C ↦ ?_⟩
  obtain ⟨I, rfl, hInorm⟩ := exists_integralIdeal_norm_le_minkowski C
  have hlt : Ideal.absNorm (I : Ideal (𝓞 K)) < 2 := by
    exact_mod_cast lt_of_le_of_lt hInorm hM
  have hpos : 0 < Ideal.absNorm (I : Ideal (𝓞 K)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
  have hone : Ideal.absNorm (I : Ideal (𝓞 K)) = 1 := by omega
  have htop : (I : Ideal (𝓞 K)) = ⊤ := Ideal.absNorm_eq_one_iff.mp hone
  rw [ClassGroup.mk0_eq_one_iff, htop]
  exact ⟨⟨1, by simp⟩⟩

/-- **Minkowski class-number-one criterion**: if `minkowskiClassConstant K < 2`, then
`NumberField.classNumber K = 1`. -/
theorem classNumber_eq_one_of_minkowskiClassConstant_lt_two {K : Type*} [Field K] [NumberField K]
    (hM : minkowskiClassConstant K < 2) : NumberField.classNumber K = 1 :=
  NumberField.classNumber_eq_one_iff.mpr
    (isPrincipalIdealRing_of_minkowskiClassConstant_lt_two hM)

/-! ## Section 2: Explicit Triviality `h_K = 1` for `ℚ`, `ℚ(i)`, `ℚ(√-3)`, and `ℚ(√2)` -/

/-- The Minkowski constant of `ℚ` is `1`. -/
theorem minkowskiClassConstant_rat : minkowskiClassConstant ℚ = 1 := by
  rw [minkowskiClassConstant_def]
  have hfin : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hcpx : nrComplexPlaces ℚ = 0 := nrComplexPlaces_eq_zero_of_finrank_eq_one hfin
  have hdiscr : NumberField.discr ℚ = 1 := NumberField.discr_rat
  rw [hfin, hcpx, hdiscr]
  norm_num

/-- The class number of `ℚ` is `1`, deduced from `minkowskiClassConstant ℚ = 1 < 2`. -/
theorem classNumber_rat_eq_one : NumberField.classNumber ℚ = 1 :=
  classNumber_eq_one_of_minkowskiClassConstant_lt_two (by rw [minkowskiClassConstant_rat]; norm_num)

/-- The discriminant of `ℚ(i) = CyclotomicField 4 ℚ` is `-4` (public re-export of
`NumberField.WorkedExamples.discr_cyclotomicField_four` for external API stability). -/
theorem discr_gaussianField : NumberField.discr (CyclotomicField 4 ℚ) = -4 :=
  NumberField.WorkedExamples.discr_cyclotomicField_four

/-- The degree of `ℚ(i) = CyclotomicField 4 ℚ` over `ℚ` is `2`. -/
theorem finrank_gaussianField : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  rw [IsCyclotomicExtension.Rat.finrank (k := 4) (K := CyclotomicField 4 ℚ)]
  decide

/-- The Gaussian field `ℚ(i) = CyclotomicField 4 ℚ` has `1` complex place. -/
theorem nrComplexPlaces_gaussianField :
    nrComplexPlaces (CyclotomicField 4 ℚ) = 1 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have : IsTotallyComplex (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) (K := CyclotomicField 4 ℚ) (by norm_num)
  exact NumberField.InfinitePlace.nrComplexPlaces_eq_one_of_finrank_eq_two finrank_gaussianField

/-- The Minkowski constant of `ℚ(i)` is `4 / π`. -/
theorem minkowskiClassConstant_gaussianField :
    minkowskiClassConstant (CyclotomicField 4 ℚ) = 4 / Real.pi := by
  rw [minkowskiClassConstant_def, finrank_gaussianField, nrComplexPlaces_gaussianField,
    discr_gaussianField]
  have h4 : Real.sqrt |((-4 : ℤ) : ℝ)| = 2 := by
    rw [show |((-4 : ℤ) : ℝ)| = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]
  norm_num [Nat.factorial]
  ring

/-- The Minkowski constant of `ℚ(i)` is strictly less than `2`. -/
theorem minkowskiClassConstant_gaussianField_lt_two :
    minkowskiClassConstant (CyclotomicField 4 ℚ) < 2 := by
  rw [minkowskiClassConstant_gaussianField, div_lt_iff₀ Real.pi_pos]
  linarith [Real.pi_gt_three]

/-- The class number of `ℚ(i) = CyclotomicField 4 ℚ` is `1`. -/
theorem classNumber_gaussianField_eq_one :
    NumberField.classNumber (CyclotomicField 4 ℚ) = 1 :=
  classNumber_eq_one_of_minkowskiClassConstant_lt_two minkowskiClassConstant_gaussianField_lt_two

/-- `FractionRing GaussianInt` is a number field (a degree-2 extension of `ℚ`). -/
scoped instance instNumberFieldFractionRingGaussianInt :
    NumberField (FractionRing GaussianInt) := by
  have hfin : Module.Finite ℚ (FractionRing GaussianInt) := by
    rw [Module.finite_def, Submodule.fg_iff_exists_fin_generating_family]
    refine ⟨2, ![1, algebraMap GaussianInt (FractionRing GaussianInt) Zsqrtd.sqrtd], ?_⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := GaussianInt) x
    have hbne : b ≠ 0 := nonZeroDivisors.ne_zero hb
    -- Step 1: Rationalize the denominator using `b * star b = b.norm`.
    have hmul_star : b * star b = (b.norm : GaussianInt) := by
      ext
      · simp [Zsqrtd.norm_def]
      · simp; ring
    let c : GaussianInt := a * star b
    have hq_eq :
        algebraMap GaussianInt (FractionRing GaussianInt) a /
          algebraMap GaussianInt (FractionRing GaussianInt) b =
        algebraMap GaussianInt (FractionRing GaussianInt) c /
          algebraMap ℚ (FractionRing GaussianInt) (b.norm : ℚ) := by
      have hb_ne_K : algebraMap GaussianInt (FractionRing GaussianInt) b ≠ 0 := by
        simpa using (IsFractionRing.injective GaussianInt (FractionRing GaussianInt)).ne hbne
      have hstar_ne_K : algebraMap GaussianInt (FractionRing GaussianInt) (star b) ≠ 0 := by
        intro h0
        have : star b = 0 :=
          (IsFractionRing.injective GaussianInt (FractionRing GaussianInt)) (by simpa using h0)
        exact hbne (by simpa using congrArg star this)
      have hbnorm_eq :
          algebraMap GaussianInt (FractionRing GaussianInt) (b * star b) =
            algebraMap ℚ (FractionRing GaussianInt) (b.norm : ℚ) := by
        rw [hmul_star, map_intCast, map_intCast]
      have hmul_ne : algebraMap ℚ (FractionRing GaussianInt) (b.norm : ℚ) ≠ 0 := by
        rw [← hbnorm_eq, map_mul]
        exact mul_ne_zero hb_ne_K hstar_ne_K
      rw [div_eq_div_iff hb_ne_K hmul_ne, ← hbnorm_eq]
      simp [c, map_mul]
      ring
    -- Step 2: Expand `c` in the `ℚ`-span of `{1, i}`.
    rw [hq_eq]
    have hc_decomp :
        algebraMap GaussianInt (FractionRing GaussianInt) c =
          (c.re : ℚ) • (1 : FractionRing GaussianInt) +
            (c.im : ℚ) • algebraMap GaussianInt (FractionRing GaussianInt) Zsqrtd.sqrtd := by
      have hc0 : c = (c.re : GaussianInt) + (c.im : GaussianInt) * Zsqrtd.sqrtd := by
        ext <;> simp [Zsqrtd.sqrtd]
      conv_lhs => rw [hc0]
      rw [map_add, map_mul, map_intCast, map_intCast, Algebra.smul_def, Algebra.smul_def,
        mul_one, map_intCast, map_intCast]
    rw [hc_decomp, div_eq_inv_mul, ← map_inv₀, ← Algebra.smul_def]
    refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  exact NumberField.mk

/-- The ring of integers of `FractionRing GaussianInt` is isomorphic to `GaussianInt`, hence is a
principal ideal domain. -/
theorem isPrincipalIdealRing_fractionRing_gaussianInt :
    IsPrincipalIdealRing (𝓞 (FractionRing GaussianInt)) := by
  have hfin_int : Module.Finite ℤ GaussianInt := by
    rw [Module.finite_def, Submodule.fg_iff_exists_fin_generating_family]
    refine ⟨2, ![1, Zsqrtd.sqrtd], ?_⟩
    rw [eq_top_iff]
    intro z _
    have hz0 : z = z.re • (1 : GaussianInt) + z.im • Zsqrtd.sqrtd := by
      ext <;> simp [Zsqrtd.sqrtd]
    rw [hz0]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hint : Algebra.IsIntegral ℤ GaussianInt := Algebra.IsIntegral.of_finite ℤ GaussianInt
  let f : GaussianInt →+* 𝓞 (FractionRing GaussianInt) :=
    { toFun z := ⟨algebraMap GaussianInt (FractionRing GaussianInt) z, by
        obtain ⟨p, hp_monic, hp_eval⟩ := hint.isIntegral z
        refine ⟨p, hp_monic, ?_⟩
        have hhom := Polynomial.hom_eval₂ p (algebraMap ℤ GaussianInt)
          (algebraMap GaussianInt (FractionRing GaussianInt)) z
        have hcomp :
            (algebraMap GaussianInt (FractionRing GaussianInt)).comp (algebraMap ℤ GaussianInt) =
              @algebraMap ℤ (FractionRing GaussianInt) _ _
                (Ring.toIntAlgebra (FractionRing GaussianInt)) := RingHom.ext_int _ _
        rw [← hcomp, ← hhom, hp_eval, map_zero]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' x y := Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' x y := Subtype.ext (map_add _ x y) }
  have hf_surj : Function.Surjective f := by
    intro x
    have hx_int : IsIntegral GaussianInt (x : FractionRing GaussianInt) := by
      obtain ⟨p, hp_monic, hp_eval⟩ := x.2
      refine ⟨p.map (algebraMap ℤ GaussianInt), hp_monic.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      convert hp_eval using 1
      congr 1
      exact RingHom.ext_int _ _
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx_int
    exact ⟨z, Subtype.ext hz⟩
  exact IsPrincipalIdealRing.of_surjective f hf_surj

/-- The class number of `FractionRing GaussianInt` is `1`. -/
theorem classNumber_fractionRing_gaussianInt_eq_one :
    NumberField.classNumber (FractionRing GaussianInt) = 1 :=
  NumberField.classNumber_eq_one_iff.mpr isPrincipalIdealRing_fractionRing_gaussianInt

/-- The discriminant of `ℚ(√-3) = CyclotomicField 3 ℚ` is `-3`. -/
theorem discr_eisensteinField : NumberField.discr (CyclotomicField 3 ℚ) = -3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  have h := IsCyclotomicExtension.Rat.discr_prime 3 (CyclotomicField 3 ℚ)
  simpa using h

/-- The degree of `ℚ(√-3) = CyclotomicField 3 ℚ` over `ℚ` is `2`. -/
theorem finrank_eisensteinField : Module.finrank ℚ (CyclotomicField 3 ℚ) = 2 := by
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  rw [IsCyclotomicExtension.Rat.finrank (k := 3) (K := CyclotomicField 3 ℚ)]
  decide

/-- The Eisenstein field `ℚ(√-3) = CyclotomicField 3 ℚ` has `1` complex place. -/
theorem nrComplexPlaces_eisensteinField :
    nrComplexPlaces (CyclotomicField 3 ℚ) = 1 := by
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  have : IsTotallyComplex (CyclotomicField 3 ℚ) :=
    IsCyclotomicExtension.Rat.isTotallyComplex (n := 3) (K := CyclotomicField 3 ℚ) (by norm_num)
  exact NumberField.InfinitePlace.nrComplexPlaces_eq_one_of_finrank_eq_two finrank_eisensteinField

/-- The Minkowski constant of `ℚ(√-3)` is `2 √3 / π`. -/
theorem minkowskiClassConstant_eisensteinField :
    minkowskiClassConstant (CyclotomicField 3 ℚ) = 2 * Real.sqrt 3 / Real.pi := by
  rw [minkowskiClassConstant_def, finrank_eisensteinField, nrComplexPlaces_eisensteinField,
    discr_eisensteinField]
  have h3 : |((-3 : ℤ) : ℝ)| = 3 := by norm_num
  rw [h3]
  norm_num [Nat.factorial]
  ring

/-- The Minkowski constant of `ℚ(√-3)` is strictly less than `2`. -/
theorem minkowskiClassConstant_eisensteinField_lt_two :
    minkowskiClassConstant (CyclotomicField 3 ℚ) < 2 := by
  rw [minkowskiClassConstant_eisensteinField, div_lt_iff₀ Real.pi_pos]
  have hsqrt3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith [Real.pi_gt_three]

/-- The class number of `ℚ(√-3) = CyclotomicField 3 ℚ` is `1`. -/
theorem classNumber_eisensteinField_eq_one :
    NumberField.classNumber (CyclotomicField 3 ℚ) = 1 :=
  classNumber_eq_one_of_minkowskiClassConstant_lt_two minkowskiClassConstant_eisensteinField_lt_two

/-- `2` is not a rational square. -/
private theorem not_isSquare_two_rat : ¬ IsSquare (2 : ℚ) := by
  rintro ⟨q, hq⟩
  have hq2 : q ^ 2 = 2 := by rw [sq, ← hq]
  have hnum : (q.num : ℤ) ^ 2 = 2 * (q.den : ℤ) ^ 2 := by
    have hq' : ((q.num : ℚ) / q.den) ^ 2 = 2 := by rwa [Rat.num_div_den]
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hden)] at hq'
    exact_mod_cast hq'
  have h2dvd_num : (2 : ℤ) ∣ q.num := by
    have h2 : Prime (2 : ℤ) := Int.prime_two
    have hdvd : (2 : ℤ) ∣ q.num * q.num := ⟨(q.den : ℤ) ^ 2, by linarith [sq q.num]⟩
    exact (h2.dvd_or_dvd hdvd).elim id id
  have ⟨k, hk⟩ := h2dvd_num
  have h2dvd_den : (2 : ℤ) ∣ (q.den : ℤ) := by
    have h2 : Prime (2 : ℤ) := Int.prime_two
    have hdvd : (2 : ℤ) ∣ (q.den : ℤ) * (q.den : ℤ) :=
      ⟨k ^ 2, by rw [hk] at hnum; linarith⟩
    exact (h2.dvd_or_dvd hdvd).elim id id
  have h2dvd_nat_num : 2 ∣ q.num.natAbs := by
    rw [← Int.natCast_dvd]
    exact h2dvd_num
  have h2dvd_nat_den : 2 ∣ q.den := by
    exact_mod_cast h2dvd_den
  have hcop := Nat.dvd_gcd h2dvd_nat_num h2dvd_nat_den
  rw [q.reduced] at hcop
  omega

/-- `X ^ 2 - 2` is irreducible over `ℚ`. -/
scoped instance instFactIrreducibleXSqSubTwo :
    Fact (Irreducible (Polynomial.X ^ 2 - 2 : Polynomial ℚ)) := ⟨by
  rw [show (Polynomial.X ^ 2 - 2 : Polynomial ℚ) = Polynomial.X ^ 2 - Polynomial.C (2 : ℚ) by
    rw [map_ofNat]]
  exact (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mpr fun q hq ↦
    not_isSquare_two_rat ⟨q, by rw [← sq, hq]⟩⟩

/-- `AdjoinRoot (X ^ 2 - 2 : ℚ[X])` is a number field (explicitly exported wrapper for external
API stability, using the scoped irreducibility instance `instFactIrreducibleXSqSubTwo`). -/
theorem numberField_sqrtTwoField :
    NumberField (AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ)) :=
  inferInstance

/-- Helper producing an integral generator `θ` of `AdjoinRoot f` when `f = X ^ 2 - C (d : ℚ)`. -/
private theorem exists_gen_adjoinRoot_X_sq_sub {d : ℤ} {f : Polynomial ℚ}
    (hf : f = Polynomial.X ^ 2 - Polynomial.C (d : ℚ))
    [Fact (Irreducible f)] (hnsq : ¬ IsSquare ((d : ℤ) : ℚ)) :
    ∃ θ : 𝓞 (AdjoinRoot f),
      minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C d ∧
        Algebra.adjoin ℚ ({(θ : AdjoinRoot f)} : Set (AdjoinRoot f)) = ⊤ := by
  subst hf
  let f : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (d : ℚ)
  have hx2_raw : (AdjoinRoot.root f) ^ 2 = (d : AdjoinRoot f) := by
    have hroot := AdjoinRoot.eval₂_root f
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      ← AdjoinRoot.algebraMap_eq, sub_eq_zero] at hroot
    rw [hroot, map_intCast]
  have hx2 : (AdjoinRoot.root f) ^ 2 =
      @algebraMap ℤ (AdjoinRoot f) _ _ (Ring.toIntAlgebra (AdjoinRoot f)) d := by
    simpa [Ring.toIntAlgebra] using hx2_raw
  refine ⟨NumberField.integralSqrt (K := AdjoinRoot f) hx2,
    NumberField.minpoly_integralSqrt (K := AdjoinRoot f) hx2 hnsq, ?_⟩
  have hcoe : ((NumberField.integralSqrt (K := AdjoinRoot f) hx2 : 𝓞 (AdjoinRoot f)) :
      AdjoinRoot f) = AdjoinRoot.root f :=
    NumberField.algebraMap_integralSqrt (K := AdjoinRoot f) hx2
  rw [hcoe, Algebra.adjoin_singleton_eq_range_aeval, eq_top_iff]
  intro y _
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
  exact ⟨p, AdjoinRoot.aeval_eq p⟩

/-- Helper producing an integral generator `θ` of `ℚ(√2)` with `minpoly ℤ θ = X ^ 2 - 2`. -/
private theorem exists_gen_sqrtTwoField :
    ∃ θ : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ)),
      minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C (2 : ℤ) ∧
        Algebra.adjoin ℚ ({(θ : AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ))} : Set _) = ⊤ :=
  exists_gen_adjoinRoot_X_sq_sub (d := 2) (by rw [Int.cast_ofNat, map_ofNat]) (by
    simpa using not_isSquare_two_rat)

/-- The degree of `ℚ(√2)` over `ℚ` is `2`. -/
theorem finrank_sqrtTwoField :
    Module.finrank ℚ (AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ)) = 2 := by
  obtain ⟨θ, hmin, hgen⟩ := exists_gen_sqrtTwoField
  exact NumberField.finrank_rat_eq_two hmin hgen

/-- The real quadratic field `ℚ(√2)` has `0` complex places. -/
theorem nrComplexPlaces_sqrtTwoField :
    nrComplexPlaces (AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ)) = 0 := by
  obtain ⟨θ, hmin, hgen⟩ := exists_gen_sqrtTwoField
  have : IsTotallyReal (AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ)) :=
    NumberField.isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen (by norm_num)
  exact NumberField.IsTotallyReal.nrComplexPlaces_eq_zero _

/-- The real quadratic field `ℚ(√2)` has `2` real places. -/
theorem nrRealPlaces_sqrtTwoField :
    nrRealPlaces (AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ)) = 2 := by
  have hcard := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank
    (K := AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ))
  rw [nrComplexPlaces_sqrtTwoField, finrank_sqrtTwoField] at hcard
  omega

/-- The discriminant of `ℚ(√2)` is `8`. -/
theorem discr_sqrtTwoField :
    NumberField.discr (AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ)) = 8 := by
  obtain ⟨θ, hmin, hgen⟩ := exists_gen_sqrtTwoField
  have hsf : Squarefree (2 : ℤ) := Int.prime_two.squarefree
  have hd4 : (2 : ℤ) % 4 ≠ 1 := by norm_num
  have h := NumberField.discr_eq_four_mul_of_mod_four_ne_one hmin hgen hsf hd4
  simpa using h

/-- The Minkowski constant of `ℚ(√2)` is `√8 / 2`. -/
theorem minkowskiClassConstant_sqrtTwoField :
    minkowskiClassConstant (AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ)) =
      Real.sqrt 8 / 2 := by
  rw [minkowskiClassConstant_def, finrank_sqrtTwoField, nrComplexPlaces_sqrtTwoField,
    discr_sqrtTwoField]
  have h8 : |((8 : ℤ) : ℝ)| = 8 := by norm_num
  rw [h8]
  norm_num [Nat.factorial]
  ring

/-- The Minkowski constant of `ℚ(√2)` is strictly less than `2`. -/
theorem minkowskiClassConstant_sqrtTwoField_lt_two :
    minkowskiClassConstant (AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ)) < 2 := by
  rw [minkowskiClassConstant_sqrtTwoField, div_lt_iff₀ (by norm_num)]
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- The ring of integers of `ℚ(√2)` is a principal ideal domain. -/
theorem isPrincipalIdealRing_sqrtTwoField :
    IsPrincipalIdealRing (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ))) :=
  isPrincipalIdealRing_of_minkowskiClassConstant_lt_two minkowskiClassConstant_sqrtTwoField_lt_two

/-- The class number of `ℚ(√2)` is `1`. -/
theorem classNumber_sqrtTwoField_eq_one :
    NumberField.classNumber (AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ)) = 1 :=
  classNumber_eq_one_of_minkowskiClassConstant_lt_two minkowskiClassConstant_sqrtTwoField_lt_two

/-! ## Section 3: Narrow Class Group Exact Sequence and Cardinality Formula -/

/-- Helper: the finite residue factor `(𝓞 K ⧸ (narrowModulus K).finitePart)ˣ` is trivial. -/
private theorem subsingleton_narrowModulus_quotUnits (K : Type*) [Field K] [NumberField K] :
    Subsingleton (𝓞 K ⧸ (TauCeti.GlobalNumberFields.narrowModulus K).finitePart)ˣ := by
  rw [TauCeti.GlobalNumberFields.narrowModulus_finitePart]
  infer_instance

/-- Canonical multiplicative isomorphism identifying the residue-and-sign group of the narrow
modulus with the pure sign group `{w : InfinitePlace K // w.IsReal} → ℤˣ`. -/
private noncomputable def narrowResidueSignEquiv (K : Type*) [Field K] [NumberField K] :
    ((𝓞 K ⧸ (TauCeti.GlobalNumberFields.narrowModulus K).finitePart)ˣ ×
        ((TauCeti.GlobalNumberFields.narrowModulus K).infinitePart → ℤˣ)) ≃*
      ({w : NumberField.InfinitePlace K // w.IsReal} → ℤˣ) where
  toFun p w := p.2 ⟨w, TauCeti.GlobalNumberFields.mem_narrowModulus_infinitePart w⟩
  invFun s := (1, fun w ↦ s w.1)
  left_inv p := by
    have := subsingleton_narrowModulus_quotUnits K
    exact Prod.ext (Subsingleton.elim _ _) rfl
  right_inv s := by funext w; rfl
  map_mul' p q := by funext w; rfl

/-- The real-signature homomorphism on integer units `(𝓞 K)ˣ → ({w // w.IsReal} → ℤˣ)`, recording
the sign of each unit at every real embedding of `K`. -/
noncomputable def unitSignatureHom (K : Type*) [Field K] [NumberField K] :
    (𝓞 K)ˣ →* ({w : NumberField.InfinitePlace K // w.IsReal} → ℤˣ) :=
  (narrowResidueSignEquiv K).toMonoidHom.comp
    (TauCeti.GlobalNumberFields.unitsResidueSignHom (TauCeti.GlobalNumberFields.narrowModulus K))

/-- A unit `u : (𝓞 K)ˣ` has signature `+1` at a real place `w` iff its real embedding is
positive. -/
theorem unitSignatureHom_apply_eq_one_iff {K : Type*} [Field K] [NumberField K]
    (u : (𝓞 K)ˣ) (w : {w : NumberField.InfinitePlace K // w.IsReal}) :
    unitSignatureHom K u w = 1 ↔
      0 < NumberField.InfinitePlace.embedding_of_isReal w.2 (u : K) := by
  change (TauCeti.GlobalNumberFields.unitsResidueSignHom
      (TauCeti.GlobalNumberFields.narrowModulus K) u).2
      ⟨w, TauCeti.GlobalNumberFields.mem_narrowModulus_infinitePart w⟩ = 1 ↔ _
  rw [TauCeti.GlobalNumberFields.unitsResidueSignHom_apply,
    TauCeti.GlobalNumberFields.residueSignHom_snd,
    TauCeti.GlobalNumberFields.modulusSignHom_apply,
    TauCeti.GlobalNumberFields.coe_unitsToPrimeToSubgroup]
  exact TauCeti.GlobalNumberFields.signHom_apply_eq_one_iff _ w

/-- A unit `u : (𝓞 K)ˣ` has signature `-1` at a real place `w` iff its real embedding is
negative. -/
theorem unitSignatureHom_apply_eq_neg_one_iff {K : Type*} [Field K] [NumberField K]
    (u : (𝓞 K)ˣ) (w : {w : NumberField.InfinitePlace K // w.IsReal}) :
    unitSignatureHom K u w = -1 ↔
      NumberField.InfinitePlace.embedding_of_isReal w.2 (u : K) < 0 := by
  change (TauCeti.GlobalNumberFields.unitsResidueSignHom
      (TauCeti.GlobalNumberFields.narrowModulus K) u).2
      ⟨w, TauCeti.GlobalNumberFields.mem_narrowModulus_infinitePart w⟩ = -1 ↔ _
  rw [TauCeti.GlobalNumberFields.unitsResidueSignHom_apply,
    TauCeti.GlobalNumberFields.residueSignHom_snd,
    TauCeti.GlobalNumberFields.modulusSignHom_apply,
    TauCeti.GlobalNumberFields.coe_unitsToPrimeToSubgroup]
  exact TauCeti.GlobalNumberFields.signHom_apply_eq_neg_one_iff _ w

/-- The unit `-1` has signature `-1` at every real place of `K`. -/
@[simp]
theorem unitSignatureHom_neg_one (K : Type*) [Field K] [NumberField K] :
    unitSignatureHom K (-1) = fun _ ↦ -1 := by
  funext w
  change (TauCeti.GlobalNumberFields.unitsResidueSignHom
      (TauCeti.GlobalNumberFields.narrowModulus K) (-1)).2
      ⟨w, TauCeti.GlobalNumberFields.mem_narrowModulus_infinitePart w⟩ = -1
  rw [TauCeti.GlobalNumberFields.unitsResidueSignHom_neg_one]

/-- The homomorphism sending a tuple of real signs `s : {w // w.IsReal} → ℤˣ` to the narrow ideal
class in `NumberField.NarrowClassGroup K` of a principal ideal generated by an element with sign
pattern `s`. -/
noncomputable def signToNarrowClass (K : Type*) [Field K] [NumberField K] :
    ({w : NumberField.InfinitePlace K // w.IsReal} → ℤˣ) →* NumberField.NarrowClassGroup K :=
  (TauCeti.GlobalNumberFields.narrowEquivNarrowClassGroup (K := K)).toMonoidHom.comp
    ((TauCeti.GlobalNumberFields.residueSignRayClass
      (TauCeti.GlobalNumberFields.narrowModulus K)).comp
      (narrowResidueSignEquiv K).symm.toMonoidHom)

/-- The kernel of `unitSignatureHom K` is the subgroup `NumberField.totallyPositiveIntegerUnits`
of totally positive integer units. -/
theorem ker_unitSignatureHom (K : Type*) [Field K] [NumberField K] :
    (unitSignatureHom K).ker = NumberField.totallyPositiveIntegerUnits := by
  ext u
  rw [MonoidHom.mem_ker, unitSignatureHom, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, map_eq_one_iff _ (narrowResidueSignEquiv K).injective,
    ← MonoidHom.mem_ker, TauCeti.GlobalNumberFields.ker_unitsResidueSignHom,
    TauCeti.GlobalNumberFields.unitsCongruenceSubgroup_narrowModulus]

/-- Exactness at `(𝓞 K)ˣ`: the image of `totallyPositiveIntegerUnits` is the kernel of
`unitSignatureHom K`. -/
theorem mulExact_totallyPositiveUnits_unitSignature (K : Type*) [Field K] [NumberField K] :
    Function.MulExact
      (NumberField.totallyPositiveIntegerUnits (K := K)).subtype
      (unitSignatureHom K) := by
  intro u
  rw [Set.mem_range, ← MonoidHom.mem_ker, ker_unitSignatureHom]
  constructor
  · intro hu
    exact ⟨⟨u, hu⟩, rfl⟩
  · rintro ⟨⟨v, hv⟩, rfl⟩
    exact hv

/-- Exactness at `{w // w.IsReal} → ℤˣ`: the image of `unitSignatureHom K` is the kernel of
`signToNarrowClass K`. -/
theorem mulExact_unitSignature_signToNarrowClass (K : Type*) [Field K] [NumberField K] :
    Function.MulExact (unitSignatureHom K) (signToNarrowClass K) := by
  intro s
  have hker :
      signToNarrowClass K s = 1 ↔
        (narrowResidueSignEquiv K).symm s ∈
          (TauCeti.GlobalNumberFields.unitsResidueSignHom
            (TauCeti.GlobalNumberFields.narrowModulus K)).range := by
    rw [signToNarrowClass, MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.coe_toMonoidHom,
      map_eq_one_iff _ (TauCeti.GlobalNumberFields.narrowEquivNarrowClassGroup (K := K)).injective,
      ← MonoidHom.mem_ker, TauCeti.GlobalNumberFields.ker_residueSignRayClass]
  rw [hker]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [unitSignatureHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hu,
      MulEquiv.apply_symm_apply]
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    apply (narrowResidueSignEquiv K).injective
    simpa [unitSignatureHom] using hu

private theorem toClassGroup_comp_narrowEquiv (K : Type*) [Field K] [NumberField K] :
    (NumberField.NarrowClassGroup.toClassGroup (K := K)).comp
        (TauCeti.GlobalNumberFields.narrowEquivNarrowClassGroup (K := K)).toMonoidHom =
      TauCeti.GlobalNumberFields.rayClassToClassGroup
        (TauCeti.GlobalNumberFields.narrowModulus K) := by
  ext c
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    TauCeti.GlobalNumberFields.toClassGroup_narrowEquiv,
    TauCeti.GlobalNumberFields.rayClassToClassGroup_eq_oneEquivClassGroup_comp_classMap]
  rfl

/-- Exactness at `NumberField.NarrowClassGroup K`: the image of `signToNarrowClass K` is the
kernel of `NumberField.NarrowClassGroup.toClassGroup`. -/
theorem mulExact_signToNarrowClass_toClassGroup (K : Type*) [Field K] [NumberField K] :
    Function.MulExact (signToNarrowClass K)
      (NumberField.NarrowClassGroup.toClassGroup (K := K)) := by
  intro c
  have hker :
      NumberField.NarrowClassGroup.toClassGroup c = 1 ↔
        (TauCeti.GlobalNumberFields.narrowEquivNarrowClassGroup (K := K)).symm c ∈
          (TauCeti.GlobalNumberFields.residueSignRayClass
            (TauCeti.GlobalNumberFields.narrowModulus K)).range := by
    have hcomp := congrArg (fun φ ↦ φ
      ((TauCeti.GlobalNumberFields.narrowEquivNarrowClassGroup (K := K)).symm c))
      (toClassGroup_comp_narrowEquiv K)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at hcomp
    rw [hcomp, ← MonoidHom.mem_ker, ← TauCeti.GlobalNumberFields.range_residueSignRayClass]
  rw [hker]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨narrowResidueSignEquiv K p, ?_⟩
    apply (TauCeti.GlobalNumberFields.narrowEquivNarrowClassGroup (K := K)).symm.injective
    simp [signToNarrowClass, hp]
  · rintro ⟨s, hs⟩
    refine ⟨(narrowResidueSignEquiv K).symm s, ?_⟩
    have := congrArg
      (TauCeti.GlobalNumberFields.narrowEquivNarrowClassGroup (K := K)).symm hs
    simpa [signToNarrowClass] using this

/-- The image of `signToNarrowClass K` equals the principal narrow class subgroup
`(NumberField.NarrowClassGroup.mkPrincipal (K := K)).range` modulo totally positive elements. -/
theorem range_signToNarrowClass_eq_range_mkPrincipal (K : Type*) [Field K] [NumberField K] :
    (signToNarrowClass K).range =
      (NumberField.NarrowClassGroup.mkPrincipal (K := K)).range := by
  rw [← NumberField.NarrowClassGroup.toClassGroup_ker]
  ext c
  exact (mulExact_signToNarrowClass_toClassGroup K c).symm

/-- **Five-term narrow class group exact sequence**:
`1 → (𝓞 K)ˣ⁺ → (𝓞 K)ˣ → {±1}^{r₁} → NumberField.NarrowClassGroup K → ClassGroup (𝓞 K) → 1`. -/
theorem narrowClassGroup_surj_exactSequence (K : Type*) [Field K] [NumberField K] :
    Function.Injective (NumberField.totallyPositiveIntegerUnits (K := K)).subtype ∧
      Function.MulExact (NumberField.totallyPositiveIntegerUnits (K := K)).subtype
        (unitSignatureHom K) ∧
      Function.MulExact (unitSignatureHom K) (signToNarrowClass K) ∧
      Function.MulExact (signToNarrowClass K)
        (NumberField.NarrowClassGroup.toClassGroup (K := K)) ∧
      Function.Surjective (NumberField.NarrowClassGroup.toClassGroup (K := K)) :=
  ⟨Subtype.val_injective,
    mulExact_totallyPositiveUnits_unitSignature K,
    mulExact_unitSignature_signToNarrowClass K,
    mulExact_signToNarrowClass_toClassGroup K,
    NumberField.NarrowClassGroup.toClassGroup_surjective⟩

/-- **Narrow class number formula**:
`|NumberField.NarrowClassGroup K| · |im(unitSignatureHom K)| = 2^{r₁} · h_K`. -/
theorem card_narrowClassGroup_mul_card_unitSignature_range (K : Type*) [Field K] [NumberField K] :
    Nat.card (NumberField.NarrowClassGroup K) * Nat.card (unitSignatureHom K).range =
      2 ^ NumberField.InfinitePlace.nrRealPlaces K * NumberField.classNumber K := by
  have hrange :
      Nat.card (unitSignatureHom K).range =
        (NumberField.totallyPositiveIntegerUnits (K := K)).index := by
    rw [← ker_unitSignatureHom K, Subgroup.index_ker]
  have hclass : Nat.card (ClassGroup (𝓞 K)) = NumberField.classNumber K := by
    rw [Nat.card_eq_fintype_card, NumberField.classNumber]
  have hnarrow :
      Nat.card (NumberField.NarrowClassGroup K) =
        Nat.card
          (TauCeti.GlobalNumberFields.RayClassGroup
            (TauCeti.GlobalNumberFields.narrowModulus K)) :=
    Nat.card_congr (TauCeti.GlobalNumberFields.narrowEquivNarrowClassGroup (K := K)).symm.toEquiv
  have hmain := TauCeti.GlobalNumberFields.card_rayClassGroup_narrowModulus_mul_index (K := K)
  rw [hnarrow, hrange, ← hclass, mul_comm (2 ^ nrRealPlaces K)]
  exact hmain

/-- For a totally complex number field `K`, the projection
`NumberField.NarrowClassGroup.toClassGroup : NumberField.NarrowClassGroup K → ClassGroup (𝓞 K)`
is bijective. -/
theorem toClassGroup_bijective_of_isTotallyComplex (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] :
    Function.Bijective (NumberField.NarrowClassGroup.toClassGroup (K := K)) := by
  refine ⟨?_, NumberField.NarrowClassGroup.toClassGroup_surjective⟩
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro c hc
  obtain ⟨s, rfl⟩ := (mulExact_signToNarrowClass_toClassGroup K c).mp hc
  have hs : s = 1 := by
    funext w
    exact (NumberField.not_isReal_of_isTotallyComplex w.1 w.2).elim
  rw [hs, map_one]

/-- The narrow class group of `ℚ` is trivial (`h_ℚ⁺ = 1`). -/
theorem card_narrowClassGroup_rat_eq_one : Nat.card (NumberField.NarrowClassGroup ℚ) = 1 := by
  classical
  have hreal : nrRealPlaces ℚ = 1 :=
    nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ)
  have hcard : Fintype.card {w : InfinitePlace ℚ // w.IsReal} = 1 := by
    convert hreal
  have hsurj : Function.Surjective (unitSignatureHom ℚ) := by
    intro s
    have : Subsingleton {w : InfinitePlace ℚ // w.IsReal} :=
      Fintype.card_le_one_iff_subsingleton.mp hcard.le
    obtain ⟨w₀⟩ : Nonempty {w : InfinitePlace ℚ // w.IsReal} :=
      Fintype.card_pos_iff.mp (by omega)
    rcases Int.units_eq_one_or (s w₀) with h1 | hneg1
    · refine ⟨1, ?_⟩
      funext w
      rw [Subsingleton.elim w w₀, h1, map_one, Pi.one_apply]
    · refine ⟨-1, ?_⟩
      funext w
      rw [Subsingleton.elim w w₀, hneg1, unitSignatureHom_neg_one]
  have hrange : Nat.card (unitSignatureHom ℚ).range = 2 := by
    rw [MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top, Nat.card_fun,
      Nat.card_eq_fintype_card (α := ℤˣ), Nat.card_eq_fintype_card, hcard]
    decide
  have hformula := card_narrowClassGroup_mul_card_unitSignature_range ℚ
  rw [hrange, hreal, classNumber_rat_eq_one] at hformula
  omega

/-- For `ℚ(i) = CyclotomicField 4 ℚ`, the narrow class group maps bijectively to the class group. -/
theorem toClassGroup_bijective_gaussianField :
    Function.Bijective
      (NumberField.NarrowClassGroup.toClassGroup (K := CyclotomicField 4 ℚ)) := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have : IsTotallyComplex (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) (K := CyclotomicField 4 ℚ) (by norm_num)
  exact toClassGroup_bijective_of_isTotallyComplex (CyclotomicField 4 ℚ)

/-- The narrow class group of `ℚ(i) = CyclotomicField 4 ℚ` is trivial (`h_{ℚ(i)}⁺ = 1`). -/
theorem card_narrowClassGroup_gaussianField_eq_one :
    Nat.card (NumberField.NarrowClassGroup (CyclotomicField 4 ℚ)) = 1 := by
  rw [Nat.card_congr (Equiv.ofBijective _ toClassGroup_bijective_gaussianField),
    Nat.card_eq_fintype_card, ← NumberField.classNumber, classNumber_gaussianField_eq_one]

/-- Helper: in a quadratic field `K` generated by `θ` with `minpoly ℤ θ = X ^ 2 - d` (`d ≥ 0`),
distinct real places evaluate `θ` to opposite real square roots of `d`. -/
private theorem embedding_of_isReal_gen_eq_neg_of_ne {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C d)
    (hgen : Algebra.adjoin ℚ ({(θ : K)} : Set K) = ⊤)
    {w₁ w₂ : {w : InfinitePlace K // w.IsReal}} (hne : w₁ ≠ w₂) :
    NumberField.InfinitePlace.embedding_of_isReal w₁.2 (θ : K) =
      -NumberField.InfinitePlace.embedding_of_isReal w₂.2 (θ : K) := by
  have hsq : ∀ w : {w : InfinitePlace K // w.IsReal},
      (NumberField.InfinitePlace.embedding_of_isReal w.2 (θ : K)) ^ 2 = (d : ℝ) := by
    intro w
    have hθ2 : (θ : K) ^ 2 = algebraMap ℤ K d := NumberField.coe_gen_sq hmin
    have := congrArg (NumberField.InfinitePlace.embedding_of_isReal w.2) hθ2
    simpa [map_pow, map_intCast] using this
  have hsq_eq : (NumberField.InfinitePlace.embedding_of_isReal w₁.2 (θ : K)) ^ 2 =
      (NumberField.InfinitePlace.embedding_of_isReal w₂.2 (θ : K)) ^ 2 := by
    rw [hsq w₁, hsq w₂]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with heq | hneg
  · exfalso
    apply hne
    apply Subtype.ext
    have hring_eq : NumberField.InfinitePlace.embedding_of_isReal w₁.2 =
        NumberField.InfinitePlace.embedding_of_isReal w₂.2 := by
      have h1 : (NumberField.InfinitePlace.embedding_of_isReal w₁.2).toRatAlgHom =
          (NumberField.InfinitePlace.embedding_of_isReal w₂.2).toRatAlgHom := by
        apply AlgHom.ext_of_adjoin_eq_top hgen
        intro x hx
        rcases Set.mem_singleton_iff.mp hx with rfl
        exact heq
      ext x
      exact AlgHom.congr_fun h1 x
    have hcpx_eq : w₁.1.embedding = w₂.1.embedding := by
      ext x
      have h1 := NumberField.InfinitePlace.embedding_of_isReal_apply w₁.2 x
      have h2 := NumberField.InfinitePlace.embedding_of_isReal_apply w₂.2 x
      rw [← h1, ← h2, hring_eq]
    rw [← NumberField.InfinitePlace.mk_embedding w₁.1,
      ← NumberField.InfinitePlace.mk_embedding w₂.1, hcpx_eq]
  · exact hneg

/-- Helper: extract the two distinct real places of a number field with `nrRealPlaces K = 2`. -/
private theorem exists_pair_isReal_of_nrRealPlaces_eq_two {K : Type*} [Field K] [NumberField K]
    (hreal : nrRealPlaces K = 2) :
    ∃ w₁ w₂ : {w : InfinitePlace K // w.IsReal},
      w₁ ≠ w₂ ∧ ∀ w : {w : InfinitePlace K // w.IsReal}, w = w₁ ∨ w = w₂ := by
  classical
  have hcard : Fintype.card {w : InfinitePlace K // w.IsReal} = 2 := by
    convert hreal
  obtain ⟨w₁, w₂, hne⟩ :=
    Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card {w : InfinitePlace K // w.IsReal})
  refine ⟨w₁, w₂, hne, fun w ↦ ?_⟩
  have hsub : ({w₁, w₂} : Finset {w : InfinitePlace K // w.IsReal}) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hne, hcard]
  have hmem : w ∈ ({w₁, w₂} : Finset {w : InfinitePlace K // w.IsReal}) := by
    rw [hsub]; exact Finset.mem_univ w
  simpa using hmem

/-- Helper: in a totally real field with two real places `w₁ ≠ w₂`, the product of the two real
embeddings of `x : K` equals `Algebra.norm ℚ x`. -/
private theorem prod_embedding_of_isReal_eq_norm {K : Type*} [Field K] [NumberField K]
    [IsTotallyReal K] {w₁ w₂ : {w : InfinitePlace K // w.IsReal}} (hne : w₁ ≠ w₂)
    (hall : ∀ w : {w : InfinitePlace K // w.IsReal}, w = w₁ ∨ w = w₂) (x : K) :
    NumberField.InfinitePlace.embedding_of_isReal w₁.2 x *
      NumberField.InfinitePlace.embedding_of_isReal w₂.2 x = (Algebra.norm ℚ x : ℝ) := by
  classical
  have hnorm_cpx : ((Algebra.norm ℚ x : ℝ) : ℂ) = ∏ σ : K →+* ℂ, σ x := by
    have h := Algebra.norm_eq_prod_embeddings (K := ℚ) (L := K) (E := ℂ) x
    rw [Complex.ofReal_ratCast]
    have hq : algebraMap ℚ ℂ (Algebra.norm ℚ x) = (Algebra.norm ℚ x : ℂ) := rfl
    rw [← hq, h]
    exact Fintype.prod_equiv (RingHom.equivRatAlgHom (R := K) (S := ℂ)).symm _ _ fun _ ↦ rfl
  have hbij : Function.Bijective (fun w : {w : InfinitePlace K // w.IsReal} ↦ w.1.embedding) := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      dsimp only at hab
      apply Subtype.ext
      rw [← NumberField.InfinitePlace.mk_embedding a.1,
        ← NumberField.InfinitePlace.mk_embedding b.1, hab]
    · intro σ
      let w : InfinitePlace K := NumberField.InfinitePlace.mk σ
      have hw : w.IsReal := NumberField.IsTotallyReal.isReal w
      refine ⟨⟨w, hw⟩, ?_⟩
      rcases NumberField.InfinitePlace.mk_eq_iff.mp
          (NumberField.InfinitePlace.mk_embedding w) with h | h
      · exact h
      · dsimp only
        rw [← h]
        refine RingHom.ext fun y ↦ ?_
        change w.embedding y = starRingEnd ℂ (w.embedding y)
        rw [← NumberField.InfinitePlace.embedding_of_isReal_apply hw y, Complex.conj_ofReal]
  have hprod_cpx :
      ∏ σ : K →+* ℂ, σ x =
        (NumberField.InfinitePlace.embedding_of_isReal w₁.2 x : ℂ) *
          (NumberField.InfinitePlace.embedding_of_isReal w₂.2 x : ℂ) := by
    rw [← Fintype.prod_equiv (Equiv.ofBijective _ hbij) _ _ (fun _ ↦ rfl)]
    have huniv : (Finset.univ : Finset {w : InfinitePlace K // w.IsReal}) = {w₁, w₂} := by
      ext w; simp [hall w]
    rw [huniv, Finset.prod_pair hne]
    simp only [Equiv.ofBijective_apply]
    rw [NumberField.InfinitePlace.embedding_of_isReal_apply w₁.2,
      NumberField.InfinitePlace.embedding_of_isReal_apply w₂.2]
  exact Complex.ofReal_injective (by rw [hnorm_cpx, hprod_cpx, Complex.ofReal_mul])

/-- The narrow class group of `ℚ(√2)` is trivial (`h_{ℚ(√2)}⁺ = 1`), since the fundamental unit
`1 + √2` has norm `-1` and realizes mixed real signs. -/
theorem card_narrowClassGroup_sqrtTwo_eq_one :
    Nat.card (NumberField.NarrowClassGroup (AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ))) =
      1 := by
  classical
  let K := AdjoinRoot (Polynomial.X ^ 2 - 2 : Polynomial ℚ)
  -- Step 1: Construct the fundamental unit `ε = 1 + θ` with inverse `θ - 1`.
  obtain ⟨θ, hmin, hgen⟩ := exists_gen_sqrtTwoField
  have hθ2 : θ ^ 2 = (2 : 𝓞 K) := by
    simpa [map_ofNat] using NumberField.gen_sq hmin
  let ε : (𝓞 K)ˣ :=
    { val := 1 + θ
      inv := θ - 1
      val_inv := by
        calc
          (1 + θ) * (θ - 1) = θ ^ 2 - 1 := by ring
          _ = 2 - 1 := by rw [hθ2]
          _ = 1 := by norm_num
      inv_val := by
        calc
          (θ - 1) * (1 + θ) = θ ^ 2 - 1 := by ring
          _ = 2 - 1 := by rw [hθ2]
          _ = 1 := by norm_num }
  -- Step 2: Show `ε` has opposite signs at the two real places `w₁ ≠ w₂`.
  have hreal : nrRealPlaces K = 2 := nrRealPlaces_sqrtTwoField
  obtain ⟨w₁, w₂, hne, hall⟩ := exists_pair_isReal_of_nrRealPlaces_eq_two hreal
  have hopp := embedding_of_isReal_gen_eq_neg_of_ne hmin hgen hne
  have hsq1 : (NumberField.InfinitePlace.embedding_of_isReal w₁.2 (θ : K)) ^ 2 = 2 := by
    have h := congrArg (NumberField.InfinitePlace.embedding_of_isReal w₁.2)
      (NumberField.coe_gen_sq hmin)
    simpa [map_pow, map_ofNat] using h
  have hε_opp : unitSignatureHom K ε w₁ = -unitSignatureHom K ε w₂ := by
    have hlt_or_gt : NumberField.InfinitePlace.embedding_of_isReal w₁.2 (θ : K) > 1 ∨
        NumberField.InfinitePlace.embedding_of_isReal w₁.2 (θ : K) < -1 := by
      by_contra hnot
      push Not at hnot
      nlinarith [hsq1, hnot.1, hnot.2]
    rcases hlt_or_gt with hgt | hlt
    · have h1 : unitSignatureHom K ε w₁ = 1 := by
        rw [unitSignatureHom_apply_eq_one_iff]
        change 0 < NumberField.InfinitePlace.embedding_of_isReal w₁.2 (1 + (θ : K))
        rw [map_add, map_one]; linarith
      have h2 : unitSignatureHom K ε w₂ = -1 := by
        rw [unitSignatureHom_apply_eq_neg_one_iff]
        change NumberField.InfinitePlace.embedding_of_isReal w₂.2 (1 + (θ : K)) < 0
        rw [map_add, map_one]; linarith
      rw [h1, h2]; decide
    · have h1 : unitSignatureHom K ε w₁ = -1 := by
        rw [unitSignatureHom_apply_eq_neg_one_iff]
        change NumberField.InfinitePlace.embedding_of_isReal w₁.2 (1 + (θ : K)) < 0
        rw [map_add, map_one]; linarith
      have h2 : unitSignatureHom K ε w₂ = 1 := by
        rw [unitSignatureHom_apply_eq_one_iff]
        change 0 < NumberField.InfinitePlace.embedding_of_isReal w₂.2 (1 + (θ : K))
        rw [map_add, map_one]; linarith
      rw [h1, h2]
  -- Step 3: Deduce surjectivity of `unitSignatureHom K` using `{1, -1, ε, -ε}`.
  have hsurj : Function.Surjective (unitSignatureHom K) := by
    intro s
    have hε2 : unitSignatureHom K ε w₂ = -unitSignatureHom K ε w₁ := by
      simpa using (congrArg Neg.neg hε_opp).symm
    rcases Int.units_eq_one_or (s w₁) with hs1 | hs1 <;>
      rcases Int.units_eq_one_or (s w₂) with hs2 | hs2
    · exact ⟨1, funext fun w ↦ by rcases hall w with rfl | rfl <;> simp [hs1, hs2]⟩
    · rcases Int.units_eq_one_or (unitSignatureHom K ε w₁) with hε1 | hε1
      · refine ⟨ε, funext fun w ↦ ?_⟩
        rcases hall w with rfl | rfl <;> simp [hε1, hε2, hs1, hs2]
      · refine ⟨(-1) * ε, funext fun w ↦ ?_⟩
        rw [map_mul, Pi.mul_apply, unitSignatureHom_neg_one]
        rcases hall w with rfl | rfl <;> simp [hε1, hε2, hs1, hs2]
    · rcases Int.units_eq_one_or (unitSignatureHom K ε w₁) with hε1 | hε1
      · refine ⟨(-1) * ε, funext fun w ↦ ?_⟩
        rw [map_mul, Pi.mul_apply, unitSignatureHom_neg_one]
        rcases hall w with rfl | rfl <;> simp [hε1, hε2, hs1, hs2]
      · refine ⟨ε, funext fun w ↦ ?_⟩
        rcases hall w with rfl | rfl <;> simp [hε1, hε2, hs1, hs2]
    · exact ⟨-1, funext fun w ↦ by rcases hall w with rfl | rfl <;> simp [hs1, hs2]⟩
  -- Step 4: Conclude `h⁺ = 1` from the narrow class number formula.
  have hcard : Fintype.card {w : InfinitePlace K // w.IsReal} = 2 := by
    convert hreal
  have hrange : Nat.card (unitSignatureHom K).range = 4 := by
    rw [MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top, Nat.card_fun,
      Nat.card_eq_fintype_card (α := ℤˣ), Nat.card_eq_fintype_card, hcard]
    decide
  have hformula := card_narrowClassGroup_mul_card_unitSignature_range K
  rw [hrange, hreal, classNumber_sqrtTwoField_eq_one] at hformula
  change Nat.card (NumberField.NarrowClassGroup K) = 1
  omega

/-- `X ^ 2 - 3` is irreducible over `ℚ`. -/
scoped instance instFactIrreducibleXSqSubThree :
    Fact (Irreducible (Polynomial.X ^ 2 - 3 : Polynomial ℚ)) := ⟨by
  rw [show (Polynomial.X ^ 2 - 3 : Polynomial ℚ) = Polynomial.X ^ 2 - Polynomial.C (3 : ℚ) by
    rw [map_ofNat]]
  exact TauCeti.NumberField.irreducible_X_sq_sub_three.out⟩

/-- The narrow class group of `ℚ(√3)` has order `2` (`h_{ℚ(√3)} = 1`, `h_{ℚ(√3)}⁺ = 2`), because
every unit of `ℤ[√3]` has norm `+1` and hence identical signs at both real places. -/
theorem card_narrowClassGroup_sqrtThree_eq_two :
    Nat.card (NumberField.NarrowClassGroup (AdjoinRoot (Polynomial.X ^ 2 - 3 : Polynomial ℚ))) =
      2 := by
  classical
  let K := AdjoinRoot (Polynomial.X ^ 2 - 3 : Polynomial ℚ)
  -- Step 1: Establish degree, class number `1`, and the two real places `w₁ ≠ w₂`.
  obtain ⟨θ, hmin, hgen⟩ :
      ∃ θ : 𝓞 K, minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C (3 : ℤ) ∧
        Algebra.adjoin ℚ ({(θ : K)} : Set K) = ⊤ :=
    exists_gen_adjoinRoot_X_sq_sub (d := 3) (by rw [Int.cast_ofNat, map_ofNat])
      TauCeti.NumberField.not_isSquare_three_rat
  have hclass : NumberField.classNumber K = 1 :=
    TauCeti.NumberField.classNumber_eq_one_of_minpoly_eq_X_sq_sub_three hmin hgen
  have hfin : Module.finrank ℚ K = 2 := NumberField.finrank_rat_eq_two hmin hgen
  have : IsTotallyReal K :=
    NumberField.isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen (by norm_num)
  have hcpx : nrComplexPlaces K = 0 := NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K
  have hreal : nrRealPlaces K = 2 := by
    have hcard := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
    rw [hcpx, hfin] at hcard
    omega
  obtain ⟨w₁, w₂, hne, hall⟩ := exists_pair_isReal_of_nrRealPlaces_eq_two hreal
  -- Step 2: Every integer unit has norm `+1`, hence equal signs at `w₁` and `w₂`.
  have hsf : Squarefree (3 : ℤ) := (Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree
  have hnorm_one : ∀ u : (𝓞 K)ˣ, Algebra.norm ℚ ((u : 𝓞 K) : K) = 1 := by
    intro u
    have hpm : Algebra.norm ℚ ((u : 𝓞 K) : K) = 1 ∨ Algebra.norm ℚ ((u : 𝓞 K) : K) = -1 := by
      have hu_int : IsUnit (Algebra.norm ℤ (u : 𝓞 K)) := u.isUnit.map (Algebra.norm ℤ)
      rcases Int.isUnit_iff.mp hu_int with h1 | hneg1
      · left; rw [← Algebra.coe_norm_int, h1]; norm_num
      · right; rw [← Algebra.coe_norm_int, hneg1]; norm_num
    rcases hpm with h1 | hneg1
    · exact h1
    · exfalso
      exact TauCeti.NumberField.norm_ne_neg_one_of_mod_four_eq_three_of_dvd hmin hgen hsf
        (p := 3) (by decide) (dvd_refl 3) (u : 𝓞 K) hneg1
  have hprod_norm := prod_embedding_of_isReal_eq_norm hne hall
  -- Step 3: Show `im(unitSignatureHom K)` has order `2` and conclude `h⁺ = 2`.
  have hrange_eq : (unitSignatureHom K).range =
      (Subgroup.zpowers (fun _ : {w : InfinitePlace K // w.IsReal} ↦ (-1 : ℤˣ))) := by
    apply le_antisymm
    · rintro s ⟨u, rfl⟩
      have hpos :
          0 < NumberField.InfinitePlace.embedding_of_isReal w₁.2 ((u : 𝓞 K) : K) *
            NumberField.InfinitePlace.embedding_of_isReal w₂.2 ((u : 𝓞 K) : K) := by
        rw [hprod_norm, hnorm_one u]
        norm_num
      have hsame : unitSignatureHom K u w₁ = unitSignatureHom K u w₂ := by
        rcases lt_or_gt_of_ne (left_ne_zero_of_mul hpos.ne') with h1 | h1
        · have h2 : NumberField.InfinitePlace.embedding_of_isReal w₂.2 ((u : 𝓞 K) : K) < 0 := by
            nlinarith
          rw [(unitSignatureHom_apply_eq_neg_one_iff u w₁).mpr h1,
            (unitSignatureHom_apply_eq_neg_one_iff u w₂).mpr h2]
        · have h2 : 0 < NumberField.InfinitePlace.embedding_of_isReal w₂.2 ((u : 𝓞 K) : K) := by
            nlinarith
          rw [(unitSignatureHom_apply_eq_one_iff u w₁).mpr h1,
            (unitSignatureHom_apply_eq_one_iff u w₂).mpr h2]
      rcases Int.units_eq_one_or (unitSignatureHom K u w₁) with hu1 | hu1
      · have heq1 : unitSignatureHom K u = 1 := by
          funext w
          rcases hall w with rfl | rfl
          · exact hu1
          · rw [← hsame, hu1]; rfl
        rw [heq1]
        exact Subgroup.one_mem _
      · have heqn : unitSignatureHom K u = fun _ ↦ -1 := by
          funext w
          rcases hall w with rfl | rfl
          · exact hu1
          · rw [← hsame, hu1]
        rw [heqn]
        exact Subgroup.mem_zpowers _
    · rw [Subgroup.zpowers_le]
      exact ⟨-1, unitSignatureHom_neg_one K⟩
  have hcard_range : Nat.card (unitSignatureHom K).range = 2 := by
    rw [hrange_eq, Nat.card_zpowers]
    have hne1 : (fun _ : {w : InfinitePlace K // w.IsReal} ↦ (-1 : ℤˣ)) ≠ 1 := by
      intro h
      have := congrFun h w₁
      simp at this
    have hsq1 : (fun _ : {w : InfinitePlace K // w.IsReal} ↦ (-1 : ℤˣ)) ^ 2 = 1 := by
      funext w
      rw [Pi.pow_apply, Pi.one_apply]
      decide
    exact orderOf_eq_prime hsq1 hne1
  have hformula := card_narrowClassGroup_mul_card_unitSignature_range K
  rw [hcard_range, hreal, hclass] at hformula
  change Nat.card (NumberField.NarrowClassGroup K) = 2
  omega

end

end PaperLib.NumberTheory.ClassGroup
