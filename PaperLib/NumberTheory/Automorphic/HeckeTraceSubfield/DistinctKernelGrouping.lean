/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.HeckeTraceSubfield.GeneratedTraceField
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Hecke Trace Relation Kernels, Galois Conjugacy, and Multi-Packet Deduplication

For a prime/index locus `L : ℕ → Prop` and an integral Hecke trace sequence `T : ℕ → 𝓞 K` valued in
an ambient number field `K : IntermediateField ℚ (AlgebraicClosure ℚ)`, this module defines the
polynomial relation kernel `traceRelationKernel L T : Ideal (MvPolynomial {q : ℕ // L q} ℤ)`,
characterizes equality of relation kernels via canonical isomorphisms of generated `ℤ`-subalgebras,
`ℚ`-algebra isomorphisms of generated coefficient fields, and `Gal(ℚ̄ / ℚ)`-conjugacy, and
constructs canonical first-occurrence deduplication of finite multi-packet families `(K_i, T_i)`
(`i : Fin r`), following Shimura (*Introduction to the Arithmetic Theory of Automorphic Functions*,
1971, Chapter 3), Atiyah and Macdonald (*Introduction to Commutative Algebra*, 1969, Chapters 1 and
5), and Bellaïche and Chenevier (*Astérisque* **324**, 2009, Chapter 7), unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Polynomial Relation Kernels, Descent Invariance, Primality, and `ℤ`-Disjointness**: defines
   `traceRelationKernel L T` as `RingHom.ker (MvPolynomial.aeval (R := ℤ) (fun q ↦ T q.1))`, proves
   invariance under coefficient-field descent
   `traceRelationKernel L (descendIntegralTrace L T) = traceRelationKernel L T`, establishes
   `(traceRelationKernel L T).IsPrime`, and proves disjointness from nonzero rational integers
   `traceRelationKernel_disjoint_int`.
2. **Generated `ℤ`-Subalgebras, Quotient Isomorphism, and `Gal(ℚ̄ / ℚ)`-Conjugacy**: proves that
   `MvPolynomial {q : ℕ // L q} ℤ ⧸ traceRelationKernel L T` is canonically isomorphic to
   `generatedTraceSubring L T = ℤ[{T(q) : L q}]`, identifies
   `FractionRing (generatedTraceSubring L T)` `ℚ`-linearly with `generatedCoeffField L T`, and
   proves that two trace sequences `(K₁, T₁)` and `(K₂, T₂)` satisfy `traceRelationKernel L T₁ =
   traceRelationKernel L T₂` if and only if there exists a unique ring isomorphism
   `generatedTraceSubring L T₁ ≃+* generatedTraceSubring L T₂` sending `T₁(q) ↦ T₂(q)` for all
   `L q`, if and only if there exists a unique `ℚ`-algebra isomorphism `generatedCoeffField L T₁
   ≃ₐ[ℚ] generatedCoeffField L T₂` matching the descended traces on `L`, if and only if `(T₁|_L)`
   and `(T₂|_L)` lie in the same `Gal(ℚ̄ / ℚ)`-orbit.
3. **Canonical Finite-Family Multi-Packet Deduplication**: for any finite family `(K_i, T_i)`
   (`i : Fin r`), constructs the deduplicated count `distinctKernelCount L T ≤ r`, strictly
   order-preserving representative injection `distinctKernelRep L T : Fin r' ↪ Fin r`, and class
   surjection `distinctKernelClass L T : Fin r → Fin r'` with pairwise distinct representative
   kernels, exact class-representative kernel agreement, and the `ℚ`-degree sum bound
   `∑ a : Fin r', finrank ℚ (generatedCoeffField L (T (rep a))) ≤ ∑ i : Fin r, finrank ℚ (K i)`.
4. **Closed `ℚ` vs `CyclotomicField 4 ℚ` Verifications**: constructs zero-binder integral trace
   sequences over `ℚ` and `CyclotomicField 4 ℚ` (`ℚ(ζ₄)`) verifying distinct relation kernels
   between `1 ∈ ℤ` and `ζ₄ ∈ ℤ[ζ₄]`, identical relation kernels `(X² + 1)` between the distinct
   Galois conjugates `ζ₄` and `-ζ₄`, and exact compression `distinctKernelCount = 2 < 3` on the
   three-element family `(1, ζ₄, -ζ₄)`.

## Main definitions

All public declarations live in `PaperLib.NumberTheory.Automorphic.HeckeTraceSubfield`:
* `traceRelationKernel`, `generatedTraceSubring`, `genTraceElt`: the `ℤ`-polynomial relation ideal
  and generated integral trace subalgebra `ℤ[{T(q) : L q}] ≤ 𝓞 K`.
* `quotientTraceKernelEquiv`, `fractionRingGeneratedSubringEquiv`: canonical quotient-to-subring
  isomorphism and fraction-field `ℚ`-algebra isomorphism onto `generatedCoeffField L T`.
* `distinctKernelIndices`, `distinctKernelCount`, `distinctKernelRep`, `distinctKernelClass`:
  canonical first-occurrence multi-packet deduplication by relation kernel.
* `cyclotomicFourSubfield`, `rationalUnitTrace`, `cyclotomicFourPosITrace`,
  `cyclotomicFourNegITrace`, `threePacketSampleField`, `threePacketSampleTrace`: concrete `ℚ` and
  `CyclotomicField 4 ℚ` trace models.

## Main results

* `traceRelationKernel_descendIntegralTrace`, `traceRelationKernel_isPrime`,
  `traceRelationKernel_disjoint_int`: descent invariance, primality, and `ℤ`-disjointness.
* `traceRelationKernel_eq_iff_existsUnique_subringEquiv`,
  `traceRelationKernel_eq_iff_existsUnique_coeffFieldAlgEquiv`,
  `traceRelationKernel_eq_iff_exists_galoisConjugate`: subring, coefficient-field, and
  `Gal(ℚ̄ / ℚ)`-conjugacy characterizations of identical relation kernels.
* `distinctKernelCount_le`, `distinctKernelClass_surjective`, `traceRelationKernel_rep_ne`,
  `traceRelationKernel_rep_class`, `sum_finrank_generatedCoeffField_rep_le`,
  `exists_distinctKernel_grouping`: pairwise distinctness, surjectivity, and degree-sum
  majorization.
* `cyclotomicFour_posI_ne_negI`, `cyclotomicFour_conjugate_traceRelationKernel_eq`,
  `rational_ne_cyclotomicFour_traceRelationKernel`,
  `threePacketSample_distinctKernelCount_eq_two`: closed `ℚ` and `CyclotomicField 4 ℚ`
  verifications.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions* (1971), Publications
  of the Mathematical Society of Japan **11**, Princeton University Press, Chapter 3, MR0314766,
  Zbl 0221.10029.
* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra* (1969), Addison-Wesley,
  Chapters 1 and 5, MR0242802, Zbl 0175.03601.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups* (2009),
  Astérisque **324**, Société Mathématique de France, Chapter 7, ISBN 978-2-85629-264-8,
  MR2656025, Zbl 1192.11035.
-/

public section

open NumberField
open scoped BigOperators NumberField nonZeroDivisors

namespace PaperLib.NumberTheory.Automorphic.HeckeTraceSubfield

/-! ### 1. Polynomial Relation Kernels, Descent Invariance, Primality, and `ℤ`-Disjointness -/

section TraceRelationKernel

variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K)

/-- Polynomial relation kernel `ker (MvPolynomial.aeval (fun q : {q : ℕ // L q} ↦ T q.1))` in
`MvPolynomial {q : ℕ // L q} ℤ` of an integral trace sequence `T : ℕ → 𝓞 K` over a locus `L`. -/
@[expose] noncomputable def traceRelationKernel : Ideal (MvPolynomial {q : ℕ // L q} ℤ) :=
  RingHom.ker (MvPolynomial.aeval (R := ℤ) (fun q : {q : ℕ // L q} ↦ T q.1)).toRingHom

/-- Membership in `traceRelationKernel L T` holds iff the multivariate `ℤ`-polynomial vanishes at
`fun q : {q : ℕ // L q} ↦ T q.1`. -/
@[simp] theorem mem_traceRelationKernel_iff (P : MvPolynomial {q : ℕ // L q} ℤ) :
    P ∈ traceRelationKernel L T ↔
      MvPolynomial.aeval (fun q : {q : ℕ // L q} ↦ T q.1) P = 0 :=
  Iff.rfl

/-- **Descent Invariance of `traceRelationKernel`**: replacing `(K, T)` by its canonical descent
`(generatedCoeffField L T, descendIntegralTrace L T)` leaves `traceRelationKernel` unchanged. -/
@[simp] theorem traceRelationKernel_descendIntegralTrace :
    traceRelationKernel L (descendIntegralTrace L T) = traceRelationKernel L T := by
  ext P
  rw [mem_traceRelationKernel_iff, mem_traceRelationKernel_iff]
  have hmap :
      ringOfIntegersInclusion L T
          (MvPolynomial.aeval (fun q : {q : ℕ // L q} ↦ descendIntegralTrace L T q.1) P) =
        MvPolynomial.aeval (fun q : {q : ℕ // L q} ↦ T q.1) P := by
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂,
      Subsingleton.elim ((ringOfIntegersInclusion L T).comp (algebraMap ℤ _))
        (algebraMap ℤ (𝓞 K))]
    congr 1; funext q; exact ringOfIntegersInclusion_descendIntegralTrace L T q.2
  rw [← hmap, map_eq_zero_iff (ringOfIntegersInclusion L T) (ringOfIntegersInclusion_injective L T)]

/-- Because `𝓞 K` is an integral domain, `traceRelationKernel L T` is always a prime ideal. -/
instance instIsPrimeTraceRelationKernel : (traceRelationKernel L T).IsPrime :=
  RingHom.ker_isPrime _

/-- Named theorem accessor for primality of `traceRelationKernel L T`. -/
theorem traceRelationKernel_isPrime : (traceRelationKernel L T).IsPrime := inferInstance

/-- **Disjointness from `ℤ`**: an integer scalar `(n : MvPolynomial {q : ℕ // L q} ℤ)` belongs to
`traceRelationKernel L T` if and only if `n = 0`. -/
theorem traceRelationKernel_disjoint_int (n : ℤ) :
    (n : MvPolynomial {q : ℕ // L q} ℤ) ∈ traceRelationKernel L T ↔ n = 0 := by
  rw [mem_traceRelationKernel_iff, map_intCast, Int.cast_eq_zero]

/-- Constant-polynomial formulation of `traceRelationKernel_disjoint_int`. -/
theorem C_mem_traceRelationKernel_iff (n : ℤ) :
    MvPolynomial.C n ∈ traceRelationKernel L T ↔ n = 0 := by
  rw [mem_traceRelationKernel_iff, MvPolynomial.aeval_C, eq_intCast, Int.cast_eq_zero]

end TraceRelationKernel

/-! ### 2. Generated `ℤ`-Subalgebras, Quotient Isomorphisms, and `Gal(ℚ̄ / ℚ)`-Conjugacy -/

section SubringAndFieldIsomorphisms

/-- The `ℤ`-subalgebra `ℤ[{T(q) : L q}] ≤ 𝓞 K` generated by the trace values of `T` on `L`. -/
@[expose] noncomputable def generatedTraceSubring
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K) :
    Subalgebra ℤ (𝓞 K) :=
  Algebra.adjoin ℤ (Set.range fun q : {q : ℕ // L q} ↦ T q.1)

/-- Every trace value `T(q)` on `L` belongs to `generatedTraceSubring L T`. -/
theorem mem_generatedTraceSubring
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    {q : ℕ} (hq : L q) :
    T q ∈ generatedTraceSubring L T :=
  Algebra.subset_adjoin ⟨⟨q, hq⟩, rfl⟩

/-- Canonical generator `⟨T q, ...⟩` inside `generatedTraceSubring L T` for `q` satisfying `L q`. -/
@[expose] noncomputable def genTraceElt
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    {q : ℕ} (hq : L q) : generatedTraceSubring L T :=
  ⟨T q, mem_generatedTraceSubring L T hq⟩

/-- Coercion of `genTraceElt L T hq` back to `𝓞 K` is `T q`. -/
@[simp]
theorem coe_genTraceElt
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    {q : ℕ} (hq : L q) :
    (genTraceElt L T hq : 𝓞 K) = T q :=
  rfl

/-- Canonical `ℤ`-algebra evaluation `MvPolynomial {q : ℕ // L q} ℤ →ₐ[ℤ] generatedTraceSubring L T`
onto the generated trace subring. -/
@[expose] noncomputable def evalToTraceSubring
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K) :
    MvPolynomial {q : ℕ // L q} ℤ →ₐ[ℤ] generatedTraceSubring L T :=
  MvPolynomial.aeval (fun q : {q : ℕ // L q} ↦ genTraceElt L T q.2)

@[simp]
theorem coe_evalToTraceSubring
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    (P : MvPolynomial {q : ℕ // L q} ℤ) :
    (evalToTraceSubring L T P : 𝓞 K) =
      MvPolynomial.aeval (fun q : {q : ℕ // L q} ↦ T q.1) P := by
  change (generatedTraceSubring L T).val (evalToTraceSubring L T P) = _
  rw [← AlgHom.comp_apply]
  congr 1
  ext q
  simp [evalToTraceSubring]

theorem evalToTraceSubring_surjective
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K) :
    Function.Surjective (evalToTraceSubring L T) := by
  intro y
  have hy : y.1 ∈ (MvPolynomial.aeval (R := ℤ) (fun q : {q : ℕ // L q} ↦ T q.1)).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact y.2
  obtain ⟨P, hP⟩ := hy
  refine ⟨P, Subtype.ext ?_⟩
  rw [coe_evalToTraceSubring]
  exact hP

theorem ker_evalToTraceSubring
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K) :
    RingHom.ker (evalToTraceSubring L T).toRingHom = traceRelationKernel L T := by
  ext P
  rw [RingHom.mem_ker, mem_traceRelationKernel_iff]
  change evalToTraceSubring L T P = 0 ↔ _
  rw [Subtype.ext_iff, ZeroMemClass.coe_zero, coe_evalToTraceSubring]

/-- Canonical ring isomorphism `(MvPolynomial {q : ℕ // L q} ℤ ⧸ traceRelationKernel L T) ≃+*
generatedTraceSubring L T` induced by polynomial evaluation at `T`. -/
@[expose] noncomputable def quotientTraceKernelEquiv
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K) :
    (MvPolynomial {q : ℕ // L q} ℤ ⧸ traceRelationKernel L T) ≃+* generatedTraceSubring L T :=
  (Ideal.quotEquivOfEq (ker_evalToTraceSubring L T).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := (evalToTraceSubring L T).toRingHom)
      (evalToTraceSubring_surjective L T))

@[simp]
theorem quotientTraceKernelEquiv_mk
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    (P : MvPolynomial {q : ℕ // L q} ℤ) :
    quotientTraceKernelEquiv L T (Ideal.Quotient.mk (traceRelationKernel L T) P) =
      evalToTraceSubring L T P := by
  unfold quotientTraceKernelEquiv
  rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  rfl

private lemma ringHomClass_evalToTraceSubring_eq
    {K₁ K₂ : IntermediateField ℚ (AlgebraicClosure ℚ)} {L : ℕ → Prop}
    {T₁ : ℕ → 𝓞 K₁} {T₂ : ℕ → 𝓞 K₂}
    {F : Type*} [FunLike F (generatedTraceSubring L T₁) (generatedTraceSubring L T₂)]
    [RingHomClass F (generatedTraceSubring L T₁) (generatedTraceSubring L T₂)]
    (f : F)
    (hf : ∀ (q : ℕ) (hq : L q), f (genTraceElt L T₁ hq) = genTraceElt L T₂ hq)
    (P : MvPolynomial {q : ℕ // L q} ℤ) :
    f (evalToTraceSubring L T₁ P) = evalToTraceSubring L T₂ P := by
  let fHom : generatedTraceSubring L T₁ →+* generatedTraceSubring L T₂ := f
  change fHom (evalToTraceSubring L T₁ P) = evalToTraceSubring L T₂ P
  rw [evalToTraceSubring, evalToTraceSubring, MvPolynomial.aeval_def, MvPolynomial.aeval_def,
    MvPolynomial.hom_eval₂,
    Subsingleton.elim (fHom.comp (algebraMap ℤ _)) (algebraMap ℤ _)]
  congr 1
  funext q
  exact hf q.1 q.2

/-- **Unique Generated `ℤ`-Subalgebra Isomorphism Criterion**: two trace sequences `(K₁, T₁)` and
`(K₂, T₂)` have identical `traceRelationKernel` on `L` if and only if there exists a unique ring
isomorphism `generatedTraceSubring L T₁ ≃+* generatedTraceSubring L T₂` sending `T₁(q) ↦ T₂(q)` for
all `q` satisfying `L q`. -/
theorem traceRelationKernel_eq_iff_existsUnique_subringEquiv
    {K₁ K₂ : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop)
    (T₁ : ℕ → 𝓞 K₁) (T₂ : ℕ → 𝓞 K₂) :
    traceRelationKernel L T₁ = traceRelationKernel L T₂ ↔
      ∃! e : generatedTraceSubring L T₁ ≃+* generatedTraceSubring L T₂,
        ∀ (q : ℕ) (hq : L q), e (genTraceElt L T₁ hq) = genTraceElt L T₂ hq := by
  constructor
  · intro hker
    let e : generatedTraceSubring L T₁ ≃+* generatedTraceSubring L T₂ :=
      ((quotientTraceKernelEquiv L T₁).symm.trans (Ideal.quotEquivOfEq hker)).trans
        (quotientTraceKernelEquiv L T₂)
    have he : ∀ (q : ℕ) (hq : L q), e (genTraceElt L T₁ hq) = genTraceElt L T₂ hq := by
      intro q hq
      have hX₁ : genTraceElt L T₁ hq =
          quotientTraceKernelEquiv L T₁
            (Ideal.Quotient.mk (traceRelationKernel L T₁) (MvPolynomial.X ⟨q, hq⟩)) := by
        simp [evalToTraceSubring]
      have hX₂ : genTraceElt L T₂ hq =
          quotientTraceKernelEquiv L T₂
            (Ideal.Quotient.mk (traceRelationKernel L T₂) (MvPolynomial.X ⟨q, hq⟩)) := by
        simp [evalToTraceSubring]
      rw [hX₁, hX₂]
      change quotientTraceKernelEquiv L T₂
          (Ideal.quotEquivOfEq hker
            ((quotientTraceKernelEquiv L T₁).symm
              (quotientTraceKernelEquiv L T₁ _))) = _
      rw [RingEquiv.symm_apply_apply, Ideal.quotEquivOfEq_mk]
    refine ⟨e, he, fun e' he' ↦ RingEquiv.ext fun x ↦ ?_⟩
    obtain ⟨P, rfl⟩ := evalToTraceSubring_surjective L T₁ x
    rw [ringHomClass_evalToTraceSubring_eq e' he' P,
      ringHomClass_evalToTraceSubring_eq e he P]
  · rintro ⟨e, he, _⟩
    ext P
    rw [← ker_evalToTraceSubring, ← ker_evalToTraceSubring, RingHom.mem_ker, RingHom.mem_ker]
    change evalToTraceSubring L T₁ P = 0 ↔ evalToTraceSubring L T₂ P = 0
    rw [← ringHomClass_evalToTraceSubring_eq e he P]
    exact (map_eq_zero_iff e e.injective).symm

/-- Every element of `generatedTraceSubring L T` embeds into `generatedCoeffField L T` inside
`AlgebraicClosure ℚ`. -/
theorem mem_generatedCoeffField_of_subring
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    (x : generatedTraceSubring L T) :
    algebraMap K (AlgebraicClosure ℚ) (algebraMap (𝓞 K) K x.1) ∈ generatedCoeffField L T := by
  obtain ⟨P, rfl⟩ := evalToTraceSubring_surjective L T x
  induction P using MvPolynomial.induction_on with
  | C n =>
      rw [coe_evalToTraceSubring, MvPolynomial.aeval_C, eq_intCast, map_intCast, map_intCast]
      exact (generatedCoeffField L T).intCast_mem n
  | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add]
      change algebraMap K (AlgebraicClosure ℚ)
          (algebraMap (𝓞 K) K ((evalToTraceSubring L T p₁ : 𝓞 K) +
            (evalToTraceSubring L T p₂ : 𝓞 K))) ∈ generatedCoeffField L T
      rw [map_add, map_add]
      exact (generatedCoeffField L T).add_mem hp₁ hp₂
  | mul_X p q hp =>
      rw [map_mul]
      change algebraMap K (AlgebraicClosure ℚ)
          (algebraMap (𝓞 K) K ((evalToTraceSubring L T p : 𝓞 K) *
            (evalToTraceSubring L T (MvPolynomial.X q) : 𝓞 K))) ∈ generatedCoeffField L T
      rw [coe_evalToTraceSubring L T (MvPolynomial.X q), MvPolynomial.aeval_X, map_mul, map_mul]
      exact (generatedCoeffField L T).mul_mem hp (mem_generatedCoeffField_of_locus L T q.2)

/-- Canonical injective ring homomorphism from `generatedTraceSubring L T` into
`generatedCoeffField L T`. -/
@[expose] noncomputable def subringToCoeffField
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K) :
    generatedTraceSubring L T →+* generatedCoeffField L T where
  toFun x := ⟨algebraMap K (AlgebraicClosure ℚ) (algebraMap (𝓞 K) K x.1),
    mem_generatedCoeffField_of_subring L T x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

theorem algebraMap_subringToCoeffField
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    (x : generatedTraceSubring L T) :
    algebraMap (generatedCoeffField L T) (AlgebraicClosure ℚ) (subringToCoeffField L T x) =
      algebraMap K (AlgebraicClosure ℚ) (algebraMap (𝓞 K) K x.1) :=
  rfl

theorem subringToCoeffField_genTraceElt
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    {q : ℕ} (hq : L q) :
    subringToCoeffField L T (genTraceElt L T hq) =
      algebraMap (𝓞 (generatedCoeffField L T)) (generatedCoeffField L T)
        (descendIntegralTrace L T q) :=
  Subtype.ext (algebraMap_descendIntegralTrace_eq L T hq).symm

theorem subringToCoeffField_injective
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K) :
    Function.Injective (subringToCoeffField L T) := by
  intro x y hxy
  have h₁ : algebraMap K (AlgebraicClosure ℚ) (algebraMap (𝓞 K) K x.1) =
      algebraMap K (AlgebraicClosure ℚ) (algebraMap (𝓞 K) K y.1) := by
    have hmap := congrArg (algebraMap (generatedCoeffField L T) (AlgebraicClosure ℚ)) hxy
    rwa [algebraMap_subringToCoeffField, algebraMap_subringToCoeffField] at hmap
  have h₂ : algebraMap (𝓞 K) K x.1 = algebraMap (𝓞 K) K y.1 :=
    (algebraMap K (AlgebraicClosure ℚ)).injective h₁
  exact Subtype.ext (RingOfIntegers.coe_injective h₂)

/-- Canonical `ℚ`-algebra isomorphism `FractionRing (generatedTraceSubring L T) ≃ₐ[ℚ]
generatedCoeffField L T`, identifying `generatedCoeffField L T` with the fraction field of the
integral trace subring `generatedTraceSubring L T`. -/
@[expose] noncomputable def fractionRingGeneratedSubringEquiv
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K) :
    FractionRing (generatedTraceSubring L T) ≃ₐ[ℚ] generatedCoeffField L T := by
  let liftHom : FractionRing (generatedTraceSubring L T) →+* generatedCoeffField L T :=
    IsFractionRing.lift (subringToCoeffField_injective L T)
  have hsurj : Function.Surjective liftHom := by
    let F : FractionRing (generatedTraceSubring L T) →ₐ[ℚ] AlgebraicClosure ℚ :=
      ((generatedCoeffField L T).val.toRingHom.comp liftHom).toRatAlgHom
    have hgen : generatedCoeffField L T ≤ F.fieldRange := by
      rw [generatedCoeffField_le_iff]
      intro q hq
      refine ⟨algebraMap (generatedTraceSubring L T) _ (genTraceElt L T hq), ?_⟩
      change (generatedCoeffField L T).val
          (IsFractionRing.lift (subringToCoeffField_injective L T)
            (algebraMap (generatedTraceSubring L T) _ (genTraceElt L T hq))) = _
      rw [IsFractionRing.lift_algebraMap]
      rfl
    intro y
    obtain ⟨z, hz⟩ := hgen y.2
    exact ⟨z, Subtype.ext hz⟩
  exact AlgEquiv.ofRingEquiv
    (f := RingEquiv.ofBijective liftHom ⟨liftHom.injective, hsurj⟩)
    (fun q ↦ map_ratCast liftHom q)

@[simp]
theorem fractionRingGeneratedSubringEquiv_algebraMap
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop) (T : ℕ → 𝓞 K)
    (x : generatedTraceSubring L T) :
    fractionRingGeneratedSubringEquiv L T
        (algebraMap (generatedTraceSubring L T) (FractionRing (generatedTraceSubring L T)) x) =
      subringToCoeffField L T x :=
  IsFractionRing.lift_algebraMap (subringToCoeffField_injective L T) x

private noncomputable def fractionRingEquivOfSubringEquiv
    {R₁ R₂ : Type*} [CommRing R₁] [IsDomain R₁] [CommRing R₂] [IsDomain R₂]
    (e : R₁ ≃+* R₂) :
    FractionRing R₁ ≃+* FractionRing R₂ := by
  let g₁₂ : R₁ →+* FractionRing R₂ := (algebraMap R₂ (FractionRing R₂)).comp e.toRingHom
  let g₂₁ : R₂ →+* FractionRing R₁ := (algebraMap R₁ (FractionRing R₁)).comp e.symm.toRingHom
  have hg₁₂ : Function.Injective g₁₂ :=
    (IsFractionRing.injective R₂ (FractionRing R₂)).comp e.injective
  have hg₂₁ : Function.Injective g₂₁ :=
    (IsFractionRing.injective R₁ (FractionRing R₁)).comp e.symm.injective
  let f₁₂ : FractionRing R₁ →+* FractionRing R₂ := IsFractionRing.lift (g := g₁₂) hg₁₂
  let f₂₁ : FractionRing R₂ →+* FractionRing R₁ := IsFractionRing.lift (g := g₂₁) hg₂₁
  have h₂₁ : f₂₁.comp f₁₂ = RingHom.id (FractionRing R₁) := by
    apply IsFractionRing.ringHom_ext (A := R₁); intro r; simp [f₁₂, f₂₁, g₁₂, g₂₁]
  have h₁₂ : f₁₂.comp f₂₁ = RingHom.id (FractionRing R₂) := by
    apply IsFractionRing.ringHom_ext (A := R₂); intro r; simp [f₁₂, f₂₁, g₁₂, g₂₁]
  exact RingEquiv.ofRingHom f₁₂ f₂₁ h₁₂ h₂₁

@[simp]
private lemma fractionRingEquivOfSubringEquiv_algebraMap
    {R₁ R₂ : Type*} [CommRing R₁] [IsDomain R₁] [CommRing R₂] [IsDomain R₂]
    (e : R₁ ≃+* R₂) (r : R₁) :
    fractionRingEquivOfSubringEquiv e (algebraMap R₁ (FractionRing R₁) r) =
      algebraMap R₂ (FractionRing R₂) (e r) := by
  simp [fractionRingEquivOfSubringEquiv]

/-- **Unique Generated Coefficient-Field `ℚ`-Isomorphism Criterion**: `traceRelationKernel L T₁ =
traceRelationKernel L T₂` if and only if there exists a unique `ℚ`-algebra isomorphism
`generatedCoeffField L T₁ ≃ₐ[ℚ] generatedCoeffField L T₂` sending the descended trace
`descendIntegralTrace L T₁ q` to `descendIntegralTrace L T₂ q` for every `q` satisfying `L q`. -/
theorem traceRelationKernel_eq_iff_existsUnique_coeffFieldAlgEquiv
    {K₁ K₂ : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop)
    (T₁ : ℕ → 𝓞 K₁) (T₂ : ℕ → 𝓞 K₂) :
    traceRelationKernel L T₁ = traceRelationKernel L T₂ ↔
      ∃! χ : generatedCoeffField L T₁ ≃ₐ[ℚ] generatedCoeffField L T₂,
        ∀ (q : ℕ), L q →
          χ (algebraMap (𝓞 (generatedCoeffField L T₁)) (generatedCoeffField L T₁)
              (descendIntegralTrace L T₁ q)) =
            algebraMap (𝓞 (generatedCoeffField L T₂)) (generatedCoeffField L T₂)
              (descendIntegralTrace L T₂ q) := by
  constructor
  · intro hker
    obtain ⟨e, he, _⟩ := (traceRelationKernel_eq_iff_existsUnique_subringEquiv L T₁ T₂).mp hker
    let eFracR : FractionRing (generatedTraceSubring L T₁) ≃+*
        FractionRing (generatedTraceSubring L T₂) :=
      fractionRingEquivOfSubringEquiv e
    let eFrac : FractionRing (generatedTraceSubring L T₁) ≃ₐ[ℚ]
        FractionRing (generatedTraceSubring L T₂) :=
      AlgEquiv.ofRingEquiv (f := eFracR) (fun q ↦ map_ratCast eFracR q)
    let χ : generatedCoeffField L T₁ ≃ₐ[ℚ] generatedCoeffField L T₂ :=
      ((fractionRingGeneratedSubringEquiv L T₁).symm.trans eFrac).trans
        (fractionRingGeneratedSubringEquiv L T₂)
    have hχ :
        ∀ (q : ℕ), L q →
          χ (algebraMap (𝓞 (generatedCoeffField L T₁)) (generatedCoeffField L T₁)
              (descendIntegralTrace L T₁ q)) =
            algebraMap (𝓞 (generatedCoeffField L T₂)) (generatedCoeffField L T₂)
              (descendIntegralTrace L T₂ q) := by
      intro q hq
      rw [← subringToCoeffField_genTraceElt L T₁ hq, ← subringToCoeffField_genTraceElt L T₂ hq,
        ← fractionRingGeneratedSubringEquiv_algebraMap L T₁,
        ← fractionRingGeneratedSubringEquiv_algebraMap L T₂]
      change fractionRingGeneratedSubringEquiv L T₂
          (eFracR ((fractionRingGeneratedSubringEquiv L T₁).symm
            (fractionRingGeneratedSubringEquiv L T₁
              (algebraMap (generatedTraceSubring L T₁) _ (genTraceElt L T₁ hq))))) = _
      rw [AlgEquiv.symm_apply_apply, fractionRingEquivOfSubringEquiv_algebraMap, he q hq]
    refine ⟨χ, hχ, fun χ' hχ' ↦ ?_⟩
    have hcomp_eq :
        (χ'.toRingEquiv.toRingHom).comp
            (fractionRingGeneratedSubringEquiv L T₁).toRingEquiv.toRingHom =
          (χ.toRingEquiv.toRingHom).comp
            (fractionRingGeneratedSubringEquiv L T₁).toRingEquiv.toRingHom := by
      apply IsFractionRing.ringHom_ext (A := generatedTraceSubring L T₁)
      intro r
      obtain ⟨P, rfl⟩ := evalToTraceSubring_surjective L T₁ r
      change χ' (fractionRingGeneratedSubringEquiv L T₁
          (algebraMap (generatedTraceSubring L T₁) _ (evalToTraceSubring L T₁ P))) =
        χ (fractionRingGeneratedSubringEquiv L T₁
          (algebraMap (generatedTraceSubring L T₁) _ (evalToTraceSubring L T₁ P)))
      rw [fractionRingGeneratedSubringEquiv_algebraMap]
      let f' : generatedTraceSubring L T₁ →+* generatedCoeffField L T₂ :=
        (χ'.toRingEquiv.toRingHom).comp (subringToCoeffField L T₁)
      let f : generatedTraceSubring L T₁ →+* generatedCoeffField L T₂ :=
        (χ.toRingEquiv.toRingHom).comp (subringToCoeffField L T₁)
      change f' (evalToTraceSubring L T₁ P) = f (evalToTraceSubring L T₁ P)
      rw [evalToTraceSubring, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂,
        MvPolynomial.hom_eval₂,
        Subsingleton.elim (f'.comp (algebraMap ℤ _)) (f.comp (algebraMap ℤ _))]
      congr 1
      funext q
      change χ' (subringToCoeffField L T₁ (genTraceElt L T₁ q.2)) =
        χ (subringToCoeffField L T₁ (genTraceElt L T₁ q.2))
      rw [subringToCoeffField_genTraceElt L T₁ q.2, hχ' q.1 q.2, hχ q.1 q.2]
    apply AlgEquiv.ext
    intro x
    obtain ⟨z, rfl⟩ := (fractionRingGeneratedSubringEquiv L T₁).surjective x
    exact RingHom.congr_fun hcomp_eq z
  · rintro ⟨χ, hχ, _⟩
    rw [← traceRelationKernel_descendIntegralTrace L T₁,
      ← traceRelationKernel_descendIntegralTrace L T₂]
    ext P
    rw [mem_traceRelationKernel_iff, mem_traceRelationKernel_iff]
    let j₁ : 𝓞 (generatedCoeffField L T₁) →+* generatedCoeffField L T₂ :=
      χ.toRingEquiv.toRingHom.comp
        (algebraMap (𝓞 (generatedCoeffField L T₁)) (generatedCoeffField L T₁))
    have hj₁_inj : Function.Injective j₁ :=
      χ.injective.comp RingOfIntegers.coe_injective
    have hj₂_inj :
        Function.Injective
          (algebraMap (𝓞 (generatedCoeffField L T₂)) (generatedCoeffField L T₂)) :=
      RingOfIntegers.coe_injective
    rw [← map_eq_zero_iff j₁ hj₁_inj,
      ← map_eq_zero_iff (algebraMap (𝓞 (generatedCoeffField L T₂)) (generatedCoeffField L T₂))
        hj₂_inj]
    have hcomm :
        j₁ (MvPolynomial.aeval (fun q : {q : ℕ // L q} ↦ descendIntegralTrace L T₁ q.1) P) =
          algebraMap (𝓞 (generatedCoeffField L T₂)) (generatedCoeffField L T₂)
            (MvPolynomial.aeval (fun q : {q : ℕ // L q} ↦ descendIntegralTrace L T₂ q.1) P) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂,
        MvPolynomial.hom_eval₂,
        Subsingleton.elim (j₁.comp (algebraMap ℤ _))
          ((algebraMap (𝓞 (generatedCoeffField L T₂)) _).comp (algebraMap ℤ _))]
      congr 1
      funext q
      exact hχ q.1 q.2
    rw [hcomm]

/-- **`Gal(ℚ̄ / ℚ)`-Conjugacy Characterization of Relation Kernels**: two integral trace sequences
`(K₁, T₁)` and `(K₂, T₂)` share the same `traceRelationKernel` on `L` if and only if there exists
an absolute Galois automorphism `σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ` mapping
`generatedCoeffField L T₁` onto `generatedCoeffField L T₂` and sending `T₁(q) ↦ T₂(q)` in
`AlgebraicClosure ℚ` for every `q` satisfying `L q`. -/
theorem traceRelationKernel_eq_iff_exists_galoisConjugate
    {K₁ K₂ : IntermediateField ℚ (AlgebraicClosure ℚ)} (L : ℕ → Prop)
    (T₁ : ℕ → 𝓞 K₁) (T₂ : ℕ → 𝓞 K₂) :
    traceRelationKernel L T₁ = traceRelationKernel L T₂ ↔
      ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        IntermediateField.map σ.toAlgHom (generatedCoeffField L T₁) = generatedCoeffField L T₂ ∧
          ∀ q : ℕ, L q →
            σ (algebraMap K₁ (AlgebraicClosure ℚ) (algebraMap (𝓞 K₁) K₁ (T₁ q))) =
              algebraMap K₂ (AlgebraicClosure ℚ) (algebraMap (𝓞 K₂) K₂ (T₂ q)) := by
  constructor
  · intro hker
    obtain ⟨χ, hχ, _⟩ :=
      (traceRelationKernel_eq_iff_existsUnique_coeffFieldAlgEquiv L T₁ T₂).mp hker
    let σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := χ.liftNormal (AlgebraicClosure ℚ)
    have hpt : ∀ q : ℕ, L q →
        σ (algebraMap K₁ (AlgebraicClosure ℚ) (algebraMap (𝓞 K₁) K₁ (T₁ q))) =
          algebraMap K₂ (AlgebraicClosure ℚ) (algebraMap (𝓞 K₂) K₂ (T₂ q)) := fun q hq ↦ by
      rw [← algebraMap_descendIntegralTrace_eq L T₁ hq,
        ← algebraMap_descendIntegralTrace_eq L T₂ hq]
      exact (AlgEquiv.liftNormal_commutes χ (AlgebraicClosure ℚ) _).trans
        (congrArg (algebraMap (generatedCoeffField L T₂) (AlgebraicClosure ℚ)) (hχ q hq))
    refine ⟨σ, le_antisymm ?_ ?_, hpt⟩
    · rintro y ⟨x, hx, rfl⟩
      have hcomm := AlgEquiv.liftNormal_commutes χ (AlgebraicClosure ℚ) ⟨x, hx⟩
      change σ.toAlgHom (algebraMap (generatedCoeffField L T₁) (AlgebraicClosure ℚ) ⟨x, hx⟩) ∈
        generatedCoeffField L T₂
      rw [show σ.toAlgHom _ = σ _ from rfl, hcomm]; exact (χ ⟨x, hx⟩).2
    · rintro y hy
      obtain ⟨x, hx⟩ := χ.surjective ⟨y, hy⟩
      refine ⟨x.1, x.2, (AlgEquiv.liftNormal_commutes χ (AlgebraicClosure ℚ) x).trans
        (congrArg Subtype.val hx)⟩
  · rintro ⟨σ, _, hpt⟩
    ext P; rw [mem_traceRelationKernel_iff, mem_traceRelationKernel_iff]
    let g₁ : 𝓞 K₁ →+* AlgebraicClosure ℚ :=
      σ.toRingEquiv.toRingHom.comp
        ((algebraMap K₁ (AlgebraicClosure ℚ)).comp (algebraMap (𝓞 K₁) K₁))
    let g₂ : 𝓞 K₂ →+* AlgebraicClosure ℚ :=
      (algebraMap K₂ (AlgebraicClosure ℚ)).comp (algebraMap (𝓞 K₂) K₂)
    have hg₁_inj : Function.Injective g₁ :=
      σ.injective.comp ((algebraMap K₁ (AlgebraicClosure ℚ)).injective.comp
        RingOfIntegers.coe_injective)
    have hg₂_inj : Function.Injective g₂ :=
      (algebraMap K₂ (AlgebraicClosure ℚ)).injective.comp RingOfIntegers.coe_injective
    rw [← map_eq_zero_iff g₁ hg₁_inj, ← map_eq_zero_iff g₂ hg₂_inj]
    have hcomm : g₁ (MvPolynomial.aeval (fun q : {q : ℕ // L q} ↦ T₁ q.1) P) =
        g₂ (MvPolynomial.aeval (fun q : {q : ℕ // L q} ↦ T₂ q.1) P) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂,
        MvPolynomial.hom_eval₂, Subsingleton.elim (g₁.comp (algebraMap ℤ _))
          (g₂.comp (algebraMap ℤ _))]
      congr 1; funext q; exact hpt q.1 q.2
    rw [hcomm]

end SubringAndFieldIsomorphisms

/-! ### 3. Canonical First-Occurrence Multi-Packet Deduplication -/

section MultiPacketDeduplication

variable {r : ℕ} {K : Fin r → IntermediateField ℚ (AlgebraicClosure ℚ)}
  (L : ℕ → Prop) (T : (i : Fin r) → ℕ → 𝓞 (K i))

/-- Set of canonical first-occurrence indices `{i : Fin r | ∀ j < i, ker(T_j) ≠ ker(T_i)}` for a
finite family of integral trace sequences `(K_i, T_i)` (`i : Fin r`). -/
@[expose] noncomputable def distinctKernelIndices : Finset (Fin r) :=
  @Finset.filter (Fin r)
    (fun i ↦ ∀ j : Fin r, j < i → traceRelationKernel L (T j) ≠ traceRelationKernel L (T i))
    (fun _i ↦ Classical.dec _) Finset.univ

theorem mem_distinctKernelIndices_iff (i : Fin r) :
    i ∈ distinctKernelIndices L T ↔
      ∀ j : Fin r, j < i → traceRelationKernel L (T j) ≠ traceRelationKernel L (T i) := by
  unfold distinctKernelIndices; simp

/-- Number `r' ≤ r` of distinct polynomial trace relation kernels among `(T_i)_{i : Fin r}`. -/
@[expose] noncomputable def distinctKernelCount : ℕ := (distinctKernelIndices L T).card

/-- The deduplicated kernel count `distinctKernelCount L T` never exceeds `r`. -/
theorem distinctKernelCount_le : distinctKernelCount L T ≤ r := by
  simpa [distinctKernelCount] using Finset.card_le_univ (distinctKernelIndices L T)

/-- Canonical strictly increasing representative embedding `Fin (distinctKernelCount L T) ↪ Fin r`
selecting the first occurrence of each trace relation kernel. -/
@[expose] noncomputable def distinctKernelRep : Fin (distinctKernelCount L T) ↪ Fin r :=
  ((distinctKernelIndices L T).orderEmbOfFin rfl).toEmbedding

theorem distinctKernelRep_mem (a : Fin (distinctKernelCount L T)) :
    distinctKernelRep L T a ∈ distinctKernelIndices L T :=
  (distinctKernelIndices L T).orderEmbOfFin_mem rfl a

/-- **Pairwise Distinctness of Representative Relation Kernels**: distinct classes
`a ≠ b : Fin (distinctKernelCount L T)` have strictly distinct polynomial relation kernels. -/
theorem traceRelationKernel_rep_ne {a b : Fin (distinctKernelCount L T)} (hab : a ≠ b) :
    traceRelationKernel L (T (distinctKernelRep L T a)) ≠
      traceRelationKernel L (T (distinctKernelRep L T b)) := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact ((mem_distinctKernelIndices_iff L T _).mp (distinctKernelRep_mem L T b)) _
      (((distinctKernelIndices L T).orderEmbOfFin rfl).strictMono hlt)
  · exact False.elim (hab rfl)
  · exact (((mem_distinctKernelIndices_iff L T _).mp (distinctKernelRep_mem L T a)) _
      (((distinctKernelIndices L T).orderEmbOfFin rfl).strictMono hgt)).symm

/-- Equivalence class `{j : Fin r | traceRelationKernel L (T j) = traceRelationKernel L (T i)}` of
indices sharing the relation kernel of `i`. -/
@[expose] noncomputable def sameKernelFinset (i : Fin r) : Finset (Fin r) :=
  @Finset.filter (Fin r)
    (fun j ↦ traceRelationKernel L (T j) = traceRelationKernel L (T i))
    (fun _j ↦ Classical.dec _) Finset.univ

theorem sameKernelFinset_nonempty (i : Fin r) : (sameKernelFinset L T i).Nonempty :=
  ⟨i, by simp [sameKernelFinset]⟩

theorem min_sameKernelFinset_mem_distinctKernelIndices (i : Fin r) :
    (sameKernelFinset L T i).min' (sameKernelFinset_nonempty L T i) ∈
      distinctKernelIndices L T := by
  have hmem := Finset.min'_mem (sameKernelFinset L T i) (sameKernelFinset_nonempty L T i)
  have hm :
      traceRelationKernel L (T ((sameKernelFinset L T i).min' (sameKernelFinset_nonempty L T i))) =
        traceRelationKernel L (T i) := by simpa [sameKernelFinset] using hmem
  rw [mem_distinctKernelIndices_iff]
  intro j hj hker_eq
  exact not_le_of_gt hj (Finset.min'_le (sameKernelFinset L T i) j
    (by simp [sameKernelFinset, hker_eq.trans hm]))

/-- Canonical class projection `Fin r → Fin (distinctKernelCount L T)` assigning each packet `i` to
the unique representative class sharing `traceRelationKernel L (T i)`. -/
@[expose] noncomputable def distinctKernelClass (i : Fin r) : Fin (distinctKernelCount L T) :=
  ((distinctKernelIndices L T).orderIsoOfFin rfl).symm
    ⟨(sameKernelFinset L T i).min' (sameKernelFinset_nonempty L T i),
      min_sameKernelFinset_mem_distinctKernelIndices L T i⟩

/-- Applying `distinctKernelRep` after `distinctKernelClass` selects the minimal index in `Fin r`
with the same relation kernel as `i`. -/
theorem distinctKernelRep_class_eq_min (i : Fin r) :
    distinctKernelRep L T (distinctKernelClass L T i) =
      (sameKernelFinset L T i).min' (sameKernelFinset_nonempty L T i) := by
  unfold distinctKernelRep distinctKernelClass
  change (((distinctKernelIndices L T).orderIsoOfFin rfl)
    (((distinctKernelIndices L T).orderIsoOfFin rfl).symm _)).1 = _
  rw [OrderIso.apply_symm_apply]

/-- **Class-Representative Kernel Agreement**: every index `i : Fin r` shares the exact same
`traceRelationKernel` as its representative `distinctKernelRep L T (distinctKernelClass L T i)`. -/
@[simp] theorem traceRelationKernel_rep_class (i : Fin r) :
    traceRelationKernel L (T (distinctKernelRep L T (distinctKernelClass L T i))) =
      traceRelationKernel L (T i) := by
  rw [distinctKernelRep_class_eq_min]
  simpa [sameKernelFinset] using
    Finset.min'_mem (sameKernelFinset L T i) (sameKernelFinset_nonempty L T i)

/-- `distinctKernelClass L T` is a left inverse to `distinctKernelRep L T`. -/
@[simp] theorem distinctKernelClass_rep (a : Fin (distinctKernelCount L T)) :
    distinctKernelClass L T (distinctKernelRep L T a) = a := by
  by_contra hne
  exact traceRelationKernel_rep_ne L T hne (traceRelationKernel_rep_class L T _)

/-- **Surjectivity of `distinctKernelClass L T`**. -/
theorem distinctKernelClass_surjective : Function.Surjective (distinctKernelClass L T) :=
  fun a ↦ ⟨distinctKernelRep L T a, distinctKernelClass_rep L T a⟩

/-- Two indices `i, j : Fin r` map to the same class in `Fin (distinctKernelCount L T)` if and only
if they have the exact same `traceRelationKernel`. -/
theorem distinctKernelClass_eq_iff (i j : Fin r) :
    distinctKernelClass L T i = distinctKernelClass L T j ↔
      traceRelationKernel L (T i) = traceRelationKernel L (T j) := by
  refine ⟨fun hcls ↦ ?_, fun hker ↦ ?_⟩
  · rw [← traceRelationKernel_rep_class L T i, ← traceRelationKernel_rep_class L T j, hcls]
  · by_contra hne
    apply traceRelationKernel_rep_ne L T hne
    rw [traceRelationKernel_rep_class L T i, traceRelationKernel_rep_class L T j, hker]

/-- **Deduplicated Coefficient-Field Degree Sum Bound**: summing
`[generatedCoeffField L (T (rep a)) : ℚ]` over `a : Fin (distinctKernelCount L T)` is bounded
above by the ambient degree sum `∑ i : Fin r, [K_i : ℚ]`. -/
theorem sum_finrank_generatedCoeffField_rep_le [∀ i : Fin r, FiniteDimensional ℚ (K i)] :
    ∑ a : Fin (distinctKernelCount L T),
        Module.finrank ℚ (generatedCoeffField L (T (distinctKernelRep L T a))) ≤
      ∑ i : Fin r, Module.finrank ℚ (K i) := by
  calc ∑ a : Fin (distinctKernelCount L T),
        Module.finrank ℚ (generatedCoeffField L (T (distinctKernelRep L T a)))
      ≤ ∑ a : Fin (distinctKernelCount L T), Module.finrank ℚ (K (distinctKernelRep L T a)) :=
        Finset.sum_le_sum fun a _ ↦ finrank_generatedCoeffField_le L (T (distinctKernelRep L T a))
    _ = ∑ i ∈ Finset.univ.map (distinctKernelRep L T), Module.finrank ℚ (K i) :=
        (Finset.sum_map Finset.univ (distinctKernelRep L T)
          (fun i ↦ Module.finrank ℚ (K i))).symm
    _ ≤ ∑ i : Fin r, Module.finrank ℚ (K i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)

/-- Packaged existential form of canonical multi-packet relation-kernel deduplication. -/
theorem exists_distinctKernel_grouping [∀ i : Fin r, FiniteDimensional ℚ (K i)] :
    ∃ (r' : ℕ) (_ : r' ≤ r) (rep : Fin r' ↪ Fin r) (cls : Fin r → Fin r'),
      Function.Surjective cls ∧
      (∀ a b : Fin r', a ≠ b →
        traceRelationKernel L (T (rep a)) ≠ traceRelationKernel L (T (rep b))) ∧
      (∀ i : Fin r, traceRelationKernel L (T (rep (cls i))) = traceRelationKernel L (T i)) ∧
      (∑ a : Fin r', Module.finrank ℚ (generatedCoeffField L (T (rep a))) ≤
        ∑ i : Fin r, Module.finrank ℚ (K i)) :=
  ⟨distinctKernelCount L T, distinctKernelCount_le L T, distinctKernelRep L T,
    distinctKernelClass L T, distinctKernelClass_surjective L T,
    fun _ _ hab ↦ traceRelationKernel_rep_ne L T hab,
    traceRelationKernel_rep_class L T, sum_finrank_generatedCoeffField_rep_le L T⟩

end MultiPacketDeduplication

/-! ### 4. Concrete `0`-Binder `ℚ` and `CyclotomicField 4 ℚ` Verifications -/

section ConcreteCyclotomicFourExamples

/-- Canonical embedding of `CyclotomicField 4 ℚ` as an `IntermediateField ℚ (AlgebraicClosure ℚ)`
via `IsAlgClosed.lift`. -/
@[expose] noncomputable def cyclotomicFourSubfield :
    IntermediateField ℚ (AlgebraicClosure ℚ) :=
  (IsAlgClosed.lift (R := ℚ) (S := CyclotomicField 4 ℚ) (M := AlgebraicClosure ℚ)).fieldRange

instance instFiniteDimensionalCyclotomicFourSubfield :
    FiniteDimensional ℚ cyclotomicFourSubfield := by
  let f := IsAlgClosed.lift (R := ℚ) (S := CyclotomicField 4 ℚ) (M := AlgebraicClosure ℚ)
  exact LinearMap.finiteDimensional_range f.toLinearMap

/-- Canonical `ℚ`-algebra equivalence `CyclotomicField 4 ℚ ≃ₐ[ℚ] cyclotomicFourSubfield`. -/
@[expose] noncomputable def cyclotomicFourEquiv :
    CyclotomicField 4 ℚ ≃ₐ[ℚ] cyclotomicFourSubfield :=
  AlgEquiv.ofInjectiveField
    (IsAlgClosed.lift (R := ℚ) (S := CyclotomicField 4 ℚ) (M := AlgebraicClosure ℚ))

/-- Primitive fourth root of unity `i₄ ∈ 𝓞 cyclotomicFourSubfield` satisfying `i₄² + 1 = 0`. -/
@[expose] noncomputable def cyclotomicFourImagUnit : 𝓞 cyclotomicFourSubfield :=
  let _ : IsCyclotomicExtension ({4} : Set ℕ) ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  RingOfIntegers.mapRingEquiv cyclotomicFourEquiv.toRingEquiv
    (IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)).toInteger

theorem cyclotomicFourImagUnit_sq_add_one :
    cyclotomicFourImagUnit ^ 2 + 1 = 0 := by
  let _ : IsCyclotomicExtension ({4} : Set ℕ) ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  let ζ : CyclotomicField 4 ℚ := IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)
  have hζ : IsPrimitiveRoot ζ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)
  have h4 : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by
    calc (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = ζ ^ 4 - 1 := by ring
      _ = 1 - 1 := by rw [hζ.pow_eq_one]
      _ = 0 := sub_self 1
  have hsq_field : ζ ^ 2 = -1 := by
    rcases mul_eq_zero.mp h4 with hsub | hadd
    · exact absurd (sub_eq_zero.mp hsub) (hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
    · exact eq_neg_of_add_eq_zero_left hadd
  have hsq_int : hζ.toInteger ^ 2 + 1 = 0 := by
    apply RingOfIntegers.ext
    have hcoe : (algebraMap (𝓞 (CyclotomicField 4 ℚ)) (CyclotomicField 4 ℚ)) hζ.toInteger = ζ :=
      rfl
    simp only [map_add, map_pow, map_one, map_zero, hcoe, hsq_field, neg_add_cancel]
  unfold cyclotomicFourImagUnit
  rw [← map_pow, ← map_one (RingOfIntegers.mapRingEquiv cyclotomicFourEquiv.toRingEquiv),
    ← map_add, hsq_int, map_zero]

/-- Constant rational unit trace sequence `q ↦ 1 ∈ 𝓞 ⊥` (`⊥ = ℚ ≤ AlgebraicClosure ℚ`). -/
@[expose] noncomputable def rationalUnitTrace (_q : ℕ) :
    𝓞 (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) := 1

/-- Constant `+i₄` integral trace sequence in `𝓞 cyclotomicFourSubfield`. -/
@[expose] noncomputable def cyclotomicFourPosITrace (_q : ℕ) :
    𝓞 cyclotomicFourSubfield := cyclotomicFourImagUnit

/-- Constant `-i₄` integral trace sequence in `𝓞 cyclotomicFourSubfield`. -/
@[expose] noncomputable def cyclotomicFourNegITrace (_q : ℕ) :
    𝓞 cyclotomicFourSubfield := -cyclotomicFourImagUnit

/-- The two `CyclotomicField 4 ℚ` trace sequences `cyclotomicFourPosITrace` and
`cyclotomicFourNegITrace` are pointwise distinct at `q = 2` (`i₄ ≠ -i₄`). -/
theorem cyclotomicFour_posI_ne_negI :
    cyclotomicFourPosITrace 2 ≠ cyclotomicFourNegITrace 2 := by
  intro heq
  change cyclotomicFourImagUnit = -cyclotomicFourImagUnit at heq
  have htwo : (2 : 𝓞 cyclotomicFourSubfield) * cyclotomicFourImagUnit = 0 := by
    calc (2 : 𝓞 cyclotomicFourSubfield) * cyclotomicFourImagUnit
        = cyclotomicFourImagUnit + cyclotomicFourImagUnit := two_mul _
      _ = cyclotomicFourImagUnit + (-cyclotomicFourImagUnit) := by rw [← heq]
      _ = 0 := add_neg_cancel _
  rcases mul_eq_zero.mp htwo with h2 | hi0
  · exact (by norm_num : (2 : 𝓞 cyclotomicFourSubfield) ≠ 0) h2
  · have h10 : (1 : 𝓞 cyclotomicFourSubfield) = 0 := by
      have h := cyclotomicFourImagUnit_sq_add_one
      rw [hi0, zero_pow (by decide : 2 ≠ 0), zero_add] at h
      exact h
    exact one_ne_zero h10

private lemma int_linear_comb_cyclotomicFourImagUnit_eq_zero_iff (a b : ℤ) :
    (a : 𝓞 cyclotomicFourSubfield) + (b : 𝓞 cyclotomicFourSubfield) * cyclotomicFourImagUnit = 0 ↔
      a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by simp [ha, hb]⟩
  have hsq : cyclotomicFourImagUnit ^ 2 = -1 :=
    eq_neg_of_add_eq_zero_left cyclotomicFourImagUnit_sq_add_one
  by_cases hb : b = 0
  · subst hb
    simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h
    exact ⟨h, rfl⟩
  · exfalso
    let K₄ := cyclotomicFourSubfield
    let ι := algebraMap (𝓞 K₄) K₄
    have hK : (a : K₄) + (b : K₄) * ι cyclotomicFourImagUnit = 0 := by
      simpa [ι] using congrArg ι h
    have hbK : (b : K₄) ≠ 0 := Int.cast_ne_zero.mpr hb
    have hiK : ι cyclotomicFourImagUnit = -(a : K₄) / (b : K₄) := by
      rw [eq_div_iff hbK]
      calc ι cyclotomicFourImagUnit * (b : K₄)
          = (a : K₄) + (b : K₄) * ι cyclotomicFourImagUnit - (a : K₄) := by ring
        _ = 0 - (a : K₄) := by rw [hK]
        _ = -(a : K₄) := zero_sub _
    have hisq : (ι cyclotomicFourImagUnit) ^ 2 = -1 := by
      rw [← map_pow, hsq, map_neg, map_one]
    have hrat_sq : ((-a : ℚ) / (b : ℚ)) ^ 2 = -1 := by
      apply (algebraMap ℚ K₄).injective
      rw [map_pow, map_div₀, map_neg, map_intCast, map_intCast, ← hiK, hisq, map_neg, map_one]
    have hnonneg : (0 : ℚ) ≤ ((-a : ℚ) / (b : ℚ)) ^ 2 := sq_nonneg _
    linarith

/-- **Galois-Conjugate Identical Relation Kernels on `CyclotomicField 4 ℚ`**: over the singleton
locus `(· = 2)`, the distinct sequences `cyclotomicFourPosITrace` (`+i₄`) and
`cyclotomicFourNegITrace` (`-i₄`) have the exact same polynomial relation kernel (`(X² + 1)`). -/
theorem cyclotomicFour_conjugate_traceRelationKernel_eq :
    traceRelationKernel (· = 2) cyclotomicFourPosITrace =
      traceRelationKernel (· = 2) cyclotomicFourNegITrace := by
  have hsq : cyclotomicFourImagUnit ^ 2 = -1 :=
    eq_neg_of_add_eq_zero_left cyclotomicFourImagUnit_sq_add_one
  have hdecomp :
      ∀ P : MvPolynomial {q : ℕ // q = 2} ℤ,
        ∃ a b : ℤ,
          MvPolynomial.aeval (fun q : {q : ℕ // q = 2} ↦ cyclotomicFourPosITrace q.1) P =
              (a : 𝓞 cyclotomicFourSubfield) +
                (b : 𝓞 cyclotomicFourSubfield) * cyclotomicFourImagUnit ∧
            MvPolynomial.aeval (fun q : {q : ℕ // q = 2} ↦ cyclotomicFourNegITrace q.1) P =
              (a : 𝓞 cyclotomicFourSubfield) +
                ((-b : ℤ) : 𝓞 cyclotomicFourSubfield) * cyclotomicFourImagUnit := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C n =>
        refine ⟨n, 0, ?_, ?_⟩ <;> simp
    | add p₁ p₂ hp₁ hp₂ =>
        obtain ⟨a₁, b₁, h₁pos, h₁neg⟩ := hp₁
        obtain ⟨a₂, b₂, h₂pos, h₂neg⟩ := hp₂
        refine ⟨a₁ + a₂, b₁ + b₂, ?_, ?_⟩
        · rw [map_add, h₁pos, h₂pos]
          push_cast
          ring
        · rw [map_add, h₁neg, h₂neg]
          push_cast
          ring
    | mul_X p q hp =>
        obtain ⟨a, b, hpos, hneg⟩ := hp
        refine ⟨-b, a, ?_, ?_⟩
        · rw [map_mul, MvPolynomial.aeval_X, hpos, cyclotomicFourPosITrace]
          calc ((a : 𝓞 cyclotomicFourSubfield) +
                  (b : 𝓞 cyclotomicFourSubfield) * cyclotomicFourImagUnit) *
                cyclotomicFourImagUnit
              = (b : 𝓞 cyclotomicFourSubfield) * cyclotomicFourImagUnit ^ 2 +
                  (a : 𝓞 cyclotomicFourSubfield) * cyclotomicFourImagUnit := by ring
            _ = ((-b : ℤ) : 𝓞 cyclotomicFourSubfield) +
                  (a : 𝓞 cyclotomicFourSubfield) * cyclotomicFourImagUnit := by
                rw [hsq]
                push_cast
                ring
        · rw [map_mul, MvPolynomial.aeval_X, hneg, cyclotomicFourNegITrace]
          calc ((a : 𝓞 cyclotomicFourSubfield) +
                  ((-b : ℤ) : 𝓞 cyclotomicFourSubfield) * cyclotomicFourImagUnit) *
                (-cyclotomicFourImagUnit)
              = (b : 𝓞 cyclotomicFourSubfield) * cyclotomicFourImagUnit ^ 2 +
                  ((-a : ℤ) : 𝓞 cyclotomicFourSubfield) * cyclotomicFourImagUnit := by
                push_cast
                ring
            _ = ((-b : ℤ) : 𝓞 cyclotomicFourSubfield) +
                  ((-a : ℤ) : 𝓞 cyclotomicFourSubfield) * cyclotomicFourImagUnit := by
                rw [hsq]
                push_cast
                ring
  ext P
  obtain ⟨a, b, hpos, hneg⟩ := hdecomp P
  rw [mem_traceRelationKernel_iff, mem_traceRelationKernel_iff, hpos, hneg,
    int_linear_comb_cyclotomicFourImagUnit_eq_zero_iff,
    int_linear_comb_cyclotomicFourImagUnit_eq_zero_iff, neg_eq_zero]

/-- **Distinct Relation Kernels Between `ℚ` and `CyclotomicField 4 ℚ`**: the rational trace
`rationalUnitTrace` (`1 ∈ ℤ`) and the cyclotomic trace `cyclotomicFourPosITrace` (`i₄ ∈ ℤ[i]`)
have strictly distinct polynomial relation kernels at `(· = 2)`. -/
theorem rational_ne_cyclotomicFour_traceRelationKernel :
    traceRelationKernel (· = 2) rationalUnitTrace ≠
      traceRelationKernel (· = 2) cyclotomicFourPosITrace := by
  intro heq
  let P : MvPolynomial {q : ℕ // q = 2} ℤ := MvPolynomial.X ⟨2, rfl⟩ ^ 2 + 1
  have hmem_cyc : P ∈ traceRelationKernel (· = 2) cyclotomicFourPosITrace := by
    rw [mem_traceRelationKernel_iff]
    simp [P, cyclotomicFourPosITrace, cyclotomicFourImagUnit_sq_add_one]
  rw [← heq, mem_traceRelationKernel_iff] at hmem_cyc
  simp only [P, map_add, map_pow, MvPolynomial.aeval_X, map_one, rationalUnitTrace, one_pow]
    at hmem_cyc
  exact (by norm_num : (1 + 1 : 𝓞 (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))) ≠ 0) hmem_cyc

/-- Three-packet sample field family `(ℚ, ℚ(ζ₄), ℚ(ζ₄))` over `Fin 3`. -/
@[expose] noncomputable def threePacketSampleField :
    Fin 3 → IntermediateField ℚ (AlgebraicClosure ℚ)
  | ⟨0, _⟩ => ⊥
  | ⟨1, _⟩ => cyclotomicFourSubfield
  | ⟨2, _⟩ => cyclotomicFourSubfield

/-- Three-packet sample trace family `(1, +i₄, -i₄)` over `Fin 3`. -/
@[expose] noncomputable def threePacketSampleTrace :
    (idx : Fin 3) → ℕ → 𝓞 (threePacketSampleField idx)
  | ⟨0, _⟩ => rationalUnitTrace
  | ⟨1, _⟩ => cyclotomicFourPosITrace
  | ⟨2, _⟩ => cyclotomicFourNegITrace

/-- On the three-packet sample `(1, +i₄, -i₄)`, `distinctKernelCount` equals `2` (`< 3`),
compressing the Galois-conjugate pair `(+i₄, -i₄)` into a single class while separating `1 ∈ ℤ`. -/
theorem threePacketSample_distinctKernelCount_eq_two :
    distinctKernelCount (· = 2) threePacketSampleTrace = 2 := by
  have heq :
      distinctKernelIndices (· = 2) threePacketSampleTrace = {(0 : Fin 3), (1 : Fin 3)} := by
    ext idx
    rw [mem_distinctKernelIndices_iff]
    fin_cases idx
    · simp only [Fin.mk_zero, Finset.mem_insert, Finset.mem_singleton, true_or, iff_true]
      intro j hj
      exact False.elim (Nat.not_lt_zero j.1 hj)
    · simp only [Fin.mk_one, Finset.mem_insert, Finset.mem_singleton, or_true, iff_true]
      intro j hj
      have hj0 : j = 0 := by ext; omega
      subst hj0
      exact rational_ne_cyclotomicFour_traceRelationKernel
    · simp only [Fin.reduceFinMk, Finset.mem_insert, Finset.mem_singleton,
        show ((2 : Fin 3) = 0) ↔ False by decide, show ((2 : Fin 3) = 1) ↔ False by decide,
        or_self, iff_false, not_forall]
      refine ⟨1, by decide, ?_⟩
      rw [not_not]
      exact cyclotomicFour_conjugate_traceRelationKernel_eq
  rw [distinctKernelCount, heq]
  decide

end ConcreteCyclotomicFourExamples

end PaperLib.NumberTheory.Automorphic.HeckeTraceSubfield
