/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.List.TFAE
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.SeparableDegree
public import TauCeti.FieldTheory.Galois.Restriction

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Normal Field Extensions, Normal Closures, and Automorphism Restriction

This module develops a universe-polymorphic theory of normal algebraic field extensions, normal
closures, and the automorphism restriction homomorphism on top of `Mathlib.FieldTheory.Normal`,
`Mathlib.FieldTheory.Galois.Basic`, `Mathlib.FieldTheory.SeparableDegree`, and
`TauCeti.FieldTheory.Galois.Restriction`. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.FieldTheory.Normal.normalClosureUniqueAlgEquivAmbient`: canonical `K`-algebra
  isomorphism between the normal closures of `E` inside any two normal ambient extensions `Ω₁`
  and `Ω₂` of `K` containing `E`.
* `PaperLib.FieldTheory.Normal.normalExtensionAutQuotientMulEquiv`: first isomorphism theorem
  `(M ≃ₐ[K] M) ⧸ L.fixingSubgroup ≃* (L ≃ₐ[K] L)` for an arbitrary normal intermediate field `L`
  of a normal extension `M / K` (without finiteness or separability).
* `PaperLib.FieldTheory.Normal.normalSupRestrictProdMulEquivRange`: group isomorphism from
  `(↥(L₁ ⊔ L₂) ≃ₐ[K] ↥(L₁ ⊔ L₂))` onto the range of
  `IntermediateField.restrictNormalHomSupProd L₁ L₂` for normal intermediate fields `L₁` and `L₂`.

## Main results

* **Characterizations of normality and automorphism orbits**:
  * `PaperLib.FieldTheory.Normal.isNormal_iff_exists_isSplittingField`,
    `PaperLib.FieldTheory.Normal.isNormal_iff_splits_family`: splitting-field and splitting-family
    characterizations of normality.
  * `PaperLib.FieldTheory.Normal.aut_orbit_eq_rootSet`,
    `PaperLib.FieldTheory.Normal.aut_transitive_on_minpoly_rootSet`,
    `PaperLib.FieldTheory.Normal.isNormal_iff_conjugate_roots_stable`,
    `PaperLib.FieldTheory.Normal.isNormal_iff_algHom_roots_in_orbit`: conjugate-root stability
    and transitive Galois action on `minpoly` root sets.
  * `PaperLib.FieldTheory.Normal.natCard_aut_orbit_eq_natSepDegree`,
    `PaperLib.FieldTheory.Normal.minpoly_natDegree_eq_natSepDegree_mul_expChar_pow`,
    `PaperLib.FieldTheory.Normal.minpoly_natDegree_eq_natCard_aut_orbit_mul_expChar_pow`,
    `PaperLib.FieldTheory.Normal.natCard_aut_orbit_eq_natDegree_of_isSeparable`: orbit
    cardinality, separable degree, and exponential-characteristic degree factorization.
  * `PaperLib.FieldTheory.Normal.normal_tfae_finite`,
    `PaperLib.FieldTheory.Normal.normal_tfae_algebraic`: four-way equivalence characterizing
    normality for finite and arbitrary algebraic intermediate fields.
* **Normal closures, automorphism restriction exact sequence, and composita**:
  * `PaperLib.FieldTheory.Normal.normalClosure_minimal`,
    `PaperLib.FieldTheory.Normal.normalClosure_unique_minimal`,
    `PaperLib.FieldTheory.Normal.normalClosureUniversalLift_exists_of_normal`: universal minimality,
    uniqueness, and lifting of normal closures.
  * `PaperLib.FieldTheory.Normal.normalExtension_autRestriction_exact`,
    `PaperLib.FieldTheory.Normal.normalExtension_lift_exists`,
    `PaperLib.FieldTheory.Normal.normalIntermediateField_lift_exists`: exactness of
    `1 → L.fixingSubgroup → (M ≃ₐ[K] M) → (L ≃ₐ[K] L) → 1` and lifting of intermediate
    automorphisms.
  * `PaperLib.FieldTheory.Normal.normalClosure_sup`,
    `PaperLib.FieldTheory.Normal.normalClosure_iSup`,
    `PaperLib.FieldTheory.Normal.normal_sup_restrictProd_ker_bot`: compositum commutation of normal
    closures and injectivity kernel of the product restriction homomorphism.
* **Quadratic extensions**:
  * `PaperLib.FieldTheory.Normal.quadraticExtension_aut_transitive_on_minpoly`: transitivity of the
    automorphism group on minimal polynomial roots in quadratic extensions.

## References

* [N. Jacobson, *Basic algebra. II*][jacobson1989] (1989), W. H. Freeman and Company, New York, Ch.
  8, Sections 1–6, ISBN 0-7167-1933-9, MR1009787.
* [N. Bourbaki, *Algebra. II. Chapters 4–7*][bourbaki1981] (1990), Elements of Mathematics, Ch. V,
  Sections 9–10, ISBN 3-540-19375-8, MR1080964.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics 211, Ch. V,
  Sections 3–6; Ch. VI, Sections 1, 6, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

normal extension, normal closure, Galois group, automorphism restriction, splitting field
-/

public section

namespace PaperLib.FieldTheory.Normal

open Polynomial

/-! ### Section 1: Characterizations of Normality and Automorphism Orbits -/

section SplittingCharacterization

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A finite field extension `L / K` is normal if and only if `L` is the splitting field of some
polynomial `p : K[X]`. -/
theorem isNormal_iff_exists_isSplittingField [FiniteDimensional K L] :
    Normal K L ↔ ∃ p : K[X], p.IsSplittingField K L :=
  ⟨fun _ ↦ Normal.exists_isSplittingField K L, fun ⟨p, _⟩ ↦ Normal.of_isSplittingField p⟩

/-- An algebraic field extension `L / K` is normal if and only if `L` is generated over `K` by
the roots of a family `S : Set K[X]` of polynomials that all split in `L`. -/
theorem isNormal_iff_splits_family [Algebra.IsAlgebraic K L] :
    Normal K L ↔
      ∃ S : Set K[X],
        (∀ p ∈ S, (p.map (algebraMap K L)).Splits) ∧
          ⨆ p ∈ S, IntermediateField.adjoin K (p.rootSet L) = ⊤ := by
  constructor
  · intro hN
    refine ⟨Set.range (minpoly K : L → K[X]), ?_, ?_⟩
    · rintro p ⟨x, rfl⟩
      exact hN.splits x
    · refine eq_top_iff.mpr fun x _ ↦ ?_
      have hx_mem : x ∈ (minpoly K x).rootSet L := by
        rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (hN.isIntegral x))]
        exact minpoly.aeval K x
      exact le_iSup₂ (f := fun p (_ : p ∈ Set.range (minpoly K : L → K[X])) ↦
        IntermediateField.adjoin K (p.rootSet L)) (minpoly K x) ⟨x, rfl⟩
        (IntermediateField.subset_adjoin K _ hx_mem)
  · rintro ⟨S, hsplits, hgen⟩
    have hadj_top : IntermediateField.adjoin K (⋃ p ∈ S, p.rootSet L) = ⊤ := by
      simpa only [IntermediateField.adjoin_iUnion] using hgen
    refine normal_iff.mpr fun x ↦ ⟨Algebra.IsIntegral.isIntegral x, ?_⟩
    have hx_mem : x ∈ IntermediateField.adjoin K (⋃ p ∈ S, p.rootSet L) := by
      rw [hadj_top]
      trivial
    refine IntermediateField.splits_of_mem_adjoin K L ?_ hx_mem
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨p, hpS, hyp⟩
    have hp_ne : p ≠ 0 := (Polynomial.mem_rootSet.mp hyp).1
    have hmap_ne : p.map (algebraMap K L) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr hp_ne
    have haeval : Polynomial.aeval y p = 0 := (Polynomial.mem_rootSet.mp hyp).2
    have hdvd : (minpoly K y).map (algebraMap K L) ∣ p.map (algebraMap K L) :=
      Polynomial.map_dvd (algebraMap K L) (minpoly.dvd K y haeval)
    exact ⟨Algebra.IsIntegral.isIntegral y, (hsplits p hpS).of_dvd hmap_ne hdvd⟩

end SplittingCharacterization

section AutomorphismOrbits

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [hN : Normal K L]

/-- In a normal extension `L / K`, the automorphism orbit of `x : L` coincides with the root set
of `minpoly K x` in `L`. -/
theorem aut_orbit_eq_rootSet (x : L) :
    MulAction.orbit (L ≃ₐ[K] L) x = (minpoly K x).rootSet L := by
  ext y
  constructor
  · intro hy
    have hmp : minpoly K y = minpoly K x := (Normal.minpoly_eq_iff_mem_orbit L).mpr hy
    rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (Normal.isIntegral hN x)), ← hmp]
    exact minpoly.aeval K y
  · intro hy
    have hmp0 : minpoly K x ≠ 0 := minpoly.ne_zero (Normal.isIntegral hN x)
    have haeval : Polynomial.aeval y (minpoly K x) = 0 :=
      (Polynomial.mem_rootSet_of_ne hmp0).mp hy
    obtain ⟨σ, hσ⟩ :=
      minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic x) haeval
    exact ⟨σ, hσ⟩

/-- In a normal extension `L / K`, the automorphism group `L ≃ₐ[K] L` acts transitively on the
roots of `minpoly K x` in `L`. -/
theorem aut_transitive_on_minpoly_rootSet (x : L) {y z : L}
    (hy : y ∈ (minpoly K x).rootSet L) (hz : z ∈ (minpoly K x).rootSet L) :
    ∃ σ : L ≃ₐ[K] L, σ y = z := by
  rw [← aut_orbit_eq_rootSet x] at hy hz
  rcases hy with ⟨σ₁, rfl⟩
  rcases hz with ⟨σ₂, rfl⟩
  exact ⟨σ₂ * σ₁⁻¹, by simp [AlgEquiv.mul_apply]⟩

/-- In a normal extension `L / K`, the size of the automorphism orbit of `x : L` equals the
separable degree of `minpoly K x` (the number of distinct roots of `minpoly K x` in `L`). -/
theorem natCard_aut_orbit_eq_natSepDegree (x : L) :
    Nat.card (MulAction.orbit (L ≃ₐ[K] L) x) = (minpoly K x).natSepDegree := by
  classical
  rw [aut_orbit_eq_rootSet x,
    Polynomial.natSepDegree_eq_of_splits (minpoly K x) (Normal.splits hN x)]
  have hset :
      ((minpoly K x).rootSet L : Set L) = (((minpoly K x).aroots L).toFinset : Set L) := by
    ext y
    simp [Polynomial.mem_rootSet]
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- For an element `x` of a normal extension `L / K` over a field of exponential characteristic
`q`, the degree of `minpoly K x` factors as `natSepDegree * q ^ k`, capturing the inseparable
root multiplicity `q ^ k`. -/
theorem minpoly_natDegree_eq_natSepDegree_mul_expChar_pow
    (q : ℕ) [ExpChar K q] (x : L) :
    ∃ k : ℕ, (minpoly K x).natDegree = (minpoly K x).natSepDegree * q ^ k := by
  have hirr : Irreducible (minpoly K x) :=
    minpoly.irreducible (Normal.isIntegral hN x)
  have hsc : (minpoly K x).HasSeparableContraction q := hirr.hasSeparableContraction q
  obtain ⟨k, hk⟩ := hsc.dvd_degree'
  exact ⟨k, by rw [hsc.natSepDegree_eq, hk]⟩

/-- Combining orbit size with separable contraction: for `x : L` in a normal extension `L / K`
of exponential characteristic `q`, `(minpoly K x).natDegree = Nat.card (orbit x) * q ^ k`. -/
theorem minpoly_natDegree_eq_natCard_aut_orbit_mul_expChar_pow
    (q : ℕ) [ExpChar K q] (x : L) :
    ∃ k : ℕ, (minpoly K x).natDegree = Nat.card (MulAction.orbit (L ≃ₐ[K] L) x) * q ^ k := by
  rw [natCard_aut_orbit_eq_natSepDegree x]
  exact minpoly_natDegree_eq_natSepDegree_mul_expChar_pow q x

/-- When `x : L` is separable over `K` in a normal extension `L / K`, its automorphism orbit has
size equal to `(minpoly K x).natDegree`. -/
theorem natCard_aut_orbit_eq_natDegree_of_isSeparable
    {x : L} (hsep : IsSeparable K x) :
    Nat.card (MulAction.orbit (L ≃ₐ[K] L) x) = (minpoly K x).natDegree := by
  rw [natCard_aut_orbit_eq_natSepDegree x]
  exact hsep.natSepDegree_eq_natDegree

end AutomorphismOrbits

section AmbientConjugates

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [Normal K Ω]

/-- An intermediate field `L` of a normal extension `Ω / K` is normal over `K` if and only if
every root in `Ω` of the minimal polynomial over `K` of any element of `L` lies in `L`. -/
theorem isNormal_iff_conjugate_roots_stable (L : IntermediateField K Ω) :
    Normal K L ↔ ∀ x ∈ L, ∀ y : Ω, Polynomial.aeval y (minpoly K x) = 0 → y ∈ L := by
  constructor
  · intro hN x hx y hy
    obtain ⟨σ, hσ⟩ :=
      minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic x) hy
    have hmap : L.map σ.toAlgHom = L := IntermediateField.normal_iff_forall_map_eq'.mp hN σ
    rw [← hmap]
    exact ⟨x, hx, hσ⟩
  · intro hconj
    refine IntermediateField.normal_iff_forall_fieldRange_le.mpr fun σ y hy ↦ ?_
    rcases AlgHom.mem_fieldRange.mp hy with ⟨x, rfl⟩
    have hmp : minpoly K (x : Ω) = minpoly K x :=
      minpoly.algebraMap_eq (algebraMap L Ω).injective x
    have haeval : Polynomial.aeval (σ x) (minpoly K (x : Ω)) = 0 := by
      rw [hmp]
      have hcomm := Polynomial.aeval_algHom_apply σ x (minpoly K x)
      rw [minpoly.aeval K x, map_zero] at hcomm
      exact hcomm
    exact hconj (x : Ω) x.2 (σ x) haeval

/-- Combined conjugate-root stability and transitive automorphism action characterization of
normality inside a normal ambient extension `Ω / K`. -/
theorem isNormal_iff_algHom_roots_in_orbit (L : IntermediateField K Ω) :
    Normal K L ↔
      ∀ x : L, ∀ y : Ω, Polynomial.aeval y (minpoly K (x : Ω)) = 0 →
        ∃ hy : y ∈ L, (⟨y, hy⟩ : L) ∈ MulAction.orbit (L ≃ₐ[K] L) x := by
  constructor
  · intro hN x y hy
    have hyL : y ∈ L := (isNormal_iff_conjugate_roots_stable L).mp hN x.1 x.2 y hy
    refine ⟨hyL, ?_⟩
    rw [aut_orbit_eq_rootSet x]
    have hmp : minpoly K (x : Ω) = minpoly K x :=
      minpoly.algebraMap_eq (algebraMap L Ω).injective x
    have hmp0 : minpoly K x ≠ 0 := minpoly.ne_zero (Normal.isIntegral hN x)
    rw [Polynomial.mem_rootSet_of_ne hmp0]
    apply (algebraMap L Ω).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply, IntermediateField.algebraMap_apply, ← hmp]
    exact hy
  · intro horb
    refine (isNormal_iff_conjugate_roots_stable L).mpr fun x hx y hy ↦ ?_
    obtain ⟨hyL, _⟩ := horb ⟨x, hx⟩ y hy
    exact hyL

/-- Four-way equivalence characterizing normality for a finite intermediate field `L` of a normal
extension `Ω / K`:
1. `Normal K L`;
2. every `K`-embedding `L →ₐ[K] Ω` has range `L`;
3. `L` is the splitting field over `K` of some polynomial `p : K[X]`;
4. every root in `Ω` of `minpoly K x` (`x ∈ L`) lies in `L`. -/
theorem normal_tfae_finite (L : IntermediateField K Ω) [FiniteDimensional K L] :
    List.TFAE
      [ Normal K L,
        ∀ σ : L →ₐ[K] Ω, σ.fieldRange = L,
        ∃ p : K[X], p.IsSplittingField K L,
        ∀ x ∈ L, ∀ y : Ω, Polynomial.aeval y (minpoly K x) = 0 → y ∈ L ] := by
  tfae_have 1 ↔ 2 := IntermediateField.normal_iff_forall_fieldRange_eq
  tfae_have 1 ↔ 3 := isNormal_iff_exists_isSplittingField
  tfae_have 1 ↔ 4 := isNormal_iff_conjugate_roots_stable L
  tfae_finish

/-- Four-way equivalence characterizing normality for an arbitrary intermediate field `L` of a
normal (hence algebraic) extension `Ω / K`, replacing a single polynomial by a family of
polynomials that split in `L` and generate `L` by their roots. -/
theorem normal_tfae_algebraic (L : IntermediateField K Ω) :
    List.TFAE
      [ Normal K L,
        ∀ σ : L →ₐ[K] Ω, σ.fieldRange = L,
        ∃ S : Set K[X],
          (∀ p ∈ S, (p.map (algebraMap K L)).Splits) ∧
            ⨆ p ∈ S, IntermediateField.adjoin K (p.rootSet L) = ⊤,
        ∀ x ∈ L, ∀ y : Ω, Polynomial.aeval y (minpoly K x) = 0 → y ∈ L ] := by
  tfae_have 1 ↔ 2 := IntermediateField.normal_iff_forall_fieldRange_eq
  tfae_have 1 ↔ 3 := isNormal_iff_splits_family
  tfae_have 1 ↔ 4 := isNormal_iff_conjugate_roots_stable L
  tfae_finish

end AmbientConjugates

/-! ### Section 2: Minimality and Universal Uniqueness of Normal Closures -/

section NormalClosureUniv

/-- Minimality of the normal closure: `normalClosure K L Ω` is a normal intermediate field
containing `L` that is contained in every normal intermediate field containing `L`. -/
theorem normalClosure_minimal
    {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [Normal K Ω]
    (L : IntermediateField K Ω) :
    Normal K (IntermediateField.normalClosure K L Ω) ∧
      L ≤ IntermediateField.normalClosure K L Ω ∧
      ∀ M : IntermediateField K Ω, Normal K M → L ≤ M →
        IntermediateField.normalClosure K L Ω ≤ M :=
  ⟨normalClosure.normal K L Ω, IntermediateField.le_normalClosure L,
    fun _ _ hLM ↦ IntermediateField.normalClosure_le_iff_of_normal.mpr hLM⟩

/-- Uniqueness of the smallest normal intermediate field containing `L` inside `Ω / K`. -/
theorem normalClosure_unique_minimal
    {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [Normal K Ω]
    {L N : IntermediateField K Ω}
    (hN : Normal K N) (hLN : L ≤ N)
    (hmin : ∀ M : IntermediateField K Ω, Normal K M → L ≤ M → N ≤ M) :
    N = IntermediateField.normalClosure K L Ω :=
  le_antisymm
    (hmin _ (normalClosure.normal K L Ω) (IntermediateField.le_normalClosure L))
    (IntermediateField.normalClosure_le_iff_of_normal.mpr hLN)

/-- Any normal extension `L' / K` into which `E` embeds over `K` admits a `K`-algebra embedding
from any normal closure `L` of `E / K`. -/
theorem normalClosureUniversalLift_exists_of_normal
    {K E L L' : Type*} [Field K] [Field E] [Field L] [Field L']
    [Algebra K E] [Algebra K L] [Algebra K L'] [IsNormalClosure K E L]
    [hL' : Normal K L'] (f : E →ₐ[K] L') :
    Nonempty (L →ₐ[K] L') := by
  refine ⟨IsNormalClosure.lift (F := K) (K := E) (L := L) fun x ↦ ?_⟩
  rw [← minpoly.algHom_eq f f.injective x]
  exact Normal.splits hL' (f x)

/-- Concrete uniqueness of `IntermediateField.normalClosure`: the normal closures of `E` inside
two normal ambient extensions `Ω₁` and `Ω₂` of `K` containing `E` are `K`-algebra isomorphic. -/
noncomputable def normalClosureUniqueAlgEquivAmbient
    (K E Ω₁ Ω₂ : Type*) [Field K] [Field E] [Field Ω₁] [Field Ω₂]
    [Algebra K E] [Algebra K Ω₁] [Algebra K Ω₂]
    [Algebra E Ω₁] [Algebra E Ω₂] [IsScalarTower K E Ω₁] [IsScalarTower K E Ω₂]
    [Normal K Ω₁] [Normal K Ω₂] :
    IntermediateField.normalClosure K E Ω₁ ≃ₐ[K] IntermediateField.normalClosure K E Ω₂ :=
  have : Nonempty (E →ₐ[K] Ω₁) := ⟨IsScalarTower.toAlgHom K E Ω₁⟩
  have : Nonempty (E →ₐ[K] Ω₂) := ⟨IsScalarTower.toAlgHom K E Ω₂⟩
  IsNormalClosure.equiv (F := K) (K := E)
    (L := IntermediateField.normalClosure K E Ω₁)
    (L' := IntermediateField.normalClosure K E Ω₂)

end NormalClosureUniv

/-! ### Section 3: Surjectivity of Automorphism Restriction and Exact Sequence -/

section RestrictionExactSequence

variable {K M : Type*} [Field K] [Field M] [Algebra K M] [Normal K M]

/-- First isomorphism theorem for automorphism restriction on an arbitrary (possibly infinite or
inseparable) normal intermediate field `L` of a normal extension `M / K`:
`(M ≃ₐ[K] M) ⧸ L.fixingSubgroup ≃* (L ≃ₐ[K] L)`. -/
noncomputable def normalExtensionAutQuotientMulEquiv
    (L : IntermediateField K M) [Normal K L] :
    (M ≃ₐ[K] M) ⧸ L.fixingSubgroup ≃* (L ≃ₐ[K] L) :=
  QuotientGroup.liftEquiv L.fixingSubgroup
    (AlgEquiv.restrictNormalHom_surjective M)
    (IntermediateField.restrictNormalHom_ker L).symm

/-- Evaluation of `normalExtensionAutQuotientMulEquiv` on a coset `(σ : (M ≃ₐ[K] M) ⧸ _)`. -/
@[simp]
theorem normalExtensionAutQuotientMulEquiv_mk
    (L : IntermediateField K M) [Normal K L] (σ : M ≃ₐ[K] M) :
    normalExtensionAutQuotientMulEquiv L (σ : (M ≃ₐ[K] M) ⧸ L.fixingSubgroup) =
      AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L σ := by
  rfl

/-- Applying the inverse of `normalExtensionAutQuotientMulEquiv` to `restrictNormalHom L σ`
recovers the coset of `σ` modulo `L.fixingSubgroup`. -/
@[simp]
theorem normalExtensionAutQuotientMulEquiv_symm_restrictNormalHom
    (L : IntermediateField K M) [Normal K L] (σ : M ≃ₐ[K] M) :
    (normalExtensionAutQuotientMulEquiv L).symm
        (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L σ) =
      (σ : (M ≃ₐ[K] M) ⧸ L.fixingSubgroup) := by
  rw [← normalExtensionAutQuotientMulEquiv_mk L σ, MulEquiv.symm_apply_apply]

/-- Exactness of the short exact sequence
`1 → L.fixingSubgroup → (M ≃ₐ[K] M) → (L ≃ₐ[K] L) → 1` for a normal intermediate field `L` of a
normal extension `M / K`. -/
theorem normalExtension_autRestriction_exact
    (L : IntermediateField K M) [Normal K L] :
    Function.Injective L.fixingSubgroup.subtype ∧
      (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L).ker = L.fixingSubgroup.subtype.range ∧
      Function.Surjective (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L) :=
  ⟨Subtype.val_injective,
    by rw [IntermediateField.restrictNormalHom_ker L, Subgroup.range_subtype],
    AlgEquiv.restrictNormalHom_surjective M⟩

/-- Every `K`-automorphism `σ : L ≃ₐ[K] L` of an intermediate extension `L / K` lifts to a
`K`-automorphism `τ : M ≃ₐ[K] M` of any normal extension `M` containing `L`. -/
theorem normalExtension_lift_exists
    {L : Type*} [Field L] [Algebra K L] [Algebra L M] [IsScalarTower K L M]
    (σ : L ≃ₐ[K] L) :
    ∃ τ : M ≃ₐ[K] M, ∀ x : L, τ (algebraMap L M x) = algebraMap L M (σ x) :=
  ⟨σ.liftNormal M, fun x ↦ AlgEquiv.liftNormal_commutes σ M x⟩

/-- Intermediate-field form of `normalExtension_lift_exists`: every `σ : L ≃ₐ[K] L` extends to
some `τ : M ≃ₐ[K] M` agreeing with `σ` on `L`. -/
theorem normalIntermediateField_lift_exists
    (L : IntermediateField K M) (σ : L ≃ₐ[K] L) :
    ∃ τ : M ≃ₐ[K] M, ∀ x : L, τ x = σ x :=
  normalExtension_lift_exists σ

end RestrictionExactSequence

/-! ### Section 4: Compositum Normal Closures and Product Automorphism Embedding -/

section CompositumStability

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- Normal closure commutes with binary composita inside a normal ambient extension `Ω / K`. -/
theorem normalClosure_sup [Normal K Ω] (L₁ L₂ : IntermediateField K Ω) :
    IntermediateField.normalClosure K (L₁ ⊔ L₂ : IntermediateField K Ω) Ω =
      IntermediateField.normalClosure K L₁ Ω ⊔ IntermediateField.normalClosure K L₂ Ω := by
  refine le_antisymm ?_ ?_
  · exact IntermediateField.normalClosure_le_iff_of_normal.mpr
      (sup_le_sup (IntermediateField.le_normalClosure L₁) (IntermediateField.le_normalClosure L₂))
  · exact sup_le
      (IntermediateField.normalClosure_mono _ _ le_sup_left)
      (IntermediateField.normalClosure_mono _ _ le_sup_right)

/-- Normal closure commutes with arbitrary composita inside a normal ambient extension `Ω / K`. -/
theorem normalClosure_iSup [Normal K Ω] {ι : Type*} (L : ι → IntermediateField K Ω) :
    IntermediateField.normalClosure K (⨆ i, L i : IntermediateField K Ω) Ω =
      ⨆ i, IntermediateField.normalClosure K (L i) Ω := by
  refine le_antisymm ?_ ?_
  · exact IntermediateField.normalClosure_le_iff_of_normal.mpr
      (iSup_mono fun i ↦ IntermediateField.le_normalClosure (L i))
  · exact iSup_le fun i ↦ IntermediateField.normalClosure_mono _ _ (le_iSup L i)

/-- The product restriction homomorphism on a compositum of normal intermediate fields has
trivial kernel. -/
theorem normal_sup_restrictProd_ker_bot
    (L₁ L₂ : IntermediateField K Ω) [Normal K L₁] [Normal K L₂] :
    (IntermediateField.restrictNormalHomSupProd L₁ L₂).ker = ⊥ :=
  (MonoidHom.ker_eq_bot_iff _).mpr (IntermediateField.restrictNormalHomSupProd_injective L₁ L₂)

/-- The automorphism group of a compositum `L₁ ⊔ L₂` of normal intermediate fields embeds
isomorphically onto the range of `IntermediateField.restrictNormalHomSupProd L₁ L₂` inside
`(L₁ ≃ₐ[K] L₁) × (L₂ ≃ₐ[K] L₂)`. -/
noncomputable def normalSupRestrictProdMulEquivRange
    (L₁ L₂ : IntermediateField K Ω) [Normal K L₁] [Normal K L₂] :
    (↥(L₁ ⊔ L₂) ≃ₐ[K] ↥(L₁ ⊔ L₂)) ≃* (IntermediateField.restrictNormalHomSupProd L₁ L₂).range :=
  MulEquiv.ofBijective (IntermediateField.restrictNormalHomSupProd L₁ L₂).rangeRestrict
    ⟨fun _ _ h ↦
        IntermediateField.restrictNormalHomSupProd_injective L₁ L₂ (congrArg Subtype.val h),
      (IntermediateField.restrictNormalHomSupProd L₁ L₂).rangeRestrict_surjective⟩

/-- Coercion to `(L₁ ≃ₐ[K] L₁) × (L₂ ≃ₐ[K] L₂)` of `normalSupRestrictProdMulEquivRange`. -/
@[simp]
theorem normalSupRestrictProdMulEquivRange_apply
    (L₁ L₂ : IntermediateField K Ω) [Normal K L₁] [Normal K L₂]
    (σ : ↥(L₁ ⊔ L₂) ≃ₐ[K] ↥(L₁ ⊔ L₂)) :
    (normalSupRestrictProdMulEquivRange L₁ L₂ σ : (L₁ ≃ₐ[K] L₁) × (L₂ ≃ₐ[K] L₂)) =
      IntermediateField.restrictNormalHomSupProd L₁ L₂ σ := by
  rfl

/-- Applying the inverse of `normalSupRestrictProdMulEquivRange` to a restricted automorphism
recovers `σ`. -/
theorem normalSupRestrictProdMulEquivRange_symm_apply
    (L₁ L₂ : IntermediateField K Ω) [Normal K L₁] [Normal K L₂]
    (σ : ↥(L₁ ⊔ L₂) ≃ₐ[K] ↥(L₁ ⊔ L₂)) :
    (normalSupRestrictProdMulEquivRange L₁ L₂).symm
        ⟨IntermediateField.restrictNormalHomSupProd L₁ L₂ σ, σ, rfl⟩ = σ :=
  (normalSupRestrictProdMulEquivRange L₁ L₂).symm_apply_apply σ

end CompositumStability

/-! ### Section 5: Quadratic Extensions and Non-Vacuity Benchmarks -/

section QuadraticAndExamples

/-- In any quadratic field extension `L / K`, `L ≃ₐ[K] L` acts transitively on the roots of
`minpoly K x` in `L`. -/
theorem quadraticExtension_aut_transitive_on_minpoly
    (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
    (x : L) {y z : L}
    (hy : y ∈ (minpoly K x).rootSet L) (hz : z ∈ (minpoly K x).rootSet L) :
    ∃ σ : L ≃ₐ[K] L, σ y = z :=
  aut_transitive_on_minpoly_rootSet x hy hz

private lemma rat_pow_ne_two {n : ℕ} (hn : 2 ≤ n) (q : ℚ) : q ^ n ≠ 2 := by
  intro hq
  have hnum_q : (q.num : ℚ) ^ n = 2 * (q.den : ℚ) ^ n := by
    have hmul := congrArg (fun t : ℚ ↦ t * (q.den : ℚ) ^ n) hq
    calc
      (q.num : ℚ) ^ n = (q * (q.den : ℚ)) ^ n := by rw [Rat.mul_den_eq_num]
      _ = q ^ n * (q.den : ℚ) ^ n := by ring
      _ = 2 * (q.den : ℚ) ^ n := hmul
  have hnum_z : q.num ^ n = 2 * (q.den : ℤ) ^ n := by exact_mod_cast hnum_q
  have hnat : q.num.natAbs ^ n = 2 * q.den ^ n := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs hnum_z
  have h2a : 2 ∣ q.num.natAbs :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨q.den ^ n, hnat⟩
  rcases h2a with ⟨k, hk⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hpow : 2 ^ (m + 2) * k ^ (m + 2) = 2 * q.den ^ (m + 2) := by
    calc
      2 ^ (m + 2) * k ^ (m + 2) = (2 * k) ^ (m + 2) := by ring
      _ = q.num.natAbs ^ (m + 2) := by rw [← hk]
      _ = 2 * q.den ^ (m + 2) := hnat
  have hden2 : q.den ^ (m + 2) = 2 * (2 ^ m * k ^ (m + 2)) := by
    have : 2 * q.den ^ (m + 2) = 2 * (2 * (2 ^ m * k ^ (m + 2))) := by
      calc
        2 * q.den ^ (m + 2) = 2 ^ (m + 2) * k ^ (m + 2) := hpow.symm
        _ = 2 * (2 * (2 ^ m * k ^ (m + 2))) := by ring
    omega
  have h2b : 2 ∣ q.den :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨2 ^ m * k ^ (m + 2), hden2⟩
  have h2gcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ h2b
  rw [q.reduced] at h2gcd
  norm_num at h2gcd

private lemma irreducible_X_pow_sub_two {n : ℕ} (hn2 : 2 ≤ n) (hn3 : n ≤ 3) :
    Irreducible (X ^ n - C (2 : ℚ) : ℚ[X]) := by
  have hdeg : (X ^ n - C (2 : ℚ) : ℚ[X]).natDegree = n := by
    have hlt : (C (2 : ℚ) : ℚ[X]).natDegree < (X ^ n : ℚ[X]).natDegree := by
      simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  have heval : (X ^ n - C (2 : ℚ) : ℚ[X]).eval r = 0 := Polynomial.isRoot_of_mem_roots hr
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at heval
  exact rat_pow_ne_two hn2 r heval

-- Non-vacuity benchmark: the splitting field `Ω` of `X ^ 2 - 2` over `ℚ` is normal over `ℚ`,
-- contains a root `α` with `α ^ 2 = 2` and `α ≠ -α`, and admits a nontrivial automorphism
-- `σ : Ω ≃ₐ[ℚ] Ω` sending `α` to `-α`.
example :
    let Ω := Polynomial.SplittingField (X ^ 2 - C (2 : ℚ) : ℚ[X])
    Normal ℚ Ω ∧
      ∃ α : Ω, α ^ 2 = 2 ∧ α ≠ -α ∧ ∃ σ : Ω ≃ₐ[ℚ] Ω, σ α = -α ∧ σ ≠ 1 := by
  intro Ω
  let p : ℚ[X] := X ^ 2 - C (2 : ℚ)
  have hmonic : p.Monic := by
    simpa [p] using Polynomial.monic_X_pow_sub_C (2 : ℚ) (by decide : 2 ≠ 0)
  have hsplits : (p.map (algebraMap ℚ Ω)).Splits := Polynomial.SplittingField.splits p
  have hdeg : (p.map (algebraMap ℚ Ω)).natDegree = 2 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Ω).injective]
    dsimp [p]
    compute_degree!
  have hne_deg : (p.map (algebraMap ℚ Ω)).degree ≠ 0 := by
    intro h0
    have hnd : (p.map (algebraMap ℚ Ω)).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨α, hα_root⟩ := hsplits.exists_eval_eq_zero hne_deg
  have hα_aeval : Polynomial.aeval α p = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hα_root
  have h2 : algebraMap ℚ Ω 2 = (2 : Ω) := map_ofNat (algebraMap ℚ Ω) 2
  have hα2 : α ^ 2 = 2 := by
    have h : α ^ 2 - algebraMap ℚ Ω 2 = 0 := by
      simpa only [p, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] using hα_aeval
    rw [h2] at h
    exact sub_eq_zero.mp h
  have hα_ne_zero : α ≠ 0 := by
    intro h0
    rw [h0] at hα2
    norm_num at hα2
  have hα_ne_neg : α ≠ -α := by
    intro h
    have h2α : (2 : Ω) * α = 0 := by
      calc
        (2 : Ω) * α = α + α := by ring
        _ = α + (-α) := by nth_rewrite 2 [h]; rfl
        _ = 0 := by ring
    have h2ne : (2 : Ω) ≠ 0 := by norm_num
    exact hα_ne_zero ((mul_eq_zero.mp h2α).resolve_left h2ne)
  have hirr2 : Irreducible p := irreducible_X_pow_sub_two (by decide) (by decide)
  have hmp : minpoly ℚ α = p :=
    (minpoly.eq_of_irreducible_of_monic hirr2 hα_aeval hmonic).symm
  have hneg_aeval : Polynomial.aeval (-α) (minpoly ℚ α) = 0 := by
    rw [hmp]
    dsimp [p]
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, h2, neg_sq, hα2, sub_self]
  obtain ⟨σ, hσ⟩ :=
    minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic α) hneg_aeval
  refine ⟨inferInstance, α, hα2, hα_ne_neg, σ, hσ, fun h1 ↦ hα_ne_neg ?_⟩
  simpa [h1] using hσ

private theorem nonNormal_real_cubic_example :
    ∃ (α : ℝ) (L : IntermediateField ℚ ℝ),
      α ^ 3 = 2 ∧ L = IntermediateField.adjoin ℚ ({α} : Set ℝ) ∧ ¬ Normal ℚ L := by
  -- Step 1: Construct `α = 2^(1/3)` in `ℝ` and show `minpoly ℚ α = X ^ 3 - C 2`.
  let α : ℝ := (2 : ℝ) ^ ((3 : ℝ)⁻¹)
  have hα3 : α ^ 3 = 2 := by
    dsimp [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  let L : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({α} : Set ℝ)
  refine ⟨α, L, hα3, rfl, fun hN ↦ ?_⟩
  let p : ℚ[X] := X ^ 3 - C (2 : ℚ)
  have hmonic : p.Monic := by
    simpa [p] using Polynomial.monic_X_pow_sub_C (2 : ℚ) (by decide : 3 ≠ 0)
  have hα_aeval : Polynomial.aeval α p = 0 := by
    simp [p, hα3]
  have hirr3 : Irreducible p := irreducible_X_pow_sub_two (by decide) (by decide)
  have hmp_R : minpoly ℚ α = p :=
    (minpoly.eq_of_irreducible_of_monic hirr3 hα_aeval hmonic).symm
  have hαL : α ∈ L := IntermediateField.subset_adjoin ℚ {α} (Set.mem_singleton α)
  have hmp_L : minpoly ℚ (⟨α, hαL⟩ : L) = p := by
    rw [← minpoly.algebraMap_eq (algebraMap L ℝ).injective ⟨α, hαL⟩]
    exact hmp_R
  -- Step 2: If `L / ℚ` were normal, `X ^ 3 - 2` would split over `L` and hence over `ℝ` as
  -- `(X - C α) ^ 3`, since `α` is the unique real cube root of `2`.
  have hsplits_L : (p.map (algebraMap ℚ L)).Splits := by
    rw [← hmp_L]
    exact hN.splits ⟨α, hαL⟩
  have hsplits_R : (X ^ 3 - C (2 : ℝ) : ℝ[X]).Splits := by
    have hmap := hsplits_L.map (algebraMap L ℝ)
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℚ L ℝ] at hmap
    simpa [p] using hmap
  let q : ℝ[X] := X ^ 3 - C (2 : ℝ)
  have hq_monic : q.Monic := by
    simpa [q] using Polynomial.monic_X_pow_sub_C (2 : ℝ) (by decide : 3 ≠ 0)
  have hq_deg : q.natDegree = 3 := by
    dsimp [q]
    compute_degree!
  have hcard : q.roots.card = 3 := by
    rw [← hsplits_R.natDegree_eq_card_roots, hq_deg]
  have hall : ∀ r ∈ q.roots, r = α := by
    intro r hr
    have heval : q.eval r = 0 := Polynomial.isRoot_of_mem_roots hr
    have hr3 : r ^ 3 = α ^ 3 := by
      have : r ^ 3 - 2 = 0 := by simpa [q] using heval
      linarith
    exact (Odd.strictMono_pow (by decide : Odd 3)).injective hr3
  have hroots_eq : q.roots = Multiset.replicate 3 α := by
    rw [← hcard]
    exact Multiset.eq_replicate_card.mpr hall
  have hq_eq : q = (X - C α) ^ 3 := by
    have hprod := hsplits_R.eq_prod_roots_of_monic hq_monic
    rw [hroots_eq, Multiset.map_replicate, Multiset.prod_replicate] at hprod
    exact hprod
  -- Step 3: Comparing the `X ^ 2` coefficient gives `0 = -3 * α`, contradicting `α ^ 3 = 2`.
  have hcoeff2 : q.coeff 2 = ((X - C α) ^ 3 : ℝ[X]).coeff 2 := congrArg (fun f ↦ f.coeff 2) hq_eq
  have hlhs : q.coeff 2 = 0 := by
    simp [q, Polynomial.coeff_X_pow]
  have hrhs : ((X - C α) ^ 3 : ℝ[X]).coeff 2 = -3 * α := by
    have hexp :
        (X - C α) ^ 3 =
          X ^ 3 - C (3 * α) * X ^ 2 + C (3 * α ^ 2) * X - C (α ^ 3) := by
      simp only [map_mul, map_ofNat, map_pow]
      ring
    rw [hexp]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  rw [hlhs, hrhs] at hcoeff2
  have hα0 : α = 0 := by linarith
  rw [hα0] at hα3
  norm_num at hα3

-- Sharpness benchmark: `AlgebraicClosure ℚ` contains a finite intermediate field `L'` that is
-- not normal over `ℚ`, fails embedding stability, and is strictly smaller than its normal
-- closure.
example :
    ∃ L' : IntermediateField ℚ (AlgebraicClosure ℚ),
      FiniteDimensional ℚ L' ∧
        ¬ Normal ℚ L' ∧
        (∃ σ : L' →ₐ[ℚ] AlgebraicClosure ℚ, σ.fieldRange ≠ L') ∧
        L' < IntermediateField.normalClosure ℚ L' (AlgebraicClosure ℚ) := by
  obtain ⟨α, L, hα3, hL, hnotN⟩ := nonNormal_real_cubic_example
  have hα_int : IsIntegral ℚ α := by
    refine ⟨X ^ 3 - C (2 : ℚ), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C (2 : ℚ) (by decide : 3 ≠ 0)
    · simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hα3]
  have hL_fin : FiniteDimensional ℚ L := by
    rw [hL]
    exact IntermediateField.adjoin.finiteDimensional hα_int
  have hL_alg : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.of_finite ℚ L
  let ι : L →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let L' : IntermediateField ℚ (AlgebraicClosure ℚ) := ι.fieldRange
  have hL'_fin : FiniteDimensional ℚ L' :=
    Module.Finite.equiv ι.equivFieldRange.toLinearEquiv
  have hnotN' : ¬ Normal ℚ L' := by
    intro hN'
    exact hnotN ((AlgEquiv.transfer_normal ι.equivFieldRange).mpr hN')
  have hnotStab : ∃ σ : L' →ₐ[ℚ] AlgebraicClosure ℚ, σ.fieldRange ≠ L' := by
    by_contra h
    push Not at h
    exact hnotN' (IntermediateField.normal_iff_forall_fieldRange_eq.mpr h)
  have hstrict : L' < IntermediateField.normalClosure ℚ L' (AlgebraicClosure ℚ) := by
    refine lt_of_le_of_ne (IntermediateField.le_normalClosure L') fun heq ↦ ?_
    exact hnotN' (IntermediateField.normal_iff_normalClosure_eq.mpr heq.symm)
  exact ⟨L', hL'_fin, hnotN', hnotStab, hstrict⟩

end QuadraticAndExamples

end PaperLib.FieldTheory.Normal
