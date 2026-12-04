/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Lie.Restricted

import Mathlib.Algebra.CharP.Lemmas
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis

/-!
# Extensions, Presentations, `p`-Nilpotence, and Base Change of Restricted Lie Algebras

Over a commutative ring `R` of prime characteristic `p`, we establish four foundational tools for
restricted (`p`-)Lie algebras and their restricted enveloping algebras `u_0(L)`:

1. **Jacobson's theorem** (`PaperLib.LieAlgebra.Restricted.ofBasis` and
   `PaperLib.LieAlgebra.Restricted.ext_of_basis`): a free `R`-Lie algebra with basis
   `b : Module.Basis ι R L` carries a unique restricted structure with prescribed basis `p`-powers
   `h : ι → L` whenever `ad R L (h i) = (ad R L (b i)) ^ p` for every `i`.
2. **Basis criteria and presentation of `u_0(L)`** (`PaperLib.LieHom.isRestricted_of_basis`,
   `PaperLib.LieHom.isRestrictedRep_of_basis`, and `PaperLib.ReducedEnvelopingAlgebra.liftOfBasis`):
   restricted Lie homomorphisms, restricted representations, and `R`-algebra maps out of `u_0(L)`
   are determined and governed on any `R`-basis by the bracket and `p`-power relations.
3. **`p`-nilpotence** (`PaperLib.LieAlgebra.IsPNilpotent` and
   `PaperLib.LieAlgebra.IsPNilpotent.of_graded_basis`): invariance under restricted Lie isomorphisms
   and a sufficient criterion for finite-dimensional restricted Lie algebras admitting a basis
   strictly descending under brackets and `p`-maps.
4. **Scalar extension** (`PaperLib.LieAlgebra.Restricted.baseChange`,
   `PaperLib.LieAlgebra.Restricted.baseChange_unique`, and
   `PaperLib.ReducedEnvelopingAlgebra.baseChangeAlgEquiv`): for a free restricted Lie algebra `M`
   over `R` and an `R`-algebra `A` of characteristic `p`, `A ⊗[R] M` admits a unique compatible
   restricted structure and `A ⊗[R] u_0(M) ≃ₐ[A] u_0(A ⊗[R] M)` as `A`-algebras.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.LieAlgebra.Restricted.ofBasis`: Jacobson's basis construction of a restricted
  structure on a free Lie algebra.
* `PaperLib.ReducedEnvelopingAlgebra.liftOfBasis`: `R`-algebra homomorphism out of `u_0(L)`
  determined on a basis.
* `PaperLib.LieAlgebra.IsPNilpotent`: `p`-nilpotence predicate for restricted Lie algebras.
* `PaperLib.LieAlgebra.Restricted.baseChange`: canonical restricted structure on `A ⊗[R] M`.
* `PaperLib.ReducedEnvelopingAlgebra.baseChangeAlgEquiv`: `A`-algebra isomorphism
  `A ⊗[R] u_0(M) ≃ₐ[A] u_0(A ⊗[R] M)`.

## Main results

* `PaperLib.LieAlgebra.Restricted.ofBasis_pMap_apply`,
  `PaperLib.LieAlgebra.Restricted.ext_of_basis`: evaluation and uniqueness in Jacobson's theorem.
* `PaperLib.LieHom.isRestricted_of_basis`, `PaperLib.LieHom.isRestrictedRep_of_basis`,
  `PaperLib.ReducedEnvelopingAlgebra.liftOfBasis_ι`,
  `PaperLib.ReducedEnvelopingAlgebra.algHom_ext_basis`: basis criteria and presentation of `u_0(L)`.
* `PaperLib.LieAlgebra.isPNilpotent_iff`,
  `PaperLib.LieAlgebra.IsPNilpotent.iff_of_isRestricted`,
  `PaperLib.LieAlgebra.IsPNilpotent.of_graded_basis`: `p`-nilpotence invariance and graded-basis
  criterion.
* `PaperLib.LieAlgebra.Restricted.baseChange_pMap_tmul`,
  `PaperLib.LieAlgebra.Restricted.baseChange_unique`: pure-tensor formula and uniqueness for scalar
  extension.

## References

* [H. Strade and R. Farnsteiner, *Modular Lie Algebras and Their Representations*][strade1988]
  (1988), Marcel Dekker, ISBN 0824775945, Zbl 0648.17003.
* [N. Jacobson, *Basic Algebra II*][jacobson1989] (1989), W. H. Freeman, ISBN 0716719339.
-/

public section

open scoped TensorProduct

universe u v w z

namespace PaperLib

open _root_.LieAlgebra
open _root_.LieHom
open _root_.ReducedEnvelopingAlgebra

namespace LieAlgebra

section Helpers

private theorem basis_sum_support_repr {R : Type u} {M : Type v} {ι : Type w}
    [Semiring R] [AddCommMonoid M] [Module R M] (b : Module.Basis ι R M) (x : M) :
    ∑ i ∈ (b.repr x).support, b.repr x i • b i = x := by
  simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr x

end Helpers

section JacobsonBasis

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem uea_ι_injective_of_basis {R : Type u} {L : Type v} {ι : Type w}
    [CommRing R] [LieRing L] [LieAlgebra R L] (b : Module.Basis ι R L) :
    Function.Injective
      (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L) := by
  classical
  let instOrd : LinearOrder ι :=
    @linearOrderOfSTO ι WellOrderingRel inferInstance (Classical.decRel _)
  let pbw := @Module.Basis.pbwBasis R L ι _ _ _ instOrd b
  have hsingle (i : ι) :
      pbw (Finsupp.single i 1) = UniversalEnvelopingAlgebra.ι R (b i) := by
    rw [@Module.Basis.pbwBasis_single R L ι _ _ _ instOrd b i 1, pow_one]
  have hinj : Function.Injective (fun i : ι ↦ Finsupp.single i (1 : ℕ)) :=
    Finsupp.single_left_injective one_ne_zero
  refine LinearMap.injective_of_linearIndependent
    (f := (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L).toLinearMap)
    b.span_eq ?_
  simpa only [Function.comp_def, LieHom.coe_toLinearMap, hsingle] using
    pbw.linearIndependent.comp _ hinj

private theorem ad_pow_prime_assoc (p : ℕ) (R : Type u) {A : Type v}
    [Fact p.Prime] [CommRing R] [CharP R p] [Ring A] [Algebra R A] (a : A) :
    ad R A (a ^ p) = (ad R A a) ^ p := by
  let rAssoc := Restricted.ofAssociativeRing p R A
  have hdef : @pMap p R A _ _ _ _ _ rAssoc a = a ^ p :=
    pMap_ofAssociativeRing_apply p R a
  rw [← hdef]
  exact @ad_pMap p R A _ _ _ _ _ rAssoc a

variable (p : ℕ) (R : Type u) {L : Type v} {ι : Type w}
  [Fact p.Prime] [CommRing R] [CharP R p] [LieRing L] [LieAlgebra R L]

private theorem exists_basisPShiftLift
    (b : Module.Basis ι R L) (h : ι → L) (x : L) :
    ∃ y : L, UniversalEnvelopingAlgebra.ι R y =
      UniversalEnvelopingAlgebra.ι R x ^ p -
        ∑ i ∈ (b.repr x).support, (b.repr x i ^ p) •
          (UniversalEnvelopingAlgebra.ι R (b i) ^ p - UniversalEnvelopingAlgebra.ι R (h i)) := by
  let ιU := (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L)
  let z (i : ι) : UniversalEnvelopingAlgebra R L := ιU (b i) ^ p - ιU (h i)
  have hsum : ∀ (s : Finset ι) (c : ι → R),
      ∃ y : L, ιU y = ιU (∑ i ∈ s, c i • b i) ^ p - ∑ i ∈ s, (c i ^ p) • z i := by
    classical
    intro s c
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ?_⟩
      simp [zero_pow (Fact.out : p.Prime).ne_zero]
    | @insert i s his ih =>
      obtain ⟨y₀, hy₀⟩ := ih
      set u : L := c i • b i
      set v : L := ∑ j ∈ s, c j • b j
      refine ⟨(c i ^ p) • h i + y₀ +
        ∑ k ∈ Finset.Icc 1 (p - 1), jacobsonPoly p R u v k, ?_⟩
      have hu_pow : ιU u ^ p - (c i ^ p) • z i = (c i ^ p) • ιU (h i) := by
        simp only [u, z, map_smul, smul_pow, smul_sub, sub_sub_cancel]
      have hjac : ∑ k ∈ Finset.Icc 1 (p - 1), ιU (jacobsonPoly p R u v k) =
          ∑ k ∈ Finset.Icc 1 (p - 1), jacobsonPoly p R (ιU u) (ιU v) k :=
        Finset.sum_congr rfl fun k _ ↦ map_jacobsonPoly p R ιU u v k
      rw [Finset.sum_insert his, Finset.sum_insert his]
      change ιU (c i ^ p • h i + y₀ + ∑ k ∈ Finset.Icc 1 (p - 1), jacobsonPoly p R u v k) =
        ιU (u + v) ^ p - (c i ^ p • z i + ∑ j ∈ s, c j ^ p • z j)
      rw [map_add ιU u v, add_pow_prime_eq_add_sum_jacobsonPoly p R (ιU u) (ιU v),
        map_add, map_add, map_smul, map_sum, hy₀, hjac, ← hu_pow]
      abel
  have hmain := hsum (b.repr x).support (fun i ↦ b.repr x i)
  rw [basis_sum_support_repr] at hmain
  exact hmain

private noncomputable def basisPShiftLift
    (b : Module.Basis ι R L) (h : ι → L) (x : L) : L :=
  Classical.choose (exists_basisPShiftLift p R b h x)

private theorem ι_basisPShiftLift
    (b : Module.Basis ι R L) (h : ι → L) (x : L) :
    UniversalEnvelopingAlgebra.ι R (basisPShiftLift p R b h x) =
      UniversalEnvelopingAlgebra.ι R x ^ p -
        ∑ i ∈ (b.repr x).support, (b.repr x i ^ p) •
          (UniversalEnvelopingAlgebra.ι R (b i) ^ p - UniversalEnvelopingAlgebra.ι R (h i)) :=
  Classical.choose_spec (exists_basisPShiftLift p R b h x)

/-- **Jacobson's theorem**: a free `R`-Lie algebra with basis `b : Module.Basis ι R L` carries a
restricted Lie algebra structure with `pMap (b i) = h i` whenever `ad (h i) = (ad (b i)) ^ p`. -/
@[instance_reducible]
noncomputable def Restricted.ofBasis
    (b : Module.Basis ι R L) (h : ι → L)
    (had : ∀ i : ι, ad R L (h i) = (ad R L (b i)) ^ p) :
    Restricted p R L where
  pMap := basisPShiftLift p R b h
  pMap_smul c x := by
    apply uea_ι_injective_of_basis b
    have hcx := ι_basisPShiftLift p R b h (c • x)
    have hx := ι_basisPShiftLift p R b h x
    change UniversalEnvelopingAlgebra.ι R (basisPShiftLift p R b h (c • x)) =
      UniversalEnvelopingAlgebra.ι R ((c ^ p) • basisPShiftLift p R b h x)
    simp only [hcx, map_smul, hx, smul_pow, smul_sub, Finset.smul_sum]
    congr 1
    have hsub : (c • b.repr x).support ⊆ (b.repr x).support := by
      intro i hi
      rw [Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul] at hi
      exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hi)
    have hsum_eq :
        ∑ i ∈ (c • b.repr x).support,
          ((c • b.repr x) i ^ p • UniversalEnvelopingAlgebra.ι R (b i) ^ p -
            (c • b.repr x) i ^ p • UniversalEnvelopingAlgebra.ι R (h i)) =
        ∑ i ∈ (b.repr x).support,
          ((c • b.repr x) i ^ p • UniversalEnvelopingAlgebra.ι R (b i) ^ p -
            (c • b.repr x) i ^ p • UniversalEnvelopingAlgebra.ι R (h i)) := by
      refine Finset.sum_subset hsub fun i _ hnot ↦ ?_
      rw [Finsupp.mem_support_iff, not_not] at hnot
      rw [hnot, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul, zero_smul, sub_self]
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.smul_apply, smul_eq_mul, mul_pow, mul_smul, mul_smul]
  ad_pMap x := by
    ext y
    apply uea_ι_injective_of_basis b
    let ιU := (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L)
    have hx := ι_basisPShiftLift p R b h x
    change ιU ⁅basisPShiftLift p R b h x, y⁆ = ιU (((ad R L x) ^ p) y)
    rw [LieHom.map_lie]
    change ⁅UniversalEnvelopingAlgebra.ι R (basisPShiftLift p R b h x), ιU y⁆ = _
    rw [hx, sub_lie, ← TauCeti.UniversalEnvelopingAlgebra.ad_ι_pow_apply_ι x y p]
    have hpow_eq : ⁅ιU x ^ p, ιU y⁆ =
        ((ad R (UniversalEnvelopingAlgebra R L) (ιU x)) ^ p) (ιU y) := by
      rw [← ad_apply R, ad_pow_prime_assoc p R]
    rw [hpow_eq, sub_eq_self, sum_lie]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [smul_lie, sub_lie, ← ad_apply R, ad_pow_prime_assoc p R,
      TauCeti.UniversalEnvelopingAlgebra.ad_ι_pow_apply_ι (b i) y p,
      ← had i, ad_apply, LieHom.map_lie, sub_self, smul_zero]
  pMap_add x y := by
    classical
    apply uea_ι_injective_of_basis b
    let z (i : ι) :=
      UniversalEnvelopingAlgebra.ι R (b i) ^ p - UniversalEnvelopingAlgebra.ι R (h i)
    have hxy := ι_basisPShiftLift p R b h (x + y)
    have hx := ι_basisPShiftLift p R b h x
    have hy := ι_basisPShiftLift p R b h y
    change UniversalEnvelopingAlgebra.ι R (basisPShiftLift p R b h (x + y)) =
      UniversalEnvelopingAlgebra.ι R (basisPShiftLift p R b h x +
        basisPShiftLift p R b h y +
        ∑ k ∈ Finset.Icc 1 (p - 1), jacobsonPoly p R x y k)
    simp only [hxy, map_add, add_pow_prime_eq_add_sum_jacobsonPoly p R, hx, hy, map_sum]
    have hjac : ∑ k ∈ Finset.Icc 1 (p - 1),
          UniversalEnvelopingAlgebra.ι R (jacobsonPoly p R x y k) =
        ∑ k ∈ Finset.Icc 1 (p - 1),
          jacobsonPoly p R
            (UniversalEnvelopingAlgebra.ι R x) (UniversalEnvelopingAlgebra.ι R y) k :=
      Finset.sum_congr rfl fun k _ ↦
        map_jacobsonPoly p R (UniversalEnvelopingAlgebra.ι R) x y k
    rw [hjac]
    set s : Finset ι := (b.repr x).support ∪ (b.repr y).support
    have hs_xy : ∑ i ∈ (b.repr (x + y)).support, (b.repr (x + y) i ^ p) • z i =
        ∑ i ∈ s, (b.repr (x + y) i ^ p) • z i := by
      refine Finset.sum_subset (fun i hi ↦ ?_) (fun i _ hnot ↦ ?_)
      · rw [Finsupp.mem_support_iff, map_add, Finsupp.add_apply] at hi
        by_cases hx0 : b.repr x i = 0
        · refine Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr fun hy0 ↦ ?_)
          simp [hx0, hy0] at hi
        · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hx0)
      · rw [Finsupp.mem_support_iff, not_not] at hnot
        rw [hnot, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul]
    have hs_x : ∑ i ∈ (b.repr x).support, (b.repr x i ^ p) • z i =
        ∑ i ∈ s, (b.repr x i ^ p) • z i := by
      refine Finset.sum_subset Finset.subset_union_left (fun i _ hnot ↦ ?_)
      rw [Finsupp.mem_support_iff, not_not] at hnot
      rw [hnot, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul]
    have hs_y : ∑ i ∈ (b.repr y).support, (b.repr y i ^ p) • z i =
        ∑ i ∈ s, (b.repr y i ^ p) • z i := by
      refine Finset.sum_subset Finset.subset_union_right (fun i _ hnot ↦ ?_)
      rw [Finsupp.mem_support_iff, not_not] at hnot
      rw [hnot, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul]
    have hsum_add : ∑ i ∈ s, (b.repr (x + y) i ^ p) • z i =
        (∑ i ∈ s, (b.repr x i ^ p) • z i) + ∑ i ∈ s, (b.repr y i ^ p) • z i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_add, Finsupp.add_apply, add_pow_char (b.repr x i) (b.repr y i), add_smul]
    rw [← map_add (b.repr) x y, hs_xy, hs_x, hs_y, hsum_add]
    abel

/-- Evaluating `Restricted.ofBasis` on a basis element `b i` returns `h i`. -/
@[simp]
theorem Restricted.ofBasis_pMap_apply
    (b : Module.Basis ι R L) (h : ι → L)
    (had : ∀ i : ι, ad R L (h i) = (ad R L (b i)) ^ p) (i : ι) :
    @pMap p R L _ _ _ _ _ (Restricted.ofBasis p R b h had) (b i) = h i := by
  have h10 : (1 : R) ≠ 0 := fun h0 ↦
    Nat.not_dvd_of_pos_of_lt Nat.one_pos (Fact.out : p.Prime).one_lt
      ((CharP.cast_eq_zero_iff R p 1).mp (by simpa using h0))
  apply uea_ι_injective_of_basis b
  rw [pMap_def]
  change UniversalEnvelopingAlgebra.ι R (basisPShiftLift p R b h (b i)) = _
  have hsupp : (Finsupp.single i (1 : R)).support = {i} := by
    ext j
    simp only [Finsupp.mem_support_iff, Finset.mem_singleton, ne_eq]
    by_cases hij : j = i
    · subst hij; simp [h10]
    · simp [hij, Finsupp.single_eq_of_ne]
  rw [ι_basisPShiftLift, b.repr_self, hsupp, Finset.sum_singleton, Finsupp.single_eq_same,
    one_pow, one_smul, sub_sub_cancel]

/-- **Uniqueness in Jacobson's theorem**: two restricted structures on `L` that agree on an
`R`-basis `b` are equal. -/
theorem Restricted.ext_of_basis
    (b : Module.Basis ι R L) {r₁ r₂ : _root_.LieAlgebra.Restricted p R L}
    (h : ∀ i : ι, @pMap p R L _ _ _ _ _ r₁ (b i) = @pMap p R L _ _ _ _ _ r₂ (b i)) :
    r₁ = r₂ := by
  have hsum : ∀ (s : Finset ι) (c : ι → R),
      @pMap p R L _ _ _ _ _ r₁ (∑ i ∈ s, c i • b i) =
        @pMap p R L _ _ _ _ _ r₂ (∑ i ∈ s, c i • b i) := by
    classical
    intro s c
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have hz₁ : @pMap p R L _ _ _ _ _ r₁ 0 = 0 := by
        simp
      have hz₂ : @pMap p R L _ _ _ _ _ r₂ 0 = 0 := by
        simp
      exact hz₁.trans hz₂.symm
    | @insert i s his ih =>
      simp only [Finset.sum_insert his]
      rw [@pMap_add p R L _ _ _ _ _ r₁, @pMap_add p R L _ _ _ _ _ r₂,
        @pMap_smul p R L _ _ _ _ _ r₁, @pMap_smul p R L _ _ _ _ _ r₂, h i, ih]
  cases r₁ with
  | mk p₁ s₁ a₁ j₁ =>
    cases r₂ with
    | mk p₂ s₂ a₂ j₂ =>
      congr
      ext x
      rw [← basis_sum_support_repr b x]
      have hres := hsum (b.repr x).support (fun i ↦ b.repr x i)
      simp only [pMap_def] at hres
      exact hres

end JacobsonBasis

end LieAlgebra

section BasisMorphisms

attribute [local instance 100] LieRing.ofAssociativeRing

variable (p : ℕ) {R : Type u} {L : Type v} {L' : Type w} {ι : Type z}
  [Fact p.Prime] [CommRing R] [CharP R p]
  [LieRing L] [LieAlgebra R L] [_root_.LieAlgebra.Restricted p R L]
  [LieRing L'] [LieAlgebra R L'] [_root_.LieAlgebra.Restricted p R L']

namespace LieHom

/-- A Lie homomorphism out of a free restricted Lie algebra is restricted if it commutes with
`pMap` on every basis vector. -/
theorem isRestricted_of_basis
    (b : Module.Basis ι R L) (f : L →ₗ⁅R⁆ L')
    (h : ∀ i : ι, f (pMap p R (b i)) = pMap p R (f (b i))) :
    f.IsRestricted p := by
  have hsum : ∀ (s : Finset ι) (c : ι → R),
      f (pMap p R (∑ i ∈ s, c i • b i)) =
        pMap p R (f (∑ i ∈ s, c i • b i)) := by
    classical
    intro s c
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      simp only [Finset.sum_insert his, pMap_add, map_add, pMap_smul,
        map_smul, h i, ih, map_sum, map_jacobsonPoly]
  rw [_root_.LieHom.isRestricted_iff]
  intro x
  rw [← LieAlgebra.basis_sum_support_repr b x]
  exact hsum (b.repr x).support (fun i ↦ b.repr x i)

/-- A Lie homomorphism `ρ : L →ₗ⁅R⁆ A` into an associative `R`-algebra is a restricted
representation if `ρ (b i) ^ p = ρ (pMap (b i))` for every basis vector `b i`. -/
theorem isRestrictedRep_of_basis
    {A : Type*} [Ring A] [Algebra R A]
    (b : Module.Basis ι R L) (ρ : L →ₗ⁅R⁆ A)
    (h : ∀ i : ι, ρ (b i) ^ p = ρ (pMap p R (b i))) :
    ρ.IsRestrictedRep p := by
  have hsum : ∀ (s : Finset ι) (c : ι → R),
      ρ (∑ i ∈ s, c i • b i) ^ p = ρ (pMap p R (∑ i ∈ s, c i • b i)) := by
    classical
    intro s c
    induction s using Finset.induction_on with
    | empty => simp [zero_pow (Fact.out : p.Prime).ne_zero]
    | @insert i s his ih =>
      rw [Finset.sum_insert his, map_add, add_pow_prime_eq_add_sum_jacobsonPoly p R,
        map_smul, smul_pow, h i, ih, pMap_add, pMap_smul]
      simp only [map_add, map_smul, map_sum, map_jacobsonPoly]
  rw [_root_.LieHom.isRestrictedRep_iff]
  intro x
  rw [← LieAlgebra.basis_sum_support_repr b x]
  exact hsum (b.repr x).support (fun i ↦ b.repr x i)

end LieHom

namespace ReducedEnvelopingAlgebra

/-- **Basis presentation of `u_0(L)`**: if elements `f : ι → A` of an associative `R`-algebra `A`
satisfy the bracket and `p`-power relations of an `R`-basis `b` of `L`, there is a unique
`R`-algebra homomorphism `u_0(L) →ₐ[R] A` sending `ι (b i)` to `f i`. -/
noncomputable def liftOfBasis
    {A : Type*} [Ring A] [Algebra R A]
    (b : Module.Basis ι R L) (f : ι → A)
    (hlie : ∀ i j : ι, f i * f j - f j * f i = (b.constr R f) ⁅b i, b j⁆)
    (hpow : ∀ i : ι, f i ^ p = (b.constr R f) (pMap p R (b i))) :
    _root_.ReducedEnvelopingAlgebra p R L 0 →ₐ[R] A := by
  let g : L →ₗ[R] A := b.constr R f
  have hmap_lie : ∀ x y : L, g ⁅x, y⁆ = ⁅g x, g y⁆ := by
    intro x y
    rw [← LieAlgebra.basis_sum_support_repr b x, ← LieAlgebra.basis_sum_support_repr b y]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    change g ⁅b j, b i⁆ = g (b j) * g (b i) - g (b i) * g (b j)
    simp only [g, Module.Basis.constr_basis]
    exact (hlie j i).symm
  let ρ : L →ₗ⁅R⁆ A :=
    { toLinearMap := g
      map_lie' := fun {x y} ↦ hmap_lie x y }
  have hρ : ρ.IsRestrictedRep p := by
    refine LieHom.isRestrictedRep_of_basis p b ρ fun i ↦ ?_
    change g (b i) ^ p = g (pMap p R (b i))
    simp only [g, Module.Basis.constr_basis]
    exact hpow i
  exact _root_.ReducedEnvelopingAlgebra.lift ρ ((_root_.LieHom.isChiReduced_zero_iff p).mpr hρ)

/-- Evaluating `PaperLib.ReducedEnvelopingAlgebra.liftOfBasis` on `ι (b i)` returns `f i`. -/
@[simp]
theorem liftOfBasis_ι
    {A : Type*} [Ring A] [Algebra R A]
    (b : Module.Basis ι R L) (f : ι → A)
    (hlie : ∀ i j : ι, f i * f j - f j * f i = (b.constr R f) ⁅b i, b j⁆)
    (hpow : ∀ i : ι, f i ^ p = (b.constr R f) (pMap p R (b i))) (i : ι) :
    liftOfBasis p b f hlie hpow
      (_root_.ReducedEnvelopingAlgebra.ι p R L 0 (b i)) = f i := by
  unfold liftOfBasis
  rw [_root_.ReducedEnvelopingAlgebra.lift_ι]
  exact Module.Basis.constr_basis b R f i

/-- Uniqueness of `PaperLib.ReducedEnvelopingAlgebra.liftOfBasis` from its values on
`ι (b i)`. -/
theorem algHom_ext_basis
    {A : Type*} [Ring A] [Algebra R A]
    (b : Module.Basis ι R L)
    {F G : _root_.ReducedEnvelopingAlgebra p R L 0 →ₐ[R] A}
    (h : ∀ i : ι, F (_root_.ReducedEnvelopingAlgebra.ι p R L 0 (b i)) =
      G (_root_.ReducedEnvelopingAlgebra.ι p R L 0 (b i))) :
    F = G := by
  refine _root_.ReducedEnvelopingAlgebra.algHom_ext fun x ↦ ?_
  rw [← LieAlgebra.basis_sum_support_repr b x]
  simp only [map_sum, map_smul, h]

end ReducedEnvelopingAlgebra

end BasisMorphisms

namespace LieAlgebra

section PNilpotent

variable (p : ℕ) (R : Type u) (L : Type v) [Fact p.Prime] [CommRing R] [CharP R p]
  [LieRing L] [LieAlgebra R L] [_root_.LieAlgebra.Restricted p R L]

/-- A restricted Lie algebra `L` over `R` is **`p`-nilpotent** if for every `x ∈ L` there exists
`N : ℕ` such that the `N`-fold iterate `(pMap p R)^[N] x` vanishes. -/
def IsPNilpotent : Prop :=
  ∀ x : L, ∃ N : ℕ, ((pMap p R)^[N]) x = 0

/-- Explicit unfolding of `PaperLib.LieAlgebra.IsPNilpotent`. -/
theorem isPNilpotent_iff :
    IsPNilpotent p R L ↔ ∀ x : L, ∃ N : ℕ, ((pMap p R)^[N]) x = 0 :=
  Iff.rfl

variable {p R L}

private theorem iterate_pMap_map_of_isRestricted
    {L' : Type w} [LieRing L'] [LieAlgebra R L'] [Restricted p R L']
    (f : L →ₗ⁅R⁆ L') (hf : f.IsRestricted p) :
    ∀ (N : ℕ) (x : L), f (((pMap p R)^[N]) x) = ((pMap p R)^[N]) (f x)
  | 0, _ => rfl
  | N + 1, x => by
    simp only [Function.iterate_succ_apply']
    rw [hf.map_pMap p ((pMap p R)^[N] x), iterate_pMap_map_of_isRestricted f hf N x]

/-- `p`-nilpotence is invariant under restricted Lie algebra isomorphisms. -/
theorem IsPNilpotent.iff_of_isRestricted
    {L' : Type w} [LieRing L'] [LieAlgebra R L'] [Restricted p R L']
    (e : L ≃ₗ⁅R⁆ L') (he : (e : L →ₗ⁅R⁆ L').IsRestricted p) :
    IsPNilpotent p R L ↔ IsPNilpotent p R L' := by
  constructor
  · intro hL y
    obtain ⟨N, hN⟩ := hL (e.symm y)
    refine ⟨N, ?_⟩
    have h1 := iterate_pMap_map_of_isRestricted (e : L →ₗ⁅R⁆ L') he N (e.symm y)
    change e (((pMap p R)^[N]) (e.symm y)) = ((pMap p R)^[N]) (e (e.symm y)) at h1
    rw [hN, map_zero, e.apply_symm_apply] at h1
    exact h1.symm
  · intro hL' x
    obtain ⟨N, hN⟩ := hL' (e x)
    refine ⟨N, ?_⟩
    have h1 := iterate_pMap_map_of_isRestricted (e : L →ₗ⁅R⁆ L') he N x
    change e (((pMap p R)^[N]) x) = ((pMap p R)^[N]) (e x) at h1
    rw [hN] at h1
    exact e.injective (h1.trans (map_zero _).symm)

private theorem jacobsonAdIter_mem_span_lt
    {n : ℕ} (b : Module.Basis (Fin n) R L)
    (hlie : ∀ i j : Fin n, ⁅b i, b j⁆ ∈ Submodule.span R (b '' {k : Fin n | k < min i j}))
    {m : ℕ} {x y : L}
    (hx : x ∈ Submodule.span R (b '' {i : Fin n | (i : ℕ) < m + 1}))
    (hy : y ∈ Submodule.span R (b '' {i : Fin n | (i : ℕ) < m + 1})) :
    ∀ (r s : ℕ), 1 ≤ r →
      jacobsonAdIter x y r s ∈ Submodule.span R (b '' {i : Fin n | (i : ℕ) < m}) := by
  let I (t : ℕ) : Submodule R L := Submodule.span R (b '' {i : Fin n | (i : ℕ) < t})
  have hbr : ∀ u v : L, u ∈ I (m + 1) → v ∈ I (m + 1) → ⁅u, v⁆ ∈ I m := by
    intro u v hu hv
    induction hu using Submodule.span_induction with
    | mem _ hiu =>
      rcases hiu with ⟨i, hi, rfl⟩
      change (i : ℕ) < m + 1 at hi
      induction hv using Submodule.span_induction with
      | mem _ hjv =>
        rcases hjv with ⟨j, hj, rfl⟩
        change (j : ℕ) < m + 1 at hj
        refine Submodule.span_mono (fun z hz ↦ ?_) (hlie i j)
        rcases hz with ⟨k, hk, rfl⟩
        change k < min i j at hk
        rw [Fin.lt_def, Fin.val_min] at hk
        refine ⟨k, ?_, rfl⟩
        change (k : ℕ) < m
        omega
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [lie_add]; exact (I m).add_mem h1 h2
      | smul c _ _ h1 => rw [lie_smul]; exact (I m).smul_mem c h1
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [add_lie]; exact (I m).add_mem h1 h2
    | smul c _ _ h1 => rw [smul_lie]; exact (I m).smul_mem c h1
  have hmono : I m ≤ I (m + 1) :=
    Submodule.span_mono (Set.image_mono fun _ hi ↦ Nat.lt_succ_of_lt hi)
  intro r
  induction r with
  | zero => intro _ hr; omega
  | succ r ih =>
    intro s _
    rw [jacobsonAdIter_succ, jacobsonAdStep_def]
    cases r with
    | zero =>
      refine (I m).add_mem ?_ ?_
      · split_ifs
        · rcases s - 1 with _ | k
          · rw [jacobsonAdIter_zero_zero]; exact hbr x x hx hx
          · simp
        · exact zero_mem _
      · split_ifs
        · rcases s with _ | k
          · rw [jacobsonAdIter_zero_zero]; exact hbr y x hy hx
          · simp
        · exact zero_mem _
    | succ r =>
      have h1 : jacobsonAdIter x y (r + 1) (s - 1) ∈ I (m + 1) :=
        hmono (ih (s - 1) (Nat.succ_pos r))
      have h2 : jacobsonAdIter x y (r + 1) s ∈ I (m + 1) :=
        hmono (ih s (Nat.succ_pos r))
      refine (I m).add_mem ?_ ?_
      · split_ifs
        · exact hbr x _ hx h1
        · exact zero_mem _
      · split_ifs
        · exact hbr y _ hy h2
        · exact zero_mem _

/-- **Triangular `p`-nilpotence criterion**: if `L` has an ordered finite basis `b : Fin n → L`
such that `pMap (b j)` lies in the span of `b '' {i | i < j}` and `⁅b i, b j⁆` lies in the span of
`b '' {k | k < min i j}`, then `L` is `p`-nilpotent. -/
theorem IsPNilpotent.of_graded_basis
    {n : ℕ} (b : Module.Basis (Fin n) R L)
    (hp : ∀ j : Fin n, pMap p R (b j) ∈ Submodule.span R (b '' {i : Fin n | i < j}))
    (hlie : ∀ i j : Fin n, ⁅b i, b j⁆ ∈ Submodule.span R (b '' {k : Fin n | k < min i j})) :
    IsPNilpotent p R L := by
  let I (t : ℕ) : Submodule R L := Submodule.span R (b '' {i : Fin n | (i : ℕ) < t})
  have hstep : ∀ (m : ℕ) {x : L}, x ∈ I (m + 1) → pMap p R x ∈ I m := by
    intro m x hx
    induction hx using Submodule.span_induction with
    | mem _ hix =>
      rcases hix with ⟨j, hj, rfl⟩
      change (j : ℕ) < m + 1 at hj
      refine Submodule.span_mono (fun z hz ↦ ?_) (hp j)
      rcases hz with ⟨i, hi, rfl⟩
      change i < j at hi
      rw [Fin.lt_def] at hi
      refine ⟨i, ?_, rfl⟩
      change (i : ℕ) < m
      omega
    | zero => rw [pMap_zero]; exact zero_mem _
    | add u v hu hv ihu ihv =>
      rw [pMap_add]
      refine (I m).add_mem ((I m).add_mem ihu ihv) ((I m).sum_mem fun k hk ↦ ?_)
      rw [Finset.mem_Icc] at hk
      rw [jacobsonPoly_def, jacobsonAdCoeff_def]
      simp only [hk, and_self, ↓reduceIte]
      refine (I m).smul_mem _ ?_
      exact jacobsonAdIter_mem_span_lt b hlie hu hv (p - 1) (k - 1)
        (by have := (Fact.out : p.Prime).two_le; omega)
    | smul c u _ ihu =>
      rw [pMap_smul]
      exact (I m).smul_mem _ ihu
  have hiter : ∀ (m : ℕ) {x : L}, x ∈ I m → ((pMap p R)^[m]) x = 0 := by
    intro m
    induction m with
    | zero =>
      intro x hx
      have h0 : I 0 = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro y hy
        induction hy using Submodule.span_induction with
        | mem _ hiz =>
          rcases hiz with ⟨i, hi, rfl⟩
          change (i : ℕ) < 0 at hi
          omega
        | zero => rfl
        | add _ _ _ _ h1 h2 => simp [h1, h2]
        | smul _ _ _ h1 => simp [h1]
      rw [h0, Submodule.mem_bot] at hx
      exact hx
    | succ m ih =>
      intro x hx
      rw [Function.iterate_succ_apply]
      exact ih (hstep m hx)
  intro x
  refine ⟨n, hiter n ?_⟩
  have htop : I n = ⊤ := by
    rw [eq_top_iff, ← b.span_eq]
    refine Submodule.span_mono fun z hz ↦ ?_
    rcases hz with ⟨i, rfl⟩
    exact ⟨i, i.isLt, rfl⟩
  rw [htop]
  trivial

end PNilpotent

end LieAlgebra

section BaseChange

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem ad_tmul_one_pow {R : Type u} {A : Type w} {M : Type v}
    [CommRing R] [CommRing A] [Algebra R A] [LieRing M] [LieAlgebra R M] (x : M) :
    ∀ (r : ℕ) (a : A) (m : M),
      ((ad A (A ⊗[R] M) ((1 : A) ⊗ₜ[R] x)) ^ r) (a ⊗ₜ[R] m) =
        a ⊗ₜ[R] (((ad R M x) ^ r) m)
  | 0, _, _ => rfl
  | r + 1, a, m => by
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
    simp only [ad_tmul_one_pow x r a m, ad_apply,
      _root_.LieAlgebra.ExtendScalars.bracket_tmul, one_mul]

variable (p : ℕ) (R : Type u) (A : Type w) (M : Type v) {ι : Type z}
  [Fact p.Prime] [CommRing R] [CharP R p] [CommRing A] [Algebra R A] [CharP A p]
  [LieRing M] [LieAlgebra R M] [_root_.LieAlgebra.Restricted p R M]

namespace LieAlgebra

/-- Canonical restricted Lie algebra structure on the scalar extension `A ⊗[R] M` induced by an
`R`-basis `b` of `M`. -/
@[instance_reducible]
noncomputable def Restricted.baseChange (b : Module.Basis ι R M) :
    _root_.LieAlgebra.Restricted p A (A ⊗[R] M) :=
  Restricted.ofBasis p A (b.baseChange A)
    (fun i ↦ (1 : A) ⊗ₜ[R] pMap p R (b i))
    (fun i ↦ by
      apply LinearMap.ext
      intro z
      refine TensorProduct.inductionOn z (fun a m ↦ ?_) (fun z₁ z₂ hz₁ hz₂ ↦ ?_)
      · rw [Module.Basis.baseChange_apply A b i, ad_tmul_one_pow (b i) p a m, ad_apply A,
          _root_.LieAlgebra.ExtendScalars.bracket_tmul, one_mul, ← ad_apply R, ad_pMap p R (b i)]
      · rw [map_add, map_add, hz₁, hz₂])

/-- On pure tensors `a ⊗ₜ m`, the extended `p`-map acts via `(a ⊗ₜ m)^[p] = a^p ⊗ₜ m^[p]`. -/
@[simp]
theorem Restricted.baseChange_pMap_tmul
    (b : Module.Basis ι R M) (a : A) (m : M) :
    @pMap p A (A ⊗[R] M) _ _ _ _ _ (Restricted.baseChange p R A M b) (a ⊗ₜ[R] m) =
      (a ^ p) ⊗ₜ[R] pMap p R m := by
  let rExt := Restricted.baseChange p R A M b
  let emb : M →ₗ⁅R⁆ A ⊗[R] M :=
    { toLinearMap := TensorProduct.mk R A M 1
      map_lie' := fun {x y} ↦ by
        change (1 : A) ⊗ₜ[R] ⁅x, y⁆ = ⁅(1 : A) ⊗ₜ[R] x, (1 : A) ⊗ₜ[R] y⁆
        simp only [_root_.LieAlgebra.ExtendScalars.bracket_tmul, one_mul] }
  have hone : ∀ (s : Finset ι) (c : ι → R),
      @pMap p A (A ⊗[R] M) _ _ _ _ _ rExt ((1 : A) ⊗ₜ[R] ∑ i ∈ s, c i • b i) =
        (1 : A) ⊗ₜ[R] pMap p R (∑ i ∈ s, c i • b i) := by
    classical
    intro s c
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, TensorProduct.tmul_zero]
      rw [@pMap_zero p A (A ⊗[R] M) _ _ _ _ _ rExt,
        pMap_zero p R, TensorProduct.tmul_zero]
    | @insert i s his ih =>
      have htmul_add : (1 : A) ⊗ₜ[R] (c i • b i + ∑ j ∈ s, c j • b j) =
          (algebraMap R A (c i)) • ((b.baseChange A) i) +
            (1 : A) ⊗ₜ[R] ∑ j ∈ s, c j • b j := by
        rw [TensorProduct.tmul_add, Module.Basis.baseChange_apply A b i,
          TensorProduct.tmul_smul, algebraMap_smul]
      have hbi : @pMap p A (A ⊗[R] M) _ _ _ _ _ rExt ((b.baseChange A) i) =
          (1 : A) ⊗ₜ[R] pMap p R (b i) :=
        Restricted.ofBasis_pMap_apply p A (b.baseChange A)
          (fun j ↦ (1 : A) ⊗ₜ[R] pMap p R (b j)) _ i
      have hterm1 : (algebraMap R A (c i) ^ p) • ((1 : A) ⊗ₜ[R] pMap p R (b i)) =
          (1 : A) ⊗ₜ[R] ((c i ^ p) • pMap p R (b i)) := by
        rw [← map_pow (algebraMap R A), TensorProduct.tmul_smul,
          ← algebraMap_smul A (c i ^ p) ((1 : A) ⊗ₜ[R] pMap p R (b i))]
      have htmul_jac : (1 : A) ⊗ₜ[R] ∑ k ∈ Finset.Icc 1 (p - 1),
            jacobsonPoly p R (c i • b i) (∑ j ∈ s, c j • b j) k =
          ∑ k ∈ Finset.Icc 1 (p - 1),
            (1 : A) ⊗ₜ[R] jacobsonPoly p R (c i • b i) (∑ j ∈ s, c j • b j) k :=
        TensorProduct.tmul_sum (1 : A) (Finset.Icc 1 (p - 1))
          (fun k ↦ jacobsonPoly p R (c i • b i) (∑ j ∈ s, c j • b j) k)
      rw [Finset.sum_insert his, htmul_add, @pMap_add p A (A ⊗[R] M) _ _ _ _ _ rExt,
        @pMap_smul p A (A ⊗[R] M) _ _ _ _ _ rExt, hbi, ih, hterm1, pMap_add, pMap_smul,
        TensorProduct.tmul_add, TensorProduct.tmul_add, htmul_jac]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmap := map_jacobsonPoly p R emb (c i • b i) (∑ j ∈ s, c j • b j) k
      have hci : emb (c i • b i) = algebraMap R A (c i) • (b.baseChange A) i := by
        change (1 : A) ⊗ₜ[R] (c i • b i) = algebraMap R A (c i) • (b.baseChange A) i
        rw [Module.Basis.baseChange_apply A b i, TensorProduct.tmul_smul, algebraMap_smul]
      rw [hci] at hmap
      have hjac_eq : jacobsonPoly p A
            (algebraMap R A (c i) • (b.baseChange A) i) ((1 : A) ⊗ₜ[R] ∑ j ∈ s, c j • b j) k =
          jacobsonPoly p R
            (algebraMap R A (c i) • (b.baseChange A) i) ((1 : A) ⊗ₜ[R] ∑ j ∈ s, c j • b j) k := by
        simp only [jacobsonPoly_def]
        split_ifs
        · rw [Nat.cast_smul_eq_nsmul A, Nat.cast_smul_eq_nsmul R]
        · rfl
      rw [hjac_eq]
      exact hmap.symm
  have h1m : @pMap p A (A ⊗[R] M) _ _ _ _ _ rExt ((1 : A) ⊗ₜ[R] m) =
      (1 : A) ⊗ₜ[R] pMap p R m := by
    rw [← basis_sum_support_repr b m]
    exact hone (b.repr m).support (fun i ↦ b.repr m i)
  calc
    @pMap p A (A ⊗[R] M) _ _ _ _ _ rExt (a ⊗ₜ[R] m)
      = @pMap p A (A ⊗[R] M) _ _ _ _ _ rExt (a • ((1 : A) ⊗ₜ[R] m)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    _ = (a ^ p) • @pMap p A (A ⊗[R] M) _ _ _ _ _ rExt ((1 : A) ⊗ₜ[R] m) :=
        @pMap_smul p A (A ⊗[R] M) _ _ _ _ _ rExt a _
    _ = (a ^ p) ⊗ₜ[R] pMap p R m := by
        rw [h1m, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- **Uniqueness of extended restricted structure**: any restricted Lie structure on `A ⊗[R] M`
satisfying `(1 ⊗ₜ m)^[p] = 1 ⊗ₜ m^[p]` for all `m : M` equals `Restricted.baseChange`. -/
theorem Restricted.baseChange_unique
    (b : Module.Basis ι R M) (r : _root_.LieAlgebra.Restricted p A (A ⊗[R] M))
    (hr : ∀ m : M,
      @pMap p A (A ⊗[R] M) _ _ _ _ _ r ((1 : A) ⊗ₜ[R] m) = (1 : A) ⊗ₜ[R] pMap p R m) :
    r = Restricted.baseChange p R A M b := by
  refine Restricted.ext_of_basis p A (b.baseChange A) fun i ↦ ?_
  rw [Module.Basis.baseChange_apply A b i, hr (b i), ← Module.Basis.baseChange_apply A b i]
  exact (Restricted.ofBasis_pMap_apply p A (b.baseChange A)
    (fun j ↦ (1 : A) ⊗ₜ[R] pMap p R (b j)) _ i).symm

end LieAlgebra

namespace ReducedEnvelopingAlgebra

/-- **Base change of restricted enveloping algebras**: for a finite free restricted Lie algebra
`M` over `R` and a commutative `R`-algebra `A` of characteristic `p`, the canonical `A`-algebra map
`A ⊗[R] u_0(M) →ₐ[A] u_0(A ⊗[R] M)` is an isomorphism of `A`-algebras. -/
noncomputable def baseChangeAlgEquiv
    {n : ℕ} (b : Module.Basis (Fin n) R M) :
    let _ := LieAlgebra.Restricted.baseChange p R A M b
    A ⊗[R] _root_.ReducedEnvelopingAlgebra p R M 0 ≃ₐ[A]
      _root_.ReducedEnvelopingAlgebra p A (A ⊗[R] M) 0 := by
  let rExt := LieAlgebra.Restricted.baseChange p R A M b
  let C := @_root_.ReducedEnvelopingAlgebra p A (A ⊗[R] M) _ _ _ _ _ rExt 0
  let instAlgRC : Algebra R C :=
    { algebraMap := (algebraMap A C).comp (algebraMap R A)
      smul := fun r c ↦ algebraMap R A r • c
      commutes' := fun r c ↦ Algebra.commutes (algebraMap R A r) c
      smul_def' := fun r c ↦ by
        change algebraMap R A r • c = algebraMap A C (algebraMap R A r) * c
        exact Algebra.smul_def (algebraMap R A r) c }
  have instTower : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq' rfl
  let ιExt : (A ⊗[R] M) →ₗ⁅A⁆ C :=
    @_root_.ReducedEnvelopingAlgebra.ι p A (A ⊗[R] M) _ _ _ _ _ rExt 0
  let ρ : M →ₗ⁅R⁆ C :=
    { toFun := fun m ↦ ιExt ((1 : A) ⊗ₜ[R] m)
      map_add' := fun x y ↦ by rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun r x ↦ by
        rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul A r ((1 : A) ⊗ₜ[R] x)]
        exact ιExt.map_smul (algebraMap R A r) ((1 : A) ⊗ₜ[R] x)
      map_lie' := fun {x y} ↦ by
        change ιExt ((1 : A) ⊗ₜ[R] ⁅x, y⁆) = ⁅ιExt ((1 : A) ⊗ₜ[R] x), ιExt ((1 : A) ⊗ₜ[R] y)⁆
        rw [← ιExt.map_lie]
        congr 1
        simp only [_root_.LieAlgebra.ExtendScalars.bracket_tmul, one_mul] }
  have hρ : ρ.IsRestrictedRep p := by
    rw [_root_.LieHom.isRestrictedRep_iff]
    intro m
    change ιExt ((1 : A) ⊗ₜ[R] m) ^ p = ιExt ((1 : A) ⊗ₜ[R] pMap p R m)
    rw [@_root_.ReducedEnvelopingAlgebra.ι_zero_pow p A (A ⊗[R] M) _ _ _ _ _ rExt]
    congr 1
    have htmul := LieAlgebra.Restricted.baseChange_pMap_tmul (p := p) (b := b) (a := (1 : A))
      (m := m)
    rw [one_pow] at htmul
    exact htmul
  let φM : _root_.ReducedEnvelopingAlgebra p R M 0 →ₐ[R] C :=
    _root_.ReducedEnvelopingAlgebra.lift ρ ((_root_.LieHom.isChiReduced_zero_iff p).mpr hρ)
  let φ : A ⊗[R] _root_.ReducedEnvelopingAlgebra p R M 0 →ₐ[A] C :=
    Algebra.TensorProduct.lift (Algebra.ofId A C) φM fun a y ↦
      (Algebra.commutes a (φM y) : Commute ((Algebra.ofId A C) a) (φM y))
  have hφ_tmul (a : A) (y : _root_.ReducedEnvelopingAlgebra p R M 0) :
      φ (a ⊗ₜ[R] y) = algebraMap A C a * φM y :=
    Algebra.TensorProduct.lift_tmul _ _ _ a y
  let B₁ : Module.Basis (Fin n → Fin p) A (A ⊗[R] _root_.ReducedEnvelopingAlgebra p R M 0) :=
    (_root_.ReducedEnvelopingAlgebra.pbwBasis p (0 : Module.Dual R M) b).baseChange A
  let B₂ : Module.Basis (Fin n → Fin p) A C :=
    @_root_.ReducedEnvelopingAlgebra.pbwBasis p A (A ⊗[R] M) _ _ _ _ _ rExt n
      (0 : Module.Dual A (A ⊗[R] M)) (b.baseChange A)
  have hbasis : ∀ c : Fin n → Fin p, φ (B₁ c) = B₂ c := by
    intro c
    dsimp only [B₁, B₂]
    rw [Module.Basis.baseChange_apply, hφ_tmul, map_one, one_mul,
      _root_.ReducedEnvelopingAlgebra.pbwBasis_apply,
      _root_.ReducedEnvelopingAlgebra.pbwBasis_apply,
      map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun k _ ↦ ?_
    simp only [Function.comp_def, map_pow, φM, _root_.ReducedEnvelopingAlgebra.lift_ι]
    rw [Module.Basis.baseChange_apply A b k]
    rfl
  have hlin : φ.toLinearMap = B₁.equiv B₂ (Equiv.refl _) := by
    apply B₁.ext
    intro c
    simpa [Module.Basis.equiv_apply] using hbasis c
  have hbij : Function.Bijective φ := by
    change Function.Bijective φ.toLinearMap
    rw [hlin]
    exact (B₁.equiv B₂ (Equiv.refl _)).bijective
  exact AlgEquiv.ofBijective φ hbij

end ReducedEnvelopingAlgebra

end BaseChange

end PaperLib
end
