/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm.CoprimeEulerMain

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Index.Exact
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Projection
import TauCeti.RepresentationTheory.Homological.ContCohomology.ContinuousMulEquiv
import TauCeti.RepresentationTheory.Invariants

/-!
# Real-Place Conjugation and Archimedean Orbit Decomposition on `Q₀`

This file develops real-place complex conjugation involutions and archimedean permutation-module
decompositions over open subgroups of `Q₀`:
1. The `ZMod p`-module structure on `q0RootsAddSubgroup p N` and finiteness of `Hⁿ(V, M)` in
   degrees `n ≤ 2` for finite `p`-torsion discrete `Q₀`-modules `M`.
2. Complex conjugation involutions `sepComplexConj` on `SeparableClosure ℚ` and `q0RealConj` inside
   `U.toSubgroup` attached to real places of `q0FixedField p N U`, together with conjugation
   invariance of fixed subspaces.
3. Order-two dual-line invariant dimension formulas, lifting of ramified infinite-place
   conjugations to `U.toSubgroup`, and the archimedean orbit decomposition
   `permK0_infinitePlace_decomp`.

## Main definitions

* `q0RootsZModModule`: canonical `ZMod p`-module structure on `q0RootsAddSubgroup p N`.
* `sepComplexConj`: complex conjugation in `AbsoluteGaloisGroup ℚ` induced by `ι : ℚˢ →+* ℂ`.
* `q0RealPlaceLift`, `q0RealConj`: chosen complex embedding and conjugation involution for a real
  place of `q0FixedField p N U`.
* `fixedSubspaceOfSMul`, `q0RealPlaceFixedSubspace`: fixed `ZMod p`-subspace under a group element
  or real-place complex conjugation.

## Main results

* `finite_q0Cohom_V`: finiteness of `Hⁿ(V, M)` (`n ≤ 2`) for finite `p`-torsion `Q₀`-modules.
* `finrank_fixedSubspaceOfSMul_eq_of_isConj`: conjugate elements have fixed subspaces of equal
  `ZMod p`-dimension.
* `finrank_invariants_dualLine_tprod_of_orderTwo`: invariant dimension formula for `(L^∨ ⊗ A)^S`
  when `|S| = 2` and `p ≠ 2`.
* `exists_q0RealConj_lift_of_comap`: lifting an infinite-place conjugation to `U` acting by `-1` on
  `q0RootsAddSubgroup p N` and conjugate to `q0RealConj`.
* `permK0_infinitePlace_decomp`: orbit decomposition of `permK0 k Gal(E/F) (InfinitePlace E)`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Chapter VIII, §7.
* J.-P. Serre, *Galois Cohomology*, Springer (1997), Chapter II.
-/

public section

noncomputable section

open CategoryTheory Function IntermediateField IsDedekindDomain Module MonoidalCategory
open IsDedekindDomain.HeightOneSpectrum NumberField TauCeti TauCeti.ClassFieldTheory
open TauCeti.ContCohomology TauCeti.ContinuousCohomology
open scoped MonoidAlgebra NumberField TensorProduct Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

/-! ### 1. Finite Root-of-Unity Module Structure and Cohomological Finiteness -/

section KummerBrauerCancellation

/-- Every element of `q0RootsAddSubgroup p N` is killed by `p`. -/
theorem q0Roots_nsmul_eq_zero (p N : ℕ) [hp : Fact p.Prime] (r : q0RootsAddSubgroup p N) :
    p • r = 0 := by
  have hcard : Nat.card (q0RootsAddSubgroup p N) = p := natCard_q0RootsAddSubgroup p N
  have _ : Finite (q0RootsAddSubgroup p N) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.out.ne_zero)
  have hdvd : addOrderOf r ∣ Nat.card (q0RootsAddSubgroup p N) := addOrderOf_dvd_natCard r
  rw [hcard] at hdvd
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd

/-- Canonical `ZMod p`-module structure on `q0RootsAddSubgroup p N`. -/
@[expose, instance_reducible]
def q0RootsZModModule (p N : ℕ) [Fact p.Prime] : Module (ZMod p) (q0RootsAddSubgroup p N) :=
  AddCommGroup.zmodModule (q0Roots_nsmul_eq_zero p N)

/-- Finiteness of `Hⁿ(V, M)` in degrees `n ≤ 2` for an open normal subgroup `V ◁ U ≤ Q₀` and a
finite `p`-torsion discrete `Q₀`-module `M`. -/
theorem finite_q0Cohom_V (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) (M : Type) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) M]
    [ContinuousSMul (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) M] [Finite M]
    (hpM : ∀ m : M, p • m = 0) (n : ℕ) (hn : n ≤ 2) :
    Finite (continuousCohomology n (ofDiscreteModule ℤ V.toSubgroup M)) := by
  let V' := openSubgroupMap U V.toOpenSubgroup
  have _ : CompactSpace V'.toSubgroup := compactSpace_openSubgroup V'
  have hP : IsAddPGroup p M := fun m ↦ ⟨1, by rw [pow_one]; exact hpM m⟩
  have _ := finite_continuousCohomology_q0_le_two p N hN V' M hP hn
  exact Finite.of_equiv _ (AddEquiv.ofBijective _
    (ContinuousCohomology.map_ofDiscreteModulePair_bijective_of_continuousMulEquiv
      (openSubgroupMapEquiv U V.toOpenSubgroup) (LinearEquiv.refl ℤ M) (fun v m ↦ by
        change (openSubgroupMapEquiv U V.toOpenSubgroup v).1 • m = v.1.1 • m
        rw [openSubgroupMapEquiv_apply_val]) n)).toEquiv

end KummerBrauerCancellation

/-! ### 2. Real-Place Conjugation, Archimedean Orbits, and Coprime Global Euler–Poincaré -/

section RealPlaceConjugation

private theorem exists_embedding_eq_star (ι : SeparableClosure ℚ →+* ℂ)
    (x : SeparableClosure ℚ) : ∃ y : SeparableClosure ℚ, ι y = star (ι x) := by
  have hint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  let P : Polynomial ℚ := minpoly ℚ x
  have hP0 : P ≠ 0 := minpoly.ne_zero hint
  have hsplit : (P.map (algebraMap ℚ (SeparableClosure ℚ))).Splits :=
    Normal.splits (inferInstance : Normal ℚ (SeparableClosure ℚ)) x
  let ιA : SeparableClosure ℚ →ₐ[ℚ] ℂ :=
    { ι with
      commutes' := fun q ↦ RingHom.congr_fun
        (Subsingleton.elim (ι.comp (algebraMap ℚ (SeparableClosure ℚ))) (algebraMap ℚ ℂ)) q }
  have hroot : Polynomial.aeval (star (ι x)) P = 0 := by
    have h1 : Polynomial.aeval (ι x) P = 0 := by
      change Polynomial.aeval (ιA x) P = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, _root_.map_zero]
    have h2 := congrArg (starRingEnd ℂ) h1
    rw [_root_.map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at h2
    have hstar : (starRingEnd ℂ).comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ :=
      Subsingleton.elim _ _
    rw [hstar] at h2
    rw [Polynomial.aeval_def]
    exact h2
  have hprod := hsplit.eq_prod_roots
  have hmap_prod : P.map (algebraMap ℚ ℂ) =
      Polynomial.C (ι (P.map (algebraMap ℚ (SeparableClosure ℚ))).leadingCoeff) *
        ((P.map (algebraMap ℚ (SeparableClosure ℚ))).roots.map
          fun r ↦ Polynomial.X - Polynomial.C (ι r)).prod := by
    have hmap : P.map (algebraMap ℚ ℂ) =
        (P.map (algebraMap ℚ (SeparableClosure ℚ))).map ι := by
      rw [Polynomial.map_map]
      congr 1
      exact Subsingleton.elim _ _
    rw [hmap]
    conv_lhs => rw [hprod]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod]
    congr 2
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun r _ ↦ ?_
    simp [Polynomial.map_sub]
  have heval0 : Polynomial.eval (star (ι x)) (P.map (algebraMap ℚ ℂ)) = 0 := by
    rwa [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
  rw [hmap_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at heval0
  have hlc : ι (P.map (algebraMap ℚ (SeparableClosure ℚ))).leadingCoeff ≠ 0 := by
    rw [map_ne_zero_iff ι ι.injective, Polynomial.leadingCoeff_ne_zero, Polynomial.map_ne_zero_iff
      (algebraMap ℚ (SeparableClosure ℚ)).injective]
    exact hP0
  have hprod0 : ((Multiset.map (fun r ↦ Polynomial.X - Polynomial.C (ι r))
      (P.map (algebraMap ℚ (SeparableClosure ℚ))).roots).map
      (Polynomial.eval (star (ι x)))).prod = 0 :=
    (mul_eq_zero.mp heval0).resolve_left hlc
  rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod0
  rcases hprod0 with ⟨q, hq, hq0⟩
  rw [Multiset.mem_map] at hq
  rcases hq with ⟨y, _, rfl⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
  exact ⟨y, hq0.symm⟩

/-- Complex conjugation automorphism of `SeparableClosure ℚ` induced by an embedding into `ℂ`. -/
def sepComplexConj (ι : SeparableClosure ℚ →+* ℂ) : TauCeti.AbsoluteGaloisGroup ℚ :=
  let f : SeparableClosure ℚ → SeparableClosure ℚ := fun x ↦ (exists_embedding_eq_star ι x).choose
  have hf : ∀ x, ι (f x) = star (ι x) := fun x ↦ (exists_embedding_eq_star ι x).choose_spec
  AlgEquiv.ofBijective
    ({ toFun := f
       map_one' := ι.injective (by rw [hf, _root_.map_one, star_one])
       map_mul' := fun a b ↦ ι.injective (by
         rw [hf, _root_.map_mul, _root_.map_mul, hf, hf, star_mul'])
       map_zero' := ι.injective (by rw [hf, _root_.map_zero, star_zero])
       map_add' := fun a b ↦ ι.injective (by
         rw [hf, _root_.map_add, _root_.map_add, hf, hf, star_add])
       commutes' := fun q ↦ ι.injective <| by
         rw [hf]
         have hstar : (starRingEnd ℂ) (ι (algebraMap ℚ (SeparableClosure ℚ) q)) =
             ι (algebraMap ℚ (SeparableClosure ℚ) q) := by
           have h1 : ι.comp (algebraMap ℚ (SeparableClosure ℚ)) = algebraMap ℚ ℂ :=
             Subsingleton.elim _ _
           have h2 : (starRingEnd ℂ).comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ :=
             Subsingleton.elim _ _
           calc (starRingEnd ℂ) (ι (algebraMap ℚ (SeparableClosure ℚ) q))
               = ((starRingEnd ℂ).comp (ι.comp (algebraMap ℚ (SeparableClosure ℚ)))) q := rfl
             _ = ((starRingEnd ℂ).comp (algebraMap ℚ ℂ)) q := by rw [h1]
             _ = algebraMap ℚ ℂ q := by rw [h2]
             _ = (ι.comp (algebraMap ℚ (SeparableClosure ℚ))) q := by rw [h1]
         exact hstar } : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ)
    ⟨fun a b hab ↦ ι.injective (star_injective <| by
        rw [← hf, ← hf]
        exact congrArg ι hab),
     fun y ↦ ⟨f y, ι.injective (by
       change ι (f (f y)) = ι y
       rw [hf, hf, star_star])⟩⟩

/-- Characterizing equation `ι (sepComplexConj ι x) = star (ι x)`. -/
@[simp]
theorem sepComplexConj_apply (ι : SeparableClosure ℚ →+* ℂ) (x : SeparableClosure ℚ) :
    ι (sepComplexConj ι x) = star (ι x) :=
  (exists_embedding_eq_star ι x).choose_spec

/-- `sepComplexConj ι` is an involution in `AbsoluteGaloisGroup ℚ`. -/
@[simp]
theorem sepComplexConj_mul_self (ι : SeparableClosure ℚ →+* ℂ) :
    sepComplexConj ι * sepComplexConj ι = 1 :=
  AlgEquiv.ext fun x ↦ ι.injective (by
    change ι (sepComplexConj ι (sepComplexConj ι x)) = ι x
    rw [sepComplexConj_apply, sepComplexConj_apply, star_star])

/-- Every complex embedding of an intermediate field `F ≤ SeparableClosure ℚ` extends to
`SeparableClosure ℚ`. -/
theorem exists_sepClosure_embedding_extends {F : IntermediateField ℚ (SeparableClosure ℚ)}
    (φ : F →+* ℂ) : ∃ ι : SeparableClosure ℚ →+* ℂ, ∀ x : F, ι x.1 = φ x := by
  let _ : Algebra F ℂ := φ.toAlgebra
  let ιA : SeparableClosure ℚ →ₐ[F] ℂ := IsAlgClosed.lift
  refine ⟨ιA.toRingHom, fun x ↦ ?_⟩
  have h := ιA.commutes x
  exact h

/-- Chosen embedding `SeparableClosure ℚ →+* ℂ` extending `v.embedding`. -/
def q0RealPlaceLift (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (v : InfinitePlace (q0FixedField p N U)) : SeparableClosure ℚ →+* ℂ :=
  (exists_sepClosure_embedding_extends v.embedding).choose

/-- `q0RealPlaceLift p N U v` restricts to `v.embedding` on `q0FixedField p N U`. -/
theorem q0RealPlaceLift_apply (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (v : InfinitePlace (q0FixedField p N U)) (x : q0FixedField p N U) :
    q0RealPlaceLift p N U v x.1 = v.embedding x :=
  (exists_sepClosure_embedding_extends v.embedding).choose_spec x

/-- Complex conjugation element in `U.toSubgroup` attached to a real place `v` of
`q0FixedField p N U`. -/
def q0RealConj (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (v : InfinitePlace (q0FixedField p N U)) (hv : v.IsReal) : U.toSubgroup :=
  ⟨QuotientGroup.mk (sepComplexConj (q0RealPlaceLift p N U v)), by
    have hfix : sepComplexConj (q0RealPlaceLift p N U v) ∈
        (q0FixedField p N U).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      apply (q0RealPlaceLift p N U v).injective
      rw [sepComplexConj_apply, q0RealPlaceLift_apply p N U v ⟨x, hx⟩]
      have hreal := ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hv)
      exact RingHom.congr_fun hreal ⟨x, hx⟩
    rw [fixingSubgroup_q0FixedField] at hfix
    exact hfix⟩

/-- Underlying quotient element of `q0RealConj p N U v hv`. -/
theorem q0RealConj_val (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (v : InfinitePlace (q0FixedField p N U)) (hv : v.IsReal) :
    (q0RealConj p N U v hv : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) =
      QuotientGroup.mk (sepComplexConj (q0RealPlaceLift p N U v)) := by
  rfl

/-- `q0RealConj p N U v hv` squares to `1` in `U.toSubgroup`. -/
@[simp]
theorem q0RealConj_mul_self (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (v : InfinitePlace (q0FixedField p N U)) (hv : v.IsReal) :
    q0RealConj p N U v hv * q0RealConj p N U v hv = 1 :=
  Subtype.ext <| by
    change QuotientGroup.mk (sepComplexConj (q0RealPlaceLift p N U v)) *
        QuotientGroup.mk (sepComplexConj (q0RealPlaceLift p N U v)) = 1
    rw [← QuotientGroup.mk_mul, sepComplexConj_mul_self, QuotientGroup.mk_one]

/-- Fixed `ZMod p`-subspace `{m : M | g • m = m}` of a single group element `g : G`. -/
def fixedSubspaceOfSMul {p : ℕ} [NeZero p] {G M : Type} [Group G]
    [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M] (g : G) :
    Submodule (ZMod p) M where
  carrier := {m : M | g • m = m}
  zero_mem' := smul_zero g
  add_mem' := fun ha hb ↦ by
    change g • (_ + _) = _
    rw [smul_add, ha, hb]
  smul_mem' := fun c m hm ↦ by
    change g • (c • m) = c • m
    have hc := smul_comm c.val g m
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ← Nat.cast_smul_eq_nsmul (ZMod p),
      ZMod.natCast_zmod_val] at hc
    rw [← hc, hm]

/-- The fixed subspace `M^{q0RealConj v}` of a discrete `U`-module over `ZMod p`. -/
def q0RealPlaceFixedSubspace (p N : ℕ) [NeZero p]
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (v : InfinitePlace (q0FixedField p N U)) (hv : v.IsReal)
    (M : Type) [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction U.toSubgroup M] :
    Submodule (ZMod p) M :=
  fixedSubspaceOfSMul (q0RealConj p N U v hv)

/-- Membership criterion for `fixedSubspaceOfSMul`. -/
@[simp]
theorem mem_fixedSubspaceOfSMul_iff {p : ℕ} [NeZero p] {G M : Type} [Group G]
    [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M] (g : G) (m : M) :
    m ∈ fixedSubspaceOfSMul (p := p) (M := M) g ↔ g • m = m := by
  rfl

/-- Membership criterion for `q0RealPlaceFixedSubspace`. -/
@[simp]
theorem mem_q0RealPlaceFixedSubspace_iff (p N : ℕ) [NeZero p]
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (v : InfinitePlace (q0FixedField p N U)) (hv : v.IsReal)
    (M : Type) [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction U.toSubgroup M] (m : M) :
    m ∈ q0RealPlaceFixedSubspace p N U v hv M ↔ q0RealConj p N U v hv • m = m := by
  rfl

/-- Conjugate elements in `G` have fixed subspaces of equal `ZMod p`-dimension. -/
theorem finrank_fixedSubspaceOfSMul_eq_of_isConj {p : ℕ} [NeZero p] {G M : Type} [Group G]
    [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M] {a b : G} (h : IsConj a b) :
    finrank (ZMod p) (fixedSubspaceOfSMul (p := p) (M := M) a) =
      finrank (ZMod p) (fixedSubspaceOfSMul (p := p) (M := M) b) := by
  rcases h with ⟨u, hu⟩
  have hab : b * (u : G) = (u : G) * a := hu.symm
  have hba : (u⁻¹ : Gˣ).1 * b = a * (u⁻¹ : Gˣ).1 := by
    have h1 := congrArg (fun x ↦ (u⁻¹ : Gˣ).1 * x * (u⁻¹ : Gˣ).1) hab
    simp only [mul_assoc, Units.mul_inv, mul_one, Units.inv_mul_cancel_left] at h1
    exact h1
  let e : fixedSubspaceOfSMul (p := p) (M := M) a ≃ₗ[ZMod p]
      fixedSubspaceOfSMul (p := p) (M := M) b :=
    { toFun := fun m ↦ ⟨u • m.1, by
        change b • (u • m.1) = u • m.1
        rw [Units.smul_def, smul_smul, hab, mul_smul, m.2]⟩
      invFun := fun m ↦ ⟨u⁻¹ • m.1, by
        change a • (u⁻¹ • m.1) = u⁻¹ • m.1
        rw [Units.smul_def, smul_smul, ← hba, mul_smul, m.2]⟩
      left_inv := fun m ↦ Subtype.ext (inv_smul_smul u m.1)
      right_inv := fun m ↦ Subtype.ext (smul_inv_smul u m.1)
      map_add' := fun x y ↦ Subtype.ext (smul_add u x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext <| by
        change u • (c • x.1) = c • (u • x.1)
        have hc := smul_comm c.val u x.1
        rw [← Nat.cast_smul_eq_nsmul (ZMod p), ← Nat.cast_smul_eq_nsmul (ZMod p),
          ZMod.natCast_zmod_val] at hc
        exact hc.symm }
  exact e.finrank_eq

end RealPlaceConjugation

section ArchimedeanEuler

/-- For a group `S = {1, c}` of order `2` with `2 ≠ 0` in `ZMod p` and a `1`-dimensional
representation `L` on which `c` acts as `-1`,
`dim (L^∨ ⊗ A)^S + dim A^{c = 1} = dim A`. -/
theorem finrank_invariants_dualLine_tprod_of_orderTwo {p : ℕ} [Fact p.Prime]
    {S : Type} [Group S] (c : S) (hc_sq : c * c = 1) (hc_ne : c ≠ 1)
    (hS : ∀ s : S, s = 1 ∨ s = c) [hcard : NeZero (Nat.card S : ZMod p)]
    (L A : FDRep (ZMod p) S) (hL_dim : finrank (ZMod p) L = 1)
    (hL_c : ∀ x : L, L.ρ c x = -x) :
    finrank (ZMod p) (Representation.invariants (FDRep.of (Representation.dual L.ρ) ⊗ A).ρ) +
      finrank (ZMod p) (LinearMap.ker (A.ρ c - LinearMap.id)) = finrank (ZMod p) A := by
  have hcard2 : Nat.card S = 2 := by
    classical
    let e : S ≃ Bool :=
      { toFun := fun s ↦ if s = c then true else false
        invFun := fun b ↦ if b then c else 1
        left_inv := fun s ↦ by
          rcases hS s with rfl | rfl
          · simp [hc_ne.symm]
          · simp
        right_inv := fun b ↦ by
          cases b
          · simp [hc_ne.symm]
          · simp }
    exact (Nat.card_congr e).trans (by simp)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    have h := hcard.out
    rwa [hcard2, Nat.cast_ofNat] at h
  let Vp : Submodule (ZMod p) A := LinearMap.ker (A.ρ c - LinearMap.id)
  let Vm : Submodule (ZMod p) A := LinearMap.ker (A.ρ c + LinearMap.id)
  have hVp : ∀ a : A, a ∈ Vp ↔ A.ρ c a = a := fun a ↦ by
    simp [Vp, sub_eq_zero]
  have hVm : ∀ a : A, a ∈ Vm ↔ A.ρ c a = -a := fun a ↦ by
    simp [Vm, add_eq_zero_iff_eq_neg]
  have hcompl : IsCompl Vp Vm := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro a hap ham
      have h1 : A.ρ c a = a := (hVp a).mp hap
      have h2 : A.ρ c a = -a := (hVm a).mp ham
      have h2a : (2 : ZMod p) • a = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp (h1.symm.trans h2)
      have hinv := congrArg ((2 : ZMod p)⁻¹ • ·) h2a
      rwa [smul_smul, inv_mul_cancel₀ h2ne, one_smul, smul_zero] at hinv
    · rw [codisjoint_iff, eq_top_iff]
      intro a _
      have hc2 : A.ρ c (A.ρ c a) = a := by
        rw [← mul_apply_eq_comp, ← _root_.map_mul, hc_sq, _root_.map_one]
        rfl
      let ap : A := (2 : ZMod p)⁻¹ • (a + A.ρ c a)
      let am : A := (2 : ZMod p)⁻¹ • (a - A.ρ c a)
      have hap : ap ∈ Vp := (hVp ap).mpr <| by
        simp only [ap, _root_.map_smul, _root_.map_add, hc2, add_comm]
      have ham : am ∈ Vm := (hVm am).mpr <| by
        simp only [am, _root_.map_smul, _root_.map_sub, hc2, ← smul_neg, neg_sub]
      have hsum : ap + am = a := by
        dsimp only [ap, am]
        rw [← smul_add, add_add_sub_cancel, ← two_smul (ZMod p), smul_smul,
          inv_mul_cancel₀ h2ne, one_smul]
      exact hsum ▸ Submodule.add_mem_sup hap ham
  have hsplit : finrank (ZMod p) Vp + finrank (ZMod p) Vm = finrank (ZMod p) A :=
    Submodule.finrank_add_eq_of_isCompl hcompl
  have hdual_dim : finrank (ZMod p) (Module.Dual (ZMod p) L) = 1 := by
    rw [Subspace.dual_finrank_eq, hL_dim]
  obtain ⟨e, he0, he_span⟩ := _root_.finrank_eq_one_iff'.mp hdual_dim
  have he_c : (Representation.dual L.ρ) c e = -e := by
    ext x
    change e (L.ρ c⁻¹ x) = -(e x)
    have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc_sq
    rw [hcinv, hL_c x, _root_.map_neg]
  let LA : FDRep (ZMod p) S := FDRep.of (Representation.dual L.ρ) ⊗ A
  let fwd : Vm →ₗ[ZMod p] Representation.invariants LA.ρ :=
    { toFun := fun a ↦ ⟨e ⊗ₜ[ZMod p] a.1, fun s ↦ by
        rcases hS s with hs | hs
        · rw [hs, _root_.map_one]
          rfl
        · rw [hs]
          change (Representation.dual L.ρ) c e ⊗ₜ[ZMod p] A.ρ c a.1 = e ⊗ₜ[ZMod p] a.1
          rw [he_c, (hVm a.1).mp a.2, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
          exact _root_.neg_neg (e ⊗ₜ[ZMod p] a.1)⟩
      map_add' := fun a b ↦ Subtype.ext (TensorProduct.tmul_add e a.1 b.1)
      map_smul' := fun r a ↦ Subtype.ext (TensorProduct.tmul_smul r e a.1) }
  let eDual : Module.Dual (ZMod p) L ≃ₗ[ZMod p] ZMod p :=
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton (ZMod p) _ e)
      ⟨fun r₁ r₂ h ↦ by
          have h0 : (r₁ - r₂) • e = 0 := by
            ext x
            change (r₁ - r₂) * e x = 0
            rw [sub_mul, sub_eq_zero]
            exact congrArg (fun f : Module.Dual (ZMod p) L ↦ f x) h
          rcases smul_eq_zero.mp h0 with hr | hne
          · exact sub_eq_zero.mp hr
          · exact absurd hne he0,
        fun φ ↦ by
          obtain ⟨r, hr⟩ := he_span φ
          exact ⟨r, hr⟩⟩).symm
  have heDual_e : eDual e = 1 := by
    apply eDual.symm.injective
    rw [eDual.symm_apply_apply]
    exact (one_smul (ZMod p) e).symm
  let projA : (Module.Dual (ZMod p) L ⊗[ZMod p] A) →ₗ[ZMod p] A :=
    (TensorProduct.lid (ZMod p) A).toLinearMap.comp (eDual.toLinearMap.rTensor A)
  have hprojA_tmul : ∀ (φ : Module.Dual (ZMod p) L) (a : A),
      projA (φ ⊗ₜ[ZMod p] a) = eDual φ • a := fun φ a ↦ by
    simp [projA]
  have hprojA_c : ∀ t : Module.Dual (ZMod p) L ⊗[ZMod p] A,
      projA (LA.ρ c t) = -(A.ρ c (projA t)) := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul φ a =>
      obtain ⟨r, rfl⟩ := he_span φ
      change projA (((Representation.dual L.ρ) c (r • e)) ⊗ₜ[ZMod p] A.ρ c a) =
        -(A.ρ c (projA ((r • e) ⊗ₜ[ZMod p] a)))
      rw [_root_.map_smul, he_c, smul_neg, hprojA_tmul, hprojA_tmul, _root_.map_neg,
        _root_.map_smul, _root_.map_smul, heDual_e, smul_eq_mul, mul_one, neg_smul]
    | add x y hx hy =>
      simp only [_root_.map_add, neg_add] at hx hy ⊢
      rw [hx, hy]
  let bwd : Representation.invariants LA.ρ →ₗ[ZMod p] Vm :=
    { toFun := fun t ↦ ⟨projA t.1, (hVm _).mpr <| by
        have ht := congrArg projA (t.2 c)
        rw [hprojA_c t.1] at ht
        exact neg_eq_iff_eq_neg.mp ht⟩
      map_add' := fun x y ↦ Subtype.ext (_root_.map_add projA x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (_root_.map_smul projA r x.1) }
  let eInv : Vm ≃ₗ[ZMod p] Representation.invariants LA.ρ :=
    LinearEquiv.ofLinearMap fwd bwd
      (LinearMap.ext fun t ↦ Subtype.ext <| by
        change e ⊗ₜ[ZMod p] projA t.1 = t.1
        have heq : ∀ u : Module.Dual (ZMod p) L ⊗[ZMod p] A, e ⊗ₜ[ZMod p] projA u = u := fun u ↦ by
          induction u using TensorProduct.inductionOn with
          | tmul φ a =>
            obtain ⟨r, rfl⟩ := he_span φ
            rw [hprojA_tmul, _root_.map_smul, heDual_e, smul_eq_mul, mul_one,
              TensorProduct.tmul_smul, TensorProduct.smul_tmul']
          | add x y hx hy =>
            simp only [_root_.map_add, TensorProduct.tmul_add] at hx hy ⊢
            rw [hx, hy]
        exact heq t.1)
      (LinearMap.ext fun a ↦ Subtype.ext <| by
        change projA (e ⊗ₜ[ZMod p] a.1) = a.1
        rw [hprojA_tmul, heDual_e, one_smul])
  rw [← eInv.finrank_eq, add_comm]
  exact hsplit

/-- Any two complex embeddings `ι₁, ι₂ : SeparableClosure ℚ →+* ℂ` differ by precomposition with an
automorphism `τ ∈ AbsoluteGaloisGroup ℚ`. -/
theorem exists_sepClosure_aut_of_embeddings (ι₁ ι₂ : SeparableClosure ℚ →+* ℂ) :
    ∃ τ : TauCeti.AbsoluteGaloisGroup ℚ, ∀ x : SeparableClosure ℚ, ι₁ (τ x) = ι₂ x := by
  have hsurj : ∀ (f₁ f₂ : SeparableClosure ℚ →+* ℂ) (x : SeparableClosure ℚ),
      ∃ y : SeparableClosure ℚ, f₁ y = f₂ x := fun f₁ f₂ x ↦ by
    have hint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
    let P : Polynomial ℚ := minpoly ℚ x
    have hsplit : (P.map (algebraMap ℚ (SeparableClosure ℚ))).Splits :=
      Normal.splits (inferInstance : Normal ℚ (SeparableClosure ℚ)) x
    let f₂A : SeparableClosure ℚ →ₐ[ℚ] ℂ :=
      { f₂ with
        commutes' := fun q ↦ RingHom.congr_fun
          (Subsingleton.elim (f₂.comp (algebraMap ℚ (SeparableClosure ℚ))) (algebraMap ℚ ℂ)) q }
    have heval0 : Polynomial.eval (f₂ x) (P.map (algebraMap ℚ ℂ)) = 0 := by
      have h1 : Polynomial.aeval (f₂A x) P = 0 := by
        rw [Polynomial.aeval_algHom_apply, minpoly.aeval, _root_.map_zero]
      rwa [Polynomial.aeval_def, ← Polynomial.eval_map] at h1
    have hmap_prod : P.map (algebraMap ℚ ℂ) =
        Polynomial.C (f₁ (P.map (algebraMap ℚ (SeparableClosure ℚ))).leadingCoeff) *
          ((P.map (algebraMap ℚ (SeparableClosure ℚ))).roots.map
            fun r ↦ Polynomial.X - Polynomial.C (f₁ r)).prod := by
      have hmap : P.map (algebraMap ℚ ℂ) =
          (P.map (algebraMap ℚ (SeparableClosure ℚ))).map f₁ := by
        rw [Polynomial.map_map]
        congr 1
        exact Subsingleton.elim _ _
      rw [hmap]
      conv_lhs => rw [hsplit.eq_prod_roots]
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod]
      congr 2
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun r _ ↦ ?_
      simp [Polynomial.map_sub]
    have hlead : f₁ (P.map (algebraMap ℚ (SeparableClosure ℚ))).leadingCoeff ≠ 0 := by
      rw [map_ne_zero_iff f₁ f₁.injective, Polynomial.leadingCoeff_ne_zero,
        Polynomial.map_ne_zero_iff (algebraMap ℚ (SeparableClosure ℚ)).injective]
      exact minpoly.ne_zero hint
    rw [hmap_prod, Polynomial.eval_mul, Polynomial.eval_C,
      mul_eq_zero, or_iff_right hlead, Polynomial.eval_multiset_prod,
      Multiset.prod_eq_zero_iff] at heval0
    rcases Multiset.mem_map.mp heval0 with ⟨q, hq, hq0⟩
    rcases Multiset.mem_map.mp hq with ⟨r, _, rfl⟩
    refine ⟨r, ?_⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
    exact hq0.symm
  let fwd : SeparableClosure ℚ → SeparableClosure ℚ := fun x ↦ (hsurj ι₁ ι₂ x).choose
  let bwd : SeparableClosure ℚ → SeparableClosure ℚ := fun x ↦ (hsurj ι₂ ι₁ x).choose
  have hfwd : ∀ x, ι₁ (fwd x) = ι₂ x := fun x ↦ (hsurj ι₁ ι₂ x).choose_spec
  have hbwd : ∀ x, ι₂ (bwd x) = ι₁ x := fun x ↦ (hsurj ι₂ ι₁ x).choose_spec
  refine ⟨{ toFun := fwd
            invFun := bwd
            left_inv := fun x ↦ ι₂.injective ((hbwd (fwd x)).trans (hfwd x))
            right_inv := fun x ↦ ι₁.injective ((hfwd (bwd x)).trans (hbwd x))
            map_mul' := fun x y ↦ ι₁.injective <| by
              rw [hfwd, _root_.map_mul, _root_.map_mul, hfwd, hfwd]
            map_add' := fun x y ↦ ι₁.injective <| by
              rw [hfwd, _root_.map_add, _root_.map_add, hfwd, hfwd]
            commutes' := fun q ↦ ι₁.injective <| by
              rw [hfwd]
              have hq : ι₂.comp (algebraMap ℚ (SeparableClosure ℚ)) =
                  ι₁.comp (algebraMap ℚ (SeparableClosure ℚ)) := Subsingleton.elim _ _
              exact RingHom.congr_fun hq q }, hfwd⟩

/-- Given a real place `v` of `F_U` and an infinite place `w` of `F_{V'}` lying above `v`, there
exists a complex conjugation lift `u_w ∈ U` inducing conjugation at `w`, acting by `-1` on
`q0RootsAddSubgroup p N`, and conjugate in `U` to `q0RealConj p N U v hv`. -/
theorem exists_q0RealConj_lift_of_comap (p N : ℕ) [Fact p.Prime]
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup)
    (v : InfinitePlace (q0FixedField p N U)) (hv : v.IsReal)
    (w : InfinitePlace (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)))
    (hw_norm : ∀ (a : q0FixedField p N U)
      (b : q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)),
      b.1 = a.1 → ‖w.embedding b‖ = ‖v.embedding a‖) :
    ∃ u_w : U.toSubgroup,
      (∀ x : q0FixedField p N (openSubgroupMap U V.toOpenSubgroup),
        star (w.embedding x) = w.embedding (q0FixedFieldAct p N U V u_w x)) ∧
      (∀ r : q0RootsAddSubgroup p N, u_w.1 • r = -r) ∧
      IsConj u_w (q0RealConj p N U v hv) := by
  let V' := openSubgroupMap U V.toOpenSubgroup
  let F := q0FixedField p N U
  let E := q0FixedField p N V'
  obtain ⟨ι_w, hι_w⟩ := exists_sepClosure_embedding_extends w.embedding
  let ι_v := q0RealPlaceLift p N U v
  have hagree_F : ∀ a : F, ι_w a.1 = ι_v a.1 := by
    have hmk : InfinitePlace.mk (ι_w.comp F.val.toRingHom) =
        InfinitePlace.mk (ι_v.comp F.val.toRingHom) := by
      ext a
      have haE : a.1 ∈ E := by
        have hle : F ≤ E := by
          dsimp only [F, E]
          rw [q0FixedField_eq, q0FixedField_eq]
          exact IntermediateField.fixedField_antitone fun g hg ↦
            openSubgroupMap_le U V.toOpenSubgroup hg
        exact hle a.2
      change ‖ι_w a.1‖ = ‖ι_v a.1‖
      rw [hι_w ⟨a.1, haE⟩, q0RealPlaceLift_apply p N U v a]
      exact hw_norm a ⟨a.1, haE⟩ rfl
    have hreal_v : ComplexEmbedding.conjugate (ι_v.comp F.val.toRingHom) =
        ι_v.comp F.val.toRingHom := by
      have h2 : ι_v.comp F.val.toRingHom = v.embedding :=
        RingHom.ext fun a ↦ q0RealPlaceLift_apply p N U v a
      rw [h2]
      exact ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hv)
    rcases InfinitePlace.mk_eq_iff.mp hmk with heq | hconj
    · exact fun a ↦ RingHom.congr_fun heq a
    · exact fun a ↦ by
        have h1 : star (ι_w a.1) = ι_v a.1 := RingHom.congr_fun hconj a
        have h2 : star (ι_v a.1) = ι_v a.1 := RingHom.congr_fun hreal_v a
        calc ι_w a.1 = star (star (ι_w a.1)) := (star_star _).symm
          _ = star (ι_v a.1) := congrArg star h1
          _ = ι_v a.1 := h2
  let g_w : TauCeti.AbsoluteGaloisGroup ℚ := sepComplexConj ι_w
  have hgw_U : QuotientGroup.mk g_w ∈ U.toSubgroup := by
    change g_w ∈ (q0LiftOpenSubgroup p N U).toSubgroup
    rw [← fixingSubgroup_q0FixedField p N U, IntermediateField.mem_fixingSubgroup_iff]
    intro a ha
    apply ι_w.injective
    have hreal : star (v.embedding ⟨a, ha⟩) = v.embedding ⟨a, ha⟩ :=
      RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hv)) ⟨a, ha⟩
    calc ι_w (g_w a) = star (ι_w a) := sepComplexConj_apply ι_w a
      _ = star (ι_v a) := congrArg star (hagree_F ⟨a, ha⟩)
      _ = star (v.embedding ⟨a, ha⟩) := congrArg star (q0RealPlaceLift_apply p N U v ⟨a, ha⟩)
      _ = v.embedding ⟨a, ha⟩ := hreal
      _ = ι_v a := (q0RealPlaceLift_apply p N U v ⟨a, ha⟩).symm
      _ = ι_w a := (hagree_F ⟨a, ha⟩).symm
  let u_w : U.toSubgroup := ⟨QuotientGroup.mk g_w, hgw_U⟩
  refine ⟨u_w, ?_, ?_, ?_⟩
  · intro x
    have hv_val := q0FixedFieldAct_apply_val p N U V u_w (rfl : QuotientGroup.mk g_w = u_w.1) x
    rw [← hι_w x, ← hι_w (q0FixedFieldAct p N U V u_w x), hv_val, sepComplexConj_apply]
  · intro r
    have hpow1 : (r.1.1.1.toMul : SeparableClosure ℚ) ^ p = 1 := by
      have h0 : p • r.1.1.1 = 0 :=
        congrArg (fun z : q0RootsAddSubgroup p N ↦ z.1.1.1) (q0Roots_nsmul_eq_zero p N r)
      have h1 : r.1.1.1.toMul ^ p = 1 := Additive.ofMul.injective ((ofMul_pow p _).trans h0)
      simpa using congrArg Units.val h1
    have hnorm : ‖ι_w (r.1.1.1.toMul : SeparableClosure ℚ)‖ = 1 := by
      have h1 : ‖ι_w (r.1.1.1.toMul : SeparableClosure ℚ)‖ ^ p = 1 := by
        rw [← norm_pow, ← _root_.map_pow, hpow1, _root_.map_one, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Fact.out : p.Prime).ne_zero).mp h1
    have hstar : star (ι_w (r.1.1.1.toMul : SeparableClosure ℚ)) =
        (ι_w (r.1.1.1.toMul : SeparableClosure ℚ))⁻¹ := by
      have hmul : ι_w (r.1.1.1.toMul : SeparableClosure ℚ) *
          star (ι_w (r.1.1.1.toMul : SeparableClosure ℚ)) = 1 := by
        change ι_w (r.1.1.1.toMul : SeparableClosure ℚ) *
          (starRingEnd ℂ) (ι_w (r.1.1.1.toMul : SeparableClosure ℚ)) = 1
        rw [RCLike.mul_conj, hnorm]
        norm_num
      exact eq_inv_of_mul_eq_one_right hmul
    have hsmul1 : (u_w.1 • r).1 = u_w.1 • r.1 := by
      change (q0RootsAddSubgroup p N).subtype (u_w.1 • r) =
        u_w.1 • (q0RootsAddSubgroup p N).subtype r
      rw [← q0KummerShortExact_incl]
      exact (q0KummerShortExact p N).incl_equivariant u_w.1 r
    have hsmul2 : (u_w.1 • r.1).1 = u_w.1 • r.1.1 := by
      rw [← q0SUnitsInclMap_apply p N U (u_w.1 • r.1), ← q0SUnitsInclMap_apply p N U r.1]
      exact (q0SUnitsInclMap p N U).map_smul' u_w r.1
    refine Subtype.ext (Subtype.ext (Subtype.ext (Additive.toMul.injective (Units.ext ?_))))
    apply ι_w.injective
    have hL : ((u_w.1 • r).1.1.1.toMul : SeparableClosure ℚ) =
        g_w (r.1.1.1.toMul : SeparableClosure ℚ) := by
      rw [hsmul1, hsmul2]
      rfl
    have hR : ((-r).1.1.1.toMul : SeparableClosure ℚ) =
        (r.1.1.1.toMul : SeparableClosure ℚ)⁻¹ := by
      change ((Additive.toMul (-r.1.1.1) : Units (SeparableClosure ℚ)) : SeparableClosure ℚ) = _
      rw [toMul_neg, Units.val_inv_eq_inv_val]
    rw [hL, hR, sepComplexConj_apply, hstar, map_inv₀]
  · obtain ⟨τ, hτ⟩ := exists_sepClosure_aut_of_embeddings ι_v ι_w
    have hτ_U : QuotientGroup.mk τ ∈ U.toSubgroup := by
      change τ ∈ (q0LiftOpenSubgroup p N U).toSubgroup
      rw [← fixingSubgroup_q0FixedField p N U, IntermediateField.mem_fixingSubgroup_iff]
      intro a ha
      apply ι_v.injective
      exact (hτ a).trans (hagree_F ⟨a, ha⟩)
    let t : U.toSubgroup := ⟨QuotientGroup.mk τ, hτ_U⟩
    refine ⟨Units.mkOfMulEqOne t t⁻¹ (mul_inv_cancel t), ?_⟩
    change t * u_w = q0RealConj p N U v hv * t
    apply Subtype.ext
    change QuotientGroup.mk τ * QuotientGroup.mk g_w =
      QuotientGroup.mk (sepComplexConj ι_v) * QuotientGroup.mk τ
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    refine congrArg QuotientGroup.mk (AlgEquiv.ext fun x ↦ ι_v.injective ?_)
    change ι_v (τ (sepComplexConj ι_w x)) = ι_v (sepComplexConj ι_v (τ x))
    rw [hτ, sepComplexConj_apply, sepComplexConj_apply, hτ]

/-- When `[U : V]` is coprime to `p`, the cardinality `|Gal(F_{V'}/F_U)|` is nonzero in `ZMod p`. -/
theorem neZero_card_gal_of_coprime (p N : ℕ) [hp : Fact p.Prime]
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) (hcop : V.toSubgroup.index.Coprime p) :
    let V' := openSubgroupMap U V.toOpenSubgroup
    let _ : Algebra (q0FixedField p N U) (q0FixedField p N V') :=
      instAlgebraQ0FixedFieldOfLe p N (openSubgroupMap_le U V.toOpenSubgroup)
    NeZero (Nat.card (q0FixedField p N V' ≃ₐ[q0FixedField p N U]
      q0FixedField p N V') : ZMod p) := by
  intro V' _
  have hcardH : Nat.card (q0FixedField p N V' ≃ₐ[q0FixedField p N U] q0FixedField p N V') =
      V.toSubgroup.index :=
    (Nat.card_congr (q0FixedFieldQuotEquivGal p N U V).symm.toEquiv).trans
      V.toSubgroup.index_eq_card.symm
  have hndvdH : ¬ p ∣ Nat.card (q0FixedField p N V' ≃ₐ[q0FixedField p N U]
      q0FixedField p N V') := by
    rw [hcardH]
    exact (hp.out.coprime_iff_not_dvd).mp hcop.symm
  exact ⟨fun h0 ↦ hndvdH ((ZMod.natCast_eq_zero_iff _ p).mp h0)⟩

/-- Orbit decomposition of the archimedean permutation module in `G₀(k[Gal(E/F)])` as the sum over
infinite places `v` of `F` of the induced trivial representations from the decomposition
stabilizers `Stab(w₀ v)`. -/
theorem permK0_infinitePlace_decomp (k : Type) [Field k] {F E : Type} [Field F] [Field E]
    [Algebra F E] [NumberField F] [NumberField E] [IsGalois F E]
    (w₀ : InfinitePlace F → InfinitePlace E)
    (hw₀ : ∀ v : InfinitePlace F, (w₀ v).comap (algebraMap F E) = v) :
    permK0 k (E ≃ₐ[F] E) (InfinitePlace E) =
      ∑ v : InfinitePlace F,
        indK0 k (MulAction.stabilizer (E ≃ₐ[F] E) (w₀ v)) 1 := by
  let H := E ≃ₐ[F] E
  let orbFun : (Σ v : InfinitePlace F, H ⧸ MulAction.stabilizer H (w₀ v)) → InfinitePlace E :=
    fun p ↦ Quotient.liftOn' p.2 (fun σ : H ↦ σ • w₀ p.1) fun σ₁ σ₂ h ↦ by
      have hmem : σ₁⁻¹ * σ₂ ∈ MulAction.stabilizer H (w₀ p.1) := QuotientGroup.leftRel_apply.mp h
      have hact : (σ₁⁻¹ * σ₂) • w₀ p.1 = w₀ p.1 := MulAction.mem_stabilizer_iff.mp hmem
      have h2 := congrArg (σ₁ • ·) hact
      simpa only [← mul_smul, mul_inv_cancel_left] using h2.symm
  have horb_smul : ∀ (σ : H) (p : Σ v : InfinitePlace F, H ⧸ MulAction.stabilizer H (w₀ v)),
      orbFun (σ • p) = σ • orbFun p := fun σ ⟨v, q⟩ ↦
    QuotientGroup.induction_on q fun τ ↦ mul_smul σ τ (w₀ v)
  have horb_bij : Bijective orbFun := by
    refine ⟨?_, ?_⟩
    · rintro ⟨v₁, q₁⟩ ⟨v₂, q₂⟩ heq
      induction q₁ using QuotientGroup.induction_on with | H σ₁ =>
      induction q₂ using QuotientGroup.induction_on with | H σ₂ =>
      change σ₁ • w₀ v₁ = σ₂ • w₀ v₂ at heq
      have hcomap : v₁ = v₂ := by
        have h1 : (σ₁ • w₀ v₁).comap (algebraMap F E) = v₁ :=
          (InfinitePlace.mem_orbit_iff.mp ⟨σ₁, rfl⟩).symm.trans (hw₀ v₁)
        have h2 : (σ₂ • w₀ v₂).comap (algebraMap F E) = v₂ :=
          (InfinitePlace.mem_orbit_iff.mp ⟨σ₂, rfl⟩).symm.trans (hw₀ v₂)
        exact h1.symm.trans ((congrArg (fun w : InfinitePlace E ↦ w.comap (algebraMap F E))
          heq).trans h2)
      subst hcomap
      refine Sigma.ext rfl (heq_of_eq (QuotientGroup.eq.mpr ?_))
      rw [MulAction.mem_stabilizer_iff, mul_smul]
      rw [← heq, inv_smul_smul]
    · intro w
      let v := w.comap (algebraMap F E)
      obtain ⟨σ, hσ⟩ := InfinitePlace.mem_orbit_iff.mpr ((hw₀ v).trans rfl)
      exact ⟨⟨v, QuotientGroup.mk σ⟩, hσ⟩
  let eOrb : (Σ v : InfinitePlace F, H ⧸ MulAction.stabilizer H (w₀ v)) ≃ InfinitePlace E :=
    Equiv.ofBijective orbFun horb_bij
  rw [← permK0_congr k eOrb horb_smul, permK0_sigma]
  refine Finset.sum_congr rfl fun v _ ↦ (indK0_one (k := k) (S := _)).symm

end ArchimedeanEuler

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

end
