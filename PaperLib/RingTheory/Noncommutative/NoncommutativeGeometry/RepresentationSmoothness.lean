/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.NoncommutativeGeometry.Abelianization
public import PaperLib.RingTheory.NoncommutativeGeometry.QuasiFree
public import PaperLib.RingTheory.NoncommutativeGeometry.RelativeOneForms
public import PaperLib.RingTheory.NoncommutativeGeometry.RepresentationFunctor
public import Mathlib.RingTheory.Smooth.Basic

import Mathlib.Tactic.NoncommRing

/-!
# Enveloping Projectivity, Matrix Permanence, and Kontsevich–Rosenberg Smoothness

This module develops enveloping projectivity, matrix permanence, and representation-scheme
smoothness for quasi-free algebras inside `namespace PaperLib.RingTheory.Noncommutative`:

1. **Enveloping Projectivity of Relative Universal One-Forms**:
   Every Cuntz–Quillen quasi-free `R`-algebra `A` has a projective bimodule of relative universal
   one-forms `TauCeti.RelativeOneForms R A` over its enveloping algebra `A ⊗[R] Aᵐᵒᵖ`
   (`PaperLib.RingTheory.Noncommutative.IsQuasiFree.instModuleProjectiveRelativeOneForms`),
   yielding universal lifting across surjective `(A ⊗[R] Aᵐᵒᵖ)`-linear maps
   (`PaperLib.RingTheory.Noncommutative.RelativeOneForms.exists_lift_of_isQuasiFree`).
2. **Matrix Permanence of Quasi-Free Algebras**:
   For every finite index type `n`, if `A` is quasi-free over `R`, then the full matrix algebra
   `Matrix n n A` is quasi-free over `R`
   (`PaperLib.RingTheory.Noncommutative.instIsQuasiFreeMatrix`), established by lifting orthogonal
   idempotent decompositions across square-zero extensions into successive complementary corner
   algebras together with lifted matrix units.
3. **Rank-One Specialization and Kontsevich–Rosenberg Commutative Smoothness**:
   At rank one (`[Unique n]`), `Algebra.RepCoordRing R n A` is canonically `R`-algebra isomorphic to
   `Ring.Abelianization A` (`PaperLib.RingTheory.Noncommutative.RepCoordRing.uniqueAlgEquiv`).
   Over any finite matrix index type `n`, if `A` is quasi-free over `R`, then the commutative
   representation coordinate algebra `Algebra.RepCoordRing R n A` is formally smooth over `R`
   (`PaperLib.RingTheory.Noncommutative.RepCoordRing.instFormallySmooth`). Concrete positive and
   negative examples over `ℤ` (`Matrix (Fin 2) (Fin 2) ℤ`, `FreeAlgebra ℤ (Fin 2)`, and `ZMod 2`)
   are included.

## Main definitions

* `PaperLib.RingTheory.Noncommutative.RepCoordRing.uniqueAlgEquiv`: rank-one isomorphism
  `Algebra.RepCoordRing R n A ≃ₐ[R] Ring.Abelianization A` for `[Unique n]`.

## Main results

* `PaperLib.RingTheory.Noncommutative.IsQuasiFree.instModuleProjectiveRelativeOneForms` and
  `PaperLib.RingTheory.Noncommutative.RelativeOneForms.exists_lift_of_isQuasiFree`: enveloping
  projectivity and lifting for `TauCeti.RelativeOneForms R A` when `[Algebra.IsQuasiFree R A]`.
* `PaperLib.RingTheory.Noncommutative.exists_lift_complete_orthogonal_idempotents` and
  `PaperLib.RingTheory.Noncommutative.exists_lift_matrix_units`: lifting complete orthogonal
  idempotents and matrix units across square-zero extensions.
* `PaperLib.RingTheory.Noncommutative.instIsQuasiFreeMatrix`: `Algebra.IsQuasiFree R (Matrix n n A)`
  for finite `n` and quasi-free `A`.
* `PaperLib.RingTheory.Noncommutative.RepCoordRing.instFormallySmooth`: Kontsevich–Rosenberg formal
  smoothness `Algebra.FormallySmooth R (Algebra.RepCoordRing R n A)` for quasi-free `A`.
* `PaperLib.RingTheory.Noncommutative.isQuasiFree_int_matrix_fin_two`,
  `PaperLib.RingTheory.Noncommutative.projective_relativeOneForms_int_matrix_fin_two`,
  `PaperLib.RingTheory.Noncommutative.formallySmooth_repCoordRing_int_fin_two_freeAlgebra`,
  `PaperLib.RingTheory.Noncommutative.not_isQuasiFree_int_zmod_two`, and
  `PaperLib.RingTheory.Noncommutative.RepCoordRing.not_formallySmooth_int_fin_one_zmod_two`:
  concrete positive and negative examples over `ℤ`.

## References

* J. Cuntz and D. Quillen, *Algebra extensions and nonsingularity*, J. Amer. Math. Soc. 8 (1995),
  251–289, doi:10.1090/s0894-0347-1995-1303029-0.
* M. Kontsevich and A. L. Rosenberg, *Noncommutative Smooth Spaces*, in *The Gelfand Mathematical
  Seminars, 1996–1999*, Birkhäuser Boston (2000), 85–108, doi:10.1007/978-1-4612-1340-6_5.
* J.-L. Loday, *Cyclic Homology*, Grundlehren der mathematischen Wissenschaften, Springer (1998),
  doi:10.1007/978-3-662-11389-9.
* J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, Graduate Studies in
  Mathematics, American Mathematical Society (2001), doi:10.1090/gsm/030.
* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), ISBN 978-0-8218-9132-2.

## Tags

quasi-free algebra, relative one-forms, projective bimodule, matrix permanence,
representation functor, Kontsevich–Rosenberg smoothness, formal smoothness
-/

open MulOpposite
open scoped TensorProduct

public section

namespace PaperLib.RingTheory.Noncommutative

/-! ### Enveloping projectivity of `RelativeOneForms` for quasi-free algebras -/

namespace IsQuasiFree

section ProjectiveRelativeOneForms
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private noncomputable def mapTrivSqZeroExtEnveloping {P N : Type*} [AddCommGroup P] [AddCommGroup N]
    [Module R P] [Module R N] [Module (A ⊗[R] Aᵐᵒᵖ) P] [Module (A ⊗[R] Aᵐᵒᵖ) N]
    [IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) P] [IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) N]
    (q : P →ₗ[A ⊗[R] Aᵐᵒᵖ] N) :
    TrivSqZeroExt A (TauCeti.EnvelopingBimodule R A P) →ₐ[R]
      TrivSqZeroExt A (TauCeti.EnvelopingBimodule R A N) :=
  let qBim : TauCeti.EnvelopingBimodule R A P →ₗ[R] TauCeti.EnvelopingBimodule R A N :=
    (TauCeti.EnvelopingBimodule.of R A N).toLinearMap ∘ₗ q.restrictScalars R ∘ₗ
      (TauCeti.EnvelopingBimodule.of R A P).symm.toLinearMap
  AlgHom.ofLinearMap
    ((TrivSqZeroExt.inlAlgHom R A (TauCeti.EnvelopingBimodule R A N)).toLinearMap ∘ₗ
        (TrivSqZeroExt.fstHom R A (TauCeti.EnvelopingBimodule R A P)).toLinearMap +
      (TrivSqZeroExt.inrHom A (TauCeti.EnvelopingBimodule R A N)).restrictScalars R ∘ₗ qBim ∘ₗ
        (TrivSqZeroExt.sndHom A (TauCeti.EnvelopingBimodule R A P)).restrictScalars R)
    (by ext <;> simp)
    (fun x y ↦ by
      ext
      · simp
      · simp only [LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.snd_add,
          TrivSqZeroExt.snd_inl, LinearMap.restrictScalars_apply, TrivSqZeroExt.inrHom_apply,
          TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.sndHom_apply, TrivSqZeroExt.snd_mul,
          TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
          map_add, qBim, LinearEquiv.coe_toLinearMap, TauCeti.EnvelopingBimodule.symm_smul_left,
          TauCeti.EnvelopingBimodule.symm_smul_right, LinearMap.map_smul,
          TauCeti.EnvelopingBimodule.smul_left_of, TauCeti.EnvelopingBimodule.smul_right_of])

private theorem mapTrivSqZeroExtEnveloping_fst {P N : Type*} [AddCommGroup P] [AddCommGroup N]
    [Module R P] [Module R N] [Module (A ⊗[R] Aᵐᵒᵖ) P] [Module (A ⊗[R] Aᵐᵒᵖ) N]
    [IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) P] [IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) N]
    (q : P →ₗ[A ⊗[R] Aᵐᵒᵖ] N) (x : TrivSqZeroExt A (TauCeti.EnvelopingBimodule R A P)) :
    (mapTrivSqZeroExtEnveloping q x).fst = x.fst := by
  simp [mapTrivSqZeroExtEnveloping]

private theorem mapTrivSqZeroExtEnveloping_snd {P N : Type*} [AddCommGroup P] [AddCommGroup N]
    [Module R P] [Module R N] [Module (A ⊗[R] Aᵐᵒᵖ) P] [Module (A ⊗[R] Aᵐᵒᵖ) N]
    [IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) P] [IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) N]
    (q : P →ₗ[A ⊗[R] Aᵐᵒᵖ] N) (x : TrivSqZeroExt A (TauCeti.EnvelopingBimodule R A P)) :
    (mapTrivSqZeroExtEnveloping q x).snd =
      TauCeti.EnvelopingBimodule.of R A N
        (q ((TauCeti.EnvelopingBimodule.of R A P).symm x.snd)) := by
  simp [mapTrivSqZeroExtEnveloping]

private theorem mapTrivSqZeroExtEnveloping_surjective {P N : Type*} [AddCommGroup P]
    [AddCommGroup N] [Module R P] [Module R N] [Module (A ⊗[R] Aᵐᵒᵖ) P] [Module (A ⊗[R] Aᵐᵒᵖ) N]
    [IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) P] [IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) N]
    {q : P →ₗ[A ⊗[R] Aᵐᵒᵖ] N} (hq : Function.Surjective q) :
    Function.Surjective (mapTrivSqZeroExtEnveloping (R := R) q) := fun y ↦ by
  obtain ⟨p, hp⟩ := hq ((TauCeti.EnvelopingBimodule.of R A N).symm y.snd)
  refine ⟨TrivSqZeroExt.inl y.fst +
    TrivSqZeroExt.inr (TauCeti.EnvelopingBimodule.of R A P p), ?_⟩
  ext
  · simp [mapTrivSqZeroExtEnveloping_fst]
  · simp [mapTrivSqZeroExtEnveloping_snd, hp]

private theorem mapTrivSqZeroExtEnveloping_sq_zero {P N : Type*} [AddCommGroup P]
    [AddCommGroup N] [Module R P] [Module R N] [Module (A ⊗[R] Aᵐᵒᵖ) P] [Module (A ⊗[R] Aᵐᵒᵖ) N]
    [IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) P] [IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) N]
    (q : P →ₗ[A ⊗[R] Aᵐᵒᵖ] N)
    {x y : TrivSqZeroExt A (TauCeti.EnvelopingBimodule R A P)}
    (hx : mapTrivSqZeroExtEnveloping (R := R) q x = 0)
    (hy : mapTrivSqZeroExtEnveloping (R := R) q y = 0) : x * y = 0 := by
  have hxfst : x.fst = 0 := by
    simpa [mapTrivSqZeroExtEnveloping_fst] using congrArg TrivSqZeroExt.fst hx
  have hyfst : y.fst = 0 := by
    simpa [mapTrivSqZeroExtEnveloping_fst] using congrArg TrivSqZeroExt.fst hy
  ext <;> simp [hxfst, hyfst]

private theorem exists_enveloping_derivation_lift [Algebra.IsQuasiFree R A] {P N : Type*}
    [AddCommGroup P] [AddCommGroup N] [Module R P] [Module R N]
    [Module (A ⊗[R] Aᵐᵒᵖ) P] [Module (A ⊗[R] Aᵐᵒᵖ) N]
    [IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) P] [IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) N]
    (q : P →ₗ[A ⊗[R] Aᵐᵒᵖ] N) (hq : Function.Surjective q)
    (D : TauCeti.BimoduleDerivation R A (TauCeti.EnvelopingBimodule R A N)) :
    ∃ Dtilde : TauCeti.BimoduleDerivation R A (TauCeti.EnvelopingBimodule R A P),
      ∀ a : A, TauCeti.EnvelopingBimodule.of R A N
        (q ((TauCeti.EnvelopingBimodule.of R A P).symm (Dtilde a))) = D a := by
  let ψD : A →ₐ[R] TrivSqZeroExt A (TauCeti.EnvelopingBimodule R A N) :=
    (TauCeti.BimoduleDerivation.trivSqZeroExtSectionEquiv R A
      (TauCeti.EnvelopingBimodule R A N) D).1
  obtain ⟨ψtilde, hψtilde⟩ :=
    @Algebra.IsQuasiFree.exists_lift_elem R A _ _ _ _
      (TrivSqZeroExt A (TauCeti.EnvelopingBimodule R A P))
      (TrivSqZeroExt A (TauCeti.EnvelopingBimodule R A N))
      TrivSqZeroExt.ring _ TrivSqZeroExt.ring _
      (mapTrivSqZeroExtEnveloping (R := R) q)
      (mapTrivSqZeroExtEnveloping_surjective hq)
      (fun _ _ ↦ mapTrivSqZeroExtEnveloping_sq_zero q) ψD
  have hfst : (TrivSqZeroExt.fstHom R A (TauCeti.EnvelopingBimodule R A P)).comp ψtilde =
      AlgHom.id R A := by
    ext a
    simpa [ψD, mapTrivSqZeroExtEnveloping_fst] using
      congrArg TrivSqZeroExt.fst (DFunLike.congr_fun hψtilde a)
  refine ⟨(TauCeti.BimoduleDerivation.trivSqZeroExtSectionEquiv R A
    (TauCeti.EnvelopingBimodule R A P)).symm ⟨ψtilde, hfst⟩, fun a ↦ ?_⟩
  have hsnd := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun hψtilde a)
  rw [AlgHom.comp_apply, mapTrivSqZeroExtEnveloping_snd] at hsnd
  have hD : ψD a = TrivSqZeroExt.inl a + TrivSqZeroExt.inr (D a) :=
    TauCeti.BimoduleDerivation.trivSqZeroExtSectionEquiv_apply D a
  rw [hD, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] at hsnd
  simpa using hsnd

end ProjectiveRelativeOneForms

/-- If `A` is Cuntz–Quillen quasi-free over `R`, then its bimodule of relative universal one-forms
`TauCeti.RelativeOneForms R A` is projective as a left `(A ⊗[R] Aᵐᵒᵖ)`-module. -/
instance instModuleProjectiveRelativeOneForms (R A : Type*) [CommRing R] [Ring A]
    [Algebra R A] [Algebra.IsQuasiFree R A] :
    Module.Projective (A ⊗[R] Aᵐᵒᵖ) (TauCeti.RelativeOneForms R A) := by
  let q : (TauCeti.RelativeOneForms R A →₀ (A ⊗[R] Aᵐᵒᵖ)) →ₗ[A ⊗[R] Aᵐᵒᵖ]
      TauCeti.RelativeOneForms R A :=
    Finsupp.linearCombination (A ⊗[R] Aᵐᵒᵖ) fun x ↦ x
  have hq : Function.Surjective q := fun ω ↦ ⟨Finsupp.single ω 1, by
    change Finsupp.linearCombination (A ⊗[R] Aᵐᵒᵖ) (fun x ↦ x) (Finsupp.single ω 1) = ω
    rw [Finsupp.linearCombination_single, one_smul]⟩
  obtain ⟨Dtilde, hDtilde⟩ :=
    @exists_enveloping_derivation_lift R A _ _ _ _
      (TauCeti.RelativeOneForms R A →₀ (A ⊗[R] Aᵐᵒᵖ))
      (TauCeti.RelativeOneForms R A)
      Finsupp.instAddCommGroup (Submodule.addCommGroup _)
      _ _ _ _ _ _ q hq
      (TauCeti.RelativeOneForms.liftEquiv R A (TauCeti.RelativeOneForms R A) LinearMap.id)
  let s := (TauCeti.RelativeOneForms.liftEquiv R A
    (TauCeti.RelativeOneForms R A →₀ (A ⊗[R] Aᵐᵒᵖ))).symm Dtilde
  refine Module.Projective.of_split s q ?_
  apply TauCeti.RelativeOneForms.hom_ext
  intro a
  change q (s (TauCeti.RelativeOneForms.derivation R A a)) =
    TauCeti.RelativeOneForms.derivation R A a
  rw [show s (TauCeti.RelativeOneForms.derivation R A a) =
      (TauCeti.EnvelopingBimodule.of R A _).symm (Dtilde a) from
    TauCeti.RelativeOneForms.liftEquiv_symm_derivation R A _ Dtilde a]
  apply (TauCeti.EnvelopingBimodule.of R A (TauCeti.RelativeOneForms R A)).injective
  simpa using hDtilde a

end IsQuasiFree

namespace RelativeOneForms

/-- Universal lifting property of `TauCeti.RelativeOneForms R A` for a quasi-free `R`-algebra `A`
across any surjective `(A ⊗[R] Aᵐᵒᵖ)`-linear homomorphism `q : P →ₗ[A ⊗[R] Aᵐᵒᵖ] N`. -/
theorem exists_lift_of_isQuasiFree {R A P N : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Algebra.IsQuasiFree R A] [AddCommMonoid P] [AddCommMonoid N]
    [Module (A ⊗[R] Aᵐᵒᵖ) P] [Module (A ⊗[R] Aᵐᵒᵖ) N]
    (q : P →ₗ[A ⊗[R] Aᵐᵒᵖ] N) (hq : Function.Surjective q)
    (f : TauCeti.RelativeOneForms R A →ₗ[A ⊗[R] Aᵐᵒᵖ] N) :
    ∃ g : TauCeti.RelativeOneForms R A →ₗ[A ⊗[R] Aᵐᵒᵖ] P, q.comp g = f :=
  Module.projective_lifting_property q f hq

end RelativeOneForms

/-! ### Matrix permanence for quasi-free algebras -/

section MatrixQuasiFree

private theorem isIdempotentElem_sum_of_pairwise_mul_eq_zero {E ι : Type*} [Ring E]
    (s : Finset ι) {e : ι → E}
    (he : ∀ i ∈ s, IsIdempotentElem (e i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → e i * e j = 0) :
    IsIdempotentElem (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsIdempotentElem.zero]
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    have ha : IsIdempotentElem (e a) := he a (Finset.mem_insert_self a s)
    have hs : IsIdempotentElem (∑ i ∈ s, e i) :=
      ih (fun i hi ↦ he i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij ↦
          horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
    have hleft : e a * ∑ i ∈ s, e i = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i hi ↦ horth a (Finset.mem_insert_self a s) i
        (Finset.mem_insert_of_mem hi) (fun h ↦ has (h ▸ hi))
    have hright : (∑ i ∈ s, e i) * e a = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i hi ↦ horth i (Finset.mem_insert_of_mem hi) a
        (Finset.mem_insert_self a s) (fun h ↦ has (h ▸ hi))
    exact ha.add hs (by rw [hleft, hright, add_zero])

private theorem exists_lift_orthogonal_idempotents_fin :
    ∀ (m : ℕ) {R E B : Type*} [CommRing R] [Ring E] [Ring B] [Algebra R E] [Algebra R B]
      (p : E →ₐ[R] B), Function.Surjective p → TwoSidedIdeal.ker p.toRingHom ^ 2 = ⊥ →
      ∀ (b : Fin m → B), (∀ i, IsIdempotentElem (b i)) →
        (∀ i j, i ≠ j → b i * b j = 0) →
        ∃ e : Fin m → E, (∀ i, IsIdempotentElem (e i)) ∧ (∀ i, p (e i) = b i) ∧
          (∀ i j, i ≠ j → e i * e j = 0)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | m + 1, R, E, B, _, _, _, _, _, p, hp, hsq, b, hb, horth => by
    obtain ⟨e₀, he₀, hpe₀⟩ :=
      exists_isIdempotentElem_lift_of_ker_sq_eq_bot p.toRingHom hp hsq (hb 0)
    let hc := he₀.one_sub
    let hbc := he₀.one_sub.map p.toNonUnitalRingHom
    have hpe₀' : p e₀ = b 0 := hpe₀
    have hp_one_sub : p (1 - e₀) = 1 - b 0 := by rw [map_sub, map_one, hpe₀']
    have hmem_succ : ∀ k : Fin m,
        b k.succ ∈ Subsemigroup.corner (p.toNonUnitalRingHom (1 - e₀)) := fun k ↦ by
      rw [Subsemigroup.mem_corner_iff hbc]
      have h0k : b 0 * b k.succ = 0 := horth 0 k.succ (Fin.succ_ne_zero k).symm
      have hk0 : b k.succ * b 0 = 0 := horth k.succ 0 (Fin.succ_ne_zero k)
      change p (1 - e₀) * b k.succ = b k.succ ∧ b k.succ * p (1 - e₀) = b k.succ
      exact ⟨by rw [hp_one_sub, sub_mul, one_mul, h0k, sub_zero],
        by rw [hp_one_sub, mul_sub, mul_one, hk0, sub_zero]⟩
    let b' : Fin m → hbc.Corner := fun k ↦ ⟨b k.succ, hmem_succ k⟩
    have hb' : ∀ k : Fin m, IsIdempotentElem (b' k) := fun k ↦
      Subtype.ext (hb k.succ).eq
    have horth' : ∀ k l : Fin m, k ≠ l → b' k * b' l = 0 := fun k l hkl ↦
      Subtype.ext (horth k.succ l.succ (Fin.succ_inj.ne.mpr hkl))
    obtain ⟨e', he', hpe', horth_e'⟩ :=
      exists_lift_orthogonal_idempotents_fin m (hc.cornerAlgHom p)
        (hc.cornerAlgHom_surjective p hp) (hc.ker_cornerAlgHom_sq_eq_bot p hsq) b' hb' horth'
    refine ⟨Fin.cons e₀ (fun k ↦ (e' k).1), ?_, ?_, ?_⟩
    · refine Fin.cases he₀ fun k ↦ ?_
      change (e' k).1 * (e' k).1 = (e' k).1
      exact congrArg Subtype.val (he' k).eq
    · refine Fin.cases hpe₀ fun k ↦ ?_
      have hk := congrArg Subtype.val (hpe' k)
      rwa [hc.val_cornerAlgHom] at hk
    · refine Fin.cases ?_ (fun k ↦ Fin.cases ?_ fun l hkl ↦ ?_)
      · refine Fin.cases (fun h ↦ (h rfl).elim) fun l _ ↦ ?_
        change e₀ * (e' l).1 = 0
        rw [← hc.mul_corner_val (e' l), ← mul_assoc, he₀.mul_one_sub_self, zero_mul]
      · intro _
        change (e' k).1 * e₀ = 0
        rw [← hc.corner_val_mul (e' k), mul_assoc, he₀.one_sub_mul_self, mul_zero]
      · change (e' k).1 * (e' l).1 = 0
        exact congrArg Subtype.val (horth_e' k l fun h ↦ hkl (h ▸ rfl))

/-- Given a surjective `R`-algebra homomorphism `p : E →ₐ[R] B` with square-zero kernel and a
complete family of pairwise orthogonal idempotents `b : n → B` summing to `1`, there exists a
lifting to a complete family of pairwise orthogonal idempotents `e : n → E` summing to `1`. -/
theorem exists_lift_complete_orthogonal_idempotents
    {R E B n : Type*} [CommRing R] [Ring E] [Ring B] [Algebra R E] [Algebra R B]
    [Fintype n] (p : E →ₐ[R] B) (hp : Function.Surjective p)
    (hsq : TwoSidedIdeal.ker p.toRingHom ^ 2 = ⊥) (b : n → B)
    (hb : ∀ i, IsIdempotentElem (b i)) (horth : ∀ i j, i ≠ j → b i * b j = 0)
    (hsum : ∑ i : n, b i = 1) :
    ∃ e : n → E, (∀ i, IsIdempotentElem (e i)) ∧ (∀ i, p (e i) = b i) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧ ∑ i : n, e i = 1 := by
  classical
  let σ : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  obtain ⟨eFin, heFin, hpeFin, horthFin⟩ :=
    exists_lift_orthogonal_idempotents_fin (Fintype.card n) p hp hsq
      (fun k ↦ b (σ.symm k)) (fun k ↦ hb (σ.symm k))
      (fun k l hkl ↦ horth _ _ (σ.symm.injective.ne hkl))
  let e : n → E := fun i ↦ eFin (σ i)
  have he : ∀ i, IsIdempotentElem (e i) := fun i ↦ heFin (σ i)
  have hpe : ∀ i, p (e i) = b i := fun i ↦ by
    simpa [e] using hpeFin (σ i)
  have horth_e : ∀ i j, i ≠ j → e i * e j = 0 := fun i j hij ↦
    horthFin (σ i) (σ j) (σ.injective.ne hij)
  have hS_idem : IsIdempotentElem (∑ i : n, e i) :=
    isIdempotentElem_sum_of_pairwise_mul_eq_zero Finset.univ
      (fun i _ ↦ he i) (fun i _ j _ hij ↦ horth_e i j hij)
  let d : E := 1 - ∑ i : n, e i
  have hpd : d ∈ TwoSidedIdeal.ker p.toRingHom := by
    rw [TwoSidedIdeal.mem_ker]
    change p (1 - ∑ i : n, e i) = 0
    rw [map_sub, map_one, map_sum]
    simp only [hpe, hsum, sub_self]
  have hdd : d * d = 0 := (TwoSidedIdeal.sq_eq_bot_iff _).mp hsq d hpd d hpd
  have h1d : 1 - d = ∑ i : n, e i := sub_sub_cancel 1 _
  have hd0 : d = 0 := (IsIdempotentElem.one_sub_iff.mp (h1d.symm ▸ hS_idem)).eq.symm.trans hdd
  exact ⟨e, he, hpe, horth_e, (sub_eq_zero.mp hd0).symm⟩

/-- Given a surjective `R`-algebra homomorphism `p : E →ₐ[R] B` with square-zero kernel and a
complete system of matrix units `b : n → n → B` with base index `i₀ : n`, there exist lifted
orthogonal idempotents `e : n → E` summing to `1` together with lifted transition elements
`u v : n → E` satisfying `v i * u i = e i₀` and `u i * v i = e i`. -/
theorem exists_lift_matrix_units
    {R E B n : Type*} [CommRing R] [Ring E] [Ring B] [Algebra R E] [Algebra R B]
    [Fintype n] [DecidableEq n] (i₀ : n) (p : E →ₐ[R] B) (hp : Function.Surjective p)
    (hsq : TwoSidedIdeal.ker p.toRingHom ^ 2 = ⊥) (b : n → n → B)
    (hbmul : ∀ i j k l, b i j * b k l = if j = k then b i l else 0)
    (hbsum : ∑ i : n, b i i = 1) :
    ∃ (e : n → E) (_ : ∀ i, IsIdempotentElem (e i)) (u v : n → E),
      (∀ i, p (e i) = b i i) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧
      (∑ i : n, e i = 1) ∧
      (∀ i, e i * u i = u i ∧ u i * e i₀ = u i) ∧
      (∀ i, e i₀ * v i = v i ∧ v i * e i = v i) ∧
      (∀ i, p (u i) = b i i₀) ∧
      (∀ i, p (v i) = b i₀ i) ∧
      (∀ i, v i * u i = e i₀) ∧
      (∀ i, u i * v i = e i) := by
  have hb_idem : ∀ i, IsIdempotentElem (b i i) := fun i ↦ by
    rw [IsIdempotentElem, hbmul]; simp
  have hb_orth : ∀ i j, i ≠ j → b i i * b j j = 0 := fun i j hij ↦ by
    rw [hbmul]; simp [hij]
  obtain ⟨e, he, hpe, horth, hsum⟩ :=
    exists_lift_complete_orthogonal_idempotents p hp hsq (fun i ↦ b i i) hb_idem hb_orth hbsum
  let u₀ : n → E := fun i ↦ Function.surjInv hp (b i i₀)
  let v₀ : n → E := fun i ↦ Function.surjInv hp (b i₀ i)
  let u : n → E := fun i ↦ e i * u₀ i * e i₀
  let v' : n → E := fun i ↦ e i₀ * v₀ i * e i
  have hpu : ∀ i, p (u i) = b i i₀ := fun i ↦ by
    simp only [u, u₀, map_mul, hpe, Function.surjInv_eq hp, hbmul, ↓reduceIte]
  have hpv' : ∀ i, p (v' i) = b i₀ i := fun i ↦ by
    simp only [v', v₀, map_mul, hpe, Function.surjInv_eq hp, hbmul, ↓reduceIte]
  let k : n → E := fun i ↦ e i₀ - v' i * u i
  have hpk : ∀ i, k i ∈ TwoSidedIdeal.ker p.toRingHom := fun i ↦ by
    rw [TwoSidedIdeal.mem_ker]
    change p (e i₀ - v' i * u i) = 0
    simp only [map_sub, map_mul, hpe, hpv', hpu, hbmul, ↓reduceIte, sub_self]
  have hkk : ∀ i, k i * k i = 0 := fun i ↦
    (TwoSidedIdeal.sq_eq_bot_iff _).mp hsq (k i) (hpk i) (k i) (hpk i)
  have hk_left : ∀ i, e i₀ * k i = k i := fun i ↦ by
    simp only [k, mul_sub, (he i₀).eq, v', ← mul_assoc]
  have hk_right : ∀ i, k i * e i₀ = k i := fun i ↦ by
    simp only [k, sub_mul, (he i₀).eq, u, mul_assoc]
  let v : n → E := fun i ↦ (e i₀ + k i) * v' i
  have hpv : ∀ i, p (v i) = b i₀ i := fun i ↦ by
    have hk0 : p (k i) = 0 := (TwoSidedIdeal.mem_ker p.toRingHom).mp (hpk i)
    simp only [v, map_mul, map_add, hpe, hk0, add_zero, hpv', hbmul, ↓reduceIte]
  have hu_absorb : ∀ i, e i * u i = u i ∧ u i * e i₀ = u i := fun i ↦
    ⟨by simp only [u, ← mul_assoc, (he i).eq], by simp only [u, mul_assoc, (he i₀).eq]⟩
  have hv_absorb : ∀ i, e i₀ * v i = v i ∧ v i * e i = v i := fun i ↦ by
    refine ⟨?_, ?_⟩
    · simp only [v, ← mul_assoc, mul_add, (he i₀).eq, hk_left]
    · simp only [v, v', mul_assoc, (he i).eq]
  have hvu : ∀ i, v i * u i = e i₀ := fun i ↦ by
    have hv'u : v' i * u i = e i₀ - k i := by simp [k]
    calc
      v i * u i = (e i₀ + k i) * (v' i * u i) := by simp [v, mul_assoc]
      _ = (e i₀ + k i) * (e i₀ - k i) := by rw [hv'u]
      _ = e i₀ * e i₀ - e i₀ * k i + k i * e i₀ - k i * k i := by noncomm_ring
      _ = e i₀ := by rw [(he i₀).eq, hk_left, hk_right, hkk, sub_add_cancel, sub_zero]
  have huv : ∀ i, u i * v i = e i := fun i ↦ by
    have huv_idem : (u i * v i) * (u i * v i) = u i * v i := by
      calc
        (u i * v i) * (u i * v i) = u i * (v i * u i) * v i := by simp [mul_assoc]
        _ = u i * e i₀ * v i := by rw [hvu]
        _ = u i * v i := by rw [(hu_absorb i).2]
    let d : E := e i - u i * v i
    have hpd : d ∈ TwoSidedIdeal.ker p.toRingHom := by
      rw [TwoSidedIdeal.mem_ker]
      change p (e i - u i * v i) = 0
      simp only [map_sub, map_mul, hpe, hpu, hpv, hbmul, ↓reduceIte, sub_self]
    have hdd : d * d = 0 := (TwoSidedIdeal.sq_eq_bot_iff _).mp hsq d hpd d hpd
    have hd_left : e i * d = d := by
      simp only [d, mul_sub, (he i).eq, ← mul_assoc, (hu_absorb i).1]
    have hd_right : d * e i = d := by
      simp only [d, sub_mul, (he i).eq, mul_assoc, (hv_absorb i).2]
    have hcalc : (e i - d) * (e i - d) = e i - d := by
      simpa [d, sub_sub_cancel] using huv_idem
    have hexpand : (e i - d) * (e i - d) - (e i - d) = d * d - d := by
      calc
        (e i - d) * (e i - d) - (e i - d)
          = e i * e i - e i * d - d * e i + d * d - e i + d := by noncomm_ring
        _ = d * d - d := by rw [(he i).eq, hd_left, hd_right]; abel
    have h0 : d * d - d = 0 := by rw [← hexpand, hcalc, sub_self]
    rw [hdd, zero_sub, neg_eq_zero] at h0
    exact (sub_eq_zero.mp h0).symm
  exact ⟨e, he, u, v, hpe, horth, hsum, hu_absorb, hv_absorb, hpu, hpv, hvu, huv⟩

private noncomputable def matrixLiftAlgHom {R n A E : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] [Ring A] [Algebra R A] [Ring E] [Algebra R E]
    (i₀ : n) {e : n → E} (he : ∀ i, IsIdempotentElem (e i))
    (u v : n → E)
    (horth : ∀ i j, i ≠ j → e i * e j = 0)
    (hsum : ∑ i : n, e i = 1)
    (hu_abs : ∀ i, e i * u i = u i ∧ u i * e i₀ = u i)
    (hv_abs : ∀ i, e i₀ * v i = v i ∧ v i * e i = v i)
    (hvu : ∀ i, v i * u i = e i₀)
    (huv : ∀ i, u i * v i = e i)
    (γ : A →ₐ[R] (he i₀).Corner) : Matrix n n A →ₐ[R] E := by
  have hv_mul_u : ∀ j k : n, v j * u k = if j = k then e i₀ else 0 := fun j k ↦ by
    by_cases hjk : j = k
    · subst hjk; simp [hvu]
    · simp only [hjk, ↓reduceIte]
      rw [← (hv_abs j).2, ← (hu_abs k).1, mul_assoc (v j), ← mul_assoc (e j),
        horth j k hjk, zero_mul, mul_zero]
  let liftLin : Matrix n n A →ₗ[R] E :=
    { toFun M := ∑ i : n, ∑ j : n, u i * (γ (M i j)).1 * v j
      map_add' M N := by
        simp only [Matrix.add_apply, map_add, IsIdempotentElem.Corner.val_add, mul_add, add_mul,
          Finset.sum_add_distrib]
      map_smul' r M := by
        simp only [RingHom.id_apply, Matrix.smul_apply, AlgHom.map_smul_of_tower,
          IsIdempotentElem.Corner.val_smul, mul_smul_comm, smul_mul_assoc, Finset.smul_sum] }
  have hlift1 : liftLin 1 = 1 := by
    change (∑ i : n, ∑ j : n, u i * (γ ((1 : Matrix n n A) i j)).1 * v j) = 1
    have hrow : ∀ i : n,
        (∑ j : n, u i * (γ ((1 : Matrix n n A) i j)).1 * v j) = e i := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · rw [Matrix.one_apply_eq, map_one, IsIdempotentElem.Corner.val_one, (hu_abs i).2, huv]
      · intro j _ hji
        rw [Matrix.one_apply_ne (Ne.symm hji), map_zero, IsIdempotentElem.Corner.val_zero,
          mul_zero, zero_mul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp_rw [hrow]
    exact hsum
  have hlift_mul : ∀ M N : Matrix n n A, liftLin (M * N) = liftLin M * liftLin N := fun M N ↦ by
    have hterm : ∀ (i j k l : n),
        (u i * (γ (M i j)).1 * v j) * (u k * (γ (N k l)).1 * v l) =
          if j = k then u i * (γ (M i j * N j l)).1 * v l else 0 := fun i j k l ↦ by
      calc
        (u i * (γ (M i j)).1 * v j) * (u k * (γ (N k l)).1 * v l)
          = u i * (γ (M i j)).1 * (v j * u k) * (γ (N k l)).1 * v l := by simp [mul_assoc]
        _ = if j = k then u i * (γ (M i j * N j l)).1 * v l else 0 := by
          rw [hv_mul_u]
          split_ifs with hjk
          · subst hjk
            rw [mul_assoc (u i), (he i₀).corner_val_mul (γ (M i j)), map_mul,
              IsIdempotentElem.Corner.val_mul]
            simp [mul_assoc]
          · simp
    have hval_sum : ∀ (s : Finset n) (g : n → (he i₀).Corner),
        (∑ j ∈ s, g j).1 = ∑ j ∈ s, (g j).1 := fun s g ↦ by
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert x s hxs ih => rw [Finset.sum_insert hxs, Finset.sum_insert hxs, ← ih]; rfl
    calc
      liftLin (M * N)
        = ∑ i : n, ∑ l : n, ∑ j : n, u i * (γ (M i j * N j l)).1 * v l := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Matrix.mul_apply, map_sum, hval_sum, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i : n, ∑ j : n, ∑ l : n, u i * (γ (M i j * N j l)).1 * v l :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i : n, ∑ j : n, ∑ l : n, ∑ k : n,
            (if j = k then u i * (γ (M i j * N j l)).1 * v l else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun l _ ↦ ?_
          simp
      _ = ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
            (u i * (γ (M i j)).1 * v j) * (u k * (γ (N k l)).1 * v l) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
            (hterm i j k l).symm
      _ = liftLin M * liftLin N := by
          change _ = (∑ i : n, ∑ j : n, u i * (γ (M i j)).1 * v j) *
            (∑ k : n, ∑ l : n, u k * (γ (N k l)).1 * v l)
          simp_rw [Finset.sum_mul, Finset.mul_sum]
  exact AlgHom.ofLinearMap liftLin hlift1 hlift_mul

/-- If `A` is Cuntz–Quillen quasi-free over `R` and `n` is any finite index type, then the full
matrix algebra `Matrix n n A` is quasi-free over `R`. -/
instance instIsQuasiFreeMatrix (R n A : Type*) [CommRing R] [Fintype n] [DecidableEq n]
    [Ring A] [Algebra R A] [Algebra.IsQuasiFree R A] :
    Algebra.IsQuasiFree R (Matrix n n A) := by
  rw [Algebra.IsQuasiFree.iff_lifting]
  intro E B _ _ _ _ p hp hsq f
  rcases isEmpty_or_nonempty n with hEmpty | hne
  · have hMsub : Subsingleton (Matrix n n A) := inferInstance
    have hB10 : (1 : B) = 0 := by
      rw [← map_one f, Subsingleton.elim (1 : Matrix n n A) 0, map_zero]
    have h1ker : (1 : E) ∈ TwoSidedIdeal.ker p.toRingHom := by
      rw [TwoSidedIdeal.mem_ker]; exact (map_one p).trans hB10
    have hE10 : (1 : E) = 0 := by
      simpa using (TwoSidedIdeal.sq_eq_bot_iff _).mp hsq 1 h1ker 1 h1ker
    have : Subsingleton E := subsingleton_of_zero_eq_one hE10.symm
    have : Subsingleton B := subsingleton_of_zero_eq_one hB10.symm
    exact ⟨AlgHom.ofLinearMap 0 (Subsingleton.elim _ _) (fun _ _ ↦ Subsingleton.elim _ _),
      AlgHom.ext fun _ ↦ Subsingleton.elim _ _⟩
  · obtain ⟨i₀⟩ := hne
    let b : n → n → B := fun i j ↦ f (Matrix.single i j 1)
    have hbmul : ∀ i j k l, b i j * b k l = if j = k then b i l else 0 := fun i j k l ↦ by
      by_cases hjk : j = k
      · subst hjk
        simp [b, ← map_mul, Matrix.single_mul_single_same]
      · simp [b, ← map_mul, Matrix.single_mul_single_of_ne (1 : A) i j k hjk (1 : A), hjk]
    have hbsum : ∑ i : n, b i i = 1 := by
      simp only [b, ← map_sum]
      have h1 : (∑ i : n, Matrix.single i i (1 : A)) = 1 := by
        ext i j
        rw [Matrix.sum_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hxi; simp [Matrix.single, hxi]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        · simp only [hij, ↓reduceIte]
          exact Finset.sum_eq_zero fun x _ ↦ by
            by_cases hxi : x = i
            · subst hxi; simp [Matrix.single, hij]
            · simp [Matrix.single, hxi]
      rw [h1, map_one]
    obtain ⟨e, he, u, v, hpe, horth, hsum, hu_abs, hv_abs, hpu, hpv, hvu, huv⟩ :=
      exists_lift_matrix_units i₀ p hp hsq b hbmul hbsum
    let hb₀ : IsIdempotentElem (p (e i₀)) := (he i₀).map p.toNonUnitalRingHom
    let diagLinear : A →ₗ[R] Matrix n n A :=
      { toFun a := Matrix.single i₀ i₀ a
        map_add' x y := Matrix.single_add i₀ i₀ x y
        map_smul' r x := by
          ext i j; simp [Matrix.single, apply_ite (r • ·)] }
    let f₀ : A →ₐ[R] hb₀.Corner :=
      hb₀.algHomOfMapOne (f.toLinearMap ∘ₗ diagLinear)
        (by simp [diagLinear, b, hpe])
        (fun x y ↦ by
          change f (Matrix.single i₀ i₀ (x * y)) =
            f (Matrix.single i₀ i₀ x) * f (Matrix.single i₀ i₀ y)
          rw [← map_mul, Matrix.single_mul_single_same])
    obtain ⟨γ, hγ⟩ := Algebra.IsQuasiFree.exists_lift ((he i₀).cornerAlgHom p)
      ((he i₀).cornerAlgHom_surjective p hp) ((he i₀).ker_cornerAlgHom_sq_eq_bot p hsq) f₀
    have hγ_lift : ∀ a : A, p (γ a).1 = f (Matrix.single i₀ i₀ a) := fun a ↦ by
      have h := congrArg Subtype.val (DFunLike.congr_fun hγ a)
      rw [AlgHom.comp_apply, (he i₀).val_cornerAlgHom] at h
      exact h.trans (hb₀.val_algHomOfMapOne_apply _ _ _ a)
    let g : Matrix n n A →ₐ[R] E :=
      matrixLiftAlgHom i₀ he u v horth hsum hu_abs hv_abs hvu huv γ
    refine ⟨g, AlgHom.ext fun M ↦ ?_⟩
    have hM_decomp : M = ∑ i : n, ∑ j : n,
        Matrix.single i i₀ 1 * Matrix.single i₀ i₀ (M i j) * Matrix.single i₀ j 1 := by
      ext r s
      simp only [Matrix.sum_apply, Matrix.single_mul_single_same, one_mul, mul_one]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single s]
        · simp
        · intro j _ hjs; simp [Matrix.single, hjs]
        · intro hs; exact (hs (Finset.mem_univ s)).elim
      · intro i _ hir
        exact Finset.sum_eq_zero fun j _ ↦ by simp [Matrix.single, hir]
      · intro hr; exact (hr (Finset.mem_univ r)).elim
    change p (∑ i : n, ∑ j : n, u i * (γ (M i j)).1 * v j) = f M
    conv_rhs => rw [hM_decomp]
    simp only [map_sum, map_mul, hpu, hpv, hγ_lift, b]

end MatrixQuasiFree

/-! ### Rank-one specialization and Kontsevich–Rosenberg formal smoothness -/

namespace RepCoordRing

section RankOne
variable (R n A : Type*) [CommSemiring R] [Fintype n] [DecidableEq n] [Unique n]
  [Semiring A] [Algebra R A]

/-- When the matrix index type `n` has a unique element (`[Unique n]`), the representation
coordinate algebra `Algebra.RepCoordRing R n A` is canonically `R`-algebra isomorphic to the
commutative abelianization `Ring.Abelianization A`. -/
noncomputable def uniqueAlgEquiv :
    Algebra.RepCoordRing R n A ≃ₐ[R] Ring.Abelianization A :=
  let ρab : A →ₐ[R] Matrix n n (Ring.Abelianization A) :=
    { toFun a := Matrix.of fun _ _ ↦ Ring.Abelianization.mkAlgHom R A a
      map_one' := by
        ext i j; simp [Matrix.one_apply, Subsingleton.elim i j]
      map_mul' a b := by
        ext i j
        rw [Matrix.of_apply, map_mul, Matrix.mul_apply, Fintype.sum_unique]
        simp
      map_zero' := by ext i j; simp
      map_add' a b := by ext i j; simp
      commutes' r := by
        ext i j
        simp [Subsingleton.elim i j, Matrix.algebraMap_matrix_apply, AlgHom.commutes] }
  let toAb : Algebra.RepCoordRing R n A →ₐ[R] Ring.Abelianization A :=
    (Algebra.RepCoordRing.homEquiv R n A (Ring.Abelianization A)).symm ρab
  let coordHom : A →ₐ[R] Algebra.RepCoordRing R n A :=
    { toFun a := Algebra.RepCoordRing.coord R n a default default
      map_one' := by simp
      map_mul' a b := by
        rw [Algebra.RepCoordRing.coord_mul, Fintype.sum_unique]
      map_zero' := by simp
      map_add' a b := by simp
      commutes' r := by simp }
  let ofAb : Ring.Abelianization A →ₐ[R] Algebra.RepCoordRing R n A :=
    (Ring.Abelianization.liftAlgEquiv R A (Algebra.RepCoordRing R n A)).symm coordHom
  AlgEquiv.ofAlgHom toAb ofAb
    (by ext a; simp [toAb, ofAb, ρab, coordHom])
    (by
      ext a i j
      rw [Subsingleton.elim i default, Subsingleton.elim j default]
      simp [toAb, ofAb, ρab, coordHom])

section UniqueLemmas
variable {R n A}

/-- `uniqueAlgEquiv R n A` sends every coordinate `Algebra.RepCoordRing.coord R n a i j` to
`Ring.Abelianization.mkAlgHom R A a`. -/
@[simp, grind =] theorem uniqueAlgEquiv_coord (a : A) (i j : n) :
    uniqueAlgEquiv R n A (Algebra.RepCoordRing.coord R n a i j) =
      Ring.Abelianization.mkAlgHom R A a :=
  Algebra.RepCoordRing.homEquiv_symm_coord _ a i j

/-- `(uniqueAlgEquiv R n A).symm` sends `mkAlgHom R A a` to
`Algebra.RepCoordRing.coord R n a default default`. -/
@[simp, grind =] theorem uniqueAlgEquiv_symm_mkAlgHom (a : A) :
    (uniqueAlgEquiv R n A).symm (Ring.Abelianization.mkAlgHom R A a) =
      Algebra.RepCoordRing.coord R n a default default :=
  Ring.Abelianization.liftAlgEquiv_symm_mkAlgHom R A (Algebra.RepCoordRing R n A) _ a

/-- `(uniqueAlgEquiv R n A).symm` sends `Ring.Abelianization.mk A a` to
`Algebra.RepCoordRing.coord R n a default default`. -/
@[simp, grind =] theorem uniqueAlgEquiv_symm_mk (a : A) :
    (uniqueAlgEquiv R n A).symm (Ring.Abelianization.mk A a) =
      Algebra.RepCoordRing.coord R n a default default := by
  rw [← Ring.Abelianization.mkAlgHom_apply R A, uniqueAlgEquiv_symm_mkAlgHom]

/-- Uniqueness characterization of `uniqueAlgEquiv` on coordinates. -/
theorem eq_uniqueAlgEquiv_iff
    {φ : Algebra.RepCoordRing R n A →ₐ[R] Ring.Abelianization A} :
    φ = (uniqueAlgEquiv R n A).toAlgHom ↔
      ∀ (a : A) (i j : n),
        φ (Algebra.RepCoordRing.coord R n a i j) = Ring.Abelianization.mkAlgHom R A a :=
  ⟨fun h a i j ↦ h ▸ uniqueAlgEquiv_coord a i j,
    fun h ↦ Algebra.RepCoordRing.algHom_ext fun a i j ↦
      (h a i j).trans (uniqueAlgEquiv_coord a i j).symm⟩

end UniqueLemmas

end RankOne

section KontsevichRosenbergSmoothness

/-- **Kontsevich–Rosenberg commutative smoothness**: if an associative unital `R`-algebra `A` is
Cuntz–Quillen quasi-free over `R`, then for every finite matrix index type `n` its commutative
representation coordinate algebra `Algebra.RepCoordRing R n A` is formally smooth over `R`. -/
instance instFormallySmooth (R n A : Type*) [CommRing R] [Fintype n] [DecidableEq n]
    [Ring A] [Algebra R A] [Algebra.IsQuasiFree R A] :
    Algebra.FormallySmooth R (Algebra.RepCoordRing R n A) := by
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  intro B _ _ J hJ φbar
  let q : B →ₐ[R] B ⧸ J := Ideal.Quotient.mkₐ R J
  have hq_surj : Function.Surjective (q.mapMatrix : Matrix n n B →ₐ[R] Matrix n n (B ⧸ J)) :=
    fun Mbar ↦
    ⟨Matrix.of fun i j ↦ Function.surjInv Ideal.Quotient.mk_surjective (Mbar i j), by
      ext i j
      simpa [q] using Function.surjInv_eq Ideal.Quotient.mk_surjective (Mbar i j)⟩
  have hq_sq : ∀ X Y : Matrix n n B, q.mapMatrix X = 0 → q.mapMatrix Y = 0 → X * Y = 0 := by
    intro X Y hX hY
    have hXJ : ∀ i k : n, X i k ∈ J := fun i k ↦ by
      have h := congr($hX i k)
      simpa [q, Ideal.Quotient.eq_zero_iff_mem] using h
    have hYJ : ∀ k j : n, Y k j ∈ J := fun k j ↦ by
      have h := congr($hY k j)
      simpa [q, Ideal.Quotient.eq_zero_iff_mem] using h
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hsum : (∑ k : n, X i k * Y k j) ∈ J ^ 2 := by
      rw [sq]
      exact Submodule.sum_mem _ fun k _ ↦ Ideal.mul_mem_mul (hXJ i k) (hYJ k j)
    rwa [hJ, Ideal.mem_bot] at hsum
  obtain ⟨ρ, hρ⟩ := Algebra.IsQuasiFree.exists_lift_elem
    (q.mapMatrix : Matrix n n B →ₐ[R] Matrix n n (B ⧸ J)) hq_surj hq_sq
    (Algebra.RepCoordRing.homEquiv R n A (B ⧸ J) φbar)
  refine ⟨(Algebra.RepCoordRing.homEquiv R n A B).symm ρ, ?_⟩
  change q.comp ((Algebra.RepCoordRing.homEquiv R n A B).symm ρ) = φbar
  rw [Algebra.RepCoordRing.comp_homEquiv_symm, hρ, Equiv.symm_apply_apply]

end KontsevichRosenbergSmoothness

end RepCoordRing

/-! ### Concrete examples over `ℤ` -/

/-- `Matrix (Fin 2) (Fin 2) ℤ` is Cuntz–Quillen quasi-free over `ℤ`. -/
theorem isQuasiFree_int_matrix_fin_two :
    Algebra.IsQuasiFree ℤ (Matrix (Fin 2) (Fin 2) ℤ) := inferInstance

/-- `TauCeti.RelativeOneForms ℤ (Matrix (Fin 2) (Fin 2) ℤ)` is projective over its
enveloping algebra. -/
theorem projective_relativeOneForms_int_matrix_fin_two :
    Module.Projective
      (Matrix (Fin 2) (Fin 2) ℤ ⊗[ℤ] (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ)
      (TauCeti.RelativeOneForms ℤ (Matrix (Fin 2) (Fin 2) ℤ)) := inferInstance

/-- `Algebra.RepCoordRing ℤ (Fin 2) (FreeAlgebra ℤ (Fin 2))` is formally smooth over `ℤ`. -/
theorem formallySmooth_repCoordRing_int_fin_two_freeAlgebra :
    Algebra.FormallySmooth ℤ (Algebra.RepCoordRing ℤ (Fin 2) (FreeAlgebra ℤ (Fin 2))) :=
  inferInstance

private theorem not_exists_ringHom_zmod_two_zmod_four (g : ZMod 2 →+* ZMod 4) : False := by
  have h0 : (1 + 1 : ZMod 2) = 0 := by decide
  have hg := congrArg g h0
  rw [map_add, map_one, map_zero] at hg
  exact (by decide : (1 + 1 : ZMod 4) ≠ 0) hg

private def zmodFourToTwo : ZMod 4 →ₐ[ℤ] ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toIntAlgHom

private theorem zmodFourToTwo_surjective : Function.Surjective zmodFourToTwo :=
  ZMod.ringHom_surjective _

private theorem zmodFourToTwo_mul_eq_zero {x y : ZMod 4}
    (hx : zmodFourToTwo x = 0) (hy : zmodFourToTwo y = 0) : x * y = 0 := by
  fin_cases x <;> fin_cases y <;> revert hx hy <;> decide

/-- `ZMod 2` is not Cuntz–Quillen quasi-free over `ℤ`, since `ZMod 4 →+* ZMod 2` has
square-zero kernel `{0, 2}` and admits no ring section. -/
theorem not_isQuasiFree_int_zmod_two : ¬ Algebra.IsQuasiFree ℤ (ZMod 2) := by
  intro hqf
  obtain ⟨g, _⟩ := Algebra.IsQuasiFree.exists_lift_elem zmodFourToTwo zmodFourToTwo_surjective
    (fun _ _ ↦ zmodFourToTwo_mul_eq_zero) (AlgHom.id ℤ (ZMod 2))
  exact not_exists_ringHom_zmod_two_zmod_four g.toRingHom

private theorem not_formallySmooth_int_zmod_two : ¬ Algebra.FormallySmooth ℤ (ZMod 2) := by
  intro hfs
  have hnil : IsNilpotent (RingHom.ker (zmodFourToTwo : ZMod 4 →+* ZMod 2)) := by
    refine ⟨2, le_bot_iff.mp ?_⟩
    rw [sq, Ideal.mul_le]
    intro x hx y hy
    rw [RingHom.mem_ker] at hx hy
    rw [Ideal.mem_bot]
    exact zmodFourToTwo_mul_eq_zero hx hy
  let g := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id ℤ (ZMod 2)) zmodFourToTwo
    zmodFourToTwo_surjective hnil
  exact not_exists_ringHom_zmod_two_zmod_four g.toRingHom

/-- The rank-one representation coordinate algebra `Algebra.RepCoordRing ℤ (Fin 1) (ZMod 2)`
is not formally smooth over `ℤ`. -/
theorem RepCoordRing.not_formallySmooth_int_fin_one_zmod_two :
    ¬ Algebra.FormallySmooth ℤ (Algebra.RepCoordRing ℤ (Fin 1) (ZMod 2)) := by
  intro hfs
  let e1 : Algebra.RepCoordRing ℤ (Fin 1) (ZMod 2) ≃ₐ[ℤ] Ring.Abelianization (ZMod 2) :=
    RepCoordRing.uniqueAlgEquiv ℤ (Fin 1) (ZMod 2)
  let e2 : Ring.Abelianization (ZMod 2) ≃ₐ[ℤ] ZMod 2 :=
    AlgEquiv.ofAlgHom
      ((Ring.Abelianization.liftAlgEquiv ℤ (ZMod 2) (ZMod 2)).symm (AlgHom.id ℤ (ZMod 2)))
      (Ring.Abelianization.mkAlgHom ℤ (ZMod 2))
      (by ext x; simp)
      (by ext x; simp)
  exact not_formallySmooth_int_zmod_two (Algebra.FormallySmooth.of_equiv (e1.trans e2))

end PaperLib.RingTheory.Noncommutative
