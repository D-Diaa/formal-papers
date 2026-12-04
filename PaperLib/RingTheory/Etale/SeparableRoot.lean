/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Unramified.Basic

import TauCeti.RingTheory.AdjoinRoot.Separable
import TauCeti.RingTheory.Unramified.AdjoinRoot

/-!
# Separable Roots, Infinitesimal Rigidity, and Monogenic Unramified Algebras

This module develops separable roots `PaperLib.Polynomial.IsSeparableRoot`, separable generating
sets `PaperLib.Algebra.IsSeparableGeneratingSet`, multiplicative factor decompositions,
second-order Taylor remainders, nilpotent infinitesimal rigidity, the non-monic five-way
unramified equivalence for monogenic quotients `AdjoinRoot f`, and multi-generator subalgebra
unramifiedness.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Polynomial.IsSeparableRoot`: predicate asserting that `aeval β f = 0` and
  `aeval β f.derivative` is a unit in `B`.
- `PaperLib.Algebra.IsSeparableGeneratingSet`: predicate asserting that every generator in
  `S : Set L` is a separable root of some polynomial in `R[X]` intrinsically inside
  `Algebra.adjoin R S`.

## Main results

- `PaperLib.Polynomial.IsSeparableRoot.map_algHom`,
  `PaperLib.Polynomial.isSeparableRoot_algEquiv_iff`,
  `PaperLib.Polynomial.isSeparableRoot_map_algebraMap_iff`,
  `PaperLib.Polynomial.IsSeparableRoot.of_subalgebra_le`: functoriality and base change of
  separable roots.
- `PaperLib.Algebra.isSeparableGeneratingSet_empty`,
  `PaperLib.Algebra.isSeparableGeneratingSet_singleton_algebraMap`,
  `PaperLib.Algebra.isSeparableGeneratingSet_of_subset_range_algebraMap`,
  `PaperLib.Algebra.IsSeparableGeneratingSet.union`,
  `PaperLib.Algebra.isSeparableGeneratingSet_iUnion`,
  `PaperLib.Algebra.IsSeparableGeneratingSet.image_algEquiv`,
  `PaperLib.Algebra.isSeparableGeneratingSet_image_algEquiv_iff`: closure and invariance of
  separable generating sets.
- `PaperLib.Polynomial.isSeparableRoot_mul_iff_of_aeval_eq_zero`,
  `PaperLib.Polynomial.IsSeparableRoot.of_dvd`: factor decompositions and divisor descent.
- `PaperLib.Polynomial.exists_aeval_add_eq_add_mul_add_mul_sq`,
  `PaperLib.Polynomial.IsSeparableRoot.eq_of_aeval_eq_zero_of_isNilpotent_sub`,
  `PaperLib.Polynomial.IsSeparableRoot.eq_of_aeval_eq_zero_of_sq_sub_eq_zero`: second-order Taylor
  remainder and nilpotent infinitesimal rigidity.
- `PaperLib.AdjoinRoot.isSeparableRoot_root_iff`, `PaperLib.AdjoinRoot.formallyUnramified_iff`,
  `PaperLib.AdjoinRoot.unramified_iff`,
  `PaperLib.Polynomial.formallyUnramified_adjoinRoot_iff_separable`,
  `PaperLib.Polynomial.unramified_adjoinRoot_iff_separable`,
  `PaperLib.Polynomial.adjoinRoot_unramified_tfae`: non-monic five-way unramified equivalence for
  monogenic quotients `AdjoinRoot f`.
- `PaperLib.Algebra.IsSeparableGeneratingSet.formallyUnramified_adjoin`,
  `PaperLib.Algebra.IsSeparableGeneratingSet.unramified_adjoin_of_finite`,
  `PaperLib.Polynomial.Separable.formallyUnramified_adjoin_of_forall_aeval_eq_zero`,
  `PaperLib.Polynomial.Separable.unramified_adjoin_of_finite_of_forall_aeval_eq_zero`:
  multi-generator unramifiedness of adjoined subalgebras.
- `PaperLib.AdjoinRoot.unramified_X_sq_sub_X_int`,
  `PaperLib.Algebra.isSeparableGeneratingSet_prod_int`,
  `PaperLib.AdjoinRoot.not_formallyUnramified_X_sq_int`,
  `PaperLib.AdjoinRoot.not_formallyUnramified_X_sq_add_one_int`,
  `PaperLib.Polynomial.not_isSeparableRoot_X_sq_zero_int`,
  `PaperLib.Algebra.not_isSeparableGeneratingSet_dualNumber_eps_int`: separating witnesses over `ℤ`.

## References

* [N. Bourbaki, *Algebra. II. Chapters 4--7*][bourbaki1981] (1990), Elements of Mathematics,
  Springer-Verlag, Berlin, Ch. V, Section 7, ISBN 3-540-19375-8, MR1080964.
* [B. Iversen, *Generic Local Structure of the Morphisms in Commutative Algebra*][iversen] (2006),
  Lecture Notes in Mathematics 310, Ch. I, doi:10.1007/BFb0060790, ISBN 978-3-540-06137-3.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  Section 25, doi:10.1017/CBO9781139171762, ISBN 9781139171762.
* [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018),
  Tags 00UB, 00UM, 00UR, 00US, 00UT.

## Tags

separable root, formally unramified, unramified algebra, AdjoinRoot, Taylor remainder
-/

public section

open _root_.Polynomial

namespace PaperLib

/-! ### 1. Separable roots and separable generating sets -/

namespace Polynomial

section Defs

variable {R B : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]

/-- An element `β` of a commutative `R`-algebra `B` is a separable root of `f : R[X]` if `f`
vanishes at `β` and the formal derivative `f.derivative` evaluates to a unit of `B` at `β`. -/
@[expose] def IsSeparableRoot (f : R[X]) (β : B) : Prop :=
  aeval β f = 0 ∧ IsUnit (aeval β f.derivative)

/-- Definitional equality for `PaperLib.Polynomial.IsSeparableRoot`. -/
lemma isSeparableRoot_def (f : R[X]) (β : B) :
    IsSeparableRoot f β = (aeval β f = 0 ∧ IsUnit (aeval β f.derivative)) := rfl

/-- Unfolding characterization of `PaperLib.Polynomial.IsSeparableRoot`. -/
lemma isSeparableRoot_iff (f : R[X]) (β : B) :
    IsSeparableRoot f β ↔ aeval β f = 0 ∧ IsUnit (aeval β f.derivative) := Iff.rfl

/-- A separable root `β` of `f` satisfies `aeval β f = 0`. -/
lemma IsSeparableRoot.aeval_eq_zero {f : R[X]} {β : B} (h : IsSeparableRoot f β) :
    aeval β f = 0 := h.1

/-- At a separable root `β` of `f`, the evaluated derivative `aeval β f.derivative` is a unit. -/
lemma IsSeparableRoot.isUnit_aeval_derivative {f : R[X]} {β : B} (h : IsSeparableRoot f β) :
    IsUnit (aeval β f.derivative) := h.2

/-- A polynomial admitting a separable root in a nontrivial commutative `R`-algebra is nonzero. -/
lemma IsSeparableRoot.ne_zero [Nontrivial B] {f : R[X]} {β : B} (h : IsSeparableRoot f β) :
    f ≠ 0 := by
  rintro rfl
  have hu := h.isUnit_aeval_derivative
  rw [derivative_zero, map_zero] at hu
  exact not_isUnit_zero hu

end Defs

/-! ### 2. Functoriality, base change, factor decomposition, and Taylor rigidity -/

section Functoriality

variable {R A B C L : Type*}

/-- Separable roots push forward along any `R`-algebra homomorphism `φ : B →ₐ[R] C`. -/
lemma IsSeparableRoot.map_algHom [CommSemiring R] [CommSemiring B] [CommSemiring C]
    [Algebra R B] [Algebra R C] {f : R[X]} {β : B} (h : IsSeparableRoot f β)
    (φ : B →ₐ[R] C) :
    IsSeparableRoot f (φ β) := by
  rw [isSeparableRoot_iff]
  refine ⟨?_, ?_⟩
  · rw [aeval_algHom_apply, h.aeval_eq_zero, map_zero]
  · rw [aeval_algHom_apply]
    exact h.isUnit_aeval_derivative.map φ

/-- An `R`-algebra equivalence `e : B ≃ₐ[R] C` preserves and reflects separable roots. -/
@[simp]
lemma isSeparableRoot_algEquiv_iff [CommSemiring R] [CommSemiring B] [CommSemiring C]
    [Algebra R B] [Algebra R C] (e : B ≃ₐ[R] C) (f : R[X]) (β : B) :
    IsSeparableRoot f (e β) ↔ IsSeparableRoot f β :=
  ⟨fun h ↦ by simpa using h.map_algHom e.symm.toAlgHom, fun h ↦ h.map_algHom e.toAlgHom⟩

/-- Base-changing `f : R[X]` along `algebraMap R A` in a scalar tower `R → A → B` preserves and
reflects separable roots in `B`. -/
@[simp]
lemma isSeparableRoot_map_algebraMap_iff [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] (f : R[X]) (β : B) :
    IsSeparableRoot (f.map (algebraMap R A)) β ↔ IsSeparableRoot f β := by
  simp only [isSeparableRoot_iff, derivative_map, aeval_map_algebraMap]

/-- Enlarging an `R`-subalgebra `S₁ ≤ S₂` preserves separability of a root via
`Subalgebra.inclusion`. -/
lemma IsSeparableRoot.of_subalgebra_le [CommSemiring R] [CommSemiring L] [Algebra R L]
    {S₁ S₂ : Subalgebra R L} (hle : S₁ ≤ S₂) {f : R[X]} {x : S₁}
    (hx : IsSeparableRoot f x) :
    IsSeparableRoot f (Subalgebra.inclusion hle x) :=
  hx.map_algHom (Subalgebra.inclusion hle)

end Functoriality

section Factor

variable {R B : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]

/-- Multiplicative factor decomposition at a root of the left factor: if `aeval β g = 0`, then `β`
is a separable root of `g * h` if and only if `β` is a separable root of `g` and `aeval β h` is a
unit of `B`. -/
theorem isSeparableRoot_mul_iff_of_aeval_eq_zero {g h : R[X]} {β : B} (hg : aeval β g = 0) :
    IsSeparableRoot (g * h) β ↔ IsSeparableRoot g β ∧ IsUnit (aeval β h) := by
  have hprod : aeval β (g * h).derivative = aeval β g.derivative * aeval β h := by
    rw [derivative_mul, map_add, map_mul, map_mul, hg, zero_mul, add_zero]
  simp only [isSeparableRoot_iff, map_mul, hg, zero_mul, true_and, hprod, IsUnit.mul_iff]

/-- If `aeval β g = 0` and `β` is a separable root of `g * h`, then `β` is a separable root of
`g`. -/
lemma IsSeparableRoot.of_mul_left {g h : R[X]} {β : B} (hg : aeval β g = 0)
    (hgh : IsSeparableRoot (g * h) β) : IsSeparableRoot g β :=
  ((isSeparableRoot_mul_iff_of_aeval_eq_zero hg).mp hgh).1

/-- If `aeval β g = 0` and `β` is a separable root of `g * h`, then `aeval β h` is a unit. -/
lemma IsSeparableRoot.isUnit_aeval_right_of_mul {g h : R[X]} {β : B} (hg : aeval β g = 0)
    (hgh : IsSeparableRoot (g * h) β) : IsUnit (aeval β h) :=
  ((isSeparableRoot_mul_iff_of_aeval_eq_zero hg).mp hgh).2

/-- Multiplying a polynomial on the right by `h` whose evaluation at `β` is a unit preserves a
separable root `β`. -/
lemma IsSeparableRoot.mul_right_of_isUnit_aeval {g h : R[X]} {β : B}
    (hg : IsSeparableRoot g β) (hh : IsUnit (aeval β h)) : IsSeparableRoot (g * h) β :=
  (isSeparableRoot_mul_iff_of_aeval_eq_zero hg.aeval_eq_zero).mpr ⟨hg, hh⟩

/-- Divisor descent for separable roots: if `g ∣ f`, `aeval β g = 0`, and `β` is a separable
root of `f`, then `β` is a separable root of `g`. -/
lemma IsSeparableRoot.of_dvd {g f : R[X]} {β : B} (hdvd : g ∣ f) (hg : aeval β g = 0)
    (hf : IsSeparableRoot f β) : IsSeparableRoot g β := by
  obtain ⟨h, rfl⟩ := hdvd
  exact hf.of_mul_left hg

end Factor

section Taylor

/-- Second-order Taylor remainder identity for polynomial evaluation: for any `f : R[X]` and
elements `x, δ` of a commutative `R`-algebra `C`, there exists `q : C` such that
`aeval (x + δ) f = aeval x f + aeval x f.derivative * δ + q * δ ^ 2`. -/
theorem exists_aeval_add_eq_add_mul_add_mul_sq {R C : Type*} [CommRing R] [CommRing C]
    [Algebra R C] (f : R[X]) (x δ : C) :
    ∃ q : C, aeval (x + δ) f = aeval x f + aeval x f.derivative * δ + q * δ ^ 2 := by
  obtain ⟨q, hq⟩ := exists_mul_sq_add_linear_part_eq_eval_add (f.map (algebraMap R C)) x δ
  refine ⟨q, ?_⟩
  rw [← eval_map_algebraMap, ← hq, eval_map_algebraMap, derivative_map, eval_map_algebraMap]
  ring

/-- Nilpotent infinitesimal rigidity of a separable root: if `b₂` is a separable root of `f`,
`aeval b₁ f = 0`, and `b₁ - b₂` is nilpotent in `C`, then `b₁ = b₂`. -/
theorem IsSeparableRoot.eq_of_aeval_eq_zero_of_isNilpotent_sub {R C : Type*} [CommRing R]
    [CommRing C] [Algebra R C] {f : R[X]} {b₁ b₂ : C}
    (hb₂ : IsSeparableRoot f b₂) (hb₁ : aeval b₁ f = 0) (hnil : IsNilpotent (b₁ - b₂)) :
    b₁ = b₂ := by
  obtain ⟨q, hq⟩ := exists_aeval_add_eq_add_mul_add_mul_sq f b₂ (b₁ - b₂)
  rw [add_sub_cancel, hb₁, hb₂.aeval_eq_zero, zero_add] at hq
  have hmul : (aeval b₂ f.derivative + q * (b₁ - b₂)) * (b₁ - b₂) = 0 := by
    linear_combination -hq
  have hu : IsUnit (aeval b₂ f.derivative + q * (b₁ - b₂)) :=
    ((Commute.all q (b₁ - b₂)).isNilpotent_mul_left hnil).isUnit_add_left_of_commute
      hb₂.isUnit_aeval_derivative (Commute.all _ _)
  exact sub_eq_zero.mp (hu.mul_right_eq_zero.mp hmul)

/-- Square-zero infinitesimal rigidity of a separable root: if `b₂` is a separable root of `f`,
`aeval b₁ f = 0`, and `(b₁ - b₂) ^ 2 = 0`, then `b₁ = b₂`. -/
theorem IsSeparableRoot.eq_of_aeval_eq_zero_of_sq_sub_eq_zero {R C : Type*} [CommRing R]
    [CommRing C] [Algebra R C] {f : R[X]} {b₁ b₂ : C}
    (hb₂ : IsSeparableRoot f b₂) (hb₁ : aeval b₁ f = 0) (hsq : (b₁ - b₂) ^ 2 = 0) :
    b₁ = b₂ :=
  hb₂.eq_of_aeval_eq_zero_of_isNilpotent_sub hb₁ ⟨2, hsq⟩

/-- Helper factoring the square-zero lift-uniqueness step at a separable root. -/
private lemma IsSeparableRoot.algHom_apply_eq_of_comp_quotient {R A C : Type*}
    [CommRing R] [CommRing A] [CommRing C] [Algebra R A] [Algebra R C]
    {f : R[X]} {b : A} (hb : IsSeparableRoot f b) {I : Ideal C} (hI : I ^ 2 = ⊥)
    {g₁ g₂ : A →ₐ[R] C}
    (heq : (Ideal.Quotient.mkₐ R I).comp g₁ = (Ideal.Quotient.mkₐ R I).comp g₂) :
    g₁ b = g₂ b := by
  have hb₂ : IsSeparableRoot f (g₂ b) := hb.map_algHom g₂
  have hb₁ : aeval (g₁ b) f = 0 := (hb.map_algHom g₁).aeval_eq_zero
  have hmem : g₁ b - g₂ b ∈ I := by
    rw [← Ideal.Quotient.eq]
    exact AlgHom.congr_fun heq b
  have hsq : (g₁ b - g₂ b) ^ 2 = 0 := by
    rw [← Ideal.mem_bot, ← hI]
    exact Ideal.pow_mem_pow hmem 2
  exact hb₂.eq_of_aeval_eq_zero_of_sq_sub_eq_zero hb₁ hsq

end Taylor

end Polynomial

namespace Algebra

section GeneratingSetDefs

variable (R : Type*) {L : Type*} [CommSemiring R] [CommSemiring L] [Algebra R L]

/-- A subset `S : Set L` of a commutative `R`-algebra `L` is a separable generating set over `R`
if every element `β ∈ S`, viewed inside the generated subalgebra `Algebra.adjoin R S`, is a
separable root of some polynomial `f : R[X]`. -/
@[expose] def IsSeparableGeneratingSet (S : Set L) : Prop :=
  ∀ β (hβ : β ∈ S), ∃ f : R[X],
    Polynomial.IsSeparableRoot f
      (⟨β, _root_.Algebra.subset_adjoin hβ⟩ : _root_.Algebra.adjoin R S)

/-- Definitional equality for `PaperLib.Algebra.IsSeparableGeneratingSet`. -/
lemma isSeparableGeneratingSet_def (S : Set L) :
    IsSeparableGeneratingSet R S = ∀ β (hβ : β ∈ S), ∃ f : R[X],
      Polynomial.IsSeparableRoot f
        (⟨β, _root_.Algebra.subset_adjoin hβ⟩ : _root_.Algebra.adjoin R S) := rfl

/-- Unfolding characterization of `PaperLib.Algebra.IsSeparableGeneratingSet`. -/
lemma isSeparableGeneratingSet_iff (S : Set L) :
    IsSeparableGeneratingSet R S ↔ ∀ β (hβ : β ∈ S), ∃ f : R[X],
      Polynomial.IsSeparableRoot f
        (⟨β, _root_.Algebra.subset_adjoin hβ⟩ : _root_.Algebra.adjoin R S) :=
  Iff.rfl

/-- The empty set is a separable generating set over any commutative semiring `R`. -/
@[simp]
lemma isSeparableGeneratingSet_empty : IsSeparableGeneratingSet R (∅ : Set L) := by
  intro β hβ
  cases hβ

end GeneratingSetDefs

section GeneratingSetClosure

/-- Every subset contained in the range of `algebraMap R L` is a separable generating set over a
commutative ring `R`, witnessed by linear polynomials `X - C r`. -/
lemma isSeparableGeneratingSet_of_subset_range_algebraMap {R L : Type*} [CommRing R] [CommRing L]
    [Algebra R L] {S : Set L} (hS : S ⊆ Set.range (algebraMap R L)) :
    IsSeparableGeneratingSet R S := by
  intro β hβ
  obtain ⟨r, rfl⟩ := hS hβ
  refine ⟨X - C r, ?_⟩
  rw [Polynomial.isSeparableRoot_iff]
  have halg :
      (⟨algebraMap R L r, _root_.Algebra.subset_adjoin hβ⟩ : _root_.Algebra.adjoin R S) =
        algebraMap R (_root_.Algebra.adjoin R S) r := Subtype.ext rfl
  rw [halg]
  refine ⟨by simp, ?_⟩
  rw [derivative_sub, derivative_X, derivative_C, sub_zero, map_one]
  exact isUnit_one

/-- A singleton `{algebraMap R L r}` in the image of the base ring is a separable generating
set. -/
lemma isSeparableGeneratingSet_singleton_algebraMap {R L : Type*} [CommRing R] [CommRing L]
    [Algebra R L] (r : R) :
    IsSeparableGeneratingSet R ({algebraMap R L r} : Set L) :=
  isSeparableGeneratingSet_of_subset_range_algebraMap (Set.singleton_subset_iff.mpr ⟨r, rfl⟩)

/-- Separable generating sets are closed under binary unions. -/
lemma IsSeparableGeneratingSet.union {R L : Type*} [CommSemiring R] [CommSemiring L] [Algebra R L]
    {S₁ S₂ : Set L} (h₁ : IsSeparableGeneratingSet R S₁)
    (h₂ : IsSeparableGeneratingSet R S₂) :
    IsSeparableGeneratingSet R (S₁ ∪ S₂) := by
  intro β hβ
  rcases hβ with hβ₁ | hβ₂
  · obtain ⟨f, hf⟩ := h₁ β hβ₁
    exact ⟨f, hf.of_subalgebra_le (_root_.Algebra.adjoin_mono Set.subset_union_left)⟩
  · obtain ⟨f, hf⟩ := h₂ β hβ₂
    exact ⟨f, hf.of_subalgebra_le (_root_.Algebra.adjoin_mono Set.subset_union_right)⟩

/-- Separable generating sets are closed under arbitrary indexed unions. -/
lemma isSeparableGeneratingSet_iUnion {R L ι : Type*} [CommSemiring R] [CommSemiring L]
    [Algebra R L] {S : ι → Set L} (hS : ∀ i, IsSeparableGeneratingSet R (S i)) :
    IsSeparableGeneratingSet R (⋃ i, S i) := by
  intro β hβ
  obtain ⟨i, hβi⟩ := Set.mem_iUnion.mp hβ
  obtain ⟨f, hf⟩ := hS i β hβi
  exact ⟨f, hf.of_subalgebra_le (_root_.Algebra.adjoin_mono (Set.subset_iUnion S i))⟩

/-- Separable generating sets push forward along `R`-algebra equivalences `e : L ≃ₐ[R] L'`. -/
lemma IsSeparableGeneratingSet.image_algEquiv {R L L' : Type*} [CommSemiring R] [CommSemiring L]
    [CommSemiring L'] [Algebra R L] [Algebra R L'] {S : Set L}
    (hS : IsSeparableGeneratingSet R S) (e : L ≃ₐ[R] L') :
    IsSeparableGeneratingSet R (e '' S) := by
  intro γ hγ
  obtain ⟨β, hβ, rfl⟩ := hγ
  obtain ⟨f, hf⟩ := hS β hβ
  have heq : (_root_.Algebra.adjoin R S).map e.toAlgHom = _root_.Algebra.adjoin R (e '' S) :=
    (_root_.Algebra.adjoin_image R e.toAlgHom S).symm
  let φ : _root_.Algebra.adjoin R S →ₐ[R] _root_.Algebra.adjoin R (e '' S) :=
    (Subalgebra.equivOfEq _ _ heq).toAlgHom.comp
      (e.subalgebraMap (_root_.Algebra.adjoin R S)).toAlgHom
  refine ⟨f, ?_⟩
  have hφ : φ ⟨β, _root_.Algebra.subset_adjoin hβ⟩ =
      ⟨e β, _root_.Algebra.subset_adjoin (Set.mem_image_of_mem e hβ)⟩ := Subtype.ext rfl
  exact hφ ▸ hf.map_algHom φ

/-- An `R`-algebra equivalence `e : L ≃ₐ[R] L'` preserves and reflects separable generating
sets. -/
@[simp]
lemma isSeparableGeneratingSet_image_algEquiv_iff {R L L' : Type*} [CommSemiring R]
    [CommSemiring L] [CommSemiring L'] [Algebra R L] [Algebra R L']
    (e : L ≃ₐ[R] L') (S : Set L) :
    IsSeparableGeneratingSet R (e '' S) ↔ IsSeparableGeneratingSet R S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_algEquiv e⟩
  have himg : e.symm '' (e '' S) = S := by ext x; simp
  exact himg ▸ h.image_algEquiv e.symm

end GeneratingSetClosure

end Algebra

/-! ### 3. Monogenic quotients and multi-generator subalgebra unramifiedness -/

namespace AdjoinRoot

section Monogenic

variable {R : Type*} [CommRing R] {f : R[X]}

/-- The canonical generator `AdjoinRoot.root f` is a separable root of `f` if and only if
`AdjoinRoot.mk f f.derivative` is a unit in `AdjoinRoot f`. -/
theorem isSeparableRoot_root_iff :
    Polynomial.IsSeparableRoot f (_root_.AdjoinRoot.root f) ↔
      IsUnit (_root_.AdjoinRoot.mk f f.derivative) := by
  simp [Polynomial.isSeparableRoot_iff]

/-- Non-monic characterization of formal unramifiedness for monogenic algebras: `AdjoinRoot f` is
formally unramified over `R` if and only if `AdjoinRoot.mk f f.derivative` is a unit. -/
theorem formallyUnramified_iff :
    _root_.Algebra.FormallyUnramified R (_root_.AdjoinRoot f) ↔
      IsUnit (_root_.AdjoinRoot.mk f f.derivative) := by
  refine ⟨fun _ ↦ f.isUnit_mk_derivative_of_formallyUnramified_adjoinRoot, fun hu ↦ ?_⟩
  have hroot : Polynomial.IsSeparableRoot f (_root_.AdjoinRoot.root f) :=
    isSeparableRoot_root_iff.mpr hu
  rw [_root_.Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ I hI g₁ g₂ heq
  apply _root_.AdjoinRoot.algHom_ext
  exact hroot.algHom_apply_eq_of_comp_quotient hI heq

/-- Non-monic characterization of unramifiedness for monogenic algebras: `AdjoinRoot f` is
unramified over `R` if and only if `AdjoinRoot.mk f f.derivative` is a unit. -/
theorem unramified_iff :
    _root_.Algebra.Unramified R (_root_.AdjoinRoot f) ↔
      IsUnit (_root_.AdjoinRoot.mk f f.derivative) := by
  refine ⟨fun h ↦ formallyUnramified_iff.mp h.formallyUnramified, fun hu ↦ ?_⟩
  have : _root_.Algebra.FormallyUnramified R (_root_.AdjoinRoot f) :=
    formallyUnramified_iff.mpr hu
  exact ⟨this, inferInstance⟩

end Monogenic

end AdjoinRoot

namespace Polynomial

section AdjoinRootEquiv

variable {R : Type*} [CommRing R]

/-- For any polynomial `f : R[X]` (without assuming monicity), `AdjoinRoot f` is formally
unramified over `R` if and only if `f` is separable (`IsCoprime f f.derivative`). -/
theorem formallyUnramified_adjoinRoot_iff_separable {f : R[X]} :
    _root_.Algebra.FormallyUnramified R (_root_.AdjoinRoot f) ↔ f.Separable :=
  AdjoinRoot.formallyUnramified_iff.trans separable_iff_isUnit_mk_derivative.symm

/-- For any polynomial `f : R[X]` (without assuming monicity), `AdjoinRoot f` is unramified over
`R` if and only if `f` is separable (`IsCoprime f f.derivative`). -/
theorem unramified_adjoinRoot_iff_separable {f : R[X]} :
    _root_.Algebra.Unramified R (_root_.AdjoinRoot f) ↔ f.Separable :=
  AdjoinRoot.unramified_iff.trans separable_iff_isUnit_mk_derivative.symm

/-- Five-way equivalence for a monogenic `R`-algebra `AdjoinRoot f` without monicity assumptions:
formal unramifiedness, unramifiedness, invertibility of `f'` modulo `f`, separability of the
universal root `AdjoinRoot.root f`, and ring-theoretic separability `f.Separable`. -/
theorem adjoinRoot_unramified_tfae (f : R[X]) :
    List.TFAE
      [_root_.Algebra.FormallyUnramified R (_root_.AdjoinRoot f),
       _root_.Algebra.Unramified R (_root_.AdjoinRoot f),
       IsUnit (_root_.AdjoinRoot.mk f f.derivative),
       IsSeparableRoot f (_root_.AdjoinRoot.root f),
       f.Separable] := by
  tfae_have 1 ↔ 3 := AdjoinRoot.formallyUnramified_iff
  tfae_have 2 ↔ 3 := AdjoinRoot.unramified_iff
  tfae_have 4 ↔ 3 := AdjoinRoot.isSeparableRoot_root_iff
  tfae_have 5 ↔ 3 := separable_iff_isUnit_mk_derivative
  tfae_finish

end AdjoinRootEquiv

end Polynomial

namespace Algebra

section SubalgebraUnramified

variable {R L : Type*} [CommRing R] [CommRing L] [Algebra R L]

/-- Any `R`-subalgebra `Algebra.adjoin R S` generated by a separable generating set `S` is formally
unramified over `R`. -/
theorem IsSeparableGeneratingSet.formallyUnramified_adjoin {S : Set L}
    (hS : IsSeparableGeneratingSet R S) :
    _root_.Algebra.FormallyUnramified R (_root_.Algebra.adjoin R S) := by
  rw [_root_.Algebra.FormallyUnramified.iff_comp_injective]
  intro C _ _ I hI g₁ g₂ heq
  have hgen :
      ∀ β (hβ : β ∈ S),
        g₁ ⟨β, _root_.Algebra.subset_adjoin hβ⟩ = g₂ ⟨β, _root_.Algebra.subset_adjoin hβ⟩ := by
    intro β hβ
    obtain ⟨f, hf⟩ := hS β hβ
    exact hf.algHom_apply_eq_of_comp_quotient hI heq
  ext ⟨x, hx⟩
  induction hx using _root_.Algebra.adjoin_induction with
  | mem β hβ => exact hgen β hβ
  | algebraMap r =>
    change g₁ (algebraMap R (_root_.Algebra.adjoin R S) r) =
      g₂ (algebraMap R (_root_.Algebra.adjoin R S) r)
    rw [g₁.commutes, g₂.commutes]
  | add x y hx hy ihx ihy =>
    change g₁ (⟨x, hx⟩ + ⟨y, hy⟩) = g₂ (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    change g₁ (⟨x, hx⟩ * ⟨y, hy⟩) = g₂ (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [map_mul, map_mul, ihx, ihy]

/-- Any `R`-subalgebra `Algebra.adjoin R S` generated by a finite separable generating set `S` is
unramified over `R`. -/
theorem IsSeparableGeneratingSet.unramified_adjoin_of_finite {S : Set L}
    (hS : IsSeparableGeneratingSet R S) (hfin : S.Finite) :
    _root_.Algebra.Unramified R (_root_.Algebra.adjoin R S) :=
  ⟨hS.formallyUnramified_adjoin, _root_.Algebra.FiniteType.adjoin_of_finite hfin⟩

end SubalgebraUnramified

end Algebra

namespace Polynomial

section SeparableToUnramified

/-- Every root `β` of a separable polynomial `f : R[X]` in a commutative `R`-algebra `B` is a
separable root of `f`. -/
lemma Separable.isSeparableRoot_of_aeval_eq_zero {R B : Type*} [CommSemiring R] [CommSemiring B]
    [Algebra R B] {f : R[X]} (hf : f.Separable) {β : B} (hβ : aeval β f = 0) :
    IsSeparableRoot f β := by
  obtain ⟨a, b, hab⟩ := hf
  refine ⟨hβ, IsUnit.of_mul_eq_one (aeval β b) ?_⟩
  have heval := congrArg (aeval β) hab
  rw [map_add, map_mul, map_mul, hβ, mul_zero, zero_add, map_one, mul_comm] at heval
  exact heval

/-- If every element of `S : Set L` is a root of a fixed separable polynomial `f : R[X]`, then `S`
is a separable generating set over `R`. -/
lemma Separable.isSeparableGeneratingSet_of_forall_aeval_eq_zero {R L : Type*} [CommSemiring R]
    [CommSemiring L] [Algebra R L] {f : R[X]} (hf : f.Separable) {S : Set L}
    (hS : ∀ β ∈ S, aeval β f = 0) :
    Algebra.IsSeparableGeneratingSet R S := by
  intro β hβ
  refine ⟨f, Separable.isSeparableRoot_of_aeval_eq_zero hf ?_⟩
  apply Subtype.ext
  change ((_root_.Algebra.adjoin R S).val
    (aeval ⟨β, _root_.Algebra.subset_adjoin hβ⟩ f)) = 0
  rw [← aeval_algHom_apply]
  exact hS β hβ

/-- If every element of `S : Set L` is a root of a fixed separable polynomial `f : R[X]`, then
`Algebra.adjoin R S` is formally unramified over `R`. -/
theorem Separable.formallyUnramified_adjoin_of_forall_aeval_eq_zero {R L : Type*} [CommRing R]
    [CommRing L] [Algebra R L] {f : R[X]} (hf : f.Separable) {S : Set L}
    (hS : ∀ β ∈ S, aeval β f = 0) :
    _root_.Algebra.FormallyUnramified R (_root_.Algebra.adjoin R S) :=
  (Separable.isSeparableGeneratingSet_of_forall_aeval_eq_zero hf hS).formallyUnramified_adjoin

/-- If every element of a finite set `S : Set L` is a root of a fixed separable polynomial
`f : R[X]`, then `Algebra.adjoin R S` is unramified over `R`. -/
theorem Separable.unramified_adjoin_of_finite_of_forall_aeval_eq_zero {R L : Type*} [CommRing R]
    [CommRing L] [Algebra R L] {f : R[X]} (hf : f.Separable) {S : Set L} (hfin : S.Finite)
    (hS : ∀ β ∈ S, aeval β f = 0) :
    _root_.Algebra.Unramified R (_root_.Algebra.adjoin R S) :=
  (Separable.isSeparableGeneratingSet_of_forall_aeval_eq_zero hf hS).unramified_adjoin_of_finite
    hfin

end SeparableToUnramified

end Polynomial

/-! ### 4. Concrete positive and negative separating witnesses over `ℤ` -/

section Witnesses

/-- The idempotent polynomial `X ^ 2 - X` over `ℤ` is separable, witnessed by the Bézout identity
`(-4) * (X ^ 2 - X) + (2 * X - 1) * (2 * X - 1) = 1`. -/
theorem Polynomial.separable_X_sq_sub_X_int : (X ^ 2 - X : ℤ[X]).Separable := by
  refine ⟨-4, 2 * X - 1, ?_⟩
  rw [derivative_sub, derivative_X_pow, derivative_X, C_eq_natCast]
  ring

/-- Positive witness: `AdjoinRoot (X ^ 2 - X : ℤ[X])` is unramified over `ℤ`. -/
theorem AdjoinRoot.unramified_X_sq_sub_X_int :
    _root_.Algebra.Unramified ℤ (_root_.AdjoinRoot (X ^ 2 - X : ℤ[X])) :=
  Polynomial.unramified_adjoinRoot_iff_separable.mpr Polynomial.separable_X_sq_sub_X_int

/-- Positive witness: `1 : ℤ` is a separable root of `X ^ 2 - X : ℤ[X]`. -/
theorem Polynomial.isSeparableRoot_X_sq_sub_X_one_int :
    Polynomial.IsSeparableRoot (X ^ 2 - X : ℤ[X]) (1 : ℤ) :=
  Polynomial.Separable.isSeparableRoot_of_aeval_eq_zero Polynomial.separable_X_sq_sub_X_int
    (by simp)

/-- Positive witness: the idempotent generator `{(1, 0)}` in `ℤ × ℤ` forms a separable
generating set over `ℤ`. -/
theorem Algebra.isSeparableGeneratingSet_prod_int :
    Algebra.IsSeparableGeneratingSet ℤ ({((1 : ℤ), (0 : ℤ))} : Set (ℤ × ℤ)) := by
  refine Polynomial.Separable.isSeparableGeneratingSet_of_forall_aeval_eq_zero
    Polynomial.separable_X_sq_sub_X_int ?_
  intro β hβ
  rw [Set.mem_singleton_iff] at hβ
  subst hβ
  ext <;> simp

/-- Negative witness: the dual-number quotient `AdjoinRoot (X ^ 2 : ℤ[X])` is not formally
unramified over `ℤ`. -/
theorem AdjoinRoot.not_formallyUnramified_X_sq_int :
    ¬ _root_.Algebra.FormallyUnramified ℤ (_root_.AdjoinRoot (X ^ 2 : ℤ[X])) := by
  intro h
  obtain ⟨a, b, hab⟩ := Polynomial.formallyUnramified_adjoinRoot_iff_separable.mp h
  simpa using congrArg (eval 0) hab

/-- Negative witness: the Gaussian-integer quotient `AdjoinRoot (X ^ 2 + 1 : ℤ[X])` is not
formally unramified over `ℤ` (ramified at the prime `2`). -/
theorem AdjoinRoot.not_formallyUnramified_X_sq_add_one_int :
    ¬ _root_.Algebra.FormallyUnramified ℤ (_root_.AdjoinRoot (X ^ 2 + 1 : ℤ[X])) := by
  intro h
  obtain ⟨a, b, hab⟩ := Polynomial.formallyUnramified_adjoinRoot_iff_separable.mp h
  have heval := congrArg (eval₂ (Int.castRingHom (ZMod 2)) (1 : ZMod 2)) hab
  simp only [eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_one, derivative_add, derivative_X_pow,
    derivative_one, add_zero, one_pow, mul_one, C_eq_natCast, eval₂_natCast] at heval
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have h20 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h11, h20, mul_zero, mul_zero, add_zero] at heval
  exact zero_ne_one heval

/-- Negative witness: `0 : ℤ` is a root of `X ^ 2 : ℤ[X]` that is not a separable root. -/
theorem Polynomial.not_isSeparableRoot_X_sq_zero_int :
    ¬ Polynomial.IsSeparableRoot (X ^ 2 : ℤ[X]) (0 : ℤ) := by
  rw [Polynomial.isSeparableRoot_iff]
  rintro ⟨_, hu⟩
  simp at hu

/-- Negative witness: the square-zero generator `{DualNumber.eps}` in `DualNumber ℤ` is not a
separable generating set over `ℤ`. -/
theorem Algebra.not_isSeparableGeneratingSet_dualNumber_eps_int :
    ¬ Algebra.IsSeparableGeneratingSet ℤ ({DualNumber.eps} : Set (DualNumber ℤ)) := by
  intro h
  obtain ⟨f, hf⟩ := h DualNumber.eps (Set.mem_singleton _)
  have hf_eps : Polynomial.IsSeparableRoot f (DualNumber.eps : DualNumber ℤ) :=
    hf.map_algHom (_root_.Algebra.adjoin ℤ ({DualNumber.eps} : Set (DualNumber ℤ))).val
  have hfst : aeval (0 : DualNumber ℤ) f = 0 := by
    have h0 : aeval (0 : ℤ) f = 0 := by
      have hmap := (hf_eps.map_algHom (TrivSqZeroExt.fstHom ℤ ℤ ℤ)).aeval_eq_zero
      simpa using hmap
    simpa [h0] using (aeval_algHom_apply (_root_.Algebra.ofId ℤ (DualNumber ℤ)) (0 : ℤ) f)
  have hsq : ((0 : DualNumber ℤ) - DualNumber.eps) ^ 2 = 0 := by simp
  have heq : (0 : DualNumber ℤ) = DualNumber.eps :=
    hf_eps.eq_of_aeval_eq_zero_of_sq_sub_eq_zero hfst hsq
  have hsnd := congrArg TrivSqZeroExt.snd heq
  simp at hsnd

-- Joint non-vacuity sanity check for multi-generator finite unramifiedness over `ℤ`.
example :
    _root_.Algebra.Unramified ℤ
      (_root_.Algebra.adjoin ℤ ({((1 : ℤ), (0 : ℤ))} : Set (ℤ × ℤ))) :=
  Algebra.isSeparableGeneratingSet_prod_int.unramified_adjoin_of_finite (Set.finite_singleton _)

end Witnesses

end PaperLib
