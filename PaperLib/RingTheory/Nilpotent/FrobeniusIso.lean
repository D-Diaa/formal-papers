/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.RingHom.Radicial
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.FieldTheory.IsPerfectClosure

import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import TauCeti.RingTheory.Perfect.Basic

/-!
# Quillen `F`-Isomorphisms of Rings and Algebras

This module develops Quillen's theory of characteristic-`p` `F`-monomorphisms, `F`-epimorphisms, and
`F`-isomorphisms of commutative semirings, commutative rings, and commutative algebras, proved
unconditionally under standard Lean axioms and bridging to `RingHom.Radicial`, `IsPRadical`,
`PrimeSpectrum`, reduced rings, `TrivSqZeroExt`, and Serre-perfect rings:

1. **`F`-monomorphisms, `F`-epimorphisms, and `F`-isomorphisms**:
   - `PaperLib.RingHom.IsFMono`, `PaperLib.RingHom.IsFEpi`, and `PaperLib.RingHom.IsFIso` over
     commutative semirings, with kernel-nilradical characterization
     `PaperLib.RingHom.isFMono_iff_ker_le_nilradical`, `IsPRadical` bridge
     `PaperLib.RingHom.isFIso_iff_isPRadical` for `1 < p`, reduced-source injectivity
     characterization `PaperLib.RingHom.isFMono_iff_injective_of_isReduced`, `AlgHom` bridges
     (`PaperLib.AlgHom.IsFMono`, `PaperLib.AlgHom.IsFEpi`, `PaperLib.AlgHom.IsFIso`), and
     subring/subalgebra inclusion characterizations (`PaperLib.Subring.isFIso_subtype_iff`,
     `PaperLib.Subalgebra.isFIso_val_iff`).
2. **Functoriality, Frobenius morphisms, and 2-out-of-3 cancellation**:
   - Identity, isomorphism, injectivity/surjectivity bridges, composition closure, left cancellation
     for `IsFMono`, right cancellation for `IsFEpi`, `IsFIso` of `frobenius` and `iterateFrobenius`
     in exponential characteristic `p`, and full 2-out-of-3 cancellation for `IsFIso` in prime
     characteristic `p` (`PaperLib.RingHom.IsFIso.isFMono_of_comp`,
     `PaperLib.RingHom.IsFIso.of_comp_left`, `PaperLib.RingHom.IsFIso.of_comp_right`).
3. **Integrality, radiciality, and spectral homeomorphisms**:
   - Every `F`-epimorphism with `0 < p` is integral (`PaperLib.RingHom.IsFEpi.isIntegral`).
   - Every `F`-epimorphism into a ring of prime characteristic `p` is radicial
     (`PaperLib.RingHom.IsFEpi.radicial`).
   - Every `F`-isomorphism with `0 < p` induces a Zariski homeomorphism on prime spectra
     (`PaperLib.RingHom.IsFIso.isHomeomorph_comap`) and, in prime characteristic `p`, a universal
     spectral homeomorphism (`PaperLib.RingHom.IsFIso.isHomeomorph_comap_tensorProduct`).
4. **Universal hom-set properties into reduced and perfect rings**:
   - Precomposition along an `F`-epimorphism into any reduced characteristic-`p` ring is injective
     (`PaperLib.RingHom.IsFEpi.comp_injective_of_isReduced`).
   - Precomposition along an `F`-isomorphism with target of prime characteristic `p` into any
     perfect characteristic-`p` ring (or reduced characteristic-`p` ring with surjective Frobenius)
     is bijective, packaged as explicit inverse homomorphisms and equivalences
     (`PaperLib.RingHom.IsFIso.liftPerfect`, `PaperLib.RingHom.IsFIso.compEquivPerfect`,
     `PaperLib.RingHom.IsFIso.comp_bijective_of_perfectRing`,
     `PaperLib.RingHom.IsFIso.comp_bijective_of_surjective_frobenius`,
     `PaperLib.AlgHom.IsFIso.compEquivPerfect`).
5. **Trivial square-zero extensions and separation theorems**:
   - For any module `M` over `A`, `TrivSqZeroExt.fstHom R A M` is `IsFIso p` for all `p : ℕ`
     (`PaperLib.TrivSqZeroExt.isFIso_fstHom`) and non-injective when `Nontrivial M`
     (`PaperLib.TrivSqZeroExt.not_injective_fstHom`).
   - General polynomial Frobenius non-surjectivity, diagonal non-`F`-epimorphism, and product
     projection non-`F`-monomorphism separation theorems over arbitrary nontrivial rings, together
     with explicit `ZMod 2` instances.

## Main definitions

- `PaperLib.RingHom.IsFMono`, `PaperLib.RingHom.IsFEpi`, `PaperLib.RingHom.IsFIso`:
  `F`-monomorphisms, `F`-epimorphisms, and `F`-isomorphisms of commutative semiring homomorphisms.
- `PaperLib.AlgHom.IsFMono`, `PaperLib.AlgHom.IsFEpi`, `PaperLib.AlgHom.IsFIso`: `AlgHom`
  counterparts.
- `PaperLib.RingHom.IsFIso.liftPerfect`, `PaperLib.RingHom.IsFIso.compEquivPerfect`: canonical lift
  and hom-set bijection into Serre-perfect rings of prime characteristic `p`.
- `PaperLib.AlgHom.IsFIso.liftPerfect`, `PaperLib.AlgHom.IsFIso.compEquivPerfect`: `R`-algebra
  lift and hom-set bijection into Serre-perfect `R`-algebras.

## Main results

- `PaperLib.RingHom.isFMono_iff_ker_le_nilradical`, `PaperLib.RingHom.isFIso_iff_isPRadical`,
  `PaperLib.RingHom.isFMono_iff_injective_of_isReduced`, `PaperLib.Subring.isFIso_subtype_iff`,
  `PaperLib.Subalgebra.isFIso_val_iff`.
- `PaperLib.RingHom.IsFMono.comp`, `PaperLib.RingHom.IsFMono.of_comp`,
  `PaperLib.RingHom.IsFEpi.comp`, `PaperLib.RingHom.IsFEpi.of_comp_right`,
  `PaperLib.RingHom.IsFIso.comp`, `PaperLib.RingHom.IsFIso.frobenius`,
  `PaperLib.RingHom.IsFIso.iterateFrobenius`, `PaperLib.RingHom.IsFIso.isFMono_of_comp`,
  `PaperLib.RingHom.IsFIso.of_comp_left`, `PaperLib.RingHom.IsFIso.of_comp_right`.
- `PaperLib.RingHom.IsFEpi.isIntegral`, `PaperLib.RingHom.IsFEpi.radicial`,
  `PaperLib.RingHom.IsFIso.isHomeomorph_comap`,
  `PaperLib.RingHom.IsFIso.isHomeomorph_comap_tensorProduct`.
- `PaperLib.RingHom.IsFEpi.ext_of_isReduced`, `PaperLib.RingHom.IsFEpi.comp_injective_of_isReduced`,
  `PaperLib.RingHom.IsFIso.comp_bijective_of_perfectRing`,
  `PaperLib.RingHom.IsFIso.comp_bijective_of_surjective_frobenius`,
  `PaperLib.AlgHom.IsFEpi.comp_injective_of_isReduced`,
  `PaperLib.AlgHom.IsFIso.comp_bijective_of_perfectRing`.
- `PaperLib.TrivSqZeroExt.isFIso_fstHom`, `PaperLib.TrivSqZeroExt.not_injective_fstHom`,
  `PaperLib.DualNumber.isFIso_fstHom_zmodTwo`, `PaperLib.DualNumber.not_injective_fstHom_zmodTwo`,
  `PaperLib.RingHom.not_surjective_frobenius_polynomial`,
  `PaperLib.RingHom.isFIso_frobenius_polynomial_zmodTwo`,
  `PaperLib.RingHom.not_surjective_frobenius_polynomial_zmodTwo`,
  `PaperLib.RingHom.isFMono_algebraMap_prod`, `PaperLib.RingHom.not_isFEpi_algebraMap_prod`,
  `PaperLib.RingHom.isFMono_and_not_isFEpi_algebraMap_zmodTwo_prod`,
  `PaperLib.RingHom.isFEpi_fst_prod`, `PaperLib.RingHom.not_isFMono_fst_prod`, and
  `PaperLib.RingHom.isFEpi_and_not_isFMono_fst_zmodTwo_prod`.

## References

* D. Quillen, *The spectrum of an equivariant cohomology ring: I*, Ann. of Math. (2) **94**
  (1971), no. 3, 549–572.
* [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*][grothendieck-1971] (1971), Grundlehren der mathematischen Wissenschaften 166,
  Springer-Verlag, ISBN 978-3-540-05113-8.
* [M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*][atiyah-macdonald]
  (1969), Addison-Wesley, MR242802.
* [B. Bhatt and P. Scholze, *The pro-étale topology for schemes*][proetale2015] (2015),
  Astérisque, 99–201, ISBN 978-2-85629-805-3, Zbl 1351.19001.
* [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018), Tag 0BR8.

## Tags

F-isomorphism, F-monomorphism, F-epimorphism, Frobenius, radicial, perfect ring, prime spectrum
-/

public section

open scoped TensorProduct

universe u v w

namespace PaperLib

/-! ### 1. Definitions and Basic Characterizations -/

namespace RingHom

section Defs

variable {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]

/-- A homomorphism `f : R →+* S` of commutative semirings is an *`F`-monomorphism* (or has locally
nilpotent kernel) if every element of `R` mapped to `0` by `f` is nilpotent in `R`. -/
@[expose] def IsFMono (f : R →+* S) : Prop :=
  ∀ x : R, f x = 0 → IsNilpotent x

/-- Characterization of `PaperLib.RingHom.IsFMono`: every element in the kernel of `f` is
nilpotent. -/
theorem isFMono_iff {f : R →+* S} : IsFMono f ↔ ∀ x : R, f x = 0 → IsNilpotent x := Iff.rfl

/-- A homomorphism `f : R →+* S` of commutative semirings is an *`F`-epimorphism* with respect to
`p : ℕ` if every element `y : S` has some `p ^ k`-th power in `Set.range f`. -/
@[expose] def IsFEpi (p : ℕ) (f : R →+* S) : Prop :=
  ∀ y : S, ∃ k : ℕ, y ^ p ^ k ∈ Set.range f

/-- Characterization of `PaperLib.RingHom.IsFEpi`: every element of `S` has a `p ^ k`-th power in
the image of `f`. -/
theorem isFEpi_iff {p : ℕ} {f : R →+* S} :
    IsFEpi p f ↔ ∀ y : S, ∃ k : ℕ, y ^ p ^ k ∈ Set.range f := Iff.rfl

/-- A homomorphism `f : R →+* S` of commutative semirings is a Quillen *`F`-isomorphism* (or
*Frobenius isomorphism*) with respect to `p : ℕ` if it is both an `F`-monomorphism and an
`F`-epimorphism with respect to `p`. -/
@[expose] def IsFIso (p : ℕ) (f : R →+* S) : Prop :=
  IsFMono f ∧ IsFEpi p f

/-- Characterization of `PaperLib.RingHom.IsFIso` as the conjunction of `IsFMono` and
`IsFEpi`. -/
theorem isFIso_iff {p : ℕ} {f : R →+* S} : IsFIso p f ↔ IsFMono f ∧ IsFEpi p f := Iff.rfl

/-- Extract the `F`-monomorphism component of an `F`-isomorphism. -/
theorem IsFIso.isFMono {p : ℕ} {f : R →+* S} (hf : IsFIso p f) : IsFMono f := hf.1

/-- Extract the `F`-epimorphism component of an `F`-isomorphism. -/
theorem IsFIso.isFEpi {p : ℕ} {f : R →+* S} (hf : IsFIso p f) : IsFEpi p f := hf.2

/-- Every injective homomorphism of commutative semirings is an `F`-monomorphism. -/
theorem IsFMono.of_injective {f : R →+* S} (hf : Function.Injective f) : IsFMono f :=
  fun x hx ↦ by
    rw [hf (hx.trans (map_zero f).symm)]
    exact IsNilpotent.zero

/-- A homomorphism `f : R →+* S` of commutative semirings is an `F`-monomorphism if and only if
its kernel is contained in `nilradical R`. -/
theorem isFMono_iff_ker_le_nilradical {f : R →+* S} :
    IsFMono f ↔ _root_.RingHom.ker f ≤ nilradical R := by
  simp [isFMono_iff, IsConcreteLE.le_iff, mem_nilradical]

/-- For `1 < p`, a commutative semiring homomorphism `f : R →+* S` is an `F`-isomorphism with
respect to `p` if and only if it is `p`-radical (`IsPRadical f p`). -/
theorem isFIso_iff_isPRadical {p : ℕ} (hp : 1 < p) {f : R →+* S} :
    IsFIso p f ↔ IsPRadical f p := by
  rw [isFIso_iff, isFMono_iff_ker_le_nilradical, ← pNilradical_eq_nilradical (R := R) hp,
    isPRadical_iff, isFEpi_iff]
  refine ⟨fun ⟨hker, hepi⟩ ↦ ⟨fun y ↦ ?_, hker⟩, fun ⟨hpow, hker⟩ ↦ ⟨hker, fun y ↦ ?_⟩⟩
  · obtain ⟨k, x, hx⟩ := hepi y
    exact ⟨k, x, hx⟩
  · obtain ⟨k, x, hx⟩ := hpow y
    exact ⟨k, x, hx⟩

/-- Every `F`-isomorphism with respect to `p > 1` is `p`-radical (`IsPRadical`). -/
theorem IsFIso.isPRadical {p : ℕ} (hp : 1 < p) {f : R →+* S} (hf : IsFIso p f) :
    IsPRadical f p :=
  (isFIso_iff_isPRadical hp).mp hf

end Defs

section CommRingCharacterization

variable {R : Type u} {S : Type v} [CommRing R] [CommSemiring S]

/-- If `f : R →+* S` is an `F`-monomorphism from a reduced commutative ring `R`, then `f` is
injective. -/
theorem IsFMono.injective_of_isReduced [IsReduced R] {f : R →+* S} (hf : IsFMono f) :
    Function.Injective f := by
  intro x y hxy
  have hker : f (x - y) = 0 := by
    calc
      f (x - y) = f (x + (-y)) := by rw [sub_eq_add_neg]
      _ = f x + f (-y) := map_add f x (-y)
      _ = f y + f (-y) := by rw [hxy]
      _ = f (y + (-y)) := (map_add f y (-y)).symm
      _ = 0 := by rw [add_neg_cancel, map_zero]
  exact sub_eq_zero.mp (hf (x - y) hker).eq_zero

/-- When the domain `R` is a reduced commutative ring, `f : R →+* S` is an `F`-monomorphism if and
only if `f` is injective. -/
theorem isFMono_iff_injective_of_isReduced [IsReduced R] {f : R →+* S} :
    IsFMono f ↔ Function.Injective f :=
  ⟨IsFMono.injective_of_isReduced, IsFMono.of_injective⟩

end CommRingCharacterization

/-! ### 2. Functoriality, Frobenius Endomorphisms, and 2-out-of-3 Cancellation -/

section SemiringFunctoriality

variable {R : Type u} {S : Type v} {T : Type w} [CommSemiring R] [CommSemiring S] [CommSemiring T]

private theorem ringEquiv_conj_cancel {R' : Type*} {S' : Type*} [CommSemiring R']
    [CommSemiring S'] (eR : R' ≃+* R) (eS : S ≃+* S') (f : R →+* S) :
    ((eS.symm : S' →+* S).comp
      (((eS : S →+* S').comp (f.comp (eR : R' →+* R))).comp (eR.symm : R →+* R'))) = f := by
  ext x
  simp

variable (R) in
/-- The identity ring homomorphism on `R` is an `F`-monomorphism. -/
@[simp] theorem IsFMono.id : IsFMono (_root_.RingHom.id R) :=
  IsFMono.of_injective Function.injective_id

/-- Every ring isomorphism is an `F`-monomorphism. -/
theorem IsFMono.of_ringEquiv (e : R ≃+* S) : IsFMono (e : R →+* S) :=
  IsFMono.of_injective e.injective

/-- Composition of `F`-monomorphisms is an `F`-monomorphism. -/
theorem IsFMono.comp {f : R →+* S} {g : S →+* T} (hg : IsFMono g) (hf : IsFMono f) :
    IsFMono (g.comp f) := by
  intro x hx
  obtain ⟨m, hm⟩ := hg (f x) hx
  rw [← map_pow] at hm
  obtain ⟨n, hn⟩ := hf (x ^ m) hm
  exact ⟨m * n, by rw [pow_mul, hn]⟩

/-- Left cancellation for `IsFMono`: if `g.comp f` is an `F`-monomorphism, then `f` is an
`F`-monomorphism. -/
theorem IsFMono.of_comp {f : R →+* S} {g : S →+* T} (h : IsFMono (g.comp f)) : IsFMono f :=
  fun x hx ↦ h x (by simp [hx])

/-- Right cancellation for `IsFMono` along an `F`-epimorphism with `p ≠ 0`: if `IsFMono (g.comp f)`
and `IsFEpi p f`, then `IsFMono g`. -/
theorem IsFMono.of_comp_right {p : ℕ} (hp : p ≠ 0) {f : R →+* S} {g : S →+* T}
    (hgf : IsFMono (g.comp f)) (hf : IsFEpi p f) : IsFMono g := by
  intro y hy
  obtain ⟨k, x, hx⟩ := hf y
  have hgfx : (g.comp f) x = 0 := by
    rw [_root_.RingHom.comp_apply, hx, map_pow, hy, zero_pow (pow_ne_zero k hp)]
  obtain ⟨m, hm⟩ := hgf x hgfx
  refine ⟨p ^ k * m, ?_⟩
  rw [pow_mul, ← hx, ← map_pow, hm, map_zero]

/-- Congruence of `IsFMono` under pre- and post-composition with ring isomorphisms. -/
theorem IsFMono.ringEquiv_congr {R' : Type*} {S' : Type*} [CommSemiring R'] [CommSemiring S']
    (eR : R' ≃+* R) (eS : S ≃+* S') {f : R →+* S} :
    IsFMono ((eS : S →+* S').comp (f.comp (eR : R' →+* R))) ↔ IsFMono f := by
  refine ⟨fun h ↦ ?_, fun h ↦ (IsFMono.of_ringEquiv eS).comp (h.comp (IsFMono.of_ringEquiv eR))⟩
  have h1 := (IsFMono.of_ringEquiv eS.symm).comp (h.comp (IsFMono.of_ringEquiv eR.symm))
  rwa [ringEquiv_conj_cancel eR eS f] at h1

variable (R) in
/-- The identity ring homomorphism on `R` is an `F`-epimorphism for every `p : ℕ`. -/
@[simp] theorem IsFEpi.id (p : ℕ) : IsFEpi p (_root_.RingHom.id R) :=
  fun y ↦ ⟨0, y, by simp⟩

/-- Every surjective homomorphism of commutative semirings is an `F`-epimorphism for every
`p : ℕ`. -/
theorem IsFEpi.of_surjective {p : ℕ} {f : R →+* S} (hf : Function.Surjective f) : IsFEpi p f :=
  fun y ↦ let ⟨x, hx⟩ := hf y; ⟨0, x, by simpa using hx⟩

/-- Every ring isomorphism is an `F`-epimorphism for every `p : ℕ`. -/
theorem IsFEpi.of_ringEquiv (p : ℕ) (e : R ≃+* S) : IsFEpi p (e : R →+* S) :=
  IsFEpi.of_surjective e.surjective

/-- Composition of `F`-epimorphisms with respect to `p` is an `F`-epimorphism with respect to
`p`. -/
theorem IsFEpi.comp {p : ℕ} {f : R →+* S} {g : S →+* T} (hg : IsFEpi p g) (hf : IsFEpi p f) :
    IsFEpi p (g.comp f) := by
  intro z
  obtain ⟨k, y, hy⟩ := hg z
  obtain ⟨m, x, hx⟩ := hf y
  refine ⟨k + m, x, ?_⟩
  rw [_root_.RingHom.comp_apply, hx, map_pow, hy, ← pow_mul, ← pow_add, add_comm]

/-- Right cancellation for `IsFEpi`: if `g.comp f` is an `F`-epimorphism with respect to `p`, then
`g` is an `F`-epimorphism with respect to `p`. -/
theorem IsFEpi.of_comp_right {p : ℕ} {f : R →+* S} {g : S →+* T} (h : IsFEpi p (g.comp f)) :
    IsFEpi p g := by
  intro z
  obtain ⟨k, x, hx⟩ := h z
  exact ⟨k, f x, hx⟩

/-- Congruence of `IsFEpi p` under pre- and post-composition with ring isomorphisms. -/
theorem IsFEpi.ringEquiv_congr {R' : Type*} {S' : Type*} [CommSemiring R'] [CommSemiring S']
    {p : ℕ} (eR : R' ≃+* R) (eS : S ≃+* S') {f : R →+* S} :
    IsFEpi p ((eS : S →+* S').comp (f.comp (eR : R' →+* R))) ↔ IsFEpi p f := by
  refine ⟨fun h ↦ ?_,
    fun h ↦ (IsFEpi.of_ringEquiv p eS).comp (h.comp (IsFEpi.of_ringEquiv p eR))⟩
  have h1 := (IsFEpi.of_ringEquiv p eS.symm).comp (h.comp (IsFEpi.of_ringEquiv p eR.symm))
  rwa [ringEquiv_conj_cancel eR eS f] at h1

variable (R) in
/-- The identity ring homomorphism on `R` is an `F`-isomorphism for every `p : ℕ`. -/
@[simp] theorem IsFIso.id (p : ℕ) : IsFIso p (_root_.RingHom.id R) :=
  ⟨IsFMono.id R, IsFEpi.id R p⟩

/-- Every bijective homomorphism of commutative semirings is an `F`-isomorphism for every
`p : ℕ`. -/
theorem IsFIso.of_bijective {p : ℕ} {f : R →+* S} (hf : Function.Bijective f) : IsFIso p f :=
  ⟨IsFMono.of_injective hf.1, IsFEpi.of_surjective hf.2⟩

/-- Every ring isomorphism is an `F`-isomorphism for every `p : ℕ`. -/
theorem IsFIso.of_ringEquiv (p : ℕ) (e : R ≃+* S) : IsFIso p (e : R →+* S) :=
  IsFIso.of_bijective e.bijective

/-- Composition of `F`-isomorphisms with respect to `p` is an `F`-isomorphism with respect to
`p`. -/
theorem IsFIso.comp {p : ℕ} {f : R →+* S} {g : S →+* T} (hg : IsFIso p g) (hf : IsFIso p f) :
    IsFIso p (g.comp f) :=
  ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

/-- Congruence of `IsFIso p` under pre- and post-composition with ring isomorphisms. -/
theorem IsFIso.ringEquiv_congr {R' : Type*} {S' : Type*} [CommSemiring R'] [CommSemiring S']
    {p : ℕ} (eR : R' ≃+* R) (eS : S ≃+* S') {f : R →+* S} :
    IsFIso p ((eS : S →+* S').comp (f.comp (eR : R' →+* R))) ↔ IsFIso p f :=
  and_congr (IsFMono.ringEquiv_congr eR eS) (IsFEpi.ringEquiv_congr eR eS)

/-- If `IsFIso p (g.comp f)`, then `IsFMono f` (in particular whenever `IsFMono g`). -/
theorem IsFIso.isFMono_of_comp {p : ℕ} {f : R →+* S} {g : S →+* T}
    (hgf : IsFIso p (g.comp f)) : IsFMono f :=
  hgf.1.of_comp

/-- **2-out-of-3 right cancellation for `IsFIso`** (`p ≠ 0`): if `IsFIso p (g.comp f)` and
`IsFIso p f`, then `IsFIso p g`. -/
theorem IsFIso.of_comp_right {p : ℕ} (hp : p ≠ 0) {f : R →+* S} {g : S →+* T}
    (hgf : IsFIso p (g.comp f)) (hf : IsFIso p f) : IsFIso p g :=
  ⟨hgf.1.of_comp_right hp hf.2, hgf.2.of_comp_right⟩

variable (R) in
/-- In exponential characteristic `p`, the Frobenius endomorphism `frobenius R p` is an
`F`-isomorphism with respect to `p`. -/
theorem IsFIso.frobenius (p : ℕ) [ExpChar R p] :
    IsFIso p (_root_.frobenius R p) :=
  ⟨fun _ hx ↦ ⟨p, hx⟩, fun y ↦ ⟨1, y, by rw [pow_one]; rfl⟩⟩

variable (R) in
/-- In exponential characteristic `p`, every iterated Frobenius endomorphism
`iterateFrobenius R p n` is an `F`-isomorphism with respect to `p`. -/
theorem IsFIso.iterateFrobenius (p n : ℕ) [ExpChar R p] :
    IsFIso p (_root_.iterateFrobenius R p n) :=
  ⟨fun _ hx ↦ ⟨p ^ n, hx⟩, fun y ↦ ⟨n, y, rfl⟩⟩

end SemiringFunctoriality

section TwoOutOfThreeCharP

variable {R : Type u} {S : Type v} {T : Type w} [CommRing R] [CommRing S] [CommRing T]

/-- Left cancellation of `IsFEpi` along an `F`-monomorphism in prime characteristic `p`: if
`IsFEpi p (g.comp f)` and `IsFMono g` with `[CharP S p]` and `hp : p.Prime`, then `IsFEpi p f`. -/
theorem IsFEpi.of_comp_left {p : ℕ} (hp : p.Prime) [CharP S p]
    {f : R →+* S} {g : S →+* T} (hgf : IsFEpi p (g.comp f)) (hg : IsFMono g) : IsFEpi p f := by
  have : Fact p.Prime := ⟨hp⟩
  intro y
  obtain ⟨k, x, hx⟩ := hgf (g y)
  have hker : g (f x - y ^ p ^ k) = 0 := by
    rw [map_sub, map_pow, ← hx, _root_.RingHom.comp_apply, sub_self]
  obtain ⟨n, hn⟩ := hg (f x - y ^ p ^ k) hker
  have hpow : (f x - y ^ p ^ k) ^ p ^ n = 0 :=
    pow_eq_zero_of_le (Nat.lt_pow_self hp.one_lt).le hn
  rw [sub_pow_char_pow, sub_eq_zero] at hpow
  exact ⟨k + n, x ^ p ^ n, by rw [map_pow, hpow, ← pow_mul, ← pow_add]⟩

/-- **2-out-of-3 left cancellation for `IsFIso`** in prime characteristic `p`: if
`IsFIso p (g.comp f)` and `IsFIso p g` with `[CharP S p]` (`hp : p.Prime`), then
`IsFIso p f`. -/
theorem IsFIso.of_comp_left {p : ℕ} (hp : p.Prime) [CharP S p]
    {f : R →+* S} {g : S →+* T} (hgf : IsFIso p (g.comp f)) (hg : IsFIso p g) : IsFIso p f :=
  ⟨hgf.1.of_comp, hgf.2.of_comp_left hp hg.1⟩

end TwoOutOfThreeCharP

end RingHom

/-! ### 3. `AlgHom`, `Subring`, and `Subalgebra` Bridges -/

namespace AlgHom

variable {R : Type u} {A : Type v} {B : Type w} [CommSemiring R] [CommSemiring A] [CommSemiring B]
  [Algebra R A] [Algebra R B]

/-- An `R`-algebra homomorphism `f : A →ₐ[R] B` is an *`F`-monomorphism* if its underlying ring
homomorphism `f.toRingHom` is an `F`-monomorphism. -/
@[expose] def IsFMono (f : A →ₐ[R] B) : Prop :=
  RingHom.IsFMono f.toRingHom

/-- `(f : A →+* B)` is an `F`-monomorphism iff `f` is an `F`-monomorphism. -/
@[simp, grind =] theorem isFMono_toRingHom {f : A →ₐ[R] B} :
    RingHom.IsFMono (f : A →+* B) ↔ IsFMono f := Iff.rfl

/-- Elementwise characterization of `PaperLib.AlgHom.IsFMono`. -/
theorem isFMono_iff {f : A →ₐ[R] B} : IsFMono f ↔ ∀ x : A, f x = 0 → IsNilpotent x := Iff.rfl

/-- An `R`-algebra homomorphism `f : A →ₐ[R] B` is an *`F`-epimorphism* with respect to `p : ℕ` if
its underlying ring homomorphism `f.toRingHom` is an `F`-epimorphism with respect to `p`. -/
@[expose] def IsFEpi (p : ℕ) (f : A →ₐ[R] B) : Prop :=
  RingHom.IsFEpi p f.toRingHom

/-- `(f : A →+* B)` is an `F`-epimorphism iff `f` is an `F`-epimorphism. -/
@[simp, grind =] theorem isFEpi_toRingHom {p : ℕ} {f : A →ₐ[R] B} :
    RingHom.IsFEpi p (f : A →+* B) ↔ IsFEpi p f := Iff.rfl

/-- Elementwise characterization of `PaperLib.AlgHom.IsFEpi`. -/
theorem isFEpi_iff {p : ℕ} {f : A →ₐ[R] B} :
    IsFEpi p f ↔ ∀ y : B, ∃ k : ℕ, y ^ p ^ k ∈ Set.range f := Iff.rfl

/-- An `R`-algebra homomorphism `f : A →ₐ[R] B` is a Quillen *`F`-isomorphism* with respect to
`p : ℕ` if `f.toRingHom` is an `F`-isomorphism with respect to `p`. -/
@[expose] def IsFIso (p : ℕ) (f : A →ₐ[R] B) : Prop :=
  RingHom.IsFIso p f.toRingHom

/-- `(f : A →+* B)` is an `F`-isomorphism iff `f` is an `F`-isomorphism. -/
@[simp, grind =] theorem isFIso_toRingHom {p : ℕ} {f : A →ₐ[R] B} :
    RingHom.IsFIso p (f : A →+* B) ↔ IsFIso p f := Iff.rfl

/-- Conjunction characterization of `PaperLib.AlgHom.IsFIso`. -/
theorem isFIso_iff {p : ℕ} {f : A →ₐ[R] B} : IsFIso p f ↔ IsFMono f ∧ IsFEpi p f := Iff.rfl

/-- Extract the `F`-monomorphism component of `PaperLib.AlgHom.IsFIso`. -/
theorem IsFIso.isFMono {p : ℕ} {f : A →ₐ[R] B} (hf : IsFIso p f) : IsFMono f := hf.1

/-- Extract the `F`-epimorphism component of `PaperLib.AlgHom.IsFIso`. -/
theorem IsFIso.isFEpi {p : ℕ} {f : A →ₐ[R] B} (hf : IsFIso p f) : IsFEpi p f := hf.2

/-- Every injective `R`-algebra homomorphism is an `F`-monomorphism. -/
theorem IsFMono.of_injective {f : A →ₐ[R] B} (hf : Function.Injective f) : IsFMono f :=
  RingHom.IsFMono.of_injective hf

/-- Every surjective `R`-algebra homomorphism is an `F`-epimorphism for every `p : ℕ`. -/
theorem IsFEpi.of_surjective {p : ℕ} {f : A →ₐ[R] B} (hf : Function.Surjective f) :
    IsFEpi p f :=
  RingHom.IsFEpi.of_surjective hf

/-- Every bijective `R`-algebra homomorphism is an `F`-isomorphism for every `p : ℕ`. -/
theorem IsFIso.of_bijective {p : ℕ} {f : A →ₐ[R] B} (hf : Function.Bijective f) : IsFIso p f :=
  RingHom.IsFIso.of_bijective hf

/-- Composition of `AlgHom.IsFMono` morphisms is `IsFMono`. -/
theorem IsFMono.comp {C : Type*} [CommSemiring C] [Algebra R C]
    {f : A →ₐ[R] B} {g : B →ₐ[R] C} (hg : IsFMono g) (hf : IsFMono f) : IsFMono (g.comp f) :=
  RingHom.IsFMono.comp hg hf

/-- Composition of `AlgHom.IsFEpi p` morphisms is `IsFEpi p`. -/
theorem IsFEpi.comp {C : Type*} [CommSemiring C] [Algebra R C] {p : ℕ}
    {f : A →ₐ[R] B} {g : B →ₐ[R] C} (hg : IsFEpi p g) (hf : IsFEpi p f) :
    IsFEpi p (g.comp f) :=
  RingHom.IsFEpi.comp hg hf

/-- Composition of `AlgHom.IsFIso p` morphisms is `IsFIso p`. -/
theorem IsFIso.comp {C : Type*} [CommSemiring C] [Algebra R C] {p : ℕ}
    {f : A →ₐ[R] B} {g : B →ₐ[R] C} (hg : IsFIso p g) (hf : IsFIso p f) :
    IsFIso p (g.comp f) :=
  RingHom.IsFIso.comp hg hf

end AlgHom

namespace Subring

variable {R : Type u} [CommRing R]

/-- The inclusion `S.subtype : S →+* R` of a subring is always an `F`-monomorphism. -/
@[simp] theorem isFMono_subtype (S : Subring R) : RingHom.IsFMono S.subtype :=
  RingHom.IsFMono.of_injective S.subtype_injective

/-- The inclusion `S.subtype : S →+* R` of a subring is an `F`-epimorphism with respect to `p` if
and only if every `y : R` satisfies `y ^ p ^ k ∈ S` for some `k : ℕ`. -/
theorem isFEpi_subtype_iff {p : ℕ} {S : Subring R} :
    RingHom.IsFEpi p S.subtype ↔ ∀ y : R, ∃ k : ℕ, y ^ p ^ k ∈ S := by
  simp [RingHom.isFEpi_iff]

/-- The inclusion `S.subtype : S →+* R` of a subring is an `F`-isomorphism with respect to `p` if
and only if every `y : R` satisfies `y ^ p ^ k ∈ S` for some `k : ℕ`. -/
theorem isFIso_subtype_iff {p : ℕ} {S : Subring R} :
    RingHom.IsFIso p S.subtype ↔ ∀ y : R, ∃ k : ℕ, y ^ p ^ k ∈ S := by
  simp [RingHom.isFIso_iff, isFMono_subtype, isFEpi_subtype_iff]

end Subring

namespace Subalgebra

variable {R : Type u} {A : Type v} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The inclusion `S.val : S →ₐ[R] A` of a subalgebra is always an `F`-monomorphism. -/
@[simp] theorem isFMono_val (S : Subalgebra R A) : AlgHom.IsFMono S.val :=
  AlgHom.IsFMono.of_injective Subtype.val_injective

/-- The inclusion `S.val : S →ₐ[R] A` of a subalgebra is an `F`-epimorphism with respect to `p` if
and only if every `y : A` satisfies `y ^ p ^ k ∈ S` for some `k : ℕ`. -/
theorem isFEpi_val_iff {p : ℕ} {S : Subalgebra R A} :
    AlgHom.IsFEpi p S.val ↔ ∀ y : A, ∃ k : ℕ, y ^ p ^ k ∈ S := by
  simp [AlgHom.isFEpi_iff]

/-- The inclusion `S.val : S →ₐ[R] A` of a subalgebra is an `F`-isomorphism with respect to `p` if
and only if every `y : A` satisfies `y ^ p ^ k ∈ S` for some `k : ℕ`. -/
theorem isFIso_val_iff {p : ℕ} {S : Subalgebra R A} :
    AlgHom.IsFIso p S.val ↔ ∀ y : A, ∃ k : ℕ, y ^ p ^ k ∈ S := by
  simp [AlgHom.isFIso_iff, isFMono_val, isFEpi_val_iff]

end Subalgebra

/-! ### 4. Integrality, Radiciality, and Spectral Homeomorphisms -/

namespace RingHom

section RadicialAndSpectrum

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- Every `F`-epimorphism `f : R →+* S` with `0 < p` is an integral ring homomorphism: each `y : S`
satisfies the monic polynomial `X ^ (p ^ k) - C x = 0` where `f x = y ^ p ^ k`. -/
theorem IsFEpi.isIntegral {p : ℕ} (hp : 0 < p) {f : R →+* S} (hf : IsFEpi p f) :
    _root_.RingHom.IsIntegral f := by
  intro y
  obtain ⟨k, x, hx⟩ := hf y
  have hpk : p ^ k ≠ 0 := pow_ne_zero k hp.ne'
  refine ⟨Polynomial.X ^ p ^ k - Polynomial.C x, Polynomial.monic_X_pow_sub_C x hpk, ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hx, sub_self]

/-- Every `F`-epimorphism `f : R →+* S` into a commutative ring `S` of prime characteristic `p` is
radicial (`RingHom.Radicial`). -/
theorem IsFEpi.radicial {p : ℕ} (hp : p.Prime) [CharP S p] {f : R →+* S} (hf : IsFEpi p f) :
    _root_.RingHom.Radicial f :=
  _root_.RingHom.Radicial.of_pow_prime_mem_range hp (CharP.cast_eq_zero S p) fun b ↦
    let ⟨n, x, hx⟩ := hf b
    ⟨n, x, hx⟩

/-- **Spectral homeomorphism for `F`-isomorphisms**: if `f : R →+* S` is an `F`-isomorphism with
`0 < p`, then `PrimeSpectrum.comap f : PrimeSpectrum S → PrimeSpectrum R` is a Zariski
homeomorphism. -/
theorem IsFIso.isHomeomorph_comap {p : ℕ} (hp : 0 < p) {f : R →+* S} (hf : IsFIso p f) :
    IsHomeomorph (PrimeSpectrum.comap f) :=
  PrimeSpectrum.isHomeomorph_comap f
    (fun y ↦ let ⟨k, x, hx⟩ := hf.2 y; ⟨p ^ k, pow_pos hp k, x, hx⟩)
    (isFMono_iff_ker_le_nilradical.mp hf.1)

/-- **Universal spectral homeomorphism for characteristic-`p` `F`-isomorphisms**: if `f : R →+* S`
is an `F`-isomorphism into a commutative ring `S` of prime characteristic `p`, then for every
commutative `R`-algebra `T` (in any universe `w`), `Spec(T ⊗[R] S) → Spec(T)` is a Zariski
homeomorphism. -/
theorem IsFIso.isHomeomorph_comap_tensorProduct {p : ℕ} (hp : p.Prime) [CharP S p]
    {f : R →+* S} (hf : IsFIso p f) :
    let _ := f.toAlgebra
    ∀ (T : Type w) [CommRing T] [Algebra R T],
      IsHomeomorph (PrimeSpectrum.comap (algebraMap T (T ⊗[R] S))) :=
  _root_.RingHom.Radicial.isHomeomorph_comap_tensorProduct (hf.2.isIntegral hp.pos)
    (hf.2.radicial hp) (hf.isHomeomorph_comap hp.pos).surjective

end RadicialAndSpectrum

/-! ### 5. Universal Properties into Reduced and Perfect Characteristic-`p` Rings -/

section ReducedInjectivity

variable {R : Type u} {S : Type v} {T : Type w} [CommSemiring R] [CommSemiring S]

/-- Two homomorphisms from `S` into a reduced commutative ring `T` of exponential characteristic
`p` that agree after precomposition with an `F`-epimorphism `f : R →+* S` are equal. -/
theorem IsFEpi.ext_of_isReduced {p : ℕ} [CommRing T] [IsReduced T] [ExpChar T p]
    {f : R →+* S} (hf : IsFEpi p f) {g₁ g₂ : S →+* T} (h : g₁.comp f = g₂.comp f) :
    g₁ = g₂ := by
  ext y
  obtain ⟨k, x, hx⟩ := hf y
  apply iterateFrobenius_inj T p k
  change g₁ y ^ p ^ k = g₂ y ^ p ^ k
  rw [← map_pow, ← map_pow, ← hx]
  exact congr($h x)

/-- **Universal injectivity into reduced characteristic-`p` rings**: if `f : R →+* S` is an
`F`-epimorphism with respect to `p` and `T` is a reduced commutative ring with `[ExpChar T p]`,
then `(·.comp f) : (S →+* T) → (R →+* T)` is injective. -/
theorem IsFEpi.comp_injective_of_isReduced {p : ℕ} [CommRing T] [IsReduced T] [ExpChar T p]
    {f : R →+* S} (hf : IsFEpi p f) :
    Function.Injective (fun g : S →+* T ↦ g.comp f) :=
  fun _ _ h ↦ hf.ext_of_isReduced h

/-- Variant of `IsFEpi.comp_injective_of_isReduced` with explicit `hp : p.Prime` and
`[CharP T p]`. -/
theorem IsFEpi.comp_injective_of_charP_isReduced {p : ℕ} (hp : p.Prime)
    [CommRing T] [IsReduced T] [CharP T p] {f : R →+* S} (hf : IsFEpi p f) :
    Function.Injective (fun g : S →+* T ↦ g.comp f) := by
  have : Fact p.Prime := ⟨hp⟩
  exact hf.comp_injective_of_isReduced

end ReducedInjectivity

section PerfectBijectivity

variable {R : Type u} {S : Type v} {T : Type w} [CommRing R] [CommRing S]

private theorem map_eq_of_isFMono_of_isReduced {f : R →+* S} (hf : IsFMono f)
    [CommRing T] [IsReduced T] (φ : R →+* T) {a b : R} (hab : f a = f b) : φ a = φ b := by
  have hker : f (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have hnil : IsNilpotent (φ (a - b)) := (hf (a - b) hker).map φ
  exact sub_eq_zero.mp (by rw [← map_sub]; exact hnil.eq_zero)

private theorem liftPerfect_wellDefined {p : ℕ} (hp : p.Prime) [CommRing T] [CharP T p]
    [PerfectRing T p] {f : R →+* S} (hf : IsFMono f) (φ : R →+* T) {k₁ k₂ : ℕ} {x₁ x₂ : R}
    {y : S} (hx₁ : f x₁ = y ^ p ^ k₁) (hx₂ : f x₂ = y ^ p ^ k₂) :
    let _ : Fact p.Prime := ⟨hp⟩
    (iterateFrobeniusEquiv T p k₁).symm (φ x₁) =
      (iterateFrobeniusEquiv T p k₂).symm (φ x₂) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have _ : IsReduced T := TauCeti.isReduced_of_perfectRing T p
  apply (iterateFrobeniusEquiv T p (k₁ + k₂)).injective
  have h1 : iterateFrobeniusEquiv T p (k₁ + k₂)
      ((iterateFrobeniusEquiv T p k₁).symm (φ x₁)) = φ (x₁ ^ p ^ k₂) := by
    rw [add_comm k₁ k₂, iterateFrobeniusEquiv_add_apply, RingEquiv.apply_symm_apply,
      iterateFrobeniusEquiv_def, map_pow]
  have h2 : iterateFrobeniusEquiv T p (k₁ + k₂)
      ((iterateFrobeniusEquiv T p k₂).symm (φ x₂)) = φ (x₂ ^ p ^ k₁) := by
    rw [iterateFrobeniusEquiv_add_apply, RingEquiv.apply_symm_apply,
      iterateFrobeniusEquiv_def, map_pow]
  rw [h1, h2]
  refine map_eq_of_isFMono_of_isReduced hf φ ?_
  rw [map_pow, map_pow, hx₁, hx₂, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, add_comm]

private theorem iterateFrobeniusEquiv_symm_add_split (p : ℕ) (T : Type w) [CommRing T] [ExpChar T p]
    [PerfectRing T p] (k₁ k₂ : ℕ) (a b : T) :
    (iterateFrobeniusEquiv T p (k₁ + k₂)).symm (a ^ p ^ k₂) = (iterateFrobeniusEquiv T p k₁).symm a
      ∧ (iterateFrobeniusEquiv T p (k₁ + k₂)).symm (b ^ p ^ k₁) =
        (iterateFrobeniusEquiv T p k₂).symm b := by
  constructor
  · rw [← iterateFrobeniusEquiv_def T p k₂ a, iterateFrobeniusEquiv_symm_add_apply,
      RingEquiv.symm_apply_apply]
  · rw [← iterateFrobeniusEquiv_def T p k₁ b, add_comm k₁ k₂,
      iterateFrobeniusEquiv_symm_add_apply, RingEquiv.symm_apply_apply]

/-- Canonical lift `S →+* T` of a ring homomorphism `φ : R →+* T` into a perfect commutative ring
`T` of prime characteristic `p` along a characteristic-`p` `F`-isomorphism `f : R →+* S`. -/
noncomputable def IsFIso.liftPerfect {p : ℕ} (hp : p.Prime) [CharP S p] [CommRing T] [CharP T p]
    [PerfectRing T p] {f : R →+* S} (hf : IsFIso p f) (φ : R →+* T) : S →+* T :=
  let _ : Fact p.Prime := ⟨hp⟩
  { toFun := fun y ↦
      (iterateFrobeniusEquiv T p (hf.2 y).choose).symm (φ (hf.2 y).choose_spec.choose)
    map_one' := by
      have h1 : f 1 = (1 : S) ^ p ^ 0 := by simp
      simpa using liftPerfect_wellDefined hp hf.1 φ (hf.2 1).choose_spec.choose_spec h1
    map_mul' := fun y₁ y₂ ↦ by
      let k₁ := (hf.2 y₁).choose
      let x₁ := (hf.2 y₁).choose_spec.choose
      have hx₁ : f x₁ = y₁ ^ p ^ k₁ := (hf.2 y₁).choose_spec.choose_spec
      let k₂ := (hf.2 y₂).choose
      let x₂ := (hf.2 y₂).choose_spec.choose
      have hx₂ : f x₂ = y₂ ^ p ^ k₂ := (hf.2 y₂).choose_spec.choose_spec
      have hmul : f (x₁ ^ p ^ k₂ * x₂ ^ p ^ k₁) = (y₁ * y₂) ^ p ^ (k₁ + k₂) := by
        rw [map_mul, map_pow, map_pow, hx₁, hx₂, mul_pow, ← pow_mul, ← pow_mul, ← pow_add,
          ← pow_add, add_comm k₂ k₁]
      have hwell := liftPerfect_wellDefined hp hf.1 φ
        (hf.2 (y₁ * y₂)).choose_spec.choose_spec hmul
      obtain ⟨hl, hr⟩ := iterateFrobeniusEquiv_symm_add_split p T k₁ k₂ (φ x₁) (φ x₂)
      rw [hwell, map_mul, map_pow, map_pow, map_mul, hl, hr]
    map_zero' := by
      have hzero : f 0 = (0 : S) ^ p ^ 0 := by simp
      simpa using liftPerfect_wellDefined hp hf.1 φ (hf.2 0).choose_spec.choose_spec hzero
    map_add' := fun y₁ y₂ ↦ by
      let k₁ := (hf.2 y₁).choose
      let x₁ := (hf.2 y₁).choose_spec.choose
      have hx₁ : f x₁ = y₁ ^ p ^ k₁ := (hf.2 y₁).choose_spec.choose_spec
      let k₂ := (hf.2 y₂).choose
      let x₂ := (hf.2 y₂).choose_spec.choose
      have hx₂ : f x₂ = y₂ ^ p ^ k₂ := (hf.2 y₂).choose_spec.choose_spec
      have hadd : f (x₁ ^ p ^ k₂ + x₂ ^ p ^ k₁) = (y₁ + y₂) ^ p ^ (k₁ + k₂) := by
        rw [map_add, map_pow, map_pow, hx₁, hx₂, add_pow_char_pow, ← pow_mul, ← pow_mul,
          ← pow_add, ← pow_add, add_comm k₂ k₁]
      have hwell := liftPerfect_wellDefined hp hf.1 φ
        (hf.2 (y₁ + y₂)).choose_spec.choose_spec hadd
      obtain ⟨hl, hr⟩ := iterateFrobeniusEquiv_symm_add_split p T k₁ k₂ (φ x₁) (φ x₂)
      rw [hwell, map_add, map_pow, map_pow, map_add, hl, hr] }

/-- Evaluation identity for `IsFIso.liftPerfect`: whenever `f x = y ^ p ^ k`, `liftPerfect` sends
`y` to `(iterateFrobeniusEquiv T p k).symm (φ x)`. -/
theorem IsFIso.liftPerfect_apply_of_pow_eq {p : ℕ} (hp : p.Prime) [CharP S p]
    [CommRing T] [CharP T p] [PerfectRing T p] {f : R →+* S} (hf : IsFIso p f) (φ : R →+* T)
    {y : S} {k : ℕ} {x : R} (hx : f x = y ^ p ^ k) :
    let _ : Fact p.Prime := ⟨hp⟩
    hf.liftPerfect hp φ y = (iterateFrobeniusEquiv T p k).symm (φ x) :=
  liftPerfect_wellDefined hp hf.1 φ (hf.2 y).choose_spec.choose_spec hx

/-- `IsFIso.liftPerfect` restricts along `f` to `φ` on elements. -/
@[simp] theorem IsFIso.liftPerfect_apply_map {p : ℕ} (hp : p.Prime) [CharP S p]
    [CommRing T] [CharP T p] [PerfectRing T p] {f : R →+* S} (hf : IsFIso p f) (φ : R →+* T)
    (x : R) : hf.liftPerfect hp φ (f x) = φ x := by
  let _ : Fact p.Prime := ⟨hp⟩
  simpa using hf.liftPerfect_apply_of_pow_eq hp φ (y := f x) (k := 0) (x := x) (by simp)

/-- `IsFIso.liftPerfect` is a right inverse to `(·.comp f)`. -/
@[simp] theorem IsFIso.liftPerfect_comp {p : ℕ} (hp : p.Prime) [CharP S p]
    [CommRing T] [CharP T p] [PerfectRing T p] {f : R →+* S} (hf : IsFIso p f) (φ : R →+* T) :
    (hf.liftPerfect hp φ).comp f = φ :=
  _root_.RingHom.ext (hf.liftPerfect_apply_map hp φ)

/-- `IsFIso.liftPerfect` is a left inverse to `(·.comp f)`. -/
@[simp] theorem IsFIso.liftPerfect_comp_self {p : ℕ} (hp : p.Prime) [CharP S p]
    [CommRing T] [CharP T p] [PerfectRing T p] {f : R →+* S} (hf : IsFIso p f) (g : S →+* T) :
    hf.liftPerfect hp (g.comp f) = g := by
  have : Fact p.Prime := ⟨hp⟩
  have _ : IsReduced T := TauCeti.isReduced_of_perfectRing T p
  exact hf.2.ext_of_isReduced (hf.liftPerfect_comp hp (g.comp f))

/-- **Explicit equivalence `(S →+* T) ≃ (R →+* T)`** induced by precomposition along a
characteristic-`p` `F`-isomorphism `f : R →+* S` into a perfect ring `T` of prime characteristic
`p`. -/
noncomputable def IsFIso.compEquivPerfect {p : ℕ} (hp : p.Prime) [CharP S p]
    [CommRing T] [CharP T p] [PerfectRing T p] {f : R →+* S} (hf : IsFIso p f) :
    (S →+* T) ≃ (R →+* T) where
  toFun g := g.comp f
  invFun := hf.liftPerfect hp
  left_inv := hf.liftPerfect_comp_self hp
  right_inv := hf.liftPerfect_comp hp

/-- Forward evaluation of `IsFIso.compEquivPerfect` as precomposition along `f`. -/
@[simp] theorem IsFIso.compEquivPerfect_apply {p : ℕ} (hp : p.Prime) [CharP S p]
    [CommRing T] [CharP T p] [PerfectRing T p] {f : R →+* S} (hf : IsFIso p f) (g : S →+* T) :
    hf.compEquivPerfect hp g = g.comp f := by
  unfold IsFIso.compEquivPerfect; rfl

/-- Inverse evaluation of `IsFIso.compEquivPerfect` as `IsFIso.liftPerfect`. -/
@[simp] theorem IsFIso.compEquivPerfect_symm_apply {p : ℕ} (hp : p.Prime) [CharP S p]
    [CommRing T] [CharP T p] [PerfectRing T p] {f : R →+* S} (hf : IsFIso p f) (φ : R →+* T) :
    (hf.compEquivPerfect hp).symm φ = hf.liftPerfect hp φ := by
  unfold IsFIso.compEquivPerfect; rfl

/-- **Universal bijectivity into perfect characteristic-`p` rings**: if `f : R →+* S` is an
`F`-isomorphism with `[CharP S p]` (`hp : p.Prime`) and `T` is a perfect commutative ring with
`[CharP T p]`, then `(·.comp f) : (S →+* T) → (R →+* T)` is bijective. -/
theorem IsFIso.comp_bijective_of_perfectRing {p : ℕ} (hp : p.Prime) [CharP S p]
    [CommRing T] [CharP T p] [PerfectRing T p] {f : R →+* S} (hf : IsFIso p f) :
    Function.Bijective (fun g : S →+* T ↦ g.comp f) :=
  (hf.compEquivPerfect hp).bijective

/-- **Universal bijectivity into reduced characteristic-`p` rings with surjective Frobenius**: if
`f : R →+* S` is an `F`-isomorphism with `[CharP S p]` (`hp : p.Prime`) and `T` is a reduced
commutative ring with `[CharP T p]` and surjective `frobenius T p`, then
`(·.comp f) : (S →+* T) → (R →+* T)` is bijective. -/
theorem IsFIso.comp_bijective_of_surjective_frobenius {p : ℕ} (hp : p.Prime) [CharP S p]
    [CommRing T] [IsReduced T] [CharP T p]
    (hsurj : let _ : Fact p.Prime := ⟨hp⟩; Function.Surjective (_root_.frobenius T p))
    {f : R →+* S} (hf : IsFIso p f) :
    Function.Bijective (fun g : S →+* T ↦ g.comp f) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have _ : PerfectRing T p := PerfectRing.ofSurjective T p hsurj
  exact hf.comp_bijective_of_perfectRing hp

end PerfectBijectivity

end RingHom

namespace AlgHom

section Universal

variable {R : Type u} {A : Type v} {B : Type w} {C : Type*} [CommSemiring R]

/-- Precomposition of `R`-algebra homomorphisms into a reduced commutative `R`-algebra `C` of
exponential characteristic `p` along an `F`-epimorphism `f : A →ₐ[R] B` is injective. -/
theorem IsFEpi.comp_injective_of_isReduced {p : ℕ} [CommSemiring A] [CommSemiring B] [CommRing C]
    [IsReduced C] [ExpChar C p] [Algebra R A] [Algebra R B] [Algebra R C]
    {f : A →ₐ[R] B} (hf : IsFEpi p f) :
    Function.Injective (fun g : B →ₐ[R] C ↦ g.comp f) := by
  intro g₁ g₂ h
  apply _root_.AlgHom.toRingHom_injective
  exact RingHom.IsFEpi.ext_of_isReduced hf (congrArg _root_.AlgHom.toRingHom h)

/-- Canonical `R`-algebra lift `B →ₐ[R] C` into a perfect `R`-algebra `C` of prime characteristic
`p` along an `R`-algebra `F`-isomorphism `f : A →ₐ[R] B`. -/
noncomputable def IsFIso.liftPerfect {p : ℕ} (hp : p.Prime) [CommRing A] [CommRing B]
    [CharP B p] [CommRing C] [CharP C p] [PerfectRing C p]
    [Algebra R A] [Algebra R B] [Algebra R C]
    {f : A →ₐ[R] B} (hf : IsFIso p f) (φ : A →ₐ[R] C) : B →ₐ[R] C :=
  { RingHom.IsFIso.liftPerfect hp (isFIso_toRingHom.mpr hf) φ.toRingHom with
    commutes' := fun r ↦ by
      rw [← f.commutes r]
      exact (RingHom.IsFIso.liftPerfect_apply_map hp (isFIso_toRingHom.mpr hf) φ.toRingHom
        (algebraMap R A r)).trans (φ.commutes r) }

/-- The underlying ring homomorphism of `AlgHom.IsFIso.liftPerfect` is
`RingHom.IsFIso.liftPerfect`. -/
theorem IsFIso.liftPerfect_toRingHom {p : ℕ} (hp : p.Prime) [CommRing A] [CommRing B]
    [CharP B p] [CommRing C] [CharP C p] [PerfectRing C p]
    [Algebra R A] [Algebra R B] [Algebra R C]
    {f : A →ₐ[R] B} (hf : IsFIso p f) (φ : A →ₐ[R] C) :
    (hf.liftPerfect hp φ).toRingHom =
      RingHom.IsFIso.liftPerfect hp (isFIso_toRingHom.mpr hf) φ.toRingHom := by
  unfold IsFIso.liftPerfect; rfl

/-- Evaluation identity for `AlgHom.IsFIso.liftPerfect`: whenever `f x = y ^ p ^ k`,
`liftPerfect` sends `y` to `(iterateFrobeniusEquiv C p k).symm (φ x)`. -/
theorem IsFIso.liftPerfect_apply_of_pow_eq {p : ℕ} (hp : p.Prime) [CommRing A] [CommRing B]
    [CharP B p] [CommRing C] [CharP C p] [PerfectRing C p]
    [Algebra R A] [Algebra R B] [Algebra R C]
    {f : A →ₐ[R] B} (hf : IsFIso p f) (φ : A →ₐ[R] C)
    {y : B} {k : ℕ} {x : A} (hx : f x = y ^ p ^ k) :
    let _ : Fact p.Prime := ⟨hp⟩
    hf.liftPerfect hp φ y = (iterateFrobeniusEquiv C p k).symm (φ x) :=
  RingHom.IsFIso.liftPerfect_apply_of_pow_eq hp (isFIso_toRingHom.mpr hf) φ.toRingHom hx

/-- `AlgHom.IsFIso.liftPerfect` restricts along `f` to `φ` on elements. -/
@[simp] theorem IsFIso.liftPerfect_apply_map {p : ℕ} (hp : p.Prime) [CommRing A] [CommRing B]
    [CharP B p] [CommRing C] [CharP C p] [PerfectRing C p]
    [Algebra R A] [Algebra R B] [Algebra R C]
    {f : A →ₐ[R] B} (hf : IsFIso p f) (φ : A →ₐ[R] C) (x : A) :
    hf.liftPerfect hp φ (f x) = φ x :=
  RingHom.IsFIso.liftPerfect_apply_map hp (isFIso_toRingHom.mpr hf) φ.toRingHom x

/-- `AlgHom.IsFIso.liftPerfect` is a right inverse to `(·.comp f)`. -/
@[simp] theorem IsFIso.liftPerfect_comp {p : ℕ} (hp : p.Prime) [CommRing A] [CommRing B]
    [CharP B p] [CommRing C] [CharP C p] [PerfectRing C p]
    [Algebra R A] [Algebra R B] [Algebra R C]
    {f : A →ₐ[R] B} (hf : IsFIso p f) (φ : A →ₐ[R] C) :
    (hf.liftPerfect hp φ).comp f = φ := by
  apply _root_.AlgHom.toRingHom_injective
  exact RingHom.IsFIso.liftPerfect_comp hp (isFIso_toRingHom.mpr hf) φ.toRingHom

/-- `AlgHom.IsFIso.liftPerfect` is a left inverse to `(·.comp f)`. -/
@[simp] theorem IsFIso.liftPerfect_comp_self {p : ℕ} (hp : p.Prime) [CommRing A] [CommRing B]
    [CharP B p] [CommRing C] [CharP C p] [PerfectRing C p]
    [Algebra R A] [Algebra R B] [Algebra R C]
    {f : A →ₐ[R] B} (hf : IsFIso p f) (g : B →ₐ[R] C) :
    hf.liftPerfect hp (g.comp f) = g := by
  apply _root_.AlgHom.toRingHom_injective
  exact RingHom.IsFIso.liftPerfect_comp_self hp (isFIso_toRingHom.mpr hf) g.toRingHom

/-- Explicit equivalence `(B →ₐ[R] C) ≃ (A →ₐ[R] C)` induced by precomposition along a
characteristic-`p` `R`-algebra `F`-isomorphism `f : A →ₐ[R] B` into a perfect `R`-algebra `C`. -/
noncomputable def IsFIso.compEquivPerfect {p : ℕ} (hp : p.Prime) [CommRing A] [CommRing B]
    [CharP B p] [CommRing C] [CharP C p] [PerfectRing C p]
    [Algebra R A] [Algebra R B] [Algebra R C]
    {f : A →ₐ[R] B} (hf : IsFIso p f) : (B →ₐ[R] C) ≃ (A →ₐ[R] C) where
  toFun g := g.comp f
  invFun := hf.liftPerfect hp
  left_inv := hf.liftPerfect_comp_self hp
  right_inv := hf.liftPerfect_comp hp

/-- Forward evaluation of `AlgHom.IsFIso.compEquivPerfect` as precomposition along `f`. -/
@[simp] theorem IsFIso.compEquivPerfect_apply {p : ℕ} (hp : p.Prime) [CommRing A] [CommRing B]
    [CharP B p] [CommRing C] [CharP C p] [PerfectRing C p]
    [Algebra R A] [Algebra R B] [Algebra R C]
    {f : A →ₐ[R] B} (hf : IsFIso p f) (g : B →ₐ[R] C) :
    hf.compEquivPerfect hp g = g.comp f := by
  unfold IsFIso.compEquivPerfect; rfl

/-- Inverse evaluation of `AlgHom.IsFIso.compEquivPerfect` as `AlgHom.IsFIso.liftPerfect`. -/
@[simp] theorem IsFIso.compEquivPerfect_symm_apply {p : ℕ} (hp : p.Prime) [CommRing A]
    [CommRing B] [CharP B p] [CommRing C] [CharP C p] [PerfectRing C p]
    [Algebra R A] [Algebra R B] [Algebra R C]
    {f : A →ₐ[R] B} (hf : IsFIso p f) (φ : A →ₐ[R] C) :
    (hf.compEquivPerfect hp).symm φ = hf.liftPerfect hp φ := by
  unfold IsFIso.compEquivPerfect; rfl

/-- Precomposition of `R`-algebra homomorphisms into a perfect characteristic-`p` `R`-algebra `C`
along an `F`-isomorphism `f : A →ₐ[R] B` is bijective. -/
theorem IsFIso.comp_bijective_of_perfectRing {p : ℕ} (hp : p.Prime) [CommRing A] [CommRing B]
    [CharP B p] [CommRing C] [CharP C p] [PerfectRing C p]
    [Algebra R A] [Algebra R B] [Algebra R C]
    {f : A →ₐ[R] B} (hf : IsFIso p f) :
    Function.Bijective (fun g : B →ₐ[R] C ↦ g.comp f) :=
  (hf.compEquivPerfect hp).bijective

end Universal

end AlgHom

/-! ### 6. Trivial Square-Zero Extensions and Separation Theorems -/

namespace TrivSqZeroExt

section

variable (R A M : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
  [Module R M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

/-- Over any commutative semiring `A` and central `A`-bimodule `M`, the scalar projection
`TrivSqZeroExt.fstHom R A M : TrivSqZeroExt A M →ₐ[R] A` is an `F`-isomorphism for every
`p : ℕ`. -/
theorem isFIso_fstHom (p : ℕ) : AlgHom.IsFIso p (_root_.TrivSqZeroExt.fstHom R A M) := by
  refine ⟨fun z hz ↦ ?_, AlgHom.IsFEpi.of_surjective fun a ↦
    ⟨_root_.TrivSqZeroExt.inl a, rfl⟩⟩
  have hfst : z.fst = 0 := hz
  refine ⟨2, ?_⟩
  ext <;> simp [hfst]

/-- When `M` is nontrivial, `TrivSqZeroExt.fstHom R A M` is not injective. -/
theorem not_injective_fstHom [Nontrivial M] :
    ¬ Function.Injective (_root_.TrivSqZeroExt.fstHom R A M) := by
  intro hinj
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have h0 : _root_.TrivSqZeroExt.fstHom R A M (_root_.TrivSqZeroExt.inr m) =
      _root_.TrivSqZeroExt.fstHom R A M 0 := by simp
  exact hm (congrArg _root_.TrivSqZeroExt.snd (hinj h0))

end

end TrivSqZeroExt

namespace DualNumber

/-- **Non-injective `IsFIso 2` witness**: `TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)` on
the nontrivial commutative ring `(ZMod 2)[ε]` is a Quillen `F`-isomorphism with respect to
`2`. -/
theorem isFIso_fstHom_zmodTwo :
    AlgHom.IsFIso 2 (_root_.TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)) :=
  TrivSqZeroExt.isFIso_fstHom (ZMod 2) (ZMod 2) (ZMod 2) 2

/-- `TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)` is not injective (`ε ≠ 0` maps to `0`). -/
theorem not_injective_fstHom_zmodTwo :
    ¬ Function.Injective (_root_.TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)) :=
  TrivSqZeroExt.not_injective_fstHom (ZMod 2) (ZMod 2) (ZMod 2)

end DualNumber

namespace RingHom

section Separation

/-- Over any nontrivial commutative ring `R` of exponential characteristic `p > 1`, the Frobenius
endomorphism `frobenius R[X] p` is not surjective (`X` has no `p`-th root). -/
theorem not_surjective_frobenius_polynomial (R : Type*) [CommRing R] [Nontrivial R]
    (p : ℕ) (hp : 1 < p) [ExpChar R p] :
    ¬ Function.Surjective (_root_.frobenius (Polynomial R) p) := by
  intro hsurj
  obtain ⟨P, hP⟩ := hsurj Polynomial.X
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  have _ : M.IsMaximal := hM
  let π : Polynomial R →+* Polynomial (R ⧸ M) := Polynomial.mapRingHom (Ideal.Quotient.mk M)
  have hpow : (π P) ^ p = Polynomial.X := by
    rw [← map_pow, show P ^ p = _root_.frobenius (Polynomial R) p P from rfl, hP]
    simp [π]
  rcases eq_or_ne (π P) 0 with h0 | hne
  · rw [h0, zero_pow (by omega)] at hpow
    exact Polynomial.X_ne_zero hpow.symm
  · have hdeg := congrArg Polynomial.natDegree hpow
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X] at hdeg
    have hdvd : p ∣ 1 := ⟨(π P).natDegree, hdeg.symm⟩
    exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (by omega)

/-- **Non-surjective `IsFIso 2` witness**: the Frobenius endomorphism
`frobenius (Polynomial (ZMod 2)) 2` on the nontrivial ring `(ZMod 2)[X]` is an `F`-isomorphism with
respect to `2`. -/
theorem isFIso_frobenius_polynomial_zmodTwo :
    IsFIso 2 (_root_.frobenius (Polynomial (ZMod 2)) 2) :=
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  IsFIso.frobenius (Polynomial (ZMod 2)) 2

/-- `frobenius (Polynomial (ZMod 2)) 2` is not surjective (`X` is not a square in `(ZMod 2)[X]`). -/
theorem not_surjective_frobenius_polynomial_zmodTwo :
    ¬ Function.Surjective (_root_.frobenius (Polynomial (ZMod 2)) 2) :=
  not_surjective_frobenius_polynomial (ZMod 2) 2 Nat.one_lt_two

/-- The diagonal embedding `algebraMap R (R × R)` is always an `F`-monomorphism. -/
theorem isFMono_algebraMap_prod (R : Type*) [CommSemiring R] :
    IsFMono (algebraMap R (R × R)) :=
  IsFMono.of_injective fun _ _ h ↦ congrArg Prod.fst h

/-- Over any nontrivial commutative semiring `R`, the diagonal map `algebraMap R (R × R)` is not
an `F`-epimorphism with respect to any `p > 0` (`(1, 0)` is idempotent and non-diagonal). -/
theorem not_isFEpi_algebraMap_prod (R : Type*) [CommSemiring R] [Nontrivial R]
    {p : ℕ} (hp : 0 < p) :
    ¬ IsFEpi p (algebraMap R (R × R)) := by
  intro hepi
  obtain ⟨k, c, hc⟩ := hepi ((1 : R), (0 : R))
  have h1 : c = 1 := by simpa using congrArg Prod.fst hc
  have h0 : c = 0 := by
    have hpow : (0 : R) ^ p ^ k = 0 := zero_pow (pow_ne_zero k hp.ne')
    simpa [hpow] using congrArg Prod.snd hc
  exact one_ne_zero (h1.symm.trans h0)

/-- **Separation witness (`IsFMono` and `¬ IsFEpi 2`)**: the diagonal map
`algebraMap (ZMod 2) (ZMod 2 × ZMod 2)` is an `F`-monomorphism. -/
theorem isFMono_algebraMap_zmodTwo_prod :
    IsFMono (algebraMap (ZMod 2) (ZMod 2 × ZMod 2)) :=
  isFMono_algebraMap_prod (ZMod 2)

/-- The diagonal map `algebraMap (ZMod 2) (ZMod 2 × ZMod 2)` is not an `F`-epimorphism with respect
to `2` (`(1, 0)` is idempotent and never diagonal). -/
theorem not_isFEpi_algebraMap_zmodTwo_prod :
    ¬ IsFEpi 2 (algebraMap (ZMod 2) (ZMod 2 × ZMod 2)) :=
  not_isFEpi_algebraMap_prod (ZMod 2) two_pos

/-- Combined separation witness: `algebraMap (ZMod 2) (ZMod 2 × ZMod 2)` satisfies
`IsFMono ∧ ¬ IsFEpi 2`. -/
theorem isFMono_and_not_isFEpi_algebraMap_zmodTwo_prod :
    IsFMono (algebraMap (ZMod 2) (ZMod 2 × ZMod 2)) ∧
      ¬ IsFEpi 2 (algebraMap (ZMod 2) (ZMod 2 × ZMod 2)) :=
  ⟨isFMono_algebraMap_zmodTwo_prod, not_isFEpi_algebraMap_zmodTwo_prod⟩

/-- The first projection `RingHom.fst R S : R × S →+* R` is an `F`-epimorphism for every
`p : ℕ`. -/
theorem isFEpi_fst_prod (R S : Type*) [CommSemiring R] [CommSemiring S] (p : ℕ) :
    IsFEpi p (_root_.RingHom.fst R S) :=
  IsFEpi.of_surjective Prod.fst_surjective

/-- Whenever `S` is nontrivial, the first projection `RingHom.fst R S` is not an `F`-monomorphism
(`(0, 1)` lies in the kernel and is idempotent). -/
theorem not_isFMono_fst_prod (R S : Type*) [CommSemiring R] [CommSemiring S] [Nontrivial S] :
    ¬ IsFMono (_root_.RingHom.fst R S) := by
  intro hmono
  obtain ⟨n, hn⟩ := hmono ((0 : R), (1 : S)) rfl
  have h1 : (1 : S) = 0 := by simpa using congrArg Prod.snd hn
  exact one_ne_zero h1

/-- **Separation witness (`IsFEpi 2` and `¬ IsFMono`)**: the first projection
`RingHom.fst (ZMod 2) (ZMod 2)` is an `F`-epimorphism with respect to `2`. -/
theorem isFEpi_fst_zmodTwo_prod : IsFEpi 2 (_root_.RingHom.fst (ZMod 2) (ZMod 2)) :=
  isFEpi_fst_prod (ZMod 2) (ZMod 2) 2

/-- The first projection `RingHom.fst (ZMod 2) (ZMod 2)` is not an `F`-monomorphism (`(0, 1)` lies
in the kernel and is idempotent, hence non-nilpotent). -/
theorem not_isFMono_fst_zmodTwo_prod : ¬ IsFMono (_root_.RingHom.fst (ZMod 2) (ZMod 2)) :=
  not_isFMono_fst_prod (ZMod 2) (ZMod 2)

/-- Combined separation witness: `RingHom.fst (ZMod 2) (ZMod 2)` satisfies
`IsFEpi 2 ∧ ¬ IsFMono`. -/
theorem isFEpi_and_not_isFMono_fst_zmodTwo_prod :
    IsFEpi 2 (_root_.RingHom.fst (ZMod 2) (ZMod 2)) ∧
      ¬ IsFMono (_root_.RingHom.fst (ZMod 2) (ZMod 2)) :=
  ⟨isFEpi_fst_zmodTwo_prod, not_isFMono_fst_zmodTwo_prod⟩

end Separation

end RingHom

end PaperLib
