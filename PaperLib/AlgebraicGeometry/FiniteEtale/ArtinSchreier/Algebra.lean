module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.RingTheory.Etale.StandardEtale

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.TensorProduct.Pi
import TauCeti.Algebra.Algebra.Pi
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Etale.AdjoinRoot

/-!
# Artin–Schreier Polynomials, Standard Étaleness, Translations, and Zero Splitting

Over a commutative ring `R` of prime characteristic `p`, the Artin–Schreier polynomial
`X ^ p - X - C a` (`a : R`) has formal derivative `-1 ∈ R[X]ˣ`, making the quotient
`ArtinSchreierAlg p a = R[X]/(X ^ p - X - a)` unconditionally monic, free of rank `p`, and
standard étale over `R` without any invertibility assumption on `a`.

This module develops the commutative-algebraic core of Artin–Schreier theory:

1. **Artin–Schreier polynomials**: `Polynomial.artinSchreierPoly`, unconditional monicity,
   degree formulas over nontrivial rings, formal derivative `-1`, and unconditional separability
   in characteristic `p`.
2. **Artin–Schreier algebras, étaleness, deck automorphisms, translations, and zero splitting**:
   `TauCeti.ArtinSchreierAlg`, `TauCeti.artinSchreierRoot`, `Fin p`-basis
   `TauCeti.artinSchreierAlgBasis`, unconditional freeness/finiteness, `[Nontrivial R]`-guarded
   `finrank = p`, standard étaleness and étaleness, `ZMod p`-deck automorphisms
   `TauCeti.artinSchreierAlgAut`, additive parameter translation
   `TauCeti.artinSchreierTranslateAlgEquiv` across `b - a = r ^ p - r`, and evaluation splitting
   `TauCeti.artinSchreierZeroAlgEquiv : ArtinSchreierAlg p (0 : R) ≃ₐ[R] (ZMod p → R)` via base
   change from `ZMod p`.

## Main declarations

- `Polynomial.artinSchreierPoly`, `Polynomial.monic_artinSchreierPoly`,
  `Polynomial.derivative_artinSchreierPoly`, `Polynomial.isUnit_derivative_artinSchreierPoly`,
  `Polynomial.separable_artinSchreierPoly`
- `TauCeti.ArtinSchreierAlg`, `TauCeti.artinSchreierRoot`, `TauCeti.artinSchreierAlgBasis`,
  `TauCeti.finrank_artinSchreierAlg`, `TauCeti.instIsStandardEtaleArtinSchreierAlg`,
  `TauCeti.instEtaleArtinSchreierAlg`
- `TauCeti.artinSchreierAlgAut`, `TauCeti.artinSchreierTranslateAlgEquiv`,
  `TauCeti.artinSchreierZeroAlgEquiv`
-/

public section

open Polynomial TensorProduct

universe u v

/-! ### 1. Artin–Schreier Polynomials and Their Unconditional Separability -/

namespace Polynomial

section Ring

variable {R : Type u} [CommRing R]

/-- The Artin–Schreier polynomial `X ^ p - X - C a` over a commutative ring `R`. -/
noncomputable def artinSchreierPoly (p : ℕ) (a : R) : R[X] :=
  X ^ p - X - C a

/-- Unfolding identity for `Polynomial.artinSchreierPoly`. -/
theorem artinSchreierPoly_def (p : ℕ) (a : R) :
    artinSchreierPoly p a = X ^ p - X - C a :=
  (rfl)

/-- At `a = 0`, `artinSchreierPoly p 0` reduces to `X ^ p - X`. -/
@[simp, grind =]
theorem artinSchreierPoly_zero (p : ℕ) : artinSchreierPoly p (0 : R) = X ^ p - X := by
  rw [artinSchreierPoly, map_zero, sub_zero]

/-- Mapping `artinSchreierPoly p a` along a ring homomorphism `f` gives
`artinSchreierPoly p (f a)`. -/
@[simp, grind =]
theorem map_artinSchreierPoly {S : Type v} [CommRing S] (f : R →+* S) (p : ℕ) (a : R) :
    (artinSchreierPoly p a).map f = artinSchreierPoly p (f a) := by
  simp [artinSchreierPoly]

/-- Evaluating `artinSchreierPoly p a` at `x : A` gives `x ^ p - x - algebraMap R A a`. -/
@[simp, grind =]
theorem aeval_artinSchreierPoly {A : Type v} [CommRing A] [Algebra R A] (p : ℕ) (a : R) (x : A) :
    aeval x (artinSchreierPoly p a) = x ^ p - x - algebraMap R A a := by
  rw [artinSchreierPoly, map_sub, map_sub, map_pow, aeval_X, aeval_C]

/-- For every prime `p` and `a : R`, `artinSchreierPoly p a` is unconditionally monic. -/
theorem monic_artinSchreierPoly (p : ℕ) [Fact p.Prime] (a : R) :
    (artinSchreierPoly p a).Monic := by
  nontriviality R using Polynomial.monic_of_subsingleton _
  have hlt : (X + C a).degree < ↑p := by
    refine (degree_add_le X (C a)).trans_lt (max_lt ?_ (degree_C_le.trans_lt ?_))
    · rw [degree_X]; exact_mod_cast (Fact.out : p.Prime).one_lt
    · exact_mod_cast (Fact.out : p.Prime).pos
  convert monic_X_pow_sub hlt using 1
  rw [artinSchreierPoly]; ring

/-- Over a nontrivial commutative ring `R`, `artinSchreierPoly p a` has `natDegree` equal to `p`
for prime `p`. -/
@[simp]
theorem natDegree_artinSchreierPoly [Nontrivial R] (p : ℕ) [Fact p.Prime] (a : R) :
    (artinSchreierPoly p a).natDegree = p := by
  rw [artinSchreierPoly, natDegree_sub_C, natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt]

/-- Over a nontrivial commutative ring `R`, `artinSchreierPoly p a` has `degree` equal to `p`
for prime `p`. -/
@[simp]
theorem degree_artinSchreierPoly [Nontrivial R] (p : ℕ) [Fact p.Prime] (a : R) :
    (artinSchreierPoly p a).degree = p := by
  rw [degree_eq_natDegree (monic_artinSchreierPoly p a).ne_zero, natDegree_artinSchreierPoly]

end Ring

section CharP

variable (p : ℕ) {R : Type u} [CommRing R] [CharP R p]

/-- In characteristic `p`, the formal derivative of `X ^ p - X - C a` is identically `-1`. -/
@[simp, grind =]
theorem derivative_artinSchreierPoly (a : R) : derivative (artinSchreierPoly p a) = -1 := by
  rw [artinSchreierPoly, derivative_sub, derivative_sub, derivative_X_pow, derivative_X,
    derivative_C, C_eq_natCast, CharP.cast_eq_zero, zero_mul, zero_sub, sub_zero]

/-- In characteristic `p`, the formal derivative of `artinSchreierPoly p a` is a unit in `R[X]`. -/
theorem isUnit_derivative_artinSchreierPoly (a : R) :
    IsUnit (derivative (artinSchreierPoly p a)) := by
  rw [derivative_artinSchreierPoly]; exact isUnit_one.neg

/-- In characteristic `p`, `artinSchreierPoly p a` is unconditionally separable in `R[X]`. -/
theorem separable_artinSchreierPoly (a : R) : (artinSchreierPoly p a).Separable := by
  rw [separable_def, derivative_artinSchreierPoly]; exact ⟨0, -1, by ring⟩

end CharP

end Polynomial

/-! ### 2. Artin–Schreier Algebras, Standard Étaleness, Translations, and Zero Splitting -/

namespace TauCeti

section AlgebraGeneral

variable {R : Type u} [CommRing R]

/-- The Artin–Schreier coordinate algebra `R[X]/(X ^ p - X - a)` attached to `p : ℕ` and `a : R`. -/
abbrev ArtinSchreierAlg (p : ℕ) (a : R) : Type u := AdjoinRoot (artinSchreierPoly p a)

/-- The distinguished Artin–Schreier root `ϑ_a = X mod (X ^ p - X - a)` in
`ArtinSchreierAlg p a`. -/
noncomputable def artinSchreierRoot (p : ℕ) (a : R) : ArtinSchreierAlg p a :=
  AdjoinRoot.root (artinSchreierPoly p a)

/-- Unfolding identity for `TauCeti.artinSchreierRoot`. -/
theorem artinSchreierRoot_def (p : ℕ) (a : R) :
    artinSchreierRoot p a = AdjoinRoot.root (artinSchreierPoly p a) := (rfl)

/-- Defining Artin–Schreier relation `ϑ_a ^ p - ϑ_a = algebraMap R _ a` in
`ArtinSchreierAlg p a`. -/
@[simp, grind =]
theorem artinSchreierRoot_pow_sub_self (p : ℕ) (a : R) :
    artinSchreierRoot p a ^ p - artinSchreierRoot p a = algebraMap R (ArtinSchreierAlg p a) a := by
  have h := AdjoinRoot.eval₂_root (artinSchreierPoly p a)
  rw [artinSchreierPoly, eval₂_sub, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero,
    ← AdjoinRoot.algebraMap_eq] at h
  exact h

end AlgebraGeneral

section PrimeStructure

variable (p : ℕ) [Fact p.Prime] {R : Type u} [CommRing R]

private noncomputable def basisOfSubsingleton {ι S M : Type*} [Semiring S] [Subsingleton S]
    [AddCommMonoid M] [Module S M] : Module.Basis ι S M :=
  have : Subsingleton M := Module.subsingleton S M
  have : Subsingleton (ι →₀ S) := Function.Injective.subsingleton DFunLike.coe_injective
  Module.Basis.ofRepr
    { toFun _ := 0, invFun _ := 0, map_add' _ _ := Subsingleton.elim _ _,
      map_smul' _ _ := Subsingleton.elim _ _, left_inv _ := Subsingleton.elim _ _,
      right_inv _ := Subsingleton.elim _ _ }

/-- Canonical `R`-basis `{1, ϑ_a, …, ϑ_a^(p-1)}` of `ArtinSchreierAlg p a` indexed by `Fin p`. -/
noncomputable def artinSchreierAlgBasis (a : R) :
    Module.Basis (Fin p) R (ArtinSchreierAlg p a) :=
  let _ := Classical.propDecidable (Nontrivial R)
  if hR : Nontrivial R then
    (AdjoinRoot.powerBasis' (monic_artinSchreierPoly p a)).basis.reindex
      (finCongr (natDegree_artinSchreierPoly p a))
  else
    have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    basisOfSubsingleton

/-- `ArtinSchreierAlg p a` is unconditionally a free `R`-module. -/
instance instModuleFreeArtinSchreierAlg (a : R) : Module.Free R (ArtinSchreierAlg p a) :=
  Module.Free.of_basis (artinSchreierAlgBasis p a)

/-- `ArtinSchreierAlg p a` is unconditionally a finite `R`-module. -/
instance instModuleFiniteArtinSchreierAlg (a : R) : Module.Finite R (ArtinSchreierAlg p a) :=
  (monic_artinSchreierPoly p a).finite_adjoinRoot

/-- Over a `[Nontrivial]` commutative ring `R`, `ArtinSchreierAlg p a` has `R`-rank `p`. -/
@[simp]
theorem finrank_artinSchreierAlg [Nontrivial R] (a : R) :
    Module.finrank R (ArtinSchreierAlg p a) = p := by
  rw [Module.finrank_eq_card_basis (artinSchreierAlgBasis p a), Fintype.card_fin]

end PrimeStructure

section CharPEtaleAndDeck

variable (p : ℕ) [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p]

/-- Over a characteristic-`p` ring `R`, `ArtinSchreierAlg p a` also has characteristic `p`. -/
instance instCharPArtinSchreierAlg (a : R) : CharP (ArtinSchreierAlg p a) p := by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  refine charP_of_injective_algebraMap
    (AdjoinRoot.of.injective_of_monic_of_degree_pos (monic_artinSchreierPoly p a) ?_) p
  rw [degree_artinSchreierPoly]; exact_mod_cast (Fact.out : p.Prime).pos

/-- Over any characteristic-`p` commutative ring `R`, `ArtinSchreierAlg p a` is unconditionally
standard étale over `R` (without any invertibility assumption on `a`). -/
instance instIsStandardEtaleArtinSchreierAlg (a : R) :
    Algebra.IsStandardEtale R (ArtinSchreierAlg p a) :=
  (monic_artinSchreierPoly p a).isStandardEtale_adjoinRoot (separable_artinSchreierPoly p a)

/-- Over any characteristic-`p` commutative ring `R`, `ArtinSchreierAlg p a` is unconditionally
étale over `R`. -/
instance instEtaleArtinSchreierAlg (a : R) : Algebra.Etale R (ArtinSchreierAlg p a) :=
  inferInstance

private lemma zmodCast_pow_eq_self {S : Type*} [CommRing S] [CharP S p] (c : ZMod p) :
    (ZMod.cast c : S) ^ p = ZMod.cast c := by
  change (ZMod.castHom (dvd_refl p) S c) ^ p = ZMod.castHom (dvd_refl p) S c
  rw [← map_pow, ZMod.pow_card]

private lemma zmodCast_pow_sub_self {S : Type*} [CommRing S] [CharP S p] (c : ZMod p) :
    (ZMod.cast c : S) ^ p - ZMod.cast c = 0 := by
  rw [zmodCast_pow_eq_self p c, sub_self]

omit [Fact p.Prime] in
private lemma algebraMap_zmodCast (S A : Type*) [CommRing S] [CharP S p] [CommRing A] [CharP A p]
    [Algebra S A] (c : ZMod p) : algebraMap S A (ZMod.cast c : S) = (ZMod.cast c : A) := by
  change ((algebraMap S A).comp (ZMod.castHom (dvd_refl p) S)) c = ZMod.castHom (dvd_refl p) A c
  exact RingHom.congr_fun (Subsingleton.elim _ _) c

/-- Every prime-subring translate `ϑ_a + c` (`c : ZMod p`) satisfies the Artin–Schreier equation
`(ϑ_a + c) ^ p - (ϑ_a + c) = algebraMap R _ a` in `ArtinSchreierAlg p a`. -/
@[simp, grind =]
theorem artinSchreierRoot_add_zmod_pow_sub (a : R) (c : ZMod p) :
    (artinSchreierRoot p a + ZMod.cast c) ^ p - (artinSchreierRoot p a + ZMod.cast c) =
      algebraMap R (ArtinSchreierAlg p a) a := by
  rw [add_pow_char, zmodCast_pow_eq_self p c, add_sub_add_right_eq_sub,
    artinSchreierRoot_pow_sub_self]

private noncomputable def artinSchreierShiftAlgHom (a : R) (c : ZMod p) :
    ArtinSchreierAlg p a →ₐ[R] ArtinSchreierAlg p a :=
  (AdjoinRoot.algHomEquiv (ArtinSchreierAlg p a) (artinSchreierPoly p a)).symm
    ⟨artinSchreierRoot p a + ZMod.cast c, by
      rw [aeval_artinSchreierPoly, artinSchreierRoot_add_zmod_pow_sub, sub_self]⟩

private lemma artinSchreierShiftAlgHom_root (a : R) (c : ZMod p) :
    artinSchreierShiftAlgHom p a c (artinSchreierRoot p a) =
      artinSchreierRoot p a + ZMod.cast c :=
  AdjoinRoot.algHomEquiv_symm_apply_root _

private lemma artinSchreierShiftAlgHom_zero (a : R) :
    artinSchreierShiftAlgHom p a 0 = AlgHom.id R (ArtinSchreierAlg p a) :=
  AdjoinRoot.algHom_ext (by
    change artinSchreierShiftAlgHom p a 0 (artinSchreierRoot p a) = artinSchreierRoot p a
    simp [artinSchreierShiftAlgHom_root])

private lemma artinSchreierShiftAlgHom_comp (a : R) (c d : ZMod p) :
    (artinSchreierShiftAlgHom p a d).comp (artinSchreierShiftAlgHom p a c) =
      artinSchreierShiftAlgHom p a (c + d) := by
  apply AdjoinRoot.algHom_ext
  change artinSchreierShiftAlgHom p a d (artinSchreierShiftAlgHom p a c (artinSchreierRoot p a)) =
    artinSchreierShiftAlgHom p a (c + d) (artinSchreierRoot p a)
  rw [artinSchreierShiftAlgHom_root, artinSchreierShiftAlgHom_root,
    ← algebraMap_zmodCast p R (ArtinSchreierAlg p a) c, map_add, AlgHom.commutes,
    artinSchreierShiftAlgHom_root, algebraMap_zmodCast p R (ArtinSchreierAlg p a) c, add_assoc]
  congr 1
  change ZMod.castHom (dvd_refl p) _ d + ZMod.castHom (dvd_refl p) _ c =
    ZMod.castHom (dvd_refl p) _ (c + d)
  rw [← map_add, add_comm]

/-- The `R`-algebra automorphism of `ArtinSchreierAlg p a` sending `ϑ_a ↦ ϑ_a + c` for
`c : ZMod p`. -/
noncomputable def artinSchreierAlgAut (a : R) (c : ZMod p) :
    ArtinSchreierAlg p a ≃ₐ[R] ArtinSchreierAlg p a :=
  AlgEquiv.ofAlgHom (artinSchreierShiftAlgHom p a c) (artinSchreierShiftAlgHom p a (-c))
    (by rw [artinSchreierShiftAlgHom_comp, neg_add_cancel, artinSchreierShiftAlgHom_zero])
    (by rw [artinSchreierShiftAlgHom_comp, add_neg_cancel, artinSchreierShiftAlgHom_zero])

/-- The deck automorphism `artinSchreierAlgAut p a c` sends `ϑ_a` to `ϑ_a + ZMod.cast c`. -/
@[simp, grind =]
theorem artinSchreierAlgAut_root (a : R) (c : ZMod p) :
    artinSchreierAlgAut p a c (artinSchreierRoot p a) = artinSchreierRoot p a + ZMod.cast c :=
  artinSchreierShiftAlgHom_root p a c

/-- The deck automorphism attached to `0 : ZMod p` is the identity `AlgEquiv.refl`. -/
@[simp]
theorem artinSchreierAlgAut_zero (a : R) : artinSchreierAlgAut p a 0 = AlgEquiv.refl :=
  AlgEquiv.ext fun x ↦ DFunLike.congr_fun (artinSchreierShiftAlgHom_zero p a) x

/-- Coordinate-algebra deck automorphisms compose additively in `ZMod p`. -/
theorem artinSchreierAlgAut_add (a : R) (c d : ZMod p) :
    artinSchreierAlgAut p a (c + d) =
      (artinSchreierAlgAut p a c).trans (artinSchreierAlgAut p a d) :=
  AlgEquiv.ext fun x ↦ (DFunLike.congr_fun (artinSchreierShiftAlgHom_comp p a c d) x).symm

/-- The inverse of `artinSchreierAlgAut p a c` is `artinSchreierAlgAut p a (-c)`. -/
@[simp, grind =]
theorem artinSchreierAlgAut_symm (a : R) (c : ZMod p) :
    (artinSchreierAlgAut p a c).symm = artinSchreierAlgAut p a (-c) := by
  ext x; apply (artinSchreierAlgAut p a c).injective
  rw [AlgEquiv.apply_symm_apply, ← AlgEquiv.trans_apply, ← artinSchreierAlgAut_add,
    neg_add_cancel, artinSchreierAlgAut_zero]
  rfl

/-! #### Parameter Translation Across `b - a = r ^ p - r` -/

private noncomputable def artinSchreierTranslateHom {a b r : R} (h : b - a = r ^ p - r) :
    ArtinSchreierAlg p b →ₐ[R] ArtinSchreierAlg p a :=
  (AdjoinRoot.algHomEquiv (ArtinSchreierAlg p a) (artinSchreierPoly p b)).symm
    ⟨artinSchreierRoot p a + algebraMap R (ArtinSchreierAlg p a) r, by
      have hr : (algebraMap R (ArtinSchreierAlg p a) r) ^ p -
          algebraMap R (ArtinSchreierAlg p a) r =
          algebraMap R (ArtinSchreierAlg p a) b - algebraMap R (ArtinSchreierAlg p a) a := by
        rw [← map_pow, ← map_sub, ← map_sub, h]
      rw [aeval_artinSchreierPoly, add_pow_char]
      linear_combination artinSchreierRoot_pow_sub_self p a + hr⟩

private lemma artinSchreierTranslateHom_root {a b r : R} (h : b - a = r ^ p - r) :
    artinSchreierTranslateHom p h (artinSchreierRoot p b) =
      artinSchreierRoot p a + algebraMap R (ArtinSchreierAlg p a) r :=
  AdjoinRoot.algHomEquiv_symm_apply_root _

private lemma artinSchreierTranslateHom_inv_rel {a b r : R} (h : b - a = r ^ p - r) :
    a - b = (-r) ^ p - (-r) := by
  have h0 : r ^ p + (-r) ^ p = 0 := by
    rw [← add_pow_char, add_neg_cancel, zero_pow (Fact.out : p.Prime).ne_zero]
  have hneg : (-r) ^ p = -(r ^ p) := eq_neg_of_add_eq_zero_right h0
  rw [hneg]
  linear_combination -h

/-- Parameter-translation `R`-algebra isomorphism `ArtinSchreierAlg p b ≃ₐ[R] ArtinSchreierAlg p a`
for `b - a = r ^ p - r`, sending `ϑ_b ↦ ϑ_a + algebraMap R _ r` and inversely
`ϑ_a ↦ ϑ_b - algebraMap R _ r`. -/
noncomputable def artinSchreierTranslateAlgEquiv {a b r : R} (h : b - a = r ^ p - r) :
    ArtinSchreierAlg p b ≃ₐ[R] ArtinSchreierAlg p a :=
  AlgEquiv.ofAlgHom (artinSchreierTranslateHom p h)
    (artinSchreierTranslateHom p (artinSchreierTranslateHom_inv_rel p h))
    (AdjoinRoot.algHom_ext (by
      change artinSchreierTranslateHom p h
          (artinSchreierTranslateHom p (artinSchreierTranslateHom_inv_rel p h)
            (artinSchreierRoot p a)) = artinSchreierRoot p a
      rw [artinSchreierTranslateHom_root, map_add, AlgHom.commutes,
        artinSchreierTranslateHom_root, map_neg]; ring))
    (AdjoinRoot.algHom_ext (by
      change artinSchreierTranslateHom p (artinSchreierTranslateHom_inv_rel p h)
          (artinSchreierTranslateHom p h (artinSchreierRoot p b)) = artinSchreierRoot p b
      rw [artinSchreierTranslateHom_root, map_add, AlgHom.commutes,
        artinSchreierTranslateHom_root, map_neg]; ring))

/-- Parameter translation `artinSchreierTranslateAlgEquiv p h` sends `ϑ_b` to
`ϑ_a + algebraMap R _ r`. -/
@[simp, grind =]
theorem artinSchreierTranslateAlgEquiv_apply_root {a b r : R} (h : b - a = r ^ p - r) :
    artinSchreierTranslateAlgEquiv p h (artinSchreierRoot p b) =
      artinSchreierRoot p a + algebraMap R (ArtinSchreierAlg p a) r :=
  artinSchreierTranslateHom_root p h

/-- The inverse parameter translation `(artinSchreierTranslateAlgEquiv p h).symm` sends `ϑ_a` to
`ϑ_b - algebraMap R _ r`. -/
@[simp, grind =]
theorem artinSchreierTranslateAlgEquiv_symm_apply_root {a b r : R} (h : b - a = r ^ p - r) :
    (artinSchreierTranslateAlgEquiv p h).symm (artinSchreierRoot p a) =
      artinSchreierRoot p b - algebraMap R (ArtinSchreierAlg p b) r := by
  change artinSchreierTranslateHom p (artinSchreierTranslateHom_inv_rel p h)
    (artinSchreierRoot p a) = _
  rw [artinSchreierTranslateHom_root, map_neg, sub_eq_add_neg]

/-- Parameter translation commutes with every `ZMod p`-deck automorphism of `ArtinSchreierAlg`. -/
theorem artinSchreierTranslateAlgEquiv_comm_aut {a b r : R} (h : b - a = r ^ p - r) (c : ZMod p) :
    (artinSchreierAlgAut p b c).trans (artinSchreierTranslateAlgEquiv p h) =
      (artinSchreierTranslateAlgEquiv p h).trans (artinSchreierAlgAut p a c) := by
  apply AlgEquiv.coe_toAlgHom_injective; apply AdjoinRoot.algHom_ext
  change artinSchreierTranslateAlgEquiv p h (artinSchreierAlgAut p b c (artinSchreierRoot p b)) =
    artinSchreierAlgAut p a c (artinSchreierTranslateAlgEquiv p h (artinSchreierRoot p b))
  rw [artinSchreierAlgAut_root, ← algebraMap_zmodCast p R (ArtinSchreierAlg p b) c, map_add,
    AlgEquiv.commutes, artinSchreierTranslateAlgEquiv_apply_root, map_add, AlgEquiv.commutes,
    artinSchreierAlgAut_root, ← algebraMap_zmodCast p R (ArtinSchreierAlg p a) c]
  ring

/-! #### Zero Splitting via Base Change from `ZMod p` -/

private noncomputable def artinSchreierZeroEvalAtHom (S : Type u) [CommRing S] [CharP S p]
    (c : ZMod p) : ArtinSchreierAlg p (0 : S) →ₐ[S] S :=
  (AdjoinRoot.algHomEquiv S (artinSchreierPoly p (0 : S))).symm ⟨ZMod.cast c, by
    rw [aeval_artinSchreierPoly, map_zero, sub_zero]; exact zmodCast_pow_sub_self p c⟩

private lemma artinSchreierZeroEvalAtHom_root (S : Type u) [CommRing S] [CharP S p] (c : ZMod p) :
    artinSchreierZeroEvalAtHom p S c (artinSchreierRoot p (0 : S)) = ZMod.cast c :=
  AdjoinRoot.algHomEquiv_symm_apply_root _

private noncomputable def artinSchreierZeroEvalHom (S : Type u) [CommRing S] [CharP S p] :
    ArtinSchreierAlg p (0 : S) →ₐ[S] (ZMod p → S) :=
  AlgHom.pi (artinSchreierZeroEvalAtHom p S)

private lemma artinSchreierZeroEvalHom_root (S : Type u) [CommRing S] [CharP S p] (c : ZMod p) :
    artinSchreierZeroEvalHom p S (artinSchreierRoot p (0 : S)) c = ZMod.cast c := by
  rw [artinSchreierZeroEvalHom, AlgHom.pi_apply, artinSchreierZeroEvalAtHom_root]

private lemma artinSchreierZeroEvalHom_zmod_bijective :
    Function.Bijective (artinSchreierZeroEvalHom p (ZMod p)) := by
  let χ := artinSchreierZeroEvalAtHom p (ZMod p)
  have hχ_root (c : ZMod p) : χ c (artinSchreierRoot p (0 : ZMod p)) = c := by
    rw [artinSchreierZeroEvalAtHom_root, ZMod.cast_id']; rfl
  have hχ_inj : Function.Injective χ := fun c d hcd ↦ by
    simpa [hχ_root] using DFunLike.congr_fun hcd (artinSchreierRoot p (0 : ZMod p))
  refine TauCeti.AlgHom.pi_bijective_of_injective χ hχ_inj (injective_iff_map_eq_zero _ |>.mpr ?_)
  intro x hx
  obtain ⟨q, hq_deg, rfl⟩ :=
    AdjoinRoot.exists_degree_lt_mk_eq (monic_artinSchreierPoly p (0 : ZMod p)) x
  have hq_lt : q.degree < (Finset.univ : Finset (ZMod p)).card := by
    rw [degree_artinSchreierPoly] at hq_deg; simpa using hq_deg
  have hq0 : q = 0 := Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero
    (s := Finset.univ) (v := id) Function.injective_id.injOn hq_lt fun c _ ↦ by
      have hc0 := congrFun hx c
      rw [AlgHom.pi_apply, AdjoinRoot.algHom_mk] at hc0
      change aeval (χ c (artinSchreierRoot p (0 : ZMod p))) q = 0 at hc0
      simpa [hχ_root] using hc0
  simp [hq0]

private noncomputable def adjoinRootEqAlgEquiv {S : Type u} [CommRing S] {f g : S[X]}
    (h : f = g) : AdjoinRoot f ≃ₐ[S] AdjoinRoot g := h ▸ AlgEquiv.refl

private lemma adjoinRootEqAlgEquiv_root {S : Type u} [CommRing S] {f g : S[X]} (h : f = g) :
    adjoinRootEqAlgEquiv h (AdjoinRoot.root f) = AdjoinRoot.root g := by subst h; rfl

private lemma artinSchreierZeroEvalHom_bijective :
    Function.Bijective (artinSchreierZeroEvalHom p R) := by
  let _ : Algebra (ZMod p) R := ZMod.algebra R p
  let eF : ArtinSchreierAlg p (0 : ZMod p) ≃ₐ[ZMod p] (ZMod p → ZMod p) :=
    AlgEquiv.ofBijective (artinSchreierZeroEvalHom p (ZMod p))
      (artinSchreierZeroEvalHom_zmod_bijective p)
  have hmap : (artinSchreierPoly p (0 : ZMod p)).map (algebraMap (ZMod p) R) =
      artinSchreierPoly p (0 : R) := by rw [map_artinSchreierPoly, map_zero]
  let eL : R ⊗[ZMod p] ArtinSchreierAlg p (0 : ZMod p) ≃ₐ[R] ArtinSchreierAlg p (0 : R) :=
    (AdjoinRoot.algebraTensorAlgEquiv R (artinSchreierPoly p (0 : ZMod p))).trans
      (adjoinRootEqAlgEquiv hmap)
  let eMid : R ⊗[ZMod p] ArtinSchreierAlg p (0 : ZMod p) ≃ₐ[R] R ⊗[ZMod p] (ZMod p → ZMod p) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) eF
  let eR : R ⊗[ZMod p] (ZMod p → ZMod p) ≃ₐ[R] (ZMod p → R) :=
    Algebra.TensorProduct.piScalarRight (ZMod p) R R (ZMod p)
  let eBase : ArtinSchreierAlg p (0 : R) ≃ₐ[R] (ZMod p → R) := eL.symm.trans (eMid.trans eR)
  have heq : (artinSchreierZeroEvalHom p R).comp eL.toAlgHom = eBase.toAlgHom.comp eL.toAlgHom := by
    apply Algebra.TensorProduct.ext
    · ext
    · apply AdjoinRoot.algHom_ext; ext c
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, AlgEquiv.coe_toAlgHom]
      have hl : eL (1 ⊗ₜ[ZMod p] AdjoinRoot.root _) = artinSchreierRoot p (0 : R) := by
        rw [AlgEquiv.trans_apply, AdjoinRoot.algebraTensorAlgEquiv_one_tmul_root,
          adjoinRootEqAlgEquiv_root, artinSchreierRoot_def]
      have hb : eBase (eL (1 ⊗ₜ[ZMod p] AdjoinRoot.root _)) =
          eR (eMid (1 ⊗ₜ[ZMod p] AdjoinRoot.root _)) := by simp [eBase]
      rw [hb, hl, artinSchreierZeroEvalHom_root]
      have hm : eMid (1 ⊗ₜ[ZMod p] AdjoinRoot.root _) =
          1 ⊗ₜ[ZMod p] eF (artinSchreierRoot p (0 : ZMod p)) := rfl
      rw [hm, Algebra.TensorProduct.piScalarRight_tmul_apply]
      have heF : eF (artinSchreierRoot p (0 : ZMod p)) c = c := by
        rw [AlgEquiv.ofBijective_apply, artinSchreierZeroEvalHom_root, ZMod.cast_id']; rfl
      rw [heF]; exact (mul_one _).symm
  have hfn : (artinSchreierZeroEvalHom p R : ArtinSchreierAlg p (0 : R) → _) = eBase := by
    ext x c; simpa using congrFun (DFunLike.congr_fun heq (eL.symm x)) c
  rw [hfn]; exact eBase.bijective

/-- At `a = 0`, evaluation at all `c : ZMod p` defines an `R`-algebra isomorphism
`ArtinSchreierAlg p (0 : R) ≃ₐ[R] (ZMod p → R)` sending `f(ϑ_0) ↦ fun c ↦ f(c)`. -/
noncomputable def artinSchreierZeroAlgEquiv :
    ArtinSchreierAlg p (0 : R) ≃ₐ[R] (ZMod p → R) :=
  AlgEquiv.ofBijective (artinSchreierZeroEvalHom p R) (artinSchreierZeroEvalHom_bijective p)

/-- On the distinguished root `ϑ_0`, `artinSchreierZeroAlgEquiv p` evaluates at `c : ZMod p` to
`ZMod.cast c`. -/
@[simp, grind =]
theorem artinSchreierZeroAlgEquiv_apply_root (c : ZMod p) :
    artinSchreierZeroAlgEquiv p (artinSchreierRoot p (0 : R)) c = ZMod.cast c :=
  artinSchreierZeroEvalHom_root p R c

/-- On a quotient class `AdjoinRoot.mk _ f`, `artinSchreierZeroAlgEquiv p` evaluates at
`c : ZMod p` to `aeval (ZMod.cast c : R) f`. -/
@[simp, grind =]
theorem artinSchreierZeroAlgEquiv_apply_mk (f : R[X]) (c : ZMod p) :
    artinSchreierZeroAlgEquiv p (AdjoinRoot.mk (artinSchreierPoly p (0 : R)) f) c =
      aeval (ZMod.cast c : R) f := by
  change artinSchreierZeroEvalAtHom p R c (AdjoinRoot.mk (artinSchreierPoly p (0 : R)) f) = _
  rw [AdjoinRoot.algHom_mk]
  change aeval (artinSchreierZeroEvalAtHom p R c (artinSchreierRoot p (0 : R))) f = _
  rw [artinSchreierZeroEvalAtHom_root]

end CharPEtaleAndDeck

end TauCeti

end
