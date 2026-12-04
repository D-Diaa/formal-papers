module

public import PaperLib.AlgebraicGeometry.FiniteEtale.ArtinSchreier.Algebra
public import TauCeti.AlgebraicGeometry.FiniteEtale.AffineFiber

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Artin–Schreier Finite Étale Covers, Deck Actions, and Geometric Fibers

Over a commutative ring `R` of prime characteristic `p`, this module constructs the affine finite
étale Artin–Schreier cover `artinSchreierCover p a = Spec(R[X]/(X ^ p - X - a)) ⟶ Spec R`,
its contravariant `ZMod p`-deck action, parameter-translation and splitting isomorphisms, and the
identification of its geometric fibers with Artin–Schreier roots:

1. **Finite étale covers and deck actions**: `TauCeti.FiniteEtaleScheme.artinSchreierAlgebra`,
   `TauCeti.FiniteEtaleScheme.artinSchreierCover`, deck transformations
   `TauCeti.FiniteEtaleScheme.artinSchreierCoverDeck` assembling into
   `TauCeti.FiniteEtaleScheme.artinSchreierCoverDeckHom`, deck-equivariant translation isomorphism
   `TauCeti.FiniteEtaleScheme.artinSchreierCoverTranslateIso`, and trivial cover splitting
   `TauCeti.FiniteEtaleScheme.artinSchreierCoverZeroIso` and
   `TauCeti.FiniteEtaleScheme.artinSchreierCoverSplitIso`.
2. **Geometric fibers and `ZMod p`-equivariance**:
   `TauCeti.FiniteEtaleScheme.artinSchreierCoverFiberEquiv` identifying the geometric fiber at a
   separably closed point `Spec Ω ⟶ Spec R` with `{ω : Ω // ω ^ p - ω = algebraMap R Ω a}`
   equivariantly for the `ZMod p`-translation action, specializing at `algebraMap R Ω a = 0` to
   `TauCeti.FiniteEtaleScheme.artinSchreierCoverFiberEquivZMod`.

## Main declarations

- `TauCeti.FiniteEtaleScheme.artinSchreierAlgebra`,
  `TauCeti.FiniteEtaleScheme.artinSchreierCover`,
  `TauCeti.FiniteEtaleScheme.artinSchreierCoverDeck`,
  `TauCeti.FiniteEtaleScheme.artinSchreierCoverDeckHom`,
  `TauCeti.FiniteEtaleScheme.artinSchreierCoverTranslateIso`,
  `TauCeti.FiniteEtaleScheme.artinSchreierCoverZeroIso`,
  `TauCeti.FiniteEtaleScheme.artinSchreierCoverSplitIso`
- `TauCeti.FiniteEtaleScheme.artinSchreierCoverFiberEquiv`,
  `TauCeti.FiniteEtaleScheme.coe_artinSchreierCoverFiberEquiv_apply`,
  `TauCeti.FiniteEtaleScheme.artinSchreierCoverFiberEquiv_map_deck`,
  `TauCeti.FiniteEtaleScheme.artinSchreierCoverFiberEquivZMod`,
  `TauCeti.FiniteEtaleScheme.artinSchreierCoverFiberEquivZMod_map_deck`
-/

public section

open CategoryTheory AlgebraicGeometry Opposite Polynomial

universe u

namespace TauCeti

namespace FiniteEtaleScheme

/-! ### 1. Artin–Schreier Finite Étale Covers and Deck Transformations -/

section CoverAndDeck

variable (p : ℕ) [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p]

/-- The Artin–Schreier algebra `R[X]/(X ^ p - X - a)` bundled as an object of
`CommAlgCat.FiniteEtale R`. -/
noncomputable abbrev artinSchreierAlgebra (a : R) : CommAlgCat.FiniteEtale.{u} R :=
  CommAlgCat.FiniteEtale.of R (ArtinSchreierAlg p a)

/-- **The Artin–Schreier cover** `Spec(R[X]/(X ^ p - X - a)) ⟶ Spec R` in
`FiniteEtaleScheme (Spec (.of R))`, unconditionally finite étale for every `a : R`. -/
@[expose] noncomputable def artinSchreierCover (a : R) : FiniteEtaleScheme (Spec (.of R)) :=
  (spec (.of R)).obj (op (artinSchreierAlgebra p a))

/-- Unfolding identity for `TauCeti.FiniteEtaleScheme.artinSchreierCover`. -/
theorem artinSchreierCover_def (a : R) :
    artinSchreierCover p a = (spec (.of R)).obj (op (artinSchreierAlgebra p a)) := (rfl)

private noncomputable def artinSchreierAlgebraDeck (a : R) (c : ZMod p) :
    artinSchreierAlgebra p a ≅ artinSchreierAlgebra p a :=
  CommAlgCat.FiniteEtale.isoMk (artinSchreierAlgAut p a c)

private lemma artinSchreierAlgebraDeck_hom_hom_hom (a : R) (c : ZMod p) :
    (artinSchreierAlgebraDeck p a c).hom.hom.hom =
      (artinSchreierAlgAut p a c : ArtinSchreierAlg p a →ₐ[R] ArtinSchreierAlg p a) := rfl

/-- The Artin–Schreier deck transformation `δ_c : artinSchreierCover p a ≅ artinSchreierCover p a`
for `c : ZMod p`, induced contravariantly by `ϑ_a ↦ ϑ_a + c`. -/
noncomputable def artinSchreierCoverDeck (a : R) (c : ZMod p) :
    artinSchreierCover p a ≅ artinSchreierCover p a :=
  (spec (.of R)).mapIso (artinSchreierAlgebraDeck p a c).op

/-- Unfolding identity for `TauCeti.FiniteEtaleScheme.artinSchreierCoverDeck`. -/
theorem artinSchreierCoverDeck_def (a : R) (c : ZMod p) :
    artinSchreierCoverDeck p a c =
      (spec (.of R)).mapIso (CommAlgCat.FiniteEtale.isoMk (artinSchreierAlgAut p a c)).op := (rfl)

/-- The deck transformation attached to `0 : ZMod p` is the identity automorphism. -/
@[simp, grind =]
theorem artinSchreierCoverDeck_zero (a : R) : artinSchreierCoverDeck p a 0 = Iso.refl _ := by
  have h0 : artinSchreierAlgebraDeck p a 0 = Iso.refl _ := by
    ext : 3; exact AlgHom.ext fun x ↦ by simp [artinSchreierAlgebraDeck_hom_hom_hom]
  ext : 1; rw [artinSchreierCoverDeck, h0, Iso.op_refl, Functor.mapIso_refl]; rfl

/-- Deck transformations satisfy `δ_{c + d} = δ_c ≪≫ δ_d` (`δ_d ∘ δ_c = δ_c ≫ δ_d` in
`FiniteEtaleScheme (Spec (.of R))`). -/
@[simp, grind =]
theorem artinSchreierCoverDeck_add (a : R) (c d : ZMod p) :
    artinSchreierCoverDeck p a (c + d) =
      artinSchreierCoverDeck p a c ≪≫ artinSchreierCoverDeck p a d := by
  have hadd : artinSchreierAlgebraDeck p a (c + d) =
      artinSchreierAlgebraDeck p a d ≪≫ artinSchreierAlgebraDeck p a c := by
    ext : 3
    exact AlgHom.ext fun x ↦ by
      simp [artinSchreierAlgebraDeck_hom_hom_hom, artinSchreierAlgAut_add, add_comm c d]
  ext : 1; rw [artinSchreierCoverDeck, hadd, Iso.op_trans, Functor.mapIso_trans]; rfl

/-- The deck transformation attached to `-c : ZMod p` is the inverse of
`artinSchreierCoverDeck p a c`. -/
@[simp, grind =]
theorem artinSchreierCoverDeck_neg (a : R) (c : ZMod p) :
    artinSchreierCoverDeck p a (-c) = (artinSchreierCoverDeck p a c).symm := by
  ext : 1
  rw [← cancel_mono (artinSchreierCoverDeck p a c).hom, Iso.symm_hom, Iso.inv_hom_id,
    ← Iso.trans_hom, ← artinSchreierCoverDeck_add, neg_add_cancel, artinSchreierCoverDeck_zero,
    Iso.refl_hom]

/-- Bundled group homomorphism `Multiplicative (ZMod p) →* Aut (artinSchreierCover p a)`
realizing the `ZMod p`-deck action by automorphisms of `artinSchreierCover p a`
(where multiplication in `Aut` is composition `f * g = g ≫ f`). -/
noncomputable def artinSchreierCoverDeckHom (a : R) :
    Multiplicative (ZMod p) →* Aut (artinSchreierCover p a) where
  toFun c := .of (artinSchreierCoverDeck p a c.toAdd)
  map_one' := Aut.ext (artinSchreierCoverDeck_zero p a)
  map_mul' c d := Aut.ext (Iso.ext (by
    change (artinSchreierCoverDeck p a (c.toAdd + d.toAdd)).hom =
      (artinSchreierCoverDeck p a d.toAdd).hom ≫ (artinSchreierCoverDeck p a c.toAdd).hom
    rw [add_comm, artinSchreierCoverDeck_add, Iso.trans_hom]))

/-- Unfolding the underlying isomorphism of `artinSchreierCoverDeckHom p a c` recovers
`artinSchreierCoverDeck p a c.toAdd`. -/
@[simp, grind =]
theorem artinSchreierCoverDeckHom_apply (a : R) (c : Multiplicative (ZMod p)) :
    (artinSchreierCoverDeckHom p a c).asIso = artinSchreierCoverDeck p a c.toAdd := (rfl)

/-! #### Scheme-Level Parameter Translation and Trivial Cover Splitting -/

/-- For `b - a = r ^ p - r` in `R`, the isomorphism of finite étale covers
`artinSchreierCover p a ≅ artinSchreierCover p b` induced contravariantly by
`artinSchreierTranslateAlgEquiv p h : ArtinSchreierAlg p b ≃ₐ[R] ArtinSchreierAlg p a`. -/
noncomputable def artinSchreierCoverTranslateIso {a b r : R} (h : b - a = r ^ p - r) :
    artinSchreierCover p a ≅ artinSchreierCover p b :=
  (spec (.of R)).mapIso (CommAlgCat.FiniteEtale.isoMk (artinSchreierTranslateAlgEquiv p h)).op

/-- Unfolding identity for `TauCeti.FiniteEtaleScheme.artinSchreierCoverTranslateIso`. -/
theorem artinSchreierCoverTranslateIso_def {a b r : R} (h : b - a = r ^ p - r) :
    artinSchreierCoverTranslateIso p h =
      (spec (.of R)).mapIso
        (CommAlgCat.FiniteEtale.isoMk (artinSchreierTranslateAlgEquiv p h)).op := (rfl)

/-- Parameter translation `artinSchreierCoverTranslateIso p h` commutes with every deck
transformation `artinSchreierCoverDeck p _ c`. -/
@[reassoc]
theorem artinSchreierCoverTranslateIso_comm_deck {a b r : R} (h : b - a = r ^ p - r)
    (c : ZMod p) :
    (artinSchreierCoverDeck p a c).hom ≫ (artinSchreierCoverTranslateIso p h).hom =
      (artinSchreierCoverTranslateIso p h).hom ≫ (artinSchreierCoverDeck p b c).hom := by
  let tIso : artinSchreierAlgebra p b ≅ artinSchreierAlgebra p a :=
    CommAlgCat.FiniteEtale.isoMk (artinSchreierTranslateAlgEquiv p h)
  have hcomm : tIso.hom ≫ (artinSchreierAlgebraDeck p a c).hom =
      (artinSchreierAlgebraDeck p b c).hom ≫ tIso.hom := by
    ext : 2; exact congrArg AlgEquiv.toAlgHom (artinSchreierTranslateAlgEquiv_comm_aut p h c).symm
  change (spec (.of R)).map (artinSchreierAlgebraDeck p a c).hom.op ≫
      (spec (.of R)).map tIso.hom.op =
    (spec (.of R)).map tIso.hom.op ≫ (spec (.of R)).map (artinSchreierAlgebraDeck p b c).hom.op
  rw [← (spec (.of R)).map_comp, ← (spec (.of R)).map_comp, ← op_comp, ← op_comp, hcomm]

/-- Isomorphism `artinSchreierCover p (0 : R) ≅ Spec (ZMod p → R)` over `Spec (.of R)`. -/
noncomputable def artinSchreierCoverZeroIso :
    artinSchreierCover p (0 : R) ≅ (spec (.of R)).obj (op (.of R (ZMod p → R))) :=
  (spec (.of R)).mapIso
    (CommAlgCat.FiniteEtale.isoMk (artinSchreierZeroAlgEquiv (R := R) p)).symm.op

/-- Whenever `a = r ^ p - r` for some `r : R`, `artinSchreierCover p a` is isomorphic in
`FiniteEtaleScheme (Spec (.of R))` to the trivial cover `Spec (ZMod p → R)`. -/
noncomputable def artinSchreierCoverSplitIso {a r : R} (h : a = r ^ p - r) :
    artinSchreierCover p a ≅ (spec (.of R)).obj (op (.of R (ZMod p → R))) :=
  (artinSchreierCoverTranslateIso p (a := 0) (b := a) (r := r) (by simpa using h)).symm ≪≫
    artinSchreierCoverZeroIso p

end CoverAndDeck

/-! ### 2. Geometric Fibers of Artin–Schreier Covers and `ZMod p`-Equivariance -/

section GeometricFibers

variable (p : ℕ) [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p]

private lemma zmodCast_pow_sub_self {S : Type*} [CommRing S] [CharP S p] (c : ZMod p) :
    (ZMod.cast c : S) ^ p - ZMod.cast c = 0 := by
  change (ZMod.castHom (dvd_refl p) S c) ^ p - ZMod.castHom (dvd_refl p) S c = 0
  rw [← map_pow, ZMod.pow_card, sub_self]

omit [Fact p.Prime] in
private lemma algebraMap_zmodCast (S A : Type*) [CommRing S] [CharP S p] [CommRing A] [CharP A p]
    [Algebra S A] (c : ZMod p) : algebraMap S A (ZMod.cast c : S) = (ZMod.cast c : A) := by
  change ((algebraMap S A).comp (ZMod.castHom (dvd_refl p) S)) c = ZMod.castHom (dvd_refl p) A c
  exact RingHom.congr_fun (Subsingleton.elim _ _) c

private lemma charP_geometric_point (Ω : Type u) [Field Ω] (S : Type u) [CommRing S] [CharP S p]
    [Algebra S Ω] : CharP Ω p := by
  refine ⟨fun n ↦ ?_⟩
  have hp0 : (p : Ω) = 0 := by rw [← map_natCast (algebraMap S Ω), CharP.cast_eq_zero, map_zero]
  refine ⟨fun hn ↦ ?_, fun ⟨k, hk⟩ ↦ by rw [hk, Nat.cast_mul, hp0, zero_mul]⟩
  by_contra hndvd
  obtain ⟨u, v, huv⟩ := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hndvd).isCoprime
  have hc := congrArg (Int.cast (R := Ω)) huv
  push_cast at hc
  rw [hp0, hn, mul_zero, mul_zero, add_zero] at hc
  exact one_ne_zero hc.symm

variable (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra R Ω]

/-- **Geometric fiber of an Artin–Schreier cover.** At the geometric point
`x = Spec.map (CommRingCat.ofHom (algebraMap R Ω))` of `Spec (.of R)` (`Ω` separably closed),
evaluation at `ϑ_a` identifies `(fiber x).obj (artinSchreierCover p a)` with the set of roots
`{ω : Ω // ω ^ p - ω = algebraMap R Ω a}`. -/
noncomputable def artinSchreierCoverFiberEquiv (a : R) :
    (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj (artinSchreierCover p a) ≃
      {ω : Ω // ω ^ p - ω = algebraMap R Ω a} :=
  (specFiberEquiv (.of R) Ω (artinSchreierAlgebra p a)).trans <|
    (AdjoinRoot.algHomEquiv Ω (artinSchreierPoly p a)).trans <|
      Equiv.subtypeEquivRight fun ω ↦ by rw [aeval_artinSchreierPoly, sub_eq_zero]

/-- Evaluating `artinSchreierCoverFiberEquiv` on a fiber point `y` yields the value of the
associated `R`-algebra homomorphism `ArtinSchreierAlg p a →ₐ[R] Ω` on `artinSchreierRoot p a`. -/
theorem coe_artinSchreierCoverFiberEquiv_apply (a : R)
    (y : (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj (artinSchreierCover p a)) :
    (artinSchreierCoverFiberEquiv p Ω a y : Ω) =
      specFiberEquiv (.of R) Ω (artinSchreierAlgebra p a) y (artinSchreierRoot p a) := by
  rw [artinSchreierRoot_def]
  exact AdjoinRoot.coe_algHomEquiv_apply _

/-- Evaluating the `R`-algebra homomorphism associated to
`(artinSchreierCoverFiberEquiv p Ω a).symm ω` at `artinSchreierRoot p a` returns `(ω : Ω)`. -/
@[simp, grind =]
theorem artinSchreierCoverFiberEquiv_symm_apply_root (a : R)
    (ω : {ω : Ω // ω ^ p - ω = algebraMap R Ω a}) :
    specFiberEquiv (.of R) Ω (artinSchreierAlgebra p a)
      ((artinSchreierCoverFiberEquiv p Ω a).symm ω) (artinSchreierRoot p a) = (ω : Ω) := by
  rw [← coe_artinSchreierCoverFiberEquiv_apply, Equiv.apply_symm_apply]

variable {Ω} in
/-- On geometric fibers, the deck transformation `artinSchreierCoverDeck p a c` translates roots by
`ω ↦ ω + ZMod.cast c`. -/
@[simp, grind =]
theorem artinSchreierCoverFiberEquiv_map_deck (a : R) (c : ZMod p)
    (y : (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj (artinSchreierCover p a)) :
    (artinSchreierCoverFiberEquiv p Ω a
        ((fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).map
          (artinSchreierCoverDeck p a c).hom y) : Ω) =
      (artinSchreierCoverFiberEquiv p Ω a y : Ω) + ZMod.cast c := by
  rw [coe_artinSchreierCoverFiberEquiv_apply, coe_artinSchreierCoverFiberEquiv_apply]
  refine (DFunLike.congr_fun
    (specFiberEquiv_map (.of R) Ω (artinSchreierAlgebraDeck p a c).hom y)
    (artinSchreierRoot p a)).trans ?_
  have : CharP Ω p := charP_geometric_point p Ω R
  rw [AlgHom.comp_apply, artinSchreierAlgebraDeck_hom_hom_hom, AlgEquiv.coe_toAlgHom,
    artinSchreierAlgAut_root, ← algebraMap_zmodCast p R (ArtinSchreierAlg p a) c, map_add,
    AlgHom.commutes, algebraMap_zmodCast p R Ω c]

/-- When `algebraMap R Ω a = 0`, the geometric fiber of `artinSchreierCover p a` at `x` is
canonically identified with `ZMod p`. -/
noncomputable def artinSchreierCoverFiberEquivZMod {a : R} (ha : algebraMap R Ω a = 0) :
    (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj (artinSchreierCover p a) ≃
      ZMod p := by
  have : CharP Ω p := charP_geometric_point p Ω R
  refine (artinSchreierCoverFiberEquiv p Ω a).trans
    (Equiv.ofBijective
      (fun c : ZMod p ↦ (⟨ZMod.cast c, by
        rw [ha, zmodCast_pow_sub_self p c]⟩ : {ω : Ω // ω ^ p - ω = algebraMap R Ω a}))
      ⟨fun c d h ↦ (ZMod.castHom (dvd_refl p) Ω).injective (Subtype.ext_iff.mp h),
       fun ⟨ω, hω⟩ ↦ ?_⟩).symm
  have hpow : ω ^ p = ω := sub_eq_zero.mp (hω.trans ha)
  rw [← Subfield.mem_bot_iff_pow_eq_self Ω p, ← ZMod.fieldRange_castHom_eq_bot p] at hpow
  obtain ⟨c, hc⟩ := hpow; exact ⟨c, Subtype.ext hc⟩

variable {Ω}

/-- Casting `artinSchreierCoverFiberEquivZMod p Ω ha y` to `Ω` recovers the root
`(artinSchreierCoverFiberEquiv p Ω a y : Ω)`. -/
@[simp, grind =]
theorem zmodCast_artinSchreierCoverFiberEquivZMod_apply {a : R} (ha : algebraMap R Ω a = 0)
    (y : (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj (artinSchreierCover p a)) :
    (ZMod.cast (artinSchreierCoverFiberEquivZMod p Ω ha y) : Ω) =
      (artinSchreierCoverFiberEquiv p Ω a y : Ω) := by
  have : CharP Ω p := charP_geometric_point p Ω R
  set eZ := Equiv.ofBijective
    (fun c : ZMod p ↦ (⟨ZMod.cast c, by
      rw [ha, zmodCast_pow_sub_self p c]⟩ : {ω : Ω // ω ^ p - ω = algebraMap R Ω a}))
    ⟨fun c d h ↦ (ZMod.castHom (dvd_refl p) Ω).injective (Subtype.ext_iff.mp h),
     fun ⟨ω, hω⟩ ↦ by
      have hpow : ω ^ p = ω := sub_eq_zero.mp (hω.trans ha)
      rw [← Subfield.mem_bot_iff_pow_eq_self Ω p, ← ZMod.fieldRange_castHom_eq_bot p] at hpow
      obtain ⟨c, hc⟩ := hpow; exact ⟨c, Subtype.ext hc⟩⟩
  change (eZ (eZ.symm (artinSchreierCoverFiberEquiv p Ω a y)) : Ω) = _
  rw [eZ.apply_symm_apply]

/-- Evaluating `artinSchreierCoverFiberEquiv p Ω a` at
`(artinSchreierCoverFiberEquivZMod p Ω ha).symm c` returns `ZMod.cast c` in `Ω`. -/
@[simp, grind =]
theorem artinSchreierCoverFiberEquivZMod_symm_apply {a : R} (ha : algebraMap R Ω a = 0)
    (c : ZMod p) :
    (artinSchreierCoverFiberEquiv p Ω a ((artinSchreierCoverFiberEquivZMod p Ω ha).symm c) : Ω) =
      ZMod.cast c := by
  rw [← zmodCast_artinSchreierCoverFiberEquivZMod_apply p ha, Equiv.apply_symm_apply]

/-- When `algebraMap R Ω a = 0`, `artinSchreierCoverFiberEquivZMod` intertwines the deck
transformation `artinSchreierCoverDeck p a c` with translation `+ c` on `ZMod p`. -/
@[simp, grind =]
theorem artinSchreierCoverFiberEquivZMod_map_deck {a : R} (ha : algebraMap R Ω a = 0) (c : ZMod p)
    (y : (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj (artinSchreierCover p a)) :
    artinSchreierCoverFiberEquivZMod p Ω ha
        ((fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).map
          (artinSchreierCoverDeck p a c).hom y) =
      artinSchreierCoverFiberEquivZMod p Ω ha y + c := by
  have : CharP Ω p := charP_geometric_point p Ω R
  apply (ZMod.castHom (dvd_refl p) Ω).injective
  change (ZMod.cast _ : Ω) = ZMod.cast (artinSchreierCoverFiberEquivZMod p Ω ha y + c)
  have hadd : (ZMod.cast (artinSchreierCoverFiberEquivZMod p Ω ha y + c) : Ω) =
      (ZMod.cast (artinSchreierCoverFiberEquivZMod p Ω ha y) : Ω) + ZMod.cast c :=
    map_add (ZMod.castHom (dvd_refl p) Ω) _ _
  rw [hadd, zmodCast_artinSchreierCoverFiberEquivZMod_apply,
    zmodCast_artinSchreierCoverFiberEquivZMod_apply, artinSchreierCoverFiberEquiv_map_deck]

end GeometricFibers

end FiniteEtaleScheme

end TauCeti

end
