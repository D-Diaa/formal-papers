module

public import PaperLib.RingTheory.Artinian.FittingIdempotent
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.Algebra.Field.ZMod

/-!
# Functoriality, Surjective Base Change, and Prime Localization of Ordinary Parts

This module develops functoriality, surjective base-change comparison, and ordinary prime
localization for Hida's ordinary part `IsArtinianRing.OrdinaryPart`:

1. **Commutativity of $u$-equivariant additive maps with Fitting idempotents**: any additive
   endomorphism $t : A \to A$ commuting with multiplication by $u \in A$ automatically commutes
   with multiplication by any Fitting idempotent $e$ of $u$
   (`IsFittingIdempotent.addMonoidHom_mul_eq`)
   and stabilizes the non-ordinary principal ideal $\langle 1 - e \rangle$.
2. **Unconditional functoriality and commuting endomorphisms on ordinary parts**: every ring
   homomorphism $f : A \to B$ (respectively, $R$-algebra homomorphism $f : A \to_R B$) between
   commutative Artinian rings induces `IsArtinianRing.OrdinaryPart.mapRingHom` (respectively,
   `IsArtinianRing.OrdinaryPart.mapAlgHom`) from $A^{\mathrm{ord}}(u)$ to $B^{\mathrm{ord}}(f(u))$,
   compatible with identities, composition, ring and algebra equivalences, and $u$-commuting
   $R$-linear endomorphisms (`IsArtinianRing.OrdinaryPart.mapEnd`).
3. **Global ordinary-part equivalence under $u$-power-torsion kernel**: when $f : A \to B$ is
   surjective and every element of $\ker(f)$ is annihilated by a power of $u$, the descended map
   upgrades to a ring isomorphism `IsArtinianRing.OrdinaryPart.mapRingEquiv` and an $R$-algebra
   isomorphism `IsArtinianRing.OrdinaryPart.mapAlgEquiv` intertwining $u$-commuting endomorphisms
   and indexed operator families.
4. **Localization equivalence at $u$-ordinary prime and maximal ideals**: over arbitrary
   commutative rings $A$ and $B$, any surjective homomorphism $f : A \to B$ with $u$-power-torsion
   kernel induces `Localization.localRingEquivOfSurjective` and
   `Localization.localAlgEquivOfSurjective` ($A_{f^{-1}(\mathfrak{m})} \simeq B_{\mathfrak{m}}$) at
   every prime ideal $\mathfrak{m} \subset B$ with $f(u) \notin \mathfrak{m}$, together with
   maximal-ideal pullback uniqueness (`Ideal.existsUnique_isMaximal_comap_le_of_surjective`).
5. **Arithmetic quotient witnesses and sharpness**: concrete realizations along
   $\pi : \mathbb{Z}/12\mathbb{Z} \twoheadrightarrow \mathbb{Z}/6\mathbb{Z}$ with nonzero
   $2$-torsion kernel $\langle \overline{6} \rangle$ at $u = \overline{2}$, and sharpness at
   $u' = \overline{3}$ where $\pi^{\mathrm{ord}}_{\overline{3}}$ fails to be injective.

## Main declarations

* `IsFittingIdempotent.addMonoidHom_mul_eq`, `IsFittingIdempotent.addMonoidHom_one_sub_mul_eq`,
  `IsFittingIdempotent.map_mem_span_one_sub`: commutativity of $u$-equivariant additive maps with
  Fitting idempotents.
* `IsArtinianRing.OrdinaryPart.mapRingHom`, `IsArtinianRing.OrdinaryPart.mapAlgHom`,
  `IsArtinianRing.OrdinaryPart.mapEnd`, `IsArtinianRing.OrdinaryPart.mapRingEquivOfRingEquiv`,
  `IsArtinianRing.OrdinaryPart.mapAlgEquivOfAlgEquiv`,
  `IsArtinianRing.OrdinaryPart.mapAlgHom_mapEnd`: functoriality and endomorphism descent on
  `IsArtinianRing.OrdinaryPart`.
* `IsArtinianRing.mem_span_one_sub_ordinaryIdempotent_of_map_mem`,
  `IsArtinianRing.OrdinaryPart.mapRingEquiv`, `IsArtinianRing.OrdinaryPart.mapAlgEquiv`: global
  ordinary-part equivalences under surjective homomorphisms with $u$-power-torsion kernel.
* `Ideal.existsUnique_isMaximal_comap_le_of_surjective`,
  `Localization.localRingEquivOfSurjective`, `Localization.localAlgEquivOfSurjective`: prime
  localization equivalences at $u$-ordinary primes without Artinian assumptions.
* `ZMod.zmodTwelveToSixAlgHom`, `ZMod.zmodTwelveToSixOrdinaryPartAlgEquiv`,
  `ZMod.zmodTwelveToSixLocalizationAlgEquiv`,
  `ZMod.not_injective_mapAlgHom_three_zmodTwelveToSixAlgHom`: concrete $\mathbb{Z}/12\mathbb{Z}
  \twoheadrightarrow \mathbb{Z}/6\mathbb{Z}$ witnesses and sharpness.
-/

@[expose] public section

section OrdinaryPartFunctoriality

/-- In a commutative ring $A$, if $e$ is a Fitting idempotent for $u \in A$ and $t : A \to A$ is
an additive endomorphism commuting with multiplication by $u$, then $t$ commutes with
multiplication by $e$. -/
theorem IsFittingIdempotent.addMonoidHom_mul_eq {A : Type*} [CommRing A] {u e : A}
    (he : IsFittingIdempotent u e) (t : A →+ A) (ht : ∀ x, t (u * x) = u * t x) (x : A) :
    t (e * x) = e * t x := by
  have hpow : ∀ (k : ℕ) (y : A), t (u ^ k * y) = u ^ k * t y := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => exact fun y ↦ by rw [pow_succ', mul_assoc, ht, ih, ← mul_assoc]
  rcases he.exists_mul_eq_self with ⟨w, hw⟩
  rcases he.isNilpotent_one_sub_mul with ⟨m, hm⟩
  have hm1 : (1 - e) * u ^ (m + 1) = 0 := by
    rw [IsFittingIdempotent.one_sub_mul_pow_eq he.isIdempotentElem (Nat.succ_pos m),
      pow_succ, hm, zero_mul]
  have h1 : (1 - e) * t (e * x) = 0 := by
    have hex : e * x = u ^ (m + 1) * (e * w ^ (m + 1) * x) := by
      calc e * x = (e * u ^ (m + 1) * w ^ (m + 1)) * x := by
            rw [IsFittingIdempotent.mul_pow_eq_self hw (m + 1)]
        _ = u ^ (m + 1) * (e * w ^ (m + 1) * x) := by ring
    rw [hex, hpow, ← mul_assoc, hm1, zero_mul]
  have h1' : t (e * x) = e * t (e * x) := sub_eq_zero.mp (by simpa [sub_mul] using h1)
  have h2 : e * t ((1 - e) * x) = 0 := by
    have hzero : u ^ (m + 1) * ((1 - e) * x) = 0 := by
      calc u ^ (m + 1) * ((1 - e) * x) = ((1 - e) * u ^ (m + 1)) * x := by ring
        _ = 0 := by rw [hm1, zero_mul]
    calc e * t ((1 - e) * x)
        = (e * u ^ (m + 1) * w ^ (m + 1)) * t ((1 - e) * x) := by
          rw [IsFittingIdempotent.mul_pow_eq_self hw (m + 1)]
      _ = e * w ^ (m + 1) * (u ^ (m + 1) * t ((1 - e) * x)) := by ring
      _ = e * w ^ (m + 1) * t (u ^ (m + 1) * ((1 - e) * x)) := by rw [hpow]
      _ = 0 := by rw [hzero, map_zero, mul_zero]
  have hsplit : t x = t (e * x) + t ((1 - e) * x) := by
    rw [← map_add]
    congr 1
    ring
  rw [hsplit, mul_add, h2, add_zero, ← h1']

/-- In a commutative ring $A$, any additive endomorphism $t : A \to A$ commuting with
multiplication by $u$ commutes with multiplication by $1 - e$ for any Fitting idempotent $e$ of
$u$. -/
theorem IsFittingIdempotent.addMonoidHom_one_sub_mul_eq {A : Type*} [CommRing A] {u e : A}
    (he : IsFittingIdempotent u e) (t : A →+ A) (ht : ∀ x, t (u * x) = u * t x) (x : A) :
    t ((1 - e) * x) = (1 - e) * t x := by
  rw [sub_mul, one_mul, map_sub, he.addMonoidHom_mul_eq t ht x, sub_mul, one_mul]

/-- In a commutative ring $A$, any additive endomorphism $t : A \to A$ commuting with
multiplication by $u$ stabilizes the principal ideal $\langle 1 - e \rangle$ associated to a
Fitting idempotent $e$ of $u$. -/
theorem IsFittingIdempotent.map_mem_span_one_sub {A : Type*} [CommRing A] {u e : A}
    (he : IsFittingIdempotent u e) (t : A →+ A) (ht : ∀ x, t (u * x) = u * t x) {x : A}
    (hx : x ∈ Ideal.span {1 - e}) :
    t x ∈ Ideal.span {1 - e} := by
  rw [Ideal.mem_span_singleton] at hx ⊢
  rcases hx with ⟨c, rfl⟩
  exact ⟨t c, he.addMonoidHom_one_sub_mul_eq t ht c⟩

namespace IsArtinianRing.OrdinaryPart

variable {A B C : Type*}
  [CommRing A] [IsArtinianRing A]
  [CommRing B] [IsArtinianRing B]
  [CommRing C] [IsArtinianRing C]

/-- Any ring homomorphism $f : A \to B$ between commutative Artinian rings unconditionally
descends to a ring homomorphism $A^{\mathrm{ord}}(u) \to B^{\mathrm{ord}}(f(u))$ on ordinary
parts. -/
noncomputable def mapRingHom (f : A →+* B) (u : A) :
    OrdinaryPart u →+* OrdinaryPart (f u) :=
  Ideal.Quotient.lift (Ideal.span {1 - ordinaryIdempotent u})
    ((Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent (f u)})).comp f)
    fun x hx ↦ by
      rw [Ideal.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨f c, by rw [map_mul, map_sub, map_one, ordinaryIdempotent_map]⟩

/-- Definitional characterization of `IsArtinianRing.OrdinaryPart.mapRingHom` via
`Ideal.Quotient.lift`. -/
theorem mapRingHom_def (f : A →+* B) (u : A) :
    mapRingHom f u =
      Ideal.Quotient.lift (Ideal.span {1 - ordinaryIdempotent u})
        ((Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent (f u)})).comp f)
        (fun x hx ↦ by
          rw [Ideal.mem_span_singleton] at hx
          rcases hx with ⟨c, rfl⟩
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          exact ⟨f c, by rw [map_mul, map_sub, map_one, ordinaryIdempotent_map]⟩) := rfl

/-- Evaluation of `IsArtinianRing.OrdinaryPart.mapRingHom` on the quotient class of $x \in A$. -/
@[simp, grind =] theorem mapRingHom_mk (f : A →+* B) (u x : A) :
    mapRingHom f u (Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u}) x) =
      Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent (f u)}) (f x) := rfl

/-- Precomposing `IsArtinianRing.OrdinaryPart.mapRingHom` with the canonical quotient map recovers
the composite quotient map on $B$. -/
@[simp, grind =] theorem mapRingHom_comp_mk (f : A →+* B) (u : A) :
    (mapRingHom f u).comp (Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u})) =
      (Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent (f u)})).comp f := rfl

/-- Functorial identity law for `IsArtinianRing.OrdinaryPart.mapRingHom`. -/
@[simp, grind =] theorem mapRingHom_id (u : A) :
    mapRingHom (RingHom.id A) u = RingHom.id (OrdinaryPart u) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ rfl)

/-- Functorial composition law for `IsArtinianRing.OrdinaryPart.mapRingHom`. -/
theorem mapRingHom_comp (g : B →+* C) (f : A →+* B) (u : A) :
    mapRingHom (g.comp f) u = (mapRingHom g (f u)).comp (mapRingHom f u) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ rfl)

/-- Under any ring isomorphism $e : A \simeq+* B$ between commutative Artinian rings, $e$ maps
$\langle 1 - e(u) \rangle$ onto $\langle 1 - e(e(u)) \rangle$. -/
theorem map_span_one_sub_ordinaryIdempotent (e : A ≃+* B) (u : A) :
    Ideal.span {1 - ordinaryIdempotent (e u)} =
      Ideal.map (e : A →+* B) (Ideal.span {1 - ordinaryIdempotent u}) := by
  rw [Ideal.map_span, Set.image_singleton, RingHom.coe_coe, map_sub, map_one]
  congr 3
  exact (ordinaryIdempotent_map (e : A →+* B) u).symm

/-- Any ring isomorphism $e : A \simeq+* B$ between commutative Artinian rings induces a canonical
ring isomorphism $A^{\mathrm{ord}}(u) \simeq+* B^{\mathrm{ord}}(e(u))$ on ordinary parts. -/
noncomputable def mapRingEquivOfRingEquiv (e : A ≃+* B) (u : A) :
    OrdinaryPart u ≃+* OrdinaryPart (e u) :=
  Ideal.quotientEquiv (Ideal.span {1 - ordinaryIdempotent u})
    (Ideal.span {1 - ordinaryIdempotent (e u)}) e (map_span_one_sub_ordinaryIdempotent e u)

/-- The underlying ring homomorphism of `IsArtinianRing.OrdinaryPart.mapRingEquivOfRingEquiv` is
`IsArtinianRing.OrdinaryPart.mapRingHom`. -/
@[simp, grind =] theorem coe_mapRingEquivOfRingEquiv (e : A ≃+* B) (u : A) :
    (mapRingEquivOfRingEquiv e u : OrdinaryPart u →+* OrdinaryPart (e u)) =
      mapRingHom e.toRingHom u :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ rfl)

/-- Forward evaluation of `IsArtinianRing.OrdinaryPart.mapRingEquivOfRingEquiv` on quotient
classes. -/
@[simp, grind =] theorem mapRingEquivOfRingEquiv_mk (e : A ≃+* B) (u x : A) :
    mapRingEquivOfRingEquiv e u (Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u}) x) =
      Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent (e u)}) (e x) := rfl

/-- Inverse evaluation of `IsArtinianRing.OrdinaryPart.mapRingEquivOfRingEquiv` on quotient
classes. -/
@[simp, grind =] theorem mapRingEquivOfRingEquiv_symm_mk (e : A ≃+* B) (u : A) (y : B) :
    (mapRingEquivOfRingEquiv e u).symm
      (Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent (e u)}) y) =
      Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u}) (e.symm y) := by
  apply (mapRingEquivOfRingEquiv e u).injective
  rw [RingEquiv.apply_symm_apply, mapRingEquivOfRingEquiv_mk, RingEquiv.apply_symm_apply]

end IsArtinianRing.OrdinaryPart

end OrdinaryPartFunctoriality

section OrdinaryPartAlgebraFunctoriality

namespace IsArtinianRing.OrdinaryPart

variable {R A B C : Type*} [CommRing R]
  [CommRing A] [IsArtinianRing A] [Algebra R A]
  [CommRing B] [IsArtinianRing B] [Algebra R B]
  [CommRing C] [IsArtinianRing C] [Algebra R C]

/-- Any $R$-algebra homomorphism $f : A \to_R B$ between commutative Artinian $R$-algebras
unconditionally descends to an $R$-algebra homomorphism
$A^{\mathrm{ord}}(u) \to_R B^{\mathrm{ord}}(f(u))$ on ordinary parts. -/
noncomputable def mapAlgHom (f : A →ₐ[R] B) (u : A) :
    OrdinaryPart u →ₐ[R] OrdinaryPart (f u) :=
  Ideal.Quotient.liftₐ (Ideal.span {1 - ordinaryIdempotent u})
    ((Ideal.Quotient.mkₐ R (Ideal.span {1 - ordinaryIdempotent (f u)})).comp f)
    fun x hx ↦ by
      rw [Ideal.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton]
      have hmap : f (ordinaryIdempotent u) = ordinaryIdempotent (f u) :=
        ordinaryIdempotent_map f.toRingHom u
      exact ⟨f c, by rw [map_mul, map_sub, map_one, hmap]⟩

/-- Definitional characterization of `IsArtinianRing.OrdinaryPart.mapAlgHom` via
`Ideal.Quotient.liftₐ`. -/
theorem mapAlgHom_def (f : A →ₐ[R] B) (u : A) :
    mapAlgHom f u =
      Ideal.Quotient.liftₐ (Ideal.span {1 - ordinaryIdempotent u})
        ((Ideal.Quotient.mkₐ R (Ideal.span {1 - ordinaryIdempotent (f u)})).comp f)
        (fun x hx ↦ by
          rw [Ideal.mem_span_singleton] at hx
          rcases hx with ⟨c, rfl⟩
          rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
            Ideal.mem_span_singleton]
          have hmap : f (ordinaryIdempotent u) = ordinaryIdempotent (f u) :=
            ordinaryIdempotent_map f.toRingHom u
          exact ⟨f c, by rw [map_mul, map_sub, map_one, hmap]⟩) := rfl

/-- Evaluation of `IsArtinianRing.OrdinaryPart.mapAlgHom` on the quotient class of $x \in A$. -/
@[simp, grind =] theorem mapAlgHom_mk (f : A →ₐ[R] B) (u x : A) :
    mapAlgHom f u (Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u}) x) =
      Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent (f u)}) (f x) := rfl

/-- The underlying ring homomorphism of `IsArtinianRing.OrdinaryPart.mapAlgHom` is
`IsArtinianRing.OrdinaryPart.mapRingHom`. -/
@[simp, grind =] theorem toRingHom_mapAlgHom (f : A →ₐ[R] B) (u : A) :
    (mapAlgHom f u : OrdinaryPart u →+* OrdinaryPart (f u)) = mapRingHom f.toRingHom u := rfl

/-- Precomposing `IsArtinianRing.OrdinaryPart.mapAlgHom` with the canonical quotient $R$-algebra
homomorphism recovers the composite quotient homomorphism on $B$. -/
@[simp, grind =] theorem mapAlgHom_comp_mkₐ (f : A →ₐ[R] B) (u : A) :
    (mapAlgHom f u).comp (Ideal.Quotient.mkₐ R (Ideal.span {1 - ordinaryIdempotent u})) =
      (Ideal.Quotient.mkₐ R (Ideal.span {1 - ordinaryIdempotent (f u)})).comp f :=
  AlgHom.ext fun _ ↦ rfl

/-- Functorial identity law for `IsArtinianRing.OrdinaryPart.mapAlgHom`. -/
@[simp, grind =] theorem mapAlgHom_id (u : A) :
    mapAlgHom (AlgHom.id R A) u = AlgHom.id R (OrdinaryPart u) := by
  ext q
  rcases Ideal.Quotient.mk_surjective q with ⟨x, rfl⟩
  rfl

/-- Functorial composition law for `IsArtinianRing.OrdinaryPart.mapAlgHom`. -/
theorem mapAlgHom_comp (g : B →ₐ[R] C) (f : A →ₐ[R] B) (u : A) :
    mapAlgHom (g.comp f) u = (mapAlgHom g (f u)).comp (mapAlgHom f u) := by
  ext q
  rcases Ideal.Quotient.mk_surjective q with ⟨x, rfl⟩
  rfl

/-- Any $R$-algebra isomorphism $e : A \simeq_R B$ between commutative Artinian $R$-algebras
induces a canonical $R$-algebra isomorphism
$A^{\mathrm{ord}}(u) \simeq_R B^{\mathrm{ord}}(e(u))$ on ordinary parts. -/
noncomputable def mapAlgEquivOfAlgEquiv (e : A ≃ₐ[R] B) (u : A) :
    OrdinaryPart u ≃ₐ[R] OrdinaryPart (e u) where
  __ := Ideal.quotientEquiv (Ideal.span {1 - ordinaryIdempotent u})
    (Ideal.span {1 - ordinaryIdempotent (e u)}) e.toRingEquiv
    (by simpa only [AlgEquiv.coe_toRingEquiv] using
      map_span_one_sub_ordinaryIdempotent e.toRingEquiv u)
  commutes' r := by
    rw [IsScalarTower.algebraMap_apply R A (OrdinaryPart u),
      IsScalarTower.algebraMap_apply R B (OrdinaryPart (e u)),
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq]
    exact congrArg (Ideal.Quotient.mk _) (e.commutes r)

/-- The underlying $R$-algebra homomorphism of `IsArtinianRing.OrdinaryPart.mapAlgEquivOfAlgEquiv`
is `IsArtinianRing.OrdinaryPart.mapAlgHom`. -/
@[simp, grind =] theorem coe_mapAlgEquivOfAlgEquiv (e : A ≃ₐ[R] B) (u : A) :
    (mapAlgEquivOfAlgEquiv e u : OrdinaryPart u →ₐ[R] OrdinaryPart (e u)) =
      mapAlgHom e.toAlgHom u := by
  ext q
  rcases Ideal.Quotient.mk_surjective q with ⟨x, rfl⟩
  rfl

/-- Forward evaluation of `IsArtinianRing.OrdinaryPart.mapAlgEquivOfAlgEquiv` on quotient
classes. -/
@[simp, grind =] theorem mapAlgEquivOfAlgEquiv_mk (e : A ≃ₐ[R] B) (u x : A) :
    mapAlgEquivOfAlgEquiv e u (Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u}) x) =
      Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent (e u)}) (e x) := rfl

/-- Inverse evaluation of `IsArtinianRing.OrdinaryPart.mapAlgEquivOfAlgEquiv` on quotient
classes. -/
@[simp, grind =] theorem mapAlgEquivOfAlgEquiv_symm_mk (e : A ≃ₐ[R] B) (u : A) (y : B) :
    (mapAlgEquivOfAlgEquiv e u).symm
      (Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent (e u)}) y) =
      Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u}) (e.symm y) := by
  apply (mapAlgEquivOfAlgEquiv e u).injective
  rw [AlgEquiv.apply_symm_apply, mapAlgEquivOfAlgEquiv_mk, AlgEquiv.apply_symm_apply]

/-- Any $R$-linear endomorphism $t : A \to_R A$ commuting with multiplication by $u$ descends to
an $R$-linear endomorphism of the ordinary part $A^{\mathrm{ord}}(u)$. -/
noncomputable def mapEnd (u : A) (t : A →ₗ[R] A) (ht : ∀ x, t (u * x) = u * t x) :
    OrdinaryPart u →ₗ[R] OrdinaryPart u where
  toFun := Quotient.map' t fun x y hxy ↦ by
    rw [Submodule.quotientRel_def] at hxy ⊢
    rw [← map_sub]
    exact (isFittingIdempotent_ordinaryIdempotent u).map_mem_span_one_sub t.toAddMonoidHom ht hxy
  map_add' p q := by
    rcases Ideal.Quotient.mk_surjective p with ⟨x, rfl⟩
    rcases Ideal.Quotient.mk_surjective q with ⟨y, rfl⟩
    exact congrArg (Ideal.Quotient.mk _) (map_add t x y)
  map_smul' r p := by
    rcases Ideal.Quotient.mk_surjective p with ⟨x, rfl⟩
    exact congrArg (Ideal.Quotient.mk _) (map_smul t r x)

/-- Definitional action of `IsArtinianRing.OrdinaryPart.mapEnd` via `Quotient.map'`. -/
theorem mapEnd_def (u : A) (t : A →ₗ[R] A) (ht : ∀ x, t (u * x) = u * t x) (q : OrdinaryPart u) :
    mapEnd u t ht q =
      Quotient.map'
        (s₁ := Submodule.quotientRel (Ideal.span {1 - ordinaryIdempotent u}))
        (s₂ := Submodule.quotientRel (Ideal.span {1 - ordinaryIdempotent u})) t
        (fun x y hxy ↦ by
          rw [Submodule.quotientRel_def] at hxy ⊢
          rw [← map_sub]
          exact (isFittingIdempotent_ordinaryIdempotent u).map_mem_span_one_sub
            t.toAddMonoidHom ht hxy) q := rfl

/-- Evaluation of `IsArtinianRing.OrdinaryPart.mapEnd` on the quotient class of $x \in A$. -/
@[simp, grind =] theorem mapEnd_mk (u : A) (t : A →ₗ[R] A) (ht : ∀ x, t (u * x) = u * t x) (x : A) :
    mapEnd u t ht (Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u}) x) =
      Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u}) (t x) := rfl

/-- Descent of the identity $R$-linear endomorphism to `OrdinaryPart u` is the identity. -/
@[simp, grind =] theorem mapEnd_id (u : A) :
    mapEnd u (LinearMap.id : A →ₗ[R] A) (fun _ ↦ rfl) = LinearMap.id :=
  LinearMap.ext fun q ↦ by
    rcases Ideal.Quotient.mk_surjective q with ⟨x, rfl⟩
    rw [mapEnd_mk, LinearMap.id_apply, LinearMap.id_apply]

/-- Descent of $u$-commuting $R$-linear endomorphisms preserves composition. -/
theorem mapEnd_comp (u : A) (t₁ t₂ : A →ₗ[R] A)
    (ht₁ : ∀ x, t₁ (u * x) = u * t₁ x) (ht₂ : ∀ x, t₂ (u * x) = u * t₂ x) :
    mapEnd u (t₁ ∘ₗ t₂) (fun x ↦ by rw [LinearMap.comp_apply, ht₂, ht₁, LinearMap.comp_apply]) =
      mapEnd u t₁ ht₁ ∘ₗ mapEnd u t₂ ht₂ :=
  LinearMap.ext fun q ↦ by
    rcases Ideal.Quotient.mk_surjective q with ⟨x, rfl⟩
    rw [mapEnd_mk, LinearMap.comp_apply, LinearMap.comp_apply, mapEnd_mk, mapEnd_mk]

/-- `IsArtinianRing.OrdinaryPart.mapAlgHom` intertwines descended $u$-commuting and
$f(u)$-commuting $R$-linear endomorphisms satisfying $f \circ t_A = t_B \circ f$. -/
theorem mapAlgHom_mapEnd (f : A →ₐ[R] B) (u : A)
    (tA : A →ₗ[R] A) (htA : ∀ x, tA (u * x) = u * tA x)
    (tB : B →ₗ[R] B) (htB : ∀ y, tB (f u * y) = f u * tB y)
    (hcomm : ∀ x, f (tA x) = tB (f x)) (q : OrdinaryPart u) :
    mapAlgHom f u (mapEnd u tA htA q) = mapEnd (f u) tB htB (mapAlgHom f u q) := by
  rcases Ideal.Quotient.mk_surjective q with ⟨x, rfl⟩
  rw [mapEnd_mk, mapAlgHom_mk, mapAlgHom_mk, mapEnd_mk, hcomm]

end IsArtinianRing.OrdinaryPart

end OrdinaryPartAlgebraFunctoriality

section OrdinaryPartSurjectiveEquiv

/-- Between commutative Artinian rings $A$ and $B$, if every element of $\ker(f)$ is annihilated by
a power of $u \in A$, then any element $x \in A$ mapping into $\langle 1 - e(f(u)) \rangle$ belongs
to $\langle 1 - e(u) \rangle$. -/
theorem IsArtinianRing.mem_span_one_sub_ordinaryIdempotent_of_map_mem
    {A B : Type*} [CommRing A] [IsArtinianRing A] [CommRing B] [IsArtinianRing B]
    (f : A →+* B) {u : A} (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0) {x : A}
    (hx : f x ∈ Ideal.span {1 - IsArtinianRing.ordinaryIdempotent (f u)}) :
    x ∈ Ideal.span {1 - IsArtinianRing.ordinaryIdempotent u} := by
  have heA_fit := IsArtinianRing.isFittingIdempotent_ordinaryIdempotent u
  have heB_idem := IsArtinianRing.isIdempotentElem_ordinaryIdempotent (f u)
  rw [Ideal.mem_span_singleton] at hx
  rcases hx with ⟨c, hc⟩
  have hmem : IsArtinianRing.ordinaryIdempotent u * x ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, map_mul, IsArtinianRing.ordinaryIdempotent_map f u, hc, ← mul_assoc,
      heB_idem.mul_one_sub_self, zero_mul]
  rcases hker _ hmem with ⟨r, hr⟩
  rcases heA_fit.exists_mul_eq_self with ⟨w, hw⟩
  have hzero : IsArtinianRing.ordinaryIdempotent u * x = 0 := by
    calc IsArtinianRing.ordinaryIdempotent u * x
        = (IsArtinianRing.ordinaryIdempotent u * u ^ r * w ^ r) * x := by
          rw [IsFittingIdempotent.mul_pow_eq_self hw r]
      _ = w ^ r * (u ^ r * (IsArtinianRing.ordinaryIdempotent u * x)) := by ring
      _ = 0 := by rw [hr, mul_zero]
  rw [Ideal.mem_span_singleton]
  refine ⟨x, ?_⟩
  calc x = x - IsArtinianRing.ordinaryIdempotent u * x := by rw [hzero, sub_zero]
    _ = (1 - IsArtinianRing.ordinaryIdempotent u) * x := by ring

namespace IsArtinianRing.OrdinaryPart

variable {A B : Type*} [CommRing A] [IsArtinianRing A] [CommRing B] [IsArtinianRing B]

/-- For a surjective ring homomorphism $f : A \to B$ between commutative Artinian rings whose
kernel is $u$-power-torsion, `IsArtinianRing.OrdinaryPart.mapRingHom` is bijective. -/
theorem bijective_mapRingHom (f : A →+* B) (u : A) (hf : Function.Surjective f)
    (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0) :
    Function.Bijective (mapRingHom f u) := by
  refine ⟨?_, fun q ↦ ?_⟩
  · rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro q hq
    rcases Ideal.Quotient.mk_surjective q with ⟨x, rfl⟩
    rw [mapRingHom_mk, Ideal.Quotient.eq_zero_iff_mem] at hq
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact IsArtinianRing.mem_span_one_sub_ordinaryIdempotent_of_map_mem f hker hq
  · rcases Ideal.Quotient.mk_surjective q with ⟨y, rfl⟩
    rcases hf y with ⟨x, rfl⟩
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩

/-- Canonical ring isomorphism $A^{\mathrm{ord}}(u) \simeq+* B^{\mathrm{ord}}(f(u))$ induced by a
surjective ring homomorphism $f : A \to B$ with $u$-power-torsion kernel. -/
noncomputable def mapRingEquiv (f : A →+* B) (u : A) (hf : Function.Surjective f)
    (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0) :
    OrdinaryPart u ≃+* OrdinaryPart (f u) :=
  RingEquiv.ofBijective (mapRingHom f u) (bijective_mapRingHom f u hf hker)

/-- The underlying ring homomorphism of `IsArtinianRing.OrdinaryPart.mapRingEquiv` is
`IsArtinianRing.OrdinaryPart.mapRingHom`. -/
@[simp, grind =] theorem coe_mapRingEquiv (f : A →+* B) (u : A) (hf : Function.Surjective f)
    (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0) :
    (mapRingEquiv f u hf hker : OrdinaryPart u →+* OrdinaryPart (f u)) = mapRingHom f u := rfl

/-- Evaluation of `IsArtinianRing.OrdinaryPart.mapRingEquiv` on the quotient class of $x \in A$. -/
@[simp, grind =] theorem mapRingEquiv_mk (f : A →+* B) (u : A) (hf : Function.Surjective f)
    (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0) (x : A) :
    mapRingEquiv f u hf hker (Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u}) x) =
      Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent (f u)}) (f x) := rfl

/-- Inverse evaluation of `IsArtinianRing.OrdinaryPart.mapRingEquiv` on the quotient class of
$f(x)$. -/
@[simp, grind =]
theorem mapRingEquiv_symm_mk_apply (f : A →+* B) (u : A) (hf : Function.Surjective f)
    (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0) (x : A) :
    (mapRingEquiv f u hf hker).symm
      (Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent (f u)}) (f x)) =
      Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u}) x := by
  rw [← mapRingEquiv_mk f u hf hker x, RingEquiv.symm_apply_apply]

end IsArtinianRing.OrdinaryPart

end OrdinaryPartSurjectiveEquiv

section OrdinaryPartSurjectiveAlgEquiv

namespace IsArtinianRing.OrdinaryPart

variable {R A B : Type*} [CommRing R]
  [CommRing A] [IsArtinianRing A] [Algebra R A]
  [CommRing B] [IsArtinianRing B] [Algebra R B]

/-- Canonical $R$-algebra isomorphism $A^{\mathrm{ord}}(u) \simeq_R B^{\mathrm{ord}}(f(u))$
induced by a surjective $R$-algebra homomorphism $f : A \to_R B$ with $u$-power-torsion
kernel. -/
noncomputable def mapAlgEquiv (f : A →ₐ[R] B) (u : A) (hf : Function.Surjective f)
    (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0) :
    OrdinaryPart u ≃ₐ[R] OrdinaryPart (f u) :=
  AlgEquiv.ofBijective (mapAlgHom f u) (bijective_mapRingHom f.toRingHom u hf hker)

/-- The underlying $R$-algebra homomorphism of `IsArtinianRing.OrdinaryPart.mapAlgEquiv` is
`IsArtinianRing.OrdinaryPart.mapAlgHom`. -/
@[simp, grind =] theorem coe_mapAlgEquiv (f : A →ₐ[R] B) (u : A) (hf : Function.Surjective f)
    (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0) :
    (mapAlgEquiv f u hf hker : OrdinaryPart u →ₐ[R] OrdinaryPart (f u)) = mapAlgHom f u := rfl

/-- The underlying ring equivalence of `IsArtinianRing.OrdinaryPart.mapAlgEquiv` is
`IsArtinianRing.OrdinaryPart.mapRingEquiv`. -/
@[simp, grind =]
theorem toRingEquiv_mapAlgEquiv (f : A →ₐ[R] B) (u : A) (hf : Function.Surjective f)
    (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0) :
    (mapAlgEquiv f u hf hker).toRingEquiv = mapRingEquiv f.toRingHom u hf hker := rfl

/-- Evaluation of `IsArtinianRing.OrdinaryPart.mapAlgEquiv` on the quotient class of $x \in A$. -/
@[simp, grind =] theorem mapAlgEquiv_mk (f : A →ₐ[R] B) (u : A) (hf : Function.Surjective f)
    (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0) (x : A) :
    mapAlgEquiv f u hf hker (Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u}) x) =
      Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent (f u)}) (f x) := rfl

/-- Inverse evaluation of `IsArtinianRing.OrdinaryPart.mapAlgEquiv` on the quotient class of
$f(x)$. -/
@[simp, grind =]
theorem mapAlgEquiv_symm_mk_apply (f : A →ₐ[R] B) (u : A) (hf : Function.Surjective f)
    (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0) (x : A) :
    (mapAlgEquiv f u hf hker).symm
      (Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent (f u)}) (f x)) =
      Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u}) x := by
  rw [← mapAlgEquiv_mk f u hf hker x, AlgEquiv.symm_apply_apply]

/-- `IsArtinianRing.OrdinaryPart.mapAlgEquiv` intertwines descended $u$-commuting and
$f(u)$-commuting $R$-linear endomorphisms satisfying $f \circ t_A = t_B \circ f$. -/
theorem mapAlgEquiv_mapEnd (f : A →ₐ[R] B) (u : A) (hf : Function.Surjective f)
    (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0)
    (tA : A →ₗ[R] A) (htA : ∀ x, tA (u * x) = u * tA x)
    (tB : B →ₗ[R] B) (htB : ∀ y, tB (f u * y) = f u * tB y)
    (hcomm : ∀ x, f (tA x) = tB (f x)) (q : OrdinaryPart u) :
    mapAlgEquiv f u hf hker (mapEnd u tA htA q) =
      mapEnd (f u) tB htB (mapAlgEquiv f u hf hker q) :=
  mapAlgHom_mapEnd f u tA htA tB htB hcomm q

/-- The inverse of `IsArtinianRing.OrdinaryPart.mapAlgEquiv` intertwines descended
$f(u)$-commuting and $u$-commuting $R$-linear endomorphisms satisfying
$f \circ t_A = t_B \circ f$. -/
theorem mapAlgEquiv_symm_mapEnd (f : A →ₐ[R] B) (u : A) (hf : Function.Surjective f)
    (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0)
    (tA : A →ₗ[R] A) (htA : ∀ x, tA (u * x) = u * tA x)
    (tB : B →ₗ[R] B) (htB : ∀ y, tB (f u * y) = f u * tB y)
    (hcomm : ∀ x, f (tA x) = tB (f x)) (q : OrdinaryPart (f u)) :
    (mapAlgEquiv f u hf hker).symm (mapEnd (f u) tB htB q) =
      mapEnd u tA htA ((mapAlgEquiv f u hf hker).symm q) := by
  apply (mapAlgEquiv f u hf hker).injective
  rw [AlgEquiv.apply_symm_apply, mapAlgEquiv_mapEnd f u hf hker tA htA tB htB hcomm,
    AlgEquiv.apply_symm_apply]

/-- `IsArtinianRing.OrdinaryPart.mapAlgEquiv` carries the ordinary residue class of $a_i \in A$ to
that of $b_i \in B$ for any indexed operator families satisfying $f(a_i) = b_i$. -/
theorem mapAlgEquiv_mk_family {ι : Type*} (f : A →ₐ[R] B) (u : A) (hf : Function.Surjective f)
    (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0) {a : ι → A} {b : ι → B}
    (hab : ∀ i, f (a i) = b i) (i : ι) :
    mapAlgEquiv f u hf hker (Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u}) (a i)) =
      Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent (f u)}) (b i) := by
  rw [mapAlgEquiv_mk, hab i]

/-- The inverse of `IsArtinianRing.OrdinaryPart.mapAlgEquiv` carries the ordinary residue class of
$b_i \in B$ to that of $a_i \in A$ for any indexed operator families satisfying $f(a_i) = b_i$. -/
theorem mapAlgEquiv_symm_mk_family {ι : Type*} (f : A →ₐ[R] B) (u : A) (hf : Function.Surjective f)
    (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0) {a : ι → A} {b : ι → B}
    (hab : ∀ i, f (a i) = b i) (i : ι) :
    (mapAlgEquiv f u hf hker).symm
      (Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent (f u)}) (b i)) =
      Ideal.Quotient.mk (Ideal.span {1 - ordinaryIdempotent u}) (a i) := by
  rw [← hab i, mapAlgEquiv_symm_mk_apply]

end IsArtinianRing.OrdinaryPart

end OrdinaryPartSurjectiveAlgEquiv

section OrdinaryPrimeLocalization

/-- For a surjective ring homomorphism $f : A \to B$ and any maximal ideal $\mathfrak{m}$ of $B$,
the preimage $f^{-1}(\mathfrak{m})$ is the unique maximal ideal of $A$ containing
$f^{-1}(\mathfrak{m})$. -/
theorem Ideal.existsUnique_isMaximal_comap_le_of_surjective {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (m : Ideal B) [m.IsMaximal] :
    ∃! p : Ideal A, p.IsMaximal ∧ Ideal.comap f m ≤ p := by
  have hm_max : (Ideal.comap f m).IsMaximal := Ideal.comap_isMaximal_of_surjective f hf
  refine ⟨Ideal.comap f m, ⟨hm_max, le_rfl⟩, ?_⟩
  rintro p ⟨hp, hle⟩
  exact (hm_max.eq_of_le hp.ne_top hle).symm

namespace Localization

variable {A B : Type*} [CommRing A] [CommRing B]

/-- For a surjective ring homomorphism $f : A \to B$ whose kernel is $u$-power-torsion and any
prime ideal $\mathfrak{m}$ of $B$ with $f(u) \notin \mathfrak{m}$, the canonical localized map
$A_{f^{-1}(\mathfrak{m})} \to B_{\mathfrak{m}}$ is bijective. -/
theorem bijective_localRingHom_of_surjective (f : A →+* B) {u : A} (hf : Function.Surjective f)
    (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0)
    (m : Ideal B) [m.IsPrime] (hm : f u ∉ m) :
    Function.Bijective (localRingHom (Ideal.comap f m) m f rfl) := by
  refine ⟨?_, fun z ↦ ?_⟩
  · rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro z hz
    rcases IsLocalization.exists_mk'_eq (Ideal.comap f m).primeCompl z with ⟨a, s, rfl⟩
    rw [localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hz
    rcases hz with ⟨⟨t, ht⟩, ht_eq⟩
    rcases hf t with ⟨v, rfl⟩
    have hv_mem : v ∈ (Ideal.comap f m).primeCompl := ht
    have hva_ker : v * a ∈ RingHom.ker f := by
      rw [RingHom.mem_ker, map_mul]
      exact ht_eq
    rcases hker _ hva_ker with ⟨r, hr⟩
    have hu_mem : u ∈ (Ideal.comap f m).primeCompl := hm
    have hpow_v_mem : u ^ r * v ∈ (Ideal.comap f m).primeCompl :=
      Submonoid.mul_mem _ (Submonoid.pow_mem _ hu_mem r) hv_mem
    rw [IsLocalization.mk'_eq_zero_iff]
    exact ⟨⟨u ^ r * v, hpow_v_mem⟩, by dsimp; rw [mul_assoc, hr]⟩
  · rcases IsLocalization.exists_mk'_eq m.primeCompl z with ⟨b, ⟨t, ht⟩, rfl⟩
    rcases hf b with ⟨a, rfl⟩
    rcases hf t with ⟨s, rfl⟩
    have hs : s ∈ (Ideal.comap f m).primeCompl := ht
    refine ⟨IsLocalization.mk' (Localization.AtPrime (Ideal.comap f m)) a ⟨s, hs⟩, ?_⟩
    rw [localRingHom_mk']

/-- Canonical local ring isomorphism $A_{f^{-1}(\mathfrak{m})} \simeq+* B_{\mathfrak{m}}$ induced
by a surjective ring homomorphism $f : A \to B$ with $u$-power-torsion kernel at any prime ideal
$\mathfrak{m} \subset B$ with $f(u) \notin \mathfrak{m}$. -/
noncomputable def localRingEquivOfSurjective (f : A →+* B) {u : A} (hf : Function.Surjective f)
    (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0)
    (m : Ideal B) [m.IsPrime] (hm : f u ∉ m) :
    Localization.AtPrime (Ideal.comap f m) ≃+* Localization.AtPrime m :=
  RingEquiv.ofBijective (localRingHom (Ideal.comap f m) m f rfl)
    (bijective_localRingHom_of_surjective f hf hker m hm)

/-- The underlying ring homomorphism of `Localization.localRingEquivOfSurjective` is
`Localization.localRingHom`. -/
@[simp, grind =]
theorem coe_localRingEquivOfSurjective (f : A →+* B) {u : A} (hf : Function.Surjective f)
    (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0)
    (m : Ideal B) [m.IsPrime] (hm : f u ∉ m) :
    (localRingEquivOfSurjective f hf hker m hm :
      Localization.AtPrime (Ideal.comap f m) →+* Localization.AtPrime m) =
      localRingHom (Ideal.comap f m) m f rfl := rfl

/-- Compatibility of `Localization.localRingEquivOfSurjective` with `algebraMap`. -/
@[simp, grind =]
theorem localRingEquivOfSurjective_algebraMap (f : A →+* B) {u : A} (hf : Function.Surjective f)
    (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0)
    (m : Ideal B) [m.IsPrime] (hm : f u ∉ m) (x : A) :
    localRingEquivOfSurjective f hf hker m hm
      (algebraMap A (Localization.AtPrime (Ideal.comap f m)) x) =
      algebraMap B (Localization.AtPrime m) (f x) :=
  localRingHom_to_map (Ideal.comap f m) m f rfl x

/-- Action of `Localization.localRingEquivOfSurjective` on fractions `IsLocalization.mk'`. -/
@[simp, grind =]
theorem localRingEquivOfSurjective_mk' (f : A →+* B) {u : A} (hf : Function.Surjective f)
    (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0)
    (m : Ideal B) [m.IsPrime] (hm : f u ∉ m) (x : A) (s : (Ideal.comap f m).primeCompl) :
    localRingEquivOfSurjective f hf hker m hm
      (IsLocalization.mk' (Localization.AtPrime (Ideal.comap f m)) x s) =
      IsLocalization.mk' (Localization.AtPrime m) (f x) (⟨f s, s.2⟩ : m.primeCompl) :=
  localRingHom_mk' (Ideal.comap f m) m f rfl x s

/-- Inverse evaluation of `Localization.localRingEquivOfSurjective` on the localized image of
$f(x)$. -/
@[simp, grind =] theorem localRingEquivOfSurjective_symm_algebraMap_apply (f : A →+* B) {u : A}
    (hf : Function.Surjective f) (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0)
    (m : Ideal B) [m.IsPrime] (hm : f u ∉ m) (x : A) :
    (localRingEquivOfSurjective f hf hker m hm).symm
      (algebraMap B (Localization.AtPrime m) (f x)) =
      algebraMap A (Localization.AtPrime (Ideal.comap f m)) x := by
  rw [← localRingEquivOfSurjective_algebraMap f hf hker m hm x, RingEquiv.symm_apply_apply]

end Localization

end OrdinaryPrimeLocalization

section OrdinaryPrimeAlgebraLocalization

namespace Localization

variable {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- Canonical local $R$-algebra isomorphism $A_{f^{-1}(\mathfrak{m})} \simeq_R B_{\mathfrak{m}}$
induced by a surjective $R$-algebra homomorphism $f : A \to_R B$ with $u$-power-torsion kernel at
any prime ideal $\mathfrak{m} \subset B$ with $f(u) \notin \mathfrak{m}$. -/
noncomputable def localAlgEquivOfSurjective (f : A →ₐ[R] B) {u : A} (hf : Function.Surjective f)
    (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0)
    (m : Ideal B) [m.IsPrime] (hm : f u ∉ m) :
    Localization.AtPrime (Ideal.comap f m) ≃ₐ[R] Localization.AtPrime m :=
  AlgEquiv.ofBijective (localAlgHom (Ideal.comap f m) m f rfl)
    (bijective_localRingHom_of_surjective f.toRingHom hf hker m hm)

/-- The underlying $R$-algebra homomorphism of `Localization.localAlgEquivOfSurjective` is
`Localization.localAlgHom`. -/
@[simp, grind =]
theorem coe_localAlgEquivOfSurjective (f : A →ₐ[R] B) {u : A} (hf : Function.Surjective f)
    (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0)
    (m : Ideal B) [m.IsPrime] (hm : f u ∉ m) :
    (localAlgEquivOfSurjective f hf hker m hm :
      Localization.AtPrime (Ideal.comap f m) →ₐ[R] Localization.AtPrime m) =
      localAlgHom (Ideal.comap f m) m f rfl := rfl

/-- The underlying ring equivalence of `Localization.localAlgEquivOfSurjective` is
`Localization.localRingEquivOfSurjective`. -/
@[simp, grind =]
theorem toRingEquiv_localAlgEquivOfSurjective (f : A →ₐ[R] B) {u : A} (hf : Function.Surjective f)
    (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0)
    (m : Ideal B) [m.IsPrime] (hm : f u ∉ m) :
    (localAlgEquivOfSurjective f hf hker m hm).toRingEquiv =
      localRingEquivOfSurjective f.toRingHom hf hker m hm := rfl

/-- Compatibility of `Localization.localAlgEquivOfSurjective` with `algebraMap`. -/
@[simp, grind =]
theorem localAlgEquivOfSurjective_algebraMap (f : A →ₐ[R] B) {u : A} (hf : Function.Surjective f)
    (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0)
    (m : Ideal B) [m.IsPrime] (hm : f u ∉ m) (x : A) :
    localAlgEquivOfSurjective f hf hker m hm
      (algebraMap A (Localization.AtPrime (Ideal.comap f m)) x) =
      algebraMap B (Localization.AtPrime m) (f x) :=
  localRingHom_to_map (Ideal.comap f m) m f.toRingHom rfl x

/-- Action of `Localization.localAlgEquivOfSurjective` on fractions `IsLocalization.mk'`. -/
@[simp, grind =]
theorem localAlgEquivOfSurjective_mk' (f : A →ₐ[R] B) {u : A} (hf : Function.Surjective f)
    (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0)
    (m : Ideal B) [m.IsPrime] (hm : f u ∉ m) (x : A) (s : (Ideal.comap f m).primeCompl) :
    localAlgEquivOfSurjective f hf hker m hm
      (IsLocalization.mk' (Localization.AtPrime (Ideal.comap f m)) x s) =
      IsLocalization.mk' (Localization.AtPrime m) (f x) (⟨f s, s.2⟩ : m.primeCompl) :=
  localRingHom_mk' (Ideal.comap f m) m f.toRingHom rfl x s

/-- Inverse evaluation of `Localization.localAlgEquivOfSurjective` on the localized image of
$f(x)$. -/
@[simp, grind =] theorem localAlgEquivOfSurjective_symm_algebraMap_apply (f : A →ₐ[R] B) {u : A}
    (hf : Function.Surjective f) (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0)
    (m : Ideal B) [m.IsPrime] (hm : f u ∉ m) (x : A) :
    (localAlgEquivOfSurjective f hf hker m hm).symm
      (algebraMap B (Localization.AtPrime m) (f x)) =
      algebraMap A (Localization.AtPrime (Ideal.comap f m)) x := by
  rw [← localAlgEquivOfSurjective_algebraMap f hf hker m hm x, AlgEquiv.symm_apply_apply]

/-- `Localization.localAlgEquivOfSurjective` carries the localized image of $a_i \in A$ to that of
$b_i \in B$ for any indexed operator families satisfying $f(a_i) = b_i$. -/
theorem localAlgEquivOfSurjective_family {ι : Type*} (f : A →ₐ[R] B) {u : A}
    (hf : Function.Surjective f) (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0)
    (m : Ideal B) [m.IsPrime] (hm : f u ∉ m) {a : ι → A} {b : ι → B}
    (hab : ∀ i, f (a i) = b i) (i : ι) :
    localAlgEquivOfSurjective f hf hker m hm
      (algebraMap A (Localization.AtPrime (Ideal.comap f m)) (a i)) =
      algebraMap B (Localization.AtPrime m) (b i) := by
  rw [localAlgEquivOfSurjective_algebraMap, hab i]

/-- The inverse of `Localization.localAlgEquivOfSurjective` carries the localized image of
$b_i \in B$ to that of $a_i \in A$ for any indexed operator families satisfying $f(a_i) = b_i$. -/
theorem localAlgEquivOfSurjective_symm_family {ι : Type*} (f : A →ₐ[R] B) {u : A}
    (hf : Function.Surjective f) (hker : ∀ x ∈ RingHom.ker f, ∃ r : ℕ, u ^ r * x = 0)
    (m : Ideal B) [m.IsPrime] (hm : f u ∉ m) {a : ι → A} {b : ι → B}
    (hab : ∀ i, f (a i) = b i) (i : ι) :
    (localAlgEquivOfSurjective f hf hker m hm).symm
      (algebraMap B (Localization.AtPrime m) (b i)) =
      algebraMap A (Localization.AtPrime (Ideal.comap f m)) (a i) := by
  rw [← hab i, localAlgEquivOfSurjective_symm_algebraMap_apply]

end Localization

end OrdinaryPrimeAlgebraLocalization

section OrdinaryComparisonWitnesses

namespace ZMod

/-- The canonical surjective $\mathbb{Z}$-algebra projection
$\pi : \mathbb{Z}/12\mathbb{Z} \to \mathbb{Z}/6\mathbb{Z}$. -/
def zmodTwelveToSixAlgHom : ZMod 12 →ₐ[ℤ] ZMod 6 :=
  (ZMod.castHom (by decide : 6 ∣ 12) (ZMod 6)).toIntAlgHom

/-- Pointwise evaluation of `ZMod.zmodTwelveToSixAlgHom` as `ZMod.castHom`. -/
@[simp, grind =] theorem zmodTwelveToSixAlgHom_apply (x : ZMod 12) :
    zmodTwelveToSixAlgHom x = ZMod.castHom (by decide : 6 ∣ 12) (ZMod 6) x := rfl

/-- The canonical projection $\pi : \mathbb{Z}/12\mathbb{Z} \to \mathbb{Z}/6\mathbb{Z}$ is
surjective. -/
theorem surjective_zmodTwelveToSixAlgHom :
    Function.Surjective zmodTwelveToSixAlgHom :=
  ZMod.castHom_surjective (by decide : 6 ∣ 12)

/-- The residue class $\overline{6} \in \mathbb{Z}/12\mathbb{Z}$ lies in the kernel of
`ZMod.zmodTwelveToSixAlgHom`. -/
theorem six_mem_ker_zmodTwelveToSixAlgHom :
    (6 : ZMod 12) ∈ RingHom.ker zmodTwelveToSixAlgHom := by
  rw [RingHom.mem_ker]
  exact (by decide : zmodTwelveToSixAlgHom 6 = 0)

/-- The kernel of $\pi : \mathbb{Z}/12\mathbb{Z} \to \mathbb{Z}/6\mathbb{Z}$ is nonzero. -/
theorem ker_zmodTwelveToSixAlgHom_ne_bot :
    RingHom.ker zmodTwelveToSixAlgHom ≠ ⊥ := by
  intro hbot
  have hzero : (6 : ZMod 12) = 0 := by
    simpa only [hbot, Ideal.mem_bot] using six_mem_ker_zmodTwelveToSixAlgHom
  exact (by decide : (6 : ZMod 12) ≠ 0) hzero

/-- Every element in $\ker(\pi)$ is annihilated by $\overline{2}^1 \in \mathbb{Z}/12\mathbb{Z}$. -/
theorem exists_two_pow_mul_eq_zero_of_mem_ker_zmodTwelveToSixAlgHom :
    ∀ x ∈ RingHom.ker zmodTwelveToSixAlgHom, ∃ r : ℕ, (2 : ZMod 12) ^ r * x = 0 := by
  have hdec : ∀ x : ZMod 12,
      ZMod.castHom (by decide : 6 ∣ 12) (ZMod 6) x = 0 → (2 : ZMod 12) * x = 0 := by decide
  intro x hx
  exact ⟨1, by simpa only [pow_one] using hdec x hx⟩

/-- In $\mathbb{Z}/12\mathbb{Z}$, Hida's ordinary projector of $\overline{2}$ is $\overline{4}$. -/
theorem ordinaryIdempotent_two_zmodTwelve :
    IsArtinianRing.ordinaryIdempotent (2 : ZMod 12) = 4 := by
  have hfit : IsFittingIdempotent (2 : ZMod 12) (4 : ZMod 12) :=
    ⟨by change (4 : ZMod 12) * 4 = 4; decide, ⟨2, by decide⟩, ⟨2, by decide⟩⟩
  exact hfit.eq_ordinaryIdempotent.symm

/-- The ordinary part $(\mathbb{Z}/12\mathbb{Z})^{\mathrm{ord}}(\overline{2})$ is a nontrivial
ring. -/
theorem nontrivial_ordinaryPart_two_zmodTwelve :
    Nontrivial (IsArtinianRing.OrdinaryPart (2 : ZMod 12)) := by
  rw [IsArtinianRing.nontrivial_ordinaryPart_iff, ← IsArtinianRing.ordinaryIdempotent_eq_zero_iff,
    ordinaryIdempotent_two_zmodTwelve]
  decide

/-- Concrete $\mathbb{Z}$-algebra isomorphism
$(\mathbb{Z}/12\mathbb{Z})^{\mathrm{ord}}(\overline{2}) \simeq_ℤ
(\mathbb{Z}/6\mathbb{Z})^{\mathrm{ord}}(\overline{2})$ induced by $\pi$ with nonzero kernel. -/
noncomputable def zmodTwelveToSixOrdinaryPartAlgEquiv :
    IsArtinianRing.OrdinaryPart (2 : ZMod 12) ≃ₐ[ℤ]
      IsArtinianRing.OrdinaryPart (zmodTwelveToSixAlgHom 2) :=
  IsArtinianRing.OrdinaryPart.mapAlgEquiv zmodTwelveToSixAlgHom 2
    surjective_zmodTwelveToSixAlgHom
    exists_two_pow_mul_eq_zero_of_mem_ker_zmodTwelveToSixAlgHom

/-- The principal ideal $\langle \overline{3} \rangle \subset \mathbb{Z}/6\mathbb{Z}$ is maximal. -/
scoped instance instIsMaximalSpanThreeZModSix : (Ideal.span {(3 : ZMod 6)}).IsMaximal := by
  have hdec : ∀ x : ZMod 6,
      ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) x = 0 ↔ ∃ a : ZMod 6, a * 3 = x := by decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : (⊥ : Ideal (ZMod 3)).IsMaximal := Ideal.bot_isMaximal
  have hker : RingHom.ker (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)) =
      Ideal.span {(3 : ZMod 6)} := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton']
    exact hdec x
  have hmax : (Ideal.comap (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)) ⊥).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ (ZMod.castHom_surjective _)
  rwa [← RingHom.ker_eq_comap_bot, hker] at hmax

/-- Under $\pi : \mathbb{Z}/12\mathbb{Z} \to \mathbb{Z}/6\mathbb{Z}$, the image of $\overline{2}$
does not lie in $\langle \overline{3} \rangle \subset \mathbb{Z}/6\mathbb{Z}$. -/
theorem two_notMem_span_three_zmodSix :
    zmodTwelveToSixAlgHom 2 ∉ Ideal.span {(3 : ZMod 6)} := by
  rw [Ideal.mem_span_singleton']
  rintro ⟨c, hc⟩
  have hno : ∀ a : ZMod 6, a * 3 ≠ zmodTwelveToSixAlgHom 2 := by decide
  exact hno c hc

/-- The element $\overline{2} \in \mathbb{Z}/12\mathbb{Z}$ does not lie in the pullback maximal
ideal $\pi^{-1}(\langle \overline{3} \rangle)$. -/
theorem two_notMem_comap_span_three_zmodTwelve :
    (2 : ZMod 12) ∉ Ideal.comap zmodTwelveToSixAlgHom (Ideal.span {(3 : ZMod 6)}) :=
  two_notMem_span_three_zmodSix

/-- The localization of $\mathbb{Z}/6\mathbb{Z}$ at the maximal ideal
$\langle \overline{3} \rangle$ is a nontrivial ring. -/
theorem nontrivial_localization_span_three_zmodSix :
    Nontrivial (Localization.AtPrime (Ideal.span {(3 : ZMod 6)})) :=
  inferInstance

/-- Concrete local $\mathbb{Z}$-algebra isomorphism
$(\mathbb{Z}/12\mathbb{Z})_{\pi^{-1}(\langle \overline{3} \rangle)} \simeq_ℤ
(\mathbb{Z}/6\mathbb{Z})_{\langle \overline{3} \rangle}$ at the $\overline{2}$-ordinary maximal
ideal $\langle \overline{3} \rangle$. -/
noncomputable def zmodTwelveToSixLocalizationAlgEquiv :
    Localization.AtPrime (Ideal.comap zmodTwelveToSixAlgHom (Ideal.span {(3 : ZMod 6)})) ≃ₐ[ℤ]
      Localization.AtPrime (Ideal.span {(3 : ZMod 6)}) :=
  Localization.localAlgEquivOfSurjective zmodTwelveToSixAlgHom
    surjective_zmodTwelveToSixAlgHom
    exists_two_pow_mul_eq_zero_of_mem_ker_zmodTwelveToSixAlgHom
    (Ideal.span {(3 : ZMod 6)}) two_notMem_span_three_zmodSix

/-- Sharpness witness: the kernel of
$\pi : \mathbb{Z}/12\mathbb{Z} \to \mathbb{Z}/6\mathbb{Z}$ is not
$\overline{3}$-power-torsion. -/
theorem not_exists_three_pow_mul_eq_zero_of_mem_ker_zmodTwelveToSixAlgHom :
    ¬ ∀ x ∈ RingHom.ker zmodTwelveToSixAlgHom, ∃ r : ℕ, (3 : ZMod 12) ^ r * x = 0 := by
  intro h
  rcases h 6 six_mem_ker_zmodTwelveToSixAlgHom with ⟨r, hr⟩
  have hpow : ∀ k : ℕ, (3 : ZMod 12) ^ k * 6 = 6 := fun k ↦ by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih]
      decide
  rw [hpow r] at hr
  exact (by decide : (6 : ZMod 12) ≠ 0) hr

/-- In $\mathbb{Z}/12\mathbb{Z}$, Hida's ordinary projector of $\overline{3}$ is $\overline{9}$. -/
theorem ordinaryIdempotent_three_zmodTwelve :
    IsArtinianRing.ordinaryIdempotent (3 : ZMod 12) = 9 := by
  have hfit : IsFittingIdempotent (3 : ZMod 12) (9 : ZMod 12) :=
    ⟨by change (9 : ZMod 12) * 9 = 9; decide, ⟨3, by decide⟩, ⟨2, by decide⟩⟩
  exact hfit.eq_ordinaryIdempotent.symm

/-- Sharpness witness: when the kernel of $\pi$ is not $\overline{3}$-power-torsion, the descended
ordinary-part homomorphism
$(\mathbb{Z}/12\mathbb{Z})^{\mathrm{ord}}(\overline{3}) \to
(\mathbb{Z}/6\mathbb{Z})^{\mathrm{ord}}(\overline{3})$ fails to be injective. -/
theorem not_injective_mapAlgHom_three_zmodTwelveToSixAlgHom :
    ¬ Function.Injective
      (IsArtinianRing.OrdinaryPart.mapAlgHom zmodTwelveToSixAlgHom (3 : ZMod 12)) := by
  intro hinj
  let q : IsArtinianRing.OrdinaryPart (3 : ZMod 12) :=
    Ideal.Quotient.mk (Ideal.span {1 - IsArtinianRing.ordinaryIdempotent (3 : ZMod 12)}) 6
  have hmap :
      IsArtinianRing.OrdinaryPart.mapAlgHom zmodTwelveToSixAlgHom (3 : ZMod 12) q = 0 := by
    rw [IsArtinianRing.OrdinaryPart.mapAlgHom_mk]
    have h6 : zmodTwelveToSixAlgHom 6 = 0 := six_mem_ker_zmodTwelveToSixAlgHom
    rw [h6, map_zero]
  have hq0 : q = 0 := hinj (hmap.trans (map_zero _).symm)
  have hmem :
      (6 : ZMod 12) ∈ Ideal.span {1 - IsArtinianRing.ordinaryIdempotent (3 : ZMod 12)} :=
    Ideal.Quotient.eq_zero_iff_mem.mp hq0
  rw [ordinaryIdempotent_three_zmodTwelve, Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨c, hc⟩
  have hno : ∀ y : ZMod 12, (1 - (9 : ZMod 12)) * y ≠ 6 := by decide
  exact hno c hc.symm

end ZMod

end OrdinaryComparisonWitnesses

