module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Unramified.Basic
public import PaperLib.NumberTheory.LocalField.MessingCrystal.CanonicalBarsottiTate
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.DerivationMap

/-!
# Cotangent and Lie Algebras of Finite Flat Group Schemes

This module defines the invariant cotangent module `finiteGroupCotangent` (`ω_G = I_e / I_e^2`)
and the identity Lie algebra `finiteGroupLie` (`Lie(G) = Der_R(𝒪(G), R_ε)`) for any finite flat
commutative group scheme `G` over `Spec (.of R)`, connects `finiteGroupLie` with `tangentKer` and
the `R`-linear dual of `finiteGroupCotangent`, proves vanishing of both spaces for formally
unramified / étale / finite constant group schemes (hence for all levels of `ℚ_p/ℤ_p`), and
exhibits non-triviality of `Lie(μ_2)` over `ℤ/2ℤ` separating `ℚ_2/ℤ_2` from `μ_{2^∞}`.

## Main declarations

* `MessingCrystal.finiteGroupCoordHopf`, `MessingCrystal.finiteGroupCoordHopfMap`: the coordinate
  finite locally free bicommutative Hopf algebra of a finite flat commutative group scheme over
  `Spec (.of R)` and its contravariant functoriality.
* `MessingCrystal.finiteGroupCotangent`, `MessingCrystal.finiteGroupCotangentMap`: the identity
  cotangent space `ω_G` and induced linear maps.
* `MessingCrystal.finiteGroupLie`, `MessingCrystal.finiteGroupLieMap`: the abelian Lie algebra
  `Lie(G)` and induced `R`-linear maps.
* `MessingCrystal.finiteGroupLieEquivTangentKer`, `MessingCrystal.finiteGroupLieEquivDualCotangent`:
  canonical `R`-linear identifications of `Lie(G)` with `R[ε]`-points in the kernel of reduction
  and with `Dual R ω_G`.
* `MessingCrystal.subsingleton_finiteGroupCotangent_constantGroup`,
  `MessingCrystal.subsingleton_finiteGroupLie_constantGroup`,
  `MessingCrystal.subsingleton_finiteGroupCotangent_qpZp`,
  `MessingCrystal.subsingleton_finiteGroupLie_qpZp`: vanishing on constant group schemes and `qpZp`.
* `MessingCrystal.muPInfinity_tangent_nontrivial_witness`,
  `MessingCrystal.qpZp_muPInfinity_intTwo_witness`: explicit non-triviality of `Lie(μ_2)` over
  `ZMod 2` and non-isomorphism of `qpZp (ZMod 2) 2` with `muPInfinity (ZMod 2) 2`.
-/

public section

noncomputable section

open CategoryTheory Opposite
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry

namespace MessingCrystal

open scoped MessingCrystal

universe u

/-- The finite locally free bicommutative Hopf algebra underlying a finite flat commutative
group scheme `G` over `Spec (.of R)`. -/
@[expose]
def finiteGroupCoordHopf {R : Type u} [CommRing R]
    (G : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))) :
    FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R :=
  ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
    R).inverse.obj ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj G)).unop

/-- The contravariant bialgebra homomorphism on coordinate Hopf algebras induced by a morphism
`f : G ⟶ H` of finite flat commutative group schemes over `Spec (.of R)`. -/
@[expose]
def finiteGroupCoordHopfMap {R : Type u} [CommRing R]
    {G H : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))} (f : G ⟶ H) :
    finiteGroupCoordHopf H →ₐc[R] finiteGroupCoordHopf G :=
  FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
    (((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
      R).inverse.map ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).map f)).unop)

@[simp]
theorem finiteGroupCoordHopfMap_id {R : Type u} [CommRing R]
    (G : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))) :
    finiteGroupCoordHopfMap (𝟙 G) = BialgHom.id R (finiteGroupCoordHopf G) := by
  dsimp [finiteGroupCoordHopfMap]
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, unop_id]
  exact FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_id

/-- Contravariant functoriality of `finiteGroupCoordHopfMap` with respect to composition. -/
theorem finiteGroupCoordHopfMap_comp {R : Type u} [CommRing R]
    {G H K : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))} (f : G ⟶ H) (g : H ⟶ K) :
    finiteGroupCoordHopfMap (f ≫ g) =
      (finiteGroupCoordHopfMap f).comp (finiteGroupCoordHopfMap g) := by
  dsimp [finiteGroupCoordHopfMap]
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, unop_comp]
  exact FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp _ _

/-- The invariant cotangent module `ω_G = I_e / I_e^2` of a finite flat commutative group scheme
`G` over `Spec (.of R)`. -/
abbrev finiteGroupCotangent {R : Type u} [CommRing R]
    (G : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))) : Type u :=
  TauCeti.Bialgebra.CotangentSpace R (finiteGroupCoordHopf G)

/-- The contravariant `R`-linear map on cotangent modules induced by a morphism `f : G ⟶ H`
of finite flat commutative group schemes over `Spec (.of R)`. -/
@[expose]
def finiteGroupCotangentMap {R : Type u} [CommRing R]
    {G H : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))} (f : G ⟶ H) :
    finiteGroupCotangent H →ₗ[R] finiteGroupCotangent G :=
  TauCeti.Bialgebra.cotangentSpaceMap (finiteGroupCoordHopfMap f)

/-- The Lie algebra `Lie(G) = Der_R(𝒪(G), R_ε)` at the identity section of a finite flat
commutative group scheme `G` over `Spec (.of R)`. -/
abbrev finiteGroupLie {R : Type u} [CommRing R]
    (G : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))) : Type u :=
  Derivation R (finiteGroupCoordHopf G)
    (TauCeti.Bialgebra.CounitAlgebra R (finiteGroupCoordHopf G) R)

/-- The covariant `R`-linear map on Lie algebras induced by a morphism `f : G ⟶ H` of finite flat
commutative group schemes over `Spec (.of R)`. -/
@[expose]
def finiteGroupLieMap {R : Type u} [CommRing R]
    {G H : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))} (f : G ⟶ H) :
    finiteGroupLie G →ₗ[R] finiteGroupLie H :=
  TauCeti.derivationComp (B := R) (finiteGroupCoordHopfMap f)

@[simp]
theorem finiteGroupLieMap_id {R : Type u} [CommRing R]
    (G : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))) :
    finiteGroupLieMap (𝟙 G) = LinearMap.id := by
  dsimp [finiteGroupLieMap]
  rw [finiteGroupCoordHopfMap_id, TauCeti.derivationComp_id]
  ext x; rfl

/-- Covariant functoriality of `finiteGroupLieMap` with respect to composition. -/
theorem finiteGroupLieMap_comp {R : Type u} [CommRing R]
    {G H K : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))} (f : G ⟶ H) (g : H ⟶ K) :
    finiteGroupLieMap (f ≫ g) = (finiteGroupLieMap g).comp (finiteGroupLieMap f) := by
  dsimp [finiteGroupLieMap]
  rw [finiteGroupCoordHopfMap_comp, TauCeti.derivationComp_comp]
  ext x; rfl

/-- Canonical `R`-linear equivalence identifying `Lie(G)` with the `R[ε]`-points of `G` lying in
the kernel of reduction `R[ε] ↠ R`. -/
def finiteGroupLieEquivTangentKer {R : Type u} [CommRing R]
    (G : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))) :
    finiteGroupLie G ≃ₗ[R]
      Additive (TauCeti.tangentKer R (finiteGroupCoordHopf G) R) :=
  TauCeti.derivationLinearEquivTangentKer R (finiteGroupCoordHopf G) R

/-- Canonical `R`-linear equivalence identifying `Lie(G)` with the `R`-linear dual
`Hom_R(ω_G, R)` of the identity cotangent module `ω_G`. -/
def finiteGroupLieEquivDualCotangent {R : Type u} [CommRing R]
    (G : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))) :
    finiteGroupLie G ≃ₗ[R] Module.Dual R (finiteGroupCotangent G) :=
  (Derivation.cotangentLinearEquiv (R := R) (A := finiteGroupCoordHopf G) (B := R)).symm

private def finiteGroupLieEquivOfIso {R : Type u} [CommRing R]
    {G H : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))} (e : G ≅ H) :
    finiteGroupLie G ≃ₗ[R] finiteGroupLie H :=
  LinearEquiv.ofLinearMap (finiteGroupLieMap e.hom) (finiteGroupLieMap e.inv)
    (by rw [← finiteGroupLieMap_comp, e.inv_hom_id, finiteGroupLieMap_id])
    (by rw [← finiteGroupLieMap_comp, e.hom_inv_id, finiteGroupLieMap_id])

/-- If an `R`-bialgebra `A` is formally unramified over `R`, then its identity cotangent space
`TauCeti.Bialgebra.CotangentSpace R A` vanishes. -/
theorem subsingleton_bialgebraCotangentSpace_of_formallyUnramified
    (R A : Type*) [CommRing R] [CommRing A] [Bialgebra R A] [Algebra.FormallyUnramified R A] :
    Subsingleton (TauCeti.Bialgebra.CotangentSpace R A) := by
  let I := TauCeti.Bialgebra.AugmentationIdeal R A
  let g₀ : A →ₐ[R] A ⧸ I ^ 2 :=
    (Algebra.ofId R (A ⧸ I ^ 2)).comp (Bialgebra.counitAlgHom R A)
  let g₁ : A →ₐ[R] A ⧸ I ^ 2 := Ideal.Quotient.mkₐ R (I ^ 2)
  have hq : (Ideal.Quotient.mkₐ R I.cotangentIdeal).comp g₁ =
      (Ideal.Quotient.mkₐ R I.cotangentIdeal).comp g₀ := by
    apply AlgHom.ext; intro a
    change Ideal.Quotient.mk I.cotangentIdeal (Ideal.Quotient.mk (I ^ 2) a) =
      Ideal.Quotient.mk I.cotangentIdeal
        (Ideal.Quotient.mk (I ^ 2) (algebraMap R A (Bialgebra.counitAlgHom R A a)))
    rw [Ideal.Quotient.eq, ← map_sub, Ideal.mk_mem_cotangentIdeal]
    exact RingHom.mem_ker.mpr (by simp)
  have heq : g₁ = g₀ :=
    Algebra.FormallyUnramified.comp_injective I.cotangentIdeal I.cotangentIdeal_square hq
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨a, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective R A x
  obtain ⟨b, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective R A y
  have hzero : ∀ c : A, TauCeti.Bialgebra.cotangentMap R A c = 0 := fun c ↦ by
    rw [TauCeti.Bialgebra.cotangentMap_apply, Ideal.toCotangent_eq_zero,
      ← Ideal.Quotient.eq_zero_iff_mem]
    have hc := congrArg
      (fun f : A →ₐ[R] A ⧸ I ^ 2 ↦ f (c - algebraMap R A (Coalgebra.counit (R := R) c))) heq
    simpa [g₁, g₀, AlgHom.commutes] using hc
  rw [hzero a, hzero b]

private def bialgEquivOfHopfCatIso {R : Type u} [CommRing R]
    {H K : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R} (e : H ≅ K) :
    H ≃ₐc[R] K :=
  BialgEquiv.ofBialgHom
    (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom e.hom)
    (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom e.inv)
    (by rw [← FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp, e.inv_hom_id,
      FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_id])
    (by rw [← FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp, e.hom_inv_id,
      FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_id])

private def constantGroupCoordHopfBialgEquiv (R : Type u) [CommRing R]
    (G : Type u) [CommGroup G] [Finite G] :
    ConstantGroup.coordinateRing R G ≃ₐc[R]
      finiteGroupCoordHopf ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
        (ConstantGroup.finiteLocallyFreeGroupScheme R G)) := by
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
  let H₀ := FiniteLocallyFreeBicommutativeHopfAlgCat.of R (ConstantGroup.coordinateRing R G)
  let isoAff : E.functor.obj (op H₀) ≅
      (FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj
        ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
          (ConstantGroup.finiteLocallyFreeGroupScheme R G)) :=
    ConstantGroup.finiteLocallyFreeGroupSchemeIso R G ≪≫
      eqToIso (FiniteFlatCommGroupScheme.toAffine_obj_fromAffine_obj (R := CommRingCat.of R)
        (ConstantGroup.finiteLocallyFreeGroupScheme R G)).symm
  let isoOp : op H₀ ≅ E.inverse.obj
      ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj
        ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
          (ConstantGroup.finiteLocallyFreeGroupScheme R G))) :=
    E.unitIso.app (op H₀) ≪≫ E.inverse.mapIso isoAff
  exact bialgEquivOfHopfCatIso isoOp.unop.symm

private def diagonalizableGroupCoordHopfBialgEquiv (R : Type u) [CommRing R]
    (G : FGCommGrpCat.{u}) [Finite G] :
    MonoidAlgebra R G ≃ₐc[R]
      finiteGroupCoordHopf ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
        (DiagonalizableGroup.finiteLocallyFreeGroupScheme R G)) := by
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
  let H₀ := FiniteLocallyFreeBicommutativeHopfAlgCat.of R (MonoidAlgebra R G)
  let isoAff : E.functor.obj (op H₀) ≅
      (FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj
        ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
          (DiagonalizableGroup.finiteLocallyFreeGroupScheme R G)) :=
    DiagonalizableGroup.finiteLocallyFreeGroupSchemeIso R G ≪≫
      eqToIso (FiniteFlatCommGroupScheme.toAffine_obj_fromAffine_obj (R := CommRingCat.of R)
        (DiagonalizableGroup.finiteLocallyFreeGroupScheme R G)).symm
  let isoOp : op H₀ ≅ E.inverse.obj
      ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj
        ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
          (DiagonalizableGroup.finiteLocallyFreeGroupScheme R G))) :=
    E.unitIso.app (op H₀) ≪≫ E.inverse.mapIso isoAff
  exact bialgEquivOfHopfCatIso isoOp.unop.symm

/-- The identity cotangent module of any finite constant group scheme over `Spec (.of R)`
vanishes. -/
theorem subsingleton_finiteGroupCotangent_constantGroup (R : Type u) [CommRing R]
    (G : Type u) [CommGroup G] [Finite G] :
    Subsingleton (finiteGroupCotangent
      ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
        (ConstantGroup.finiteLocallyFreeGroupScheme R G))) := by
  have het : Algebra.Etale R (finiteGroupCoordHopf
      ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
        (ConstantGroup.finiteLocallyFreeGroupScheme R G))) :=
    Algebra.Etale.of_equiv (constantGroupCoordHopfBialgEquiv R G).toAlgEquiv
  exact subsingleton_bialgebraCotangentSpace_of_formallyUnramified R _

/-- The Lie algebra at the identity section of any finite constant group scheme over
`Spec (.of R)` vanishes. -/
theorem subsingleton_finiteGroupLie_constantGroup (R : Type u) [CommRing R]
    (G : Type u) [CommGroup G] [Finite G] :
    Subsingleton (finiteGroupLie
      ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
        (ConstantGroup.finiteLocallyFreeGroupScheme R G))) := by
  have hsub := subsingleton_finiteGroupCotangent_constantGroup R G
  refine ⟨fun d₁ d₂ ↦ ?_⟩
  apply (finiteGroupLieEquivDualCotangent _).injective
  ext x
  have hx : x = 0 := Subsingleton.elim x 0
  rw [hx, map_zero, map_zero]

/-- Every finite level `(qpZp R p).level n` of `ℚ_p/ℤ_p` has trivial identity cotangent
module. -/
theorem subsingleton_finiteGroupCotangent_qpZp (R : Type u) [CommRing R] (p : ℕ) [NeZero p]
    (n : ℕ) :
    Subsingleton (finiteGroupCotangent ((qpZp R p).level n)) := by
  rw [qpZp_level]
  exact subsingleton_finiteGroupCotangent_constantGroup R (zmodCharGroup.{u} p n)

/-- Every finite level `(qpZp R p).level n` of `ℚ_p/ℤ_p` has trivial Lie algebra. -/
theorem subsingleton_finiteGroupLie_qpZp (R : Type u) [CommRing R] (p : ℕ) [NeZero p] (n : ℕ) :
    Subsingleton (finiteGroupLie ((qpZp R p).level n)) := by
  rw [qpZp_level]
  exact subsingleton_finiteGroupLie_constantGroup R (zmodCharGroup.{u} p n)

private noncomputable def zmod2MonoidAlgebraDeriv :
    Derivation (ZMod 2) (MonoidAlgebra (ZMod 2) (zmodCharGroup.{0} 2 1))
      (TauCeti.Bialgebra.CounitAlgebra (ZMod 2)
        (MonoidAlgebra (ZMod 2) (zmodCharGroup.{0} 2 1)) (ZMod 2)) :=
  let φ : zmodCharGroup.{0} 2 1 → ZMod 2 := fun g ↦ g.down.toAdd
  let coeffLM : MonoidAlgebra (ZMod 2) (zmodCharGroup.{0} 2 1) →ₗ[ZMod 2]
      (zmodCharGroup.{0} 2 1 →₀ ZMod 2) :=
    { toFun := MonoidAlgebra.coeff
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let L₀ : MonoidAlgebra (ZMod 2) (zmodCharGroup.{0} 2 1) →ₗ[ZMod 2] ZMod 2 :=
    Finsupp.linearCombination (ZMod 2) φ ∘ₗ coeffLM
  let L : MonoidAlgebra (ZMod 2) (zmodCharGroup.{0} 2 1) →ₗ[ZMod 2]
      TauCeti.Bialgebra.CounitAlgebra (ZMod 2)
        (MonoidAlgebra (ZMod 2) (zmodCharGroup.{0} 2 1)) (ZMod 2) :=
    (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf (ZMod 2)
        (MonoidAlgebra (ZMod 2) (zmodCharGroup.{0} 2 1)) (ZMod 2)).symm.toLinearMap ∘ₗ L₀
  { toLinearMap := L
    map_one_eq_zero' := by
      have hval : L₀ 1 = 0 := by
        change Finsupp.linearCombination (ZMod 2) φ
          (Finsupp.single (1 : zmodCharGroup.{0} 2 1) (1 : ZMod 2)) = 0
        simp [φ, Finsupp.linearCombination_single]
      change (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf (ZMod 2)
        (MonoidAlgebra (ZMod 2) (zmodCharGroup.{0} 2 1)) (ZMod 2)).symm (L₀ 1) = 0
      rw [hval, map_zero]
    leibniz' := fun a b ↦ by
      have halg : ∀ x, TauCeti.Bialgebra.CounitAlgebra.algEquivSelf (ZMod 2)
          (MonoidAlgebra (ZMod 2) (zmodCharGroup.{0} 2 1)) (ZMod 2) (L x) = L₀ x := fun x ↦
        (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf (ZMod 2)
          (MonoidAlgebra (ZMod 2) (zmodCharGroup.{0} 2 1)) (ZMod 2)).apply_symm_apply (L₀ x)
      have hs : ∀ (u : zmodCharGroup.{0} 2 1) (c : ZMod 2),
          L₀ (MonoidAlgebra.single u c) = c * φ u := fun u c ↦ by
        change (Finsupp.linearCombination (ZMod 2) φ) (Finsupp.single u c) = c * φ u
        simp [Finsupp.linearCombination_single]
      have hε : ∀ (u : zmodCharGroup.{0} 2 1) (c : ZMod 2),
          Bialgebra.counitAlgHom (ZMod 2) (MonoidAlgebra (ZMod 2) (zmodCharGroup.{0} 2 1))
            (MonoidAlgebra.single u c) = c := fun u c ↦ by
        change (Bialgebra.counitAlgHom (ZMod 2)
          (MonoidAlgebra (ZMod 2) (zmodCharGroup.{0} 2 1)) :
            MonoidAlgebra (ZMod 2) (zmodCharGroup.{0} 2 1) →+* ZMod 2)
            (MonoidAlgebra.single u c) = c
        rw [TauCeti.MonoidAlgebra.counitAlgHom_toRingHom]; simp
      refine MonoidAlgebra.induction_linear
        (motive := fun x ↦ L (x * b) = x • L b + b • L x) a
        (by simp) (fun x y hx hy ↦ by simp [add_mul, hx, hy, add_smul]; abel) (fun g r ↦ ?_)
      refine MonoidAlgebra.induction_linear
        (motive := fun y ↦ L (MonoidAlgebra.single g r * y) =
          MonoidAlgebra.single g r • L y + y • L (MonoidAlgebra.single g r))
        b (by simp) (fun x y hx hy ↦ by simp [mul_add, hx, hy, add_smul]; abel) (fun h s ↦ ?_)
      apply (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf (ZMod 2)
        (MonoidAlgebra (ZMod 2) (zmodCharGroup.{0} 2 1)) (ZMod 2)).injective
      rw [map_add, TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_smul,
        TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_smul, halg, halg, halg]
      have hcg := hε g r; have hch := hε h s
      rw [Bialgebra.counitAlgHom_apply] at hcg hch
      change L₀ (MonoidAlgebra.single g r * MonoidAlgebra.single h s) =
        Coalgebra.counit (R := ZMod 2) (MonoidAlgebra.single g r) * L₀ (MonoidAlgebra.single h s) +
        Coalgebra.counit (R := ZMod 2) (MonoidAlgebra.single h s) * L₀ (MonoidAlgebra.single g r)
      rw [hcg, hch, MonoidAlgebra.single_mul_single, hs, hs, hs]
      have hmul : φ (g * h) = φ g + φ h := rfl
      rw [hmul]; ring }

/-- Over `ZMod 2`, the Lie algebra of `μ_2 = (muPInfinity (ZMod 2) 2).level 1` is nontrivial. -/
theorem muPInfinity_tangent_nontrivial_witness :
    Nontrivial (finiteGroupLie ((muPInfinity (ZMod 2) 2).level 1)) := by
  rw [muPInfinity_level]
  let G := (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of (ZMod 2))).obj
    (DiagonalizableGroup.finiteLocallyFreeGroupScheme (ZMod 2) (zmodCharGroup.{0} 2 1))
  let e := (diagonalizableGroupCoordHopfBialgEquiv (ZMod 2) (zmodCharGroup.{0} 2 1)).symm
  let d : finiteGroupLie G :=
    TauCeti.derivationComp (B := ZMod 2) e.toBialgHom zmod2MonoidAlgebraDeriv
  refine ⟨⟨d, 0, ?_⟩⟩
  intro h0
  let x₀ : finiteGroupCoordHopf G :=
    e.symm (MonoidAlgebra.single (ULift.up (Multiplicative.ofAdd (1 : ZMod 2))) (1 : ZMod 2))
  have hv := congrArg (fun k : finiteGroupLie G ↦
    TauCeti.Bialgebra.CounitAlgebra.algEquivSelf (ZMod 2) (finiteGroupCoordHopf G) (ZMod 2)
      (k x₀)) h0
  have h1 : TauCeti.Bialgebra.CounitAlgebra.algEquivSelf (ZMod 2)
      (finiteGroupCoordHopf G) (ZMod 2) (d x₀) = 1 := by
    dsimp only [d]
    rw [TauCeti.algEquivSelf_derivationComp_apply]
    have hex : (e.toBialgHom : _ →ₐ[ZMod 2] MonoidAlgebra (ZMod 2) (zmodCharGroup.{0} 2 1)) x₀ =
        MonoidAlgebra.single (ULift.up (Multiplicative.ofAdd (1 : ZMod 2))) (1 : ZMod 2) :=
      e.apply_symm_apply _
    rw [hex]
    change (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf (ZMod 2)
      (MonoidAlgebra (ZMod 2) (zmodCharGroup.{0} 2 1)) (ZMod 2))
      ((TauCeti.Bialgebra.CounitAlgebra.algEquivSelf (ZMod 2)
        (MonoidAlgebra (ZMod 2) (zmodCharGroup.{0} 2 1)) (ZMod 2)).symm
          (Finsupp.linearCombination (ZMod 2) (fun g : zmodCharGroup.{0} 2 1 ↦ g.down.toAdd)
            (Finsupp.single (ULift.up (Multiplicative.ofAdd (1 : ZMod 2))) (1 : ZMod 2)))) = 1
    rw [(TauCeti.Bialgebra.CounitAlgebra.algEquivSelf (ZMod 2)
      (MonoidAlgebra (ZMod 2) (zmodCharGroup.{0} 2 1)) (ZMod 2)).apply_symm_apply]
    simp [Finsupp.linearCombination_single]
  have h2 : TauCeti.Bialgebra.CounitAlgebra.algEquivSelf (ZMod 2)
      (finiteGroupCoordHopf G) (ZMod 2) ((0 : finiteGroupLie G) x₀) = 0 := by
    change TauCeti.Bialgebra.CounitAlgebra.algEquivSelf (ZMod 2)
      (finiteGroupCoordHopf G) (ZMod 2) 0 = 0
    exact map_zero _
  rw [h1, h2] at hv
  exact one_ne_zero hv

/-- Over `ZMod 2`, `(qpZp (ZMod 2) 2).level 1` and `(muPInfinity (ZMod 2) 2).level 1` are not
isomorphic as finite flat group schemes, and neither are `qpZp (ZMod 2) 2` and
`muPInfinity (ZMod 2) 2` as Barsotti–Tate groups. -/
theorem qpZp_muPInfinity_intTwo_witness :
    ¬ Nonempty ((qpZp (ZMod 2) 2).level 1 ≅ (muPInfinity (ZMod 2) 2).level 1) ∧
    ¬ Nonempty (qpZp (ZMod 2) 2 ≅ muPInfinity (ZMod 2) 2) := by
  have hlevel : ¬ Nonempty ((qpZp (ZMod 2) 2).level 1 ≅ (muPInfinity (ZMod 2) 2).level 1) := by
    rintro ⟨e⟩
    have hsub := subsingleton_finiteGroupLie_qpZp (ZMod 2) 2 1
    have hnt := muPInfinity_tangent_nontrivial_witness
    obtain ⟨d₁, d₂, hd⟩ := hnt
    let eqL := finiteGroupLieEquivOfIso e
    exact hd (eqL.symm.injective (Subsingleton.elim (eqL.symm d₁) (eqL.symm d₂)))
  refine ⟨hlevel, ?_⟩
  rintro ⟨eBT⟩
  exact hlevel ⟨Iso.mk (eBT.hom.levelMap 1) (eBT.inv.levelMap 1)
    (congrFun (congrArg BTHom.levelMap eBT.hom_inv_id) 1)
    (congrFun (congrArg BTHom.levelMap eBT.inv_hom_id) 1)⟩

end MessingCrystal
