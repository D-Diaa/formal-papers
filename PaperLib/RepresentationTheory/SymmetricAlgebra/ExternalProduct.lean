module

public import TauCeti.Algebra.MonoidAlgebra.CyclicTwo
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Prod
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Coinvariant.Character
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Reynolds
public import TauCeti.RepresentationTheory.Tensor.External

import PaperLib.RepresentationTheory.Tensor.ExternalKunneth
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# Equivariant Functoriality, Normal-Subgroup Towers, and External Künneth Decompositions

Functoriality of $\mathrm{Sym}_R(M)$ lifts intertwining maps and representation equivalences to
graded algebra morphisms preserving invariants, Hilbert ideals, and coinvariants. Normal subgroups
$N \trianglelefteq G$ induce $(\mathrm{Sym}_R(M)^N)^{G / N} \simeq \mathrm{Sym}_R(M)^G$ and iterated
Reynolds averaging; Cartesian products $\rho_1 \times \rho_2$ satisfy external Künneth formulas.

## Main declarations

* `Representation.IntertwiningMap.symmetricAlgebra`, `Representation.prodMap`,
  `Representation.IntertwiningMap.symmetricAlgebraHomogeneous`,
  `Representation.IntertwiningMap.symmetricAlgebraInvariantsAlgHom`: functoriality and products.
* `Representation.Equiv.symmetricAlgebra`, `Representation.Equiv.coinvariantAlgebra`,
  `Representation.Equiv.symmetricAlgebraHomogeneous`,
  `Representation.Equiv.symmetricAlgebraInvariantsAlgEquiv`,
  `Representation.Equiv.map_symmetricAlgebraHilbertIdeal`,
  `Representation.Equiv.coinvariantAlgebraHomogeneous`: equivariant symmetric/coinvariant lifts.
* `Representation.symmetricAlgebraQuotientMulSemiringAction`,
  `Representation.symmetricAlgebraInvariantsQuotientEquiv`,
  `Representation.symmetricAlgebraReynolds_eq_quotient_sum`: normal-subgroup tower and Reynolds.
* `Representation.symmetricAlgebraProdMapEquiv`, `Representation.coinvariantAlgebraProdMapAlgEquiv`,
  `Representation.coinvariantAlgebraProdMapEquiv`,
  `Representation.symmetricAlgebraInvariantsProdMapEquiv`,
  `Representation.bijective_aeval_symmetricAlgebraInvariants_prodMap`,
  `Representation.map_prodEquiv_symmetricAlgebraHilbertIdeal`: external Künneth decompositions.
* `Representation.finrank_invariants_prodMap_cyclicTwoSign_deg_two`,
  `Representation.finrank_invariants_prod_cyclicTwoSign_deg_two`,
  `Representation.finrank_invariants_prodMap_ne_prod_cyclicTwoSign`: separation witness ($2 \ne 3$).
-/

public section

open TensorProduct TauCeti.SymmetricAlgebra TauCeti.GradedAlgebra

namespace Representation

/-! ### Equivariant Symmetric-Algebra Functoriality and Cartesian Product Action -/

namespace IntertwiningMap
section CommSemiring
variable {R G M₁ M₂ M₃ : Type*} [CommSemiring R] [Monoid G]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid M₃] [Module R M₃]
  {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃}
/-- Lift of $f : \rho_1 \to \rho_2$ to $\mathrm{Sym}_R(\rho_1) \to \mathrm{Sym}_R(\rho_2)$. -/
noncomputable def symmetricAlgebra (f : IntertwiningMap ρ₁ ρ₂) :
    IntertwiningMap ρ₁.symmetricAlgebra ρ₂.symmetricAlgebra :=
  IntertwiningMap.mk (SymmetricAlgebra.map R f.toLinearMap).toLinearMap fun g ↦ LinearMap.ext <|
    (IsIntertwiningMap.mk (f.isIntertwining ρ₁ ρ₂)).symmetricAlgebraMap.isIntertwining g

/-- Underlying linear map of `Representation.IntertwiningMap.symmetricAlgebra`. -/
theorem symmetricAlgebra_def (f : IntertwiningMap ρ₁ ρ₂) :
    f.symmetricAlgebra.toLinearMap = (SymmetricAlgebra.map R f.toLinearMap).toLinearMap := by rfl

/-- Evaluating `f.symmetricAlgebra` applies `SymmetricAlgebra.map R f.toLinearMap`. -/
@[simp, grind =] theorem symmetricAlgebra_apply (f : IntertwiningMap ρ₁ ρ₂)
    (p : SymmetricAlgebra R M₁) :
    f.symmetricAlgebra p = SymmetricAlgebra.map R f.toLinearMap p := by rfl

/-- The symmetric-algebra lift of `IntertwiningMap.id ρ₁` is the identity intertwining map. -/
@[simp, grind =] theorem symmetricAlgebra_id :
    (IntertwiningMap.id ρ₁).symmetricAlgebra = IntertwiningMap.id ρ₁.symmetricAlgebra := by
  ext p; simp

/-- The symmetric-algebra lift respects composition of intertwining maps. -/
@[simp, grind =] theorem symmetricAlgebra_comp (g : IntertwiningMap ρ₂ ρ₃)
    (f : IntertwiningMap ρ₁ ρ₂) :
    (g.comp f).symmetricAlgebra = g.symmetricAlgebra.comp f.symmetricAlgebra := by
  ext p; simp [← SymmetricAlgebra.map_comp_map]

/-- An intertwining map $f : \rho_1 \to \rho_2$ restricts in degree $n$ to $\mathrm{Sym}_R^n(f) :
\mathrm{Sym}_R^n(\rho_1) \to \mathrm{Sym}_R^n(\rho_2)$. -/
noncomputable def symmetricAlgebraHomogeneous (f : IntertwiningMap ρ₁ ρ₂) (n : ℕ) :
    IntertwiningMap (ρ₁.symmetricAlgebraHomogeneous n) (ρ₂.symmetricAlgebraHomogeneous n) :=
  .mk (((SymmetricAlgebra.map R f.toLinearMap).toLinearMap.comp
    (homogeneousSubmodule R M₁ n).subtype).codRestrict (homogeneousSubmodule R M₂ n)
      fun p ↦ map_mem_homogeneousSubmodule f.toLinearMap p.2) fun g ↦ LinearMap.ext fun p ↦
    Subtype.ext <| by
      change SymmetricAlgebra.map R f.toLinearMap ((ρ₁.symmetricAlgebraHomogeneous n g p).1) =
        (ρ₂.symmetricAlgebraHomogeneous n g ⟨SymmetricAlgebra.map R f.toLinearMap p.1,
          map_mem_homogeneousSubmodule f.toLinearMap p.2⟩).1
      rw [Representation.coe_symmetricAlgebraHomogeneous_apply,
        Representation.coe_symmetricAlgebraHomogeneous_apply]
      exact IntertwiningMap.isIntertwining _ _ f.symmetricAlgebra g p.1

/-- Coercing `f.symmetricAlgebraHomogeneous n p` to `SymmetricAlgebra R M₂` applies
`SymmetricAlgebra.map R f.toLinearMap`. -/
@[simp, grind =] theorem coe_symmetricAlgebraHomogeneous_apply (f : IntertwiningMap ρ₁ ρ₂) (n : ℕ)
    (p : homogeneousSubmodule R M₁ n) : (f.symmetricAlgebraHomogeneous n p : SymmetricAlgebra R M₂)
      = SymmetricAlgebra.map R f.toLinearMap p.1 := by rfl

/-- Defining commutation between `f.symmetricAlgebraHomogeneous n` and
`SymmetricAlgebra.map R f.toLinearMap`. -/
theorem symmetricAlgebraHomogeneous_def (f : IntertwiningMap ρ₁ ρ₂) (n : ℕ) :
    (homogeneousSubmodule R M₂ n).subtype.comp (f.symmetricAlgebraHomogeneous n).toLinearMap =
      (SymmetricAlgebra.map R f.toLinearMap).toLinearMap.comp
        (homogeneousSubmodule R M₁ n).subtype := LinearMap.ext fun _ ↦ rfl

/-- The degree-`n` symmetric-algebra lift of `IntertwiningMap.id ρ₁` is the identity. -/
@[simp, grind =] theorem symmetricAlgebraHomogeneous_id (n : ℕ) :
    (IntertwiningMap.id ρ₁).symmetricAlgebraHomogeneous n =
      IntertwiningMap.id (ρ₁.symmetricAlgebraHomogeneous n) :=
  IntertwiningMap.ext <| LinearMap.ext fun _ ↦ Subtype.ext (by simp)

/-- The degree-`n` symmetric-algebra lift respects composition of intertwining maps. -/
@[simp, grind =] theorem symmetricAlgebraHomogeneous_comp (g : IntertwiningMap ρ₂ ρ₃)
    (f : IntertwiningMap ρ₁ ρ₂) (n : ℕ) : (g.comp f).symmetricAlgebraHomogeneous n =
      (g.symmetricAlgebraHomogeneous n).comp (f.symmetricAlgebraHomogeneous n) :=
  IntertwiningMap.ext <| LinearMap.ext fun _ ↦
    Subtype.ext (by simp [← SymmetricAlgebra.map_comp_map])

/-- $\mathrm{Sym}_R(f)$ maps $\mathrm{Sym}_R(M_1)^G$ into $\mathrm{Sym}_R(M_2)^G$. -/
theorem mapsTo_symmetricAlgebraInvariants (f : IntertwiningMap ρ₁ ρ₂) :
    Set.MapsTo (SymmetricAlgebra.map R f.toLinearMap)
      ρ₁.symmetricAlgebraInvariants ρ₂.symmetricAlgebraInvariants :=
  fun _ hp ↦ map_mem_symmetricAlgebraInvariants ⟨f.isIntertwining ρ₁ ρ₂⟩ hp

/-- Induced $R$-algebra map $\mathrm{Sym}_R(M_1)^G \to \mathrm{Sym}_R(M_2)^G$. -/
noncomputable def symmetricAlgebraInvariantsAlgHom (f : IntertwiningMap ρ₁ ρ₂) :
    ρ₁.symmetricAlgebraInvariants →ₐ[R] ρ₂.symmetricAlgebraInvariants :=
  ((SymmetricAlgebra.map R f.toLinearMap).comp ρ₁.symmetricAlgebraInvariants.val).codRestrict
    ρ₂.symmetricAlgebraInvariants fun p ↦ f.mapsTo_symmetricAlgebraInvariants p.2

/-- Defining commutation between `f.symmetricAlgebraInvariantsAlgHom` and
`SymmetricAlgebra.map R f.toLinearMap`. -/
theorem symmetricAlgebraInvariantsAlgHom_def (f : IntertwiningMap ρ₁ ρ₂) :
    ρ₂.symmetricAlgebraInvariants.val.comp f.symmetricAlgebraInvariantsAlgHom =
      (SymmetricAlgebra.map R f.toLinearMap).comp ρ₁.symmetricAlgebraInvariants.val := by rfl

/-- Underlying value of `f.symmetricAlgebraInvariantsAlgHom p` in `SymmetricAlgebra R M₂`. -/
@[simp, grind =] theorem coe_symmetricAlgebraInvariantsAlgHom_apply (f : IntertwiningMap ρ₁ ρ₂)
    (p : ρ₁.symmetricAlgebraInvariants) : (f.symmetricAlgebraInvariantsAlgHom p :
      SymmetricAlgebra R M₂) = SymmetricAlgebra.map R f.toLinearMap p.1 := by rfl

/-- The invariant-subalgebra lift of `IntertwiningMap.id ρ₁` is `AlgHom.id`. -/
@[simp, grind =] theorem symmetricAlgebraInvariantsAlgHom_id :
    (IntertwiningMap.id ρ₁).symmetricAlgebraInvariantsAlgHom =
      AlgHom.id R ρ₁.symmetricAlgebraInvariants := by ext p; simp

/-- The invariant-subalgebra lift respects composition of intertwining maps. -/
@[simp, grind =] theorem symmetricAlgebraInvariantsAlgHom_comp (g : IntertwiningMap ρ₂ ρ₃)
    (f : IntertwiningMap ρ₁ ρ₂) : (g.comp f).symmetricAlgebraInvariantsAlgHom =
      g.symmetricAlgebraInvariantsAlgHom.comp f.symmetricAlgebraInvariantsAlgHom := by
  ext p; simp [← SymmetricAlgebra.map_comp_map]
end CommSemiring
end IntertwiningMap

private lemma map_mem_irrelevant {R M₁ M₂ : Type*} [CommSemiring R] [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] (f : M₁ →ₗ[R] M₂) {p : SymmetricAlgebra R M₁}
    (hp : p ∈ HomogeneousIdeal.irrelevant (homogeneousSubmodule R M₁)) :
    SymmetricAlgebra.map R f p ∈ HomogeneousIdeal.irrelevant (homogeneousSubmodule R M₂) := by
  rw [mem_irrelevant_iff_algebraMapInv_eq_zero] at hp ⊢
  have h : (SymmetricAlgebra.algebraMapInv : SymmetricAlgebra R M₂ →ₐ[R] R).comp
      (SymmetricAlgebra.map R f) = SymmetricAlgebra.algebraMapInv :=
    SymmetricAlgebra.algHom_ext <| LinearMap.ext fun _ ↦ by simp [SymmetricAlgebra.algebraMapInv_ι]
  exact (AlgHom.congr_fun h p).trans hp

namespace Equiv
section CommSemiring
variable {R G M₁ M₂ : Type*} [CommSemiring R] [Monoid G]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
  {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂}
/-- Lift of $e : \rho_1 \simeq \rho_2$ to $\mathrm{Sym}_R(\rho_1) \simeq \mathrm{Sym}_R(\rho_2)$. -/
noncomputable def symmetricAlgebra (e : ρ₁.Equiv ρ₂) :
    ρ₁.symmetricAlgebra.Equiv ρ₂.symmetricAlgebra :=
  Equiv.mk (SymmetricAlgebra.mapEquiv R e.toLinearEquiv).toLinearEquiv fun g ↦
    LinearMap.ext fun p ↦ by
      simpa [SymmetricAlgebra.mapEquiv_apply, e.toLinearEquiv_toLinearMap] using
        IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap.symmetricAlgebra g p

/-- Underlying linear equivalence of `Representation.Equiv.symmetricAlgebra`. -/
theorem symmetricAlgebra_def (e : ρ₁.Equiv ρ₂) : e.symmetricAlgebra.toLinearEquiv =
    (SymmetricAlgebra.mapEquiv R e.toLinearEquiv).toLinearEquiv := by rfl

/-- Evaluating `e.symmetricAlgebra` applies `SymmetricAlgebra.map R e.toLinearMap`. -/
@[simp, grind =] theorem symmetricAlgebra_apply (e : ρ₁.Equiv ρ₂) (p : SymmetricAlgebra R M₁) :
    e.symmetricAlgebra p = SymmetricAlgebra.map R e.toLinearMap p :=
  SymmetricAlgebra.mapEquiv_apply R e.toLinearEquiv p

/-- Underlying intertwining map of `e.symmetricAlgebra` is
`e.toIntertwiningMap.symmetricAlgebra`. -/
@[simp, grind =] theorem toIntertwiningMap_symmetricAlgebra (e : ρ₁.Equiv ρ₂) :
    e.symmetricAlgebra.toIntertwiningMap = e.toIntertwiningMap.symmetricAlgebra := by ext p; simp

/-- Inverse of `e.symmetricAlgebra` equals `e.symm.symmetricAlgebra`. -/
@[simp, grind =] theorem symmetricAlgebra_symm (e : ρ₁.Equiv ρ₂) :
    e.symmetricAlgebra.symm = e.symm.symmetricAlgebra := by
  ext p; change (SymmetricAlgebra.mapEquiv R e.toLinearEquiv).symm p = _
  rw [SymmetricAlgebra.mapEquiv_symm]; rfl

/-- Degree-$n$ lift $\mathrm{Sym}_R^n(\rho_1) \simeq \mathrm{Sym}_R^n(\rho_2)$ of $e$. -/
noncomputable def symmetricAlgebraHomogeneous (e : ρ₁.Equiv ρ₂) (n : ℕ) :
    (ρ₁.symmetricAlgebraHomogeneous n).Equiv (ρ₂.symmetricAlgebraHomogeneous n) :=
  Equiv.mk (LinearEquiv.ofLinearMap (e.toIntertwiningMap.symmetricAlgebraHomogeneous n).toLinearMap
    (e.symm.toIntertwiningMap.symmetricAlgebraHomogeneous n).toLinearMap
    (LinearMap.ext fun q ↦ Subtype.ext <| by
      simpa using SymmetricAlgebra.map_leftInverse R e.apply_symm_apply q.1)
    (LinearMap.ext fun p ↦ Subtype.ext <| by
      simpa using SymmetricAlgebra.map_leftInverse R e.symm_apply_apply p.1))
    (e.toIntertwiningMap.symmetricAlgebraHomogeneous n).isIntertwining'

/-- Underlying intertwining map of `e.symmetricAlgebraHomogeneous n`. -/
theorem symmetricAlgebraHomogeneous_def (e : ρ₁.Equiv ρ₂) (n : ℕ) :
    (e.symmetricAlgebraHomogeneous n).toIntertwiningMap =
      e.toIntertwiningMap.symmetricAlgebraHomogeneous n := by rfl

/-- Coercing `e.symmetricAlgebraHomogeneous n p` to `SymmetricAlgebra R M₂` applies
`SymmetricAlgebra.map R e.toLinearMap`. -/
@[simp, grind =] theorem coe_symmetricAlgebraHomogeneous_apply (e : ρ₁.Equiv ρ₂) (n : ℕ)
    (p : homogeneousSubmodule R M₁ n) : (e.symmetricAlgebraHomogeneous n p : SymmetricAlgebra R M₂)
      = SymmetricAlgebra.map R e.toLinearMap p.1 := by rfl

/-- Inverse of `e.symmetricAlgebraHomogeneous n` equals `e.symm.symmetricAlgebraHomogeneous n`. -/
@[simp, grind =] theorem symmetricAlgebraHomogeneous_symm (e : ρ₁.Equiv ρ₂) (n : ℕ) :
    (e.symmetricAlgebraHomogeneous n).symm = e.symm.symmetricAlgebraHomogeneous n := by ext; rfl

/-- Invariant $R$-algebra isomorphism $\mathrm{Sym}_R(M_1)^G \simeq \mathrm{Sym}_R(M_2)^G$. -/
noncomputable def symmetricAlgebraInvariantsAlgEquiv (e : ρ₁.Equiv ρ₂) :
    ρ₁.symmetricAlgebraInvariants ≃ₐ[R] ρ₂.symmetricAlgebraInvariants :=
  AlgEquiv.ofAlgHom e.toIntertwiningMap.symmetricAlgebraInvariantsAlgHom
    e.symm.toIntertwiningMap.symmetricAlgebraInvariantsAlgHom
    (AlgHom.ext fun q ↦ Subtype.ext (SymmetricAlgebra.map_leftInverse R e.apply_symm_apply q.1))
    (AlgHom.ext fun p ↦ Subtype.ext (SymmetricAlgebra.map_leftInverse R e.symm_apply_apply p.1))

/-- Underlying `R`-algebra homomorphism of `e.symmetricAlgebraInvariantsAlgEquiv`. -/
theorem symmetricAlgebraInvariantsAlgEquiv_def (e : ρ₁.Equiv ρ₂) :
    e.symmetricAlgebraInvariantsAlgEquiv.toAlgHom =
      e.toIntertwiningMap.symmetricAlgebraInvariantsAlgHom := by rfl

/-- Underlying value of `e.symmetricAlgebraInvariantsAlgEquiv p` in `SymmetricAlgebra R M₂`. -/
@[simp, grind =] theorem symmetricAlgebraInvariantsAlgEquiv_apply (e : ρ₁.Equiv ρ₂)
    (p : ρ₁.symmetricAlgebraInvariants) : (e.symmetricAlgebraInvariantsAlgEquiv p :
      SymmetricAlgebra R M₂) = SymmetricAlgebra.map R e.toLinearMap p.1 := by rfl

/-- Underlying value of `e.symmetricAlgebraInvariantsAlgEquiv.symm q` in
`SymmetricAlgebra R M₁`. -/
@[simp, grind =] theorem symmetricAlgebraInvariantsAlgEquiv_symm_apply (e : ρ₁.Equiv ρ₂)
    (q : ρ₂.symmetricAlgebraInvariants) : (e.symmetricAlgebraInvariantsAlgEquiv.symm q :
      SymmetricAlgebra R M₁) = SymmetricAlgebra.map R e.symm.toLinearMap q.1 := by rfl

private lemma map_symmetricAlgebraHilbertIdeal_le (e : ρ₁.Equiv ρ₂) :
    ρ₁.symmetricAlgebraHilbertIdeal.map (SymmetricAlgebra.map R e.toLinearMap) ≤
      ρ₂.symmetricAlgebraHilbertIdeal := by
  rw [Ideal.map_le_iff_le_comap, ρ₁.symmetricAlgebraHilbertIdeal_le_iff]
  exact fun _ hp hp₀ ↦ ρ₂.mem_symmetricAlgebraHilbertIdeal_of_mem
    (e.toIntertwiningMap.mapsTo_symmetricAlgebraInvariants hp)
    (map_mem_irrelevant e.toLinearMap hp₀)

/-- A representation equivalence $e$ transports $I_G(\rho_1)$ onto $I_G(\rho_2)$. -/
theorem map_symmetricAlgebraHilbertIdeal (e : ρ₁.Equiv ρ₂) :
    ρ₁.symmetricAlgebraHilbertIdeal.map (SymmetricAlgebra.map R e.toLinearMap) =
      ρ₂.symmetricAlgebraHilbertIdeal := by
  refine le_antisymm (map_symmetricAlgebraHilbertIdeal_le e) fun q hq ↦ ?_
  have hmem := Ideal.mem_map_of_mem (SymmetricAlgebra.map R e.toLinearMap)
    (map_symmetricAlgebraHilbertIdeal_le e.symm (Ideal.mem_map_of_mem _ hq))
  rwa [SymmetricAlgebra.map_leftInverse R (f := e.symm.toLinearMap) (g := e.toLinearMap)
    e.apply_symm_apply q] at hmem
end CommSemiring

section CommRing
variable {R G M₁ M₂ : Type*} [CommRing R] [Monoid G]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
  {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂}
private noncomputable def coinvariantAlgebraAlgEquiv (e : ρ₁.Equiv ρ₂) :
    (SymmetricAlgebra R M₁ ⧸ ρ₁.symmetricAlgebraHilbertIdeal) ≃ₐ[R]
      (SymmetricAlgebra R M₂ ⧸ ρ₂.symmetricAlgebraHilbertIdeal) :=
  AlgEquiv.ofAlgHom
    (Ideal.quotientMapₐ ρ₂.symmetricAlgebraHilbertIdeal (SymmetricAlgebra.map R e.toLinearMap)
      (Ideal.map_le_iff_le_comap.mp e.map_symmetricAlgebraHilbertIdeal.le))
    (Ideal.quotientMapₐ ρ₁.symmetricAlgebraHilbertIdeal (SymmetricAlgebra.map R e.symm.toLinearMap)
      (Ideal.map_le_iff_le_comap.mp e.symm.map_symmetricAlgebraHilbertIdeal.le))
    (AlgHom.ext fun x ↦ by
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
      simpa using congrArg (Ideal.Quotient.mk _)
        (SymmetricAlgebra.map_leftInverse R (f := e.symm.toLinearMap) (g := e.toLinearMap)
          e.apply_symm_apply q))
    (AlgHom.ext fun x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      simpa using congrArg (Ideal.Quotient.mk _)
        (SymmetricAlgebra.map_leftInverse R (f := e.toLinearMap) (g := e.symm.toLinearMap)
          e.symm_apply_apply p))

/-- Coinvariant equivalence $\mathrm{Coinv}_R(\rho_1) \simeq \mathrm{Coinv}_R(\rho_2)$ from $e$. -/
noncomputable def coinvariantAlgebra (e : ρ₁.Equiv ρ₂) :
    ρ₁.coinvariantAlgebra.Equiv ρ₂.coinvariantAlgebra :=
  .mk (coinvariantAlgebraAlgEquiv e).toLinearEquiv fun g ↦ LinearMap.ext fun x ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    simpa [coinvariantAlgebraAlgEquiv] using congrArg (Ideal.Quotient.mk _)
      (IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap.symmetricAlgebra g p)

/-- Underlying linear map of `Representation.Equiv.coinvariantAlgebra`. -/
theorem coinvariantAlgebra_def (e : ρ₁.Equiv ρ₂) : e.coinvariantAlgebra.toLinearMap =
    (Ideal.quotientMapₐ ρ₂.symmetricAlgebraHilbertIdeal (SymmetricAlgebra.map R e.toLinearMap)
      (Ideal.map_le_iff_le_comap.mp e.map_symmetricAlgebraHilbertIdeal.le)).toLinearMap := by rfl

/-- Action of `e.coinvariantAlgebra` on a coinvariant quotient class. -/
@[simp, grind =] theorem coinvariantAlgebra_mk (e : ρ₁.Equiv ρ₂) (p : SymmetricAlgebra R M₁) :
    e.coinvariantAlgebra (Ideal.Quotient.mk ρ₁.symmetricAlgebraHilbertIdeal p) =
      Ideal.Quotient.mk ρ₂.symmetricAlgebraHilbertIdeal
        (SymmetricAlgebra.map R e.toLinearMap p) := by rfl

/-- Action of `e.coinvariantAlgebra.symm` on a coinvariant quotient class. -/
@[grind =] theorem coinvariantAlgebra_symm_mk (e : ρ₁.Equiv ρ₂) (q : SymmetricAlgebra R M₂) :
    e.coinvariantAlgebra.symm (Ideal.Quotient.mk ρ₂.symmetricAlgebraHilbertIdeal q) =
      Ideal.Quotient.mk ρ₁.symmetricAlgebraHilbertIdeal
        (SymmetricAlgebra.map R e.symm.toLinearMap q) := by rfl

/-- Inverse of `e.coinvariantAlgebra` equals `e.symm.coinvariantAlgebra`. -/
@[simp, grind =] theorem coinvariantAlgebra_symm (e : ρ₁.Equiv ρ₂) :
    e.coinvariantAlgebra.symm = e.symm.coinvariantAlgebra := by
  ext x; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl

private noncomputable def coinvariantPieceLinearMap {ρ₁ : Representation R G M₁}
    {ρ₂ : Representation R G M₂} (e : ρ₁.Equiv ρ₂) (n : ℕ) :
    quotientPiece (homogeneousSubmodule R M₁) ρ₁.symmetricAlgebraHilbertIdeal n →ₗ[R]
      quotientPiece (homogeneousSubmodule R M₂) ρ₂.symmetricAlgebraHilbertIdeal n :=
  (e.coinvariantAlgebra.toLinearMap.comp
    (quotientPiece (homogeneousSubmodule R M₁) ρ₁.symmetricAlgebraHilbertIdeal n).subtype
    ).codRestrict _ fun x ↦ by
      obtain ⟨p, hp, hpx⟩ := (mem_quotientPiece_iff _ _).mp x.2
      change e.coinvariantAlgebra x.1 ∈ _
      rw [← hpx, coinvariantAlgebra_mk]
      exact mk_mem_quotientPiece _ _ (map_mem_homogeneousSubmodule _ hp)

/-- Degree-$n$ coinvariant equivalence induced by $e : \rho_1 \simeq \rho_2$. -/
noncomputable def coinvariantAlgebraHomogeneous (e : ρ₁.Equiv ρ₂) (n : ℕ) :
    (ρ₁.coinvariantAlgebraHomogeneous n).Equiv (ρ₂.coinvariantAlgebraHomogeneous n) :=
  .mk (LinearEquiv.ofLinearMap (coinvariantPieceLinearMap e n)
    (coinvariantPieceLinearMap e.symm n)
    (LinearMap.ext fun y ↦ Subtype.ext <| by
      change e.coinvariantAlgebra (e.symm.coinvariantAlgebra y.1) = y.1
      rw [← e.coinvariantAlgebra_symm]; exact e.coinvariantAlgebra.apply_symm_apply y.1)
    (LinearMap.ext fun x ↦ Subtype.ext <| by
      change e.symm.coinvariantAlgebra (e.coinvariantAlgebra x.1) = x.1
      rw [← e.coinvariantAlgebra_symm]; exact e.coinvariantAlgebra.symm_apply_apply x.1))
    fun g ↦ LinearMap.ext fun x ↦ Subtype.ext <| by
      change e.coinvariantAlgebra (ρ₁.coinvariantAlgebraHomogeneous n g x).1 =
        (ρ₂.coinvariantAlgebraHomogeneous n g (coinvariantPieceLinearMap e n x)).1
      rw [Representation.coe_coinvariantAlgebraHomogeneous_apply,
        Representation.coe_coinvariantAlgebraHomogeneous_apply]
      exact IntertwiningMap.isIntertwining _ _ e.coinvariantAlgebra.toIntertwiningMap g x.1

/-- Coercing `e.coinvariantAlgebraHomogeneous n x` to the coinvariant algebra equals
`e.coinvariantAlgebra x.1`. -/
@[simp, grind =] theorem coe_coinvariantAlgebraHomogeneous_apply (e : ρ₁.Equiv ρ₂) (n : ℕ)
    (x : quotientPiece (homogeneousSubmodule R M₁) ρ₁.symmetricAlgebraHilbertIdeal n) :
    (e.coinvariantAlgebraHomogeneous n x :
      SymmetricAlgebra R M₂ ⧸ ρ₂.symmetricAlgebraHilbertIdeal) = e.coinvariantAlgebra x.1 := by rfl

/-- Defining commutation between `e.coinvariantAlgebraHomogeneous n` and
`e.coinvariantAlgebra`. -/
theorem coinvariantAlgebraHomogeneous_def (e : ρ₁.Equiv ρ₂) (n : ℕ) :
    (quotientPiece (homogeneousSubmodule R M₂) ρ₂.symmetricAlgebraHilbertIdeal n).subtype.comp
        (e.coinvariantAlgebraHomogeneous n).toLinearMap =
      e.coinvariantAlgebra.toLinearMap.comp
        (quotientPiece (homogeneousSubmodule R M₁) ρ₁.symmetricAlgebraHilbertIdeal n).subtype := by
  ext x; rfl

/-- Action of `e.coinvariantAlgebraHomogeneous n` on the quotient class of a homogeneous
element. -/
@[simp, grind =] theorem coinvariantAlgebraHomogeneous_mk (e : ρ₁.Equiv ρ₂) {n : ℕ}
    {p : SymmetricAlgebra R M₁} (hp : p ∈ homogeneousSubmodule R M₁ n) :
    e.coinvariantAlgebraHomogeneous n
      ⟨Ideal.Quotient.mk ρ₁.symmetricAlgebraHilbertIdeal p, mk_mem_quotientPiece _ _ hp⟩ =
      ⟨Ideal.Quotient.mk ρ₂.symmetricAlgebraHilbertIdeal (SymmetricAlgebra.map R e.toLinearMap p),
        mk_mem_quotientPiece _ _ (map_mem_homogeneousSubmodule e.toLinearMap hp)⟩ := by
  apply Subtype.ext; simp

/-- Inverse of `e.coinvariantAlgebraHomogeneous n` equals
`e.symm.coinvariantAlgebraHomogeneous n`. -/
@[simp, grind =] theorem coinvariantAlgebraHomogeneous_symm (e : ρ₁.Equiv ρ₂) (n : ℕ) :
    (e.coinvariantAlgebraHomogeneous n).symm = e.symm.coinvariantAlgebraHomogeneous n := by
  ext; rfl
end CommRing
end Equiv

section ProdMap
variable {R G₁ G₂ M₁ M₂ : Type*} [Semiring R] [Monoid G₁] [Monoid G₂]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
/-- The **Cartesian product representation** $\rho_1 \times \rho_2$ of $G_1 \times G_2$ on
$M_1 \times M_2$, acting coordinatewise by $(\rho_1(g_1)(m_1), \rho_2(g_2)(m_2))$. -/
noncomputable def prodMap (ρ₁ : Representation R G₁ M₁) (ρ₂ : Representation R G₂ M₂) :
    Representation R (G₁ × G₂) (M₁ × M₂) where
  toFun g := (ρ₁ g.1).prodMap (ρ₂ g.2)
  map_one' := by simp
  map_mul' _ _ := by simp [LinearMap.prodMap_mul]

/-- Defining linear operator `(ρ₁ g.1).prodMap (ρ₂ g.2)` of `Representation.prodMap`. -/
theorem prodMap_def (ρ₁ : Representation R G₁ M₁) (ρ₂ : Representation R G₂ M₂) (g : G₁ × G₂) :
    ρ₁.prodMap ρ₂ g = (ρ₁ g.1).prodMap (ρ₂ g.2) := by rfl

/-- Coordinatewise evaluation of `Representation.prodMap` on `M₁ × M₂`. -/
@[simp, grind =] theorem prodMap_apply (ρ₁ : Representation R G₁ M₁) (ρ₂ : Representation R G₂ M₂)
    (g : G₁ × G₂) (x : M₁ × M₂) : ρ₁.prodMap ρ₂ g x = (ρ₁ g.1 x.1, ρ₂ g.2 x.2) := by rfl

/-- Restricting $\rho_1 \times \rho_2$ along $\Delta_G : G \to G \times G$ recovers `prod`. -/
@[simp, grind =] theorem prodMap_comp_diag {G : Type*} [Monoid G]
    (ρ₁ : Representation R G M₁) (ρ₂ : Representation R G M₂) :
    (ρ₁.prodMap ρ₂).comp ((MonoidHom.id G).prod (MonoidHom.id G)) = ρ₁.prod ρ₂ := by rfl
end ProdMap

/-! ### Normal-Subgroup Invariant Tower and Iterated Reynolds Factorization -/

section NormalTower
section CommSemiring
variable {R G M : Type*} [CommSemiring R] [Group G] [AddCommMonoid M] [Module R M]
  (ρ : Representation R G M) (N : Subgroup G)
/-- On $p \in \mathrm{Sym}_R(M)^N$, $\mathrm{Sym}_R(\rho(g))(p)$ depends only on $gN \in G / N$. -/
theorem symmetricAlgebra_eq_of_quotientGroup_mk_eq {g₁ g₂ : G}
    (hg : (g₁ : G ⧸ N) = (g₂ : G ⧸ N)) {p : SymmetricAlgebra R M}
    (hp : p ∈ symmetricAlgebraInvariants (ρ.comp N.subtype)) :
    ρ.symmetricAlgebra g₁ p = ρ.symmetricAlgebra g₂ p := by
  have hfix : ρ.symmetricAlgebra (g₁⁻¹ * g₂) p = p := by
    simpa [symmetricAlgebra_comp_apply] using (mem_symmetricAlgebraInvariants _ p).mp hp
      ⟨g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.mp (Quotient.exact' hg)⟩
  rw [← mul_inv_cancel_left g₁ g₂, ρ.symmetricAlgebra.map_mul, mul_apply_eq_comp, hfix]
variable [N.Normal]
/-- For $N \trianglelefteq G$, every $g \in G$ maps $\mathrm{Sym}_R(M)^N$ into itself. -/
theorem symmetricAlgebra_mem_invariants_comp_subtype (g : G) {p : SymmetricAlgebra R M}
    (hp : p ∈ symmetricAlgebraInvariants (ρ.comp N.subtype)) :
    ρ.symmetricAlgebra g p ∈ symmetricAlgebraInvariants (ρ.comp N.subtype) := by
  rw [mem_symmetricAlgebraInvariants] at hp ⊢; intro n
  rw [symmetricAlgebra_comp_apply, Subgroup.coe_subtype]
  have hfix : ρ.symmetricAlgebra (g⁻¹ * (n : G) * g) p = p := by
    simpa [symmetricAlgebra_comp_apply] using hp
      ⟨g⁻¹ * (n : G) * g, Subgroup.Normal.conj_mem' ‹N.Normal› n.1 n.2 g⟩
  have hgroup : (n : G) * g = g * (g⁻¹ * (n : G) * g) := by group
  rw [← mul_apply_eq_comp, ← ρ.symmetricAlgebra.map_mul, hgroup, ρ.symmetricAlgebra.map_mul,
    mul_apply_eq_comp, hfix]

/-- Residual action of $G / N$ by semiring endomorphisms on $\mathrm{Sym}_R(M)^N$. -/
noncomputable abbrev symmetricAlgebraQuotientMulSemiringAction :
    MulSemiringAction (G ⧸ N) (symmetricAlgebraInvariants (ρ.comp N.subtype)) where
  smul q p := Quotient.liftOn' q
    (fun g ↦ ⟨ρ.symmetricAlgebra g p.1, ρ.symmetricAlgebra_mem_invariants_comp_subtype N g p.2⟩)
    (fun _ _ h ↦ Subtype.ext <|
      ρ.symmetricAlgebra_eq_of_quotientGroup_mk_eq N (Quotient.sound' h) p.2)
  one_smul p := Subtype.ext <| by change ρ.symmetricAlgebra 1 p.1 = p.1; simp
  mul_smul q₁ q₂ p := by
    induction q₁ using QuotientGroup.induction_on with | _ g₁ =>
    induction q₂ using QuotientGroup.induction_on with | _ g₂ =>
    rw [← QuotientGroup.mk_mul]; exact Subtype.ext <| by
      change ρ.symmetricAlgebra (g₁ * g₂) p.1 = ρ.symmetricAlgebra g₁ (ρ.symmetricAlgebra g₂ p.1)
      rw [ρ.symmetricAlgebra.map_mul, mul_apply_eq_comp]
  smul_zero q := QuotientGroup.induction_on q fun g ↦ Subtype.ext (map_zero (ρ.symmetricAlgebra g))
  smul_add q p₁ p₂ := QuotientGroup.induction_on q fun g ↦
    Subtype.ext (map_add (ρ.symmetricAlgebra g) p₁.1 p₂.1)
  smul_one q := QuotientGroup.induction_on q fun g ↦
    Subtype.ext ((ρ.symmetricAlgebra_apply g 1).trans (map_one _))
  smul_mul q p₁ p₂ := QuotientGroup.induction_on q fun g ↦ Subtype.ext <|
    (ρ.symmetricAlgebra_apply g (p₁.1 * p₂.1)).trans ((map_mul _ p₁.1 p₂.1).trans <|
      congrArg₂ (· * ·) (ρ.symmetricAlgebra_apply g p₁.1).symm
        (ρ.symmetricAlgebra_apply g p₂.1).symm)

/-- On $g \in G$, the residual action of $gN \in G / N$ agrees with $\mathrm{Sym}_R(\rho(g))$. -/
theorem coe_symmetricAlgebraQuotientMulSemiringAction_smul_mk (g : G)
    (p : symmetricAlgebraInvariants (ρ.comp N.subtype)) :
    let _ := symmetricAlgebraQuotientMulSemiringAction ρ N
    ((((g : G ⧸ N) • p : symmetricAlgebraInvariants (ρ.comp N.subtype)) :
      SymmetricAlgebra R M)) = ρ.symmetricAlgebra g p.1 := by rfl

/-- Scalar multiplication by $R$ commutes with the residual action of $G / N$. -/
theorem smulCommClass_symmetricAlgebraQuotientMulSemiringAction :
    let _ := symmetricAlgebraQuotientMulSemiringAction ρ N
    SMulCommClass (G ⧸ N) R (symmetricAlgebraInvariants (ρ.comp N.subtype)) :=
  let _ := symmetricAlgebraQuotientMulSemiringAction ρ N
  ⟨fun q r p ↦ QuotientGroup.induction_on q fun g ↦
    Subtype.ext (map_smul (ρ.symmetricAlgebra g) r p.1)⟩

/-- **Normal-subgroup invariant tower.** For $N \trianglelefteq G$, the fixed subalgebra of $G / N$
on $\mathrm{Sym}_R(M)^N$ is canonically isomorphic as an $R$-algebra to $\mathrm{Sym}_R(M)^G$. -/
noncomputable def symmetricAlgebraInvariantsQuotientEquiv :
    let _ := symmetricAlgebraQuotientMulSemiringAction ρ N
    let _ := smulCommClass_symmetricAlgebraQuotientMulSemiringAction ρ N
    FixedPoints.subalgebra R (symmetricAlgebraInvariants (ρ.comp N.subtype)) (G ⧸ N) ≃ₐ[R]
      ρ.symmetricAlgebraInvariants :=
  let _ := symmetricAlgebraQuotientMulSemiringAction ρ N
  let _ := smulCommClass_symmetricAlgebraQuotientMulSemiringAction ρ N
  AlgEquiv.ofAlgHom
    { toFun := fun x ↦ ⟨x.1.1, (ρ.mem_symmetricAlgebraInvariants _).mpr fun g ↦
        congrArg Subtype.val (x.2 (g : G ⧸ N))⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    { toFun := fun y ↦ ⟨⟨y.1, (mem_symmetricAlgebraInvariants _ _).mpr fun n ↦ by
          rw [symmetricAlgebra_comp_apply]
          exact (ρ.mem_symmetricAlgebraInvariants y.1).mp y.2 n.1⟩,
        fun q ↦ QuotientGroup.induction_on q fun g ↦
          Subtype.ext ((ρ.mem_symmetricAlgebraInvariants y.1).mp y.2 g)⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    rfl rfl

/-- Coercing `symmetricAlgebraInvariantsQuotientEquiv ρ N x` to `SymmetricAlgebra R M` forgets the
subtype wrappers. -/
@[simp, grind =] theorem symmetricAlgebraInvariantsQuotientEquiv_apply :
    let _ := symmetricAlgebraQuotientMulSemiringAction ρ N
    let _ := smulCommClass_symmetricAlgebraQuotientMulSemiringAction ρ N
    ∀ x : FixedPoints.subalgebra R (symmetricAlgebraInvariants (ρ.comp N.subtype)) (G ⧸ N),
      (symmetricAlgebraInvariantsQuotientEquiv ρ N x : SymmetricAlgebra R M) = x.1.1 := by
  intro _ _ _; rfl

/-- Defining compatibility of `Representation.symmetricAlgebraInvariantsQuotientEquiv` with
subalgebra inclusions. -/
theorem symmetricAlgebraInvariantsQuotientEquiv_def :
    let _ := symmetricAlgebraQuotientMulSemiringAction ρ N
    let _ := smulCommClass_symmetricAlgebraQuotientMulSemiringAction ρ N
    ρ.symmetricAlgebraInvariants.val.comp (symmetricAlgebraInvariantsQuotientEquiv ρ N).toAlgHom =
      (symmetricAlgebraInvariants (ρ.comp N.subtype)).val.comp
        (FixedPoints.subalgebra R (symmetricAlgebraInvariants (ρ.comp N.subtype)) (G ⧸ N)).val := by
  intro _ _; rfl

/-- Coercing `(symmetricAlgebraInvariantsQuotientEquiv ρ N).symm y` to `SymmetricAlgebra R M`
recovers `y.1`. -/
@[simp, grind =] theorem symmetricAlgebraInvariantsQuotientEquiv_symm_apply :
    let _ := symmetricAlgebraQuotientMulSemiringAction ρ N
    let _ := smulCommClass_symmetricAlgebraQuotientMulSemiringAction ρ N
    ∀ y : ρ.symmetricAlgebraInvariants,
      ((((symmetricAlgebraInvariantsQuotientEquiv ρ N).symm y :
        FixedPoints.subalgebra R (symmetricAlgebraInvariants (ρ.comp N.subtype)) (G ⧸ N)) :
        symmetricAlgebraInvariants (ρ.comp N.subtype)) : SymmetricAlgebra R M) = y.1 := by
  intro _ _ _; rfl
end CommSemiring

section InvertibleCard
variable {R G : Type*} [Semiring R] [Group G]

/-- By Lagrange's theorem $|G| = |G / N| \cdot |N|$, invertibility of $|N|$ and $|G / N|$ in $R$
gives an explicit `Invertible` structure on $|G|$ in $R$. -/
@[instance_reducible] noncomputable def invertibleCardOfSubgroupQuotient (N : Subgroup G)
    [Fintype G] [Fintype N] [Fintype (G ⧸ N)]
    [Invertible (Fintype.card N : R)] [Invertible (Fintype.card (G ⧸ N) : R)] :
    Invertible (Fintype.card G : R) :=
  Invertible.copy (invertibleMul (Fintype.card (G ⧸ N) : R) (Fintype.card N : R))
    (Fintype.card G : R) (by
      rw [(Fintype.card_congr (Subgroup.groupEquivQuotientProdSubgroup (s := N))).trans
        (Fintype.card_prod (G ⧸ N) N), Nat.cast_mul])
end InvertibleCard

section Reynolds
variable {R G M : Type*} [CommRing R] [Group G] [AddCommMonoid M] [Module R M]
/-- **Iterated Reynolds factorization.** When $G$ is finite with $N \trianglelefteq G$ and $|N|$,
$|G / N|$ are invertible in $R$, $\mathcal{R}_G(p)$ equals the normalized $G / N$-orbit sum of
$\mathcal{R}_N(p)$. -/
theorem symmetricAlgebraReynolds_eq_quotient_sum (ρ : Representation R G M) (N : Subgroup G)
    [N.Normal] [Fintype G] [Fintype N] [Fintype (G ⧸ N)]
    [Invertible (Fintype.card N : R)] [Invertible (Fintype.card (G ⧸ N) : R)]
    (p : SymmetricAlgebra R M) :
    let _ := invertibleCardOfSubgroupQuotient (R := R) N
    let _ := symmetricAlgebraQuotientMulSemiringAction ρ N
    (ρ.symmetricAlgebraReynolds p : SymmetricAlgebra R M) = ⅟(Fintype.card (G ⧸ N) : R) •
      ∑ q : G ⧸ N, ((q • (symmetricAlgebraReynolds (ρ.comp N.subtype) p) :
        symmetricAlgebraInvariants (ρ.comp N.subtype)) : SymmetricAlgebra R M) := by
  classical
  intro _ _; let _ := invertibleCardOfSubgroupQuotient (R := R) N
  let _ := symmetricAlgebraQuotientMulSemiringAction ρ N
  have hinv : (⅟(Fintype.card G : R)) = ⅟(Fintype.card (G ⧸ N) : R) * ⅟(Fintype.card N : R) := by
    apply invOf_eq_right_inv
    rw [(Fintype.card_congr (Subgroup.groupEquivQuotientProdSubgroup (s := N))).trans
      (Fintype.card_prod (G ⧸ N) N), Nat.cast_mul, mul_comm (Fintype.card (G ⧸ N) : R), mul_assoc,
      ← mul_assoc (Fintype.card (G ⧸ N) : R), mul_invOf_self, one_mul, mul_invOf_self]
  rw [ρ.coe_symmetricAlgebraReynolds_eq_sum p, hinv, mul_smul]; congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : G ↦ (g : G ⧸ N))
    (fun _ _ ↦ Finset.mem_univ _), Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ QuotientGroup.induction_on q fun t ↦ ?_
  rw [coe_symmetricAlgebraQuotientMulSemiringAction_smul_mk,
    Representation.coe_symmetricAlgebraReynolds_eq_sum (ρ.comp N.subtype) p, map_smul, map_sum]
  congr 1
  refine Finset.sum_bij (fun g hg ↦ ⟨t⁻¹ * g, QuotientGroup.eq.mp (Finset.mem_filter.mp hg).2.symm⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ mul_left_cancel (congrArg Subtype.val h))
    (fun n _ ↦ ⟨t * n.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, QuotientGroup.eq.mpr (by simp)⟩,
      Subtype.ext (inv_mul_cancel_left t n.1)⟩) fun _ _ ↦ ?_
  rw [symmetricAlgebra_comp_apply, Subgroup.coe_subtype, ← mul_apply_eq_comp,
    ← ρ.symmetricAlgebra.map_mul, mul_inv_cancel_left]
end Reynolds
end NormalTower

/-! ### External Künneth Decompositions for Symmetric Algebras, Invariants, and Coinvariants -/
section ExternalKunneth
section CommSemiring
variable {R G₁ G₂ M₁ M₂ : Type*} [CommSemiring R] [Monoid G₁] [Monoid G₂]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
  (ρ₁ : Representation R G₁ M₁) (ρ₂ : Representation R G₂ M₂)
/-- Over any commutative semiring $R$, `SymmetricAlgebra.prodEquiv R M₁ M₂` lifts to a
$(G_1 \times G_2)$-equivariant equivalence $\mathrm{Sym}_R(\rho_1 \times \rho_2) \xrightarrow{\sim}
\mathrm{Sym}_R(\rho_1) \boxtimes \mathrm{Sym}_R(\rho_2)$. -/
noncomputable def symmetricAlgebraProdMapEquiv :
    (ρ₁.prodMap ρ₂).symmetricAlgebra.Equiv
      (ρ₁.symmetricAlgebra.externalTensor ρ₂.symmetricAlgebra) :=
  Equiv.mk (SymmetricAlgebra.prodEquiv R M₁ M₂).toLinearEquiv fun g ↦ LinearMap.ext fun p ↦ by
    have hmap : TensorProduct.map (ρ₁.symmetricAlgebra g.1) (ρ₂.symmetricAlgebra g.2) =
        (Algebra.TensorProduct.map (SymmetricAlgebra.map R (ρ₁ g.1))
          (SymmetricAlgebra.map R (ρ₂ g.2))).toLinearMap := TensorProduct.ext' fun _ _ ↦ by simp
    simp only [LinearMap.comp_apply, symmetricAlgebra_apply, prodMap_def, externalTensor_apply,
      hmap, AlgHom.toLinearMap_apply]
    exact SymmetricAlgebra.prodEquiv_map_prodMap (ρ₁ g.1) (ρ₂ g.2) p

/-- Underlying linear equivalence of `Representation.symmetricAlgebraProdMapEquiv`. -/
theorem symmetricAlgebraProdMapEquiv_def : (symmetricAlgebraProdMapEquiv ρ₁ ρ₂).toLinearEquiv =
    (SymmetricAlgebra.prodEquiv R M₁ M₂).toLinearEquiv := by rfl

/-- Evaluating `symmetricAlgebraProdMapEquiv ρ₁ ρ₂` applies
`SymmetricAlgebra.prodEquiv R M₁ M₂`. -/
@[simp, grind =] theorem symmetricAlgebraProdMapEquiv_apply (p : SymmetricAlgebra R (M₁ × M₂)) :
    symmetricAlgebraProdMapEquiv ρ₁ ρ₂ p = SymmetricAlgebra.prodEquiv R M₁ M₂ p := by rfl

/-- Evaluating `(symmetricAlgebraProdMapEquiv ρ₁ ρ₂).symm` applies
`(SymmetricAlgebra.prodEquiv R M₁ M₂).symm`. -/
@[simp, grind =] theorem symmetricAlgebraProdMapEquiv_symm_apply
    (x : SymmetricAlgebra R M₁ ⊗[R] SymmetricAlgebra R M₂) :
    (symmetricAlgebraProdMapEquiv ρ₁ ρ₂).symm x = (SymmetricAlgebra.prodEquiv R M₁ M₂).symm x := by
  rfl

private lemma map_inl_mem_prodMap_symmetricAlgebraInvariants {p₁ : SymmetricAlgebra R M₁}
    (hp₁ : p₁ ∈ ρ₁.symmetricAlgebraInvariants) :
    SymmetricAlgebra.map R (LinearMap.inl R M₁ M₂) p₁ ∈
      (ρ₁.prodMap ρ₂).symmetricAlgebraInvariants :=
  map_mem_symmetricAlgebraInvariants (ρ := ρ₁.comp (MonoidHom.fst G₁ G₂))
    ⟨fun g v ↦ Prod.ext (by simp) (by simp)⟩
    ((mem_symmetricAlgebraInvariants _ _).mpr fun g ↦ by
      simpa [symmetricAlgebra_comp_apply] using (ρ₁.mem_symmetricAlgebraInvariants p₁).mp hp₁ g.1)

private lemma map_inr_mem_prodMap_symmetricAlgebraInvariants {p₂ : SymmetricAlgebra R M₂}
    (hp₂ : p₂ ∈ ρ₂.symmetricAlgebraInvariants) :
    SymmetricAlgebra.map R (LinearMap.inr R M₁ M₂) p₂ ∈
      (ρ₁.prodMap ρ₂).symmetricAlgebraInvariants :=
  map_mem_symmetricAlgebraInvariants (ρ := ρ₂.comp (MonoidHom.snd G₁ G₂))
    ⟨fun g v ↦ Prod.ext (by simp) (by simp)⟩
    ((mem_symmetricAlgebraInvariants _ _).mpr fun g ↦ by
      simpa [symmetricAlgebra_comp_apply] using (ρ₂.mem_symmetricAlgebraInvariants p₂).mp hp₂ g.2)
end CommSemiring

section Field
variable {K G₁ G₂ M₁ M₂ : Type*} [Field K] [Monoid G₁] [Monoid G₂]
  [AddCommMonoid M₁] [Module K M₁] [AddCommMonoid M₂] [Module K M₂]
  (ρ₁ : Representation K G₁ M₁) (ρ₂ : Representation K G₂ M₂)
private noncomputable def symmetricAlgebraInvariantsProdMapHom :
    ρ₁.symmetricAlgebraInvariants ⊗[K] ρ₂.symmetricAlgebraInvariants →ₐ[K]
      (ρ₁.prodMap ρ₂).symmetricAlgebraInvariants :=
  (((SymmetricAlgebra.prodEquiv K M₁ M₂).symm.toAlgHom.comp
    (Algebra.TensorProduct.map ρ₁.symmetricAlgebraInvariants.val
      ρ₂.symmetricAlgebraInvariants.val)).codRestrict
    (ρ₁.prodMap ρ₂).symmetricAlgebraInvariants) fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
        change (SymmetricAlgebra.prodEquiv K M₁ M₂).symm (a.1 ⊗ₜ[K] b.1) ∈ _
        rw [SymmetricAlgebra.prodEquiv_symm_tmul]
        exact mul_mem (map_inl_mem_prodMap_symmetricAlgebraInvariants ρ₁ ρ₂ a.2)
          (map_inr_mem_prodMap_symmetricAlgebraInvariants ρ₁ ρ₂ b.2)
      | add _ _ hx hy => rw [map_add]; exact add_mem hx hy

private lemma toSubmodule_symmetricAlgebraInvariants_eq_iInf_fixedSubmodule
    {G M : Type*} [Monoid G] [AddCommMonoid M] [Module K M] (ρ : Representation K G M) :
    Subalgebra.toSubmodule ρ.symmetricAlgebraInvariants =
      ⨅ g : G, (ρ.symmetricAlgebra g).fixedSubmodule := by
  ext p; simp [Submodule.mem_iInf, LinearMap.mem_fixedSubmodule_iff]

private theorem bijective_symmetricAlgebraInvariantsProdMapHom :
    Function.Bijective (symmetricAlgebraInvariantsProdMapHom ρ₁ ρ₂) := by
  have hmapEq : (Algebra.TensorProduct.map ρ₁.symmetricAlgebraInvariants.val
      ρ₂.symmetricAlgebraInvariants.val).toLinearMap =
      TensorProduct.mapIncl ρ₁.symmetricAlgebraInvariants.toSubmodule
        ρ₂.symmetricAlgebraInvariants.toSubmodule := TensorProduct.ext' fun _ _ ↦ rfl
  refine ⟨fun x y hxy ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
  · have hmap := (SymmetricAlgebra.prodEquiv K M₁ M₂).symm.injective (congrArg Subtype.val hxy)
    change (Algebra.TensorProduct.map _ _).toLinearMap x =
      (Algebra.TensorProduct.map _ _).toLinearMap y at hmap
    exact Module.Flat.tensorProduct_mapIncl_injective_of_left _ _ (hmapEq ▸ hmap)
  · have hfix : SymmetricAlgebra.prodEquiv K M₁ M₂ p ∈ ⨅ g : G₁ × G₂,
        ((ρ₁.symmetricAlgebra.externalTensor ρ₂.symmetricAlgebra) g).fixedSubmodule := by
      rw [Submodule.mem_iInf]; intro g; rw [LinearMap.mem_fixedSubmodule_iff]
      have hpg := ((ρ₁.prodMap ρ₂).mem_symmetricAlgebraInvariants p).mp hp g
      have hint := IntertwiningMap.isIntertwining _ _
        (symmetricAlgebraProdMapEquiv ρ₁ ρ₂).toIntertwiningMap g p
      rw [hpg] at hint; simpa using hint.symm
    let e₁ : ↥(⨅ g₁ : G₁, (ρ₁.symmetricAlgebra g₁).fixedSubmodule) ≃ₗ[K]
        ρ₁.symmetricAlgebraInvariants :=
      LinearEquiv.ofEq _ _ (toSubmodule_symmetricAlgebraInvariants_eq_iInf_fixedSubmodule ρ₁).symm
    let e₂ : ↥(⨅ g₂ : G₂, (ρ₂.symmetricAlgebra g₂).fixedSubmodule) ≃ₗ[K]
        ρ₂.symmetricAlgebraInvariants :=
      LinearEquiv.ofEq _ _ (toSubmodule_symmetricAlgebraInvariants_eq_iInf_fixedSubmodule ρ₂).symm
    let z₀ := (externalTensorFixedSubmoduleEquiv ρ₁.symmetricAlgebra ρ₂.symmetricAlgebra).symm
      ⟨SymmetricAlgebra.prodEquiv K M₁ M₂ p, hfix⟩
    have hcongr (t : ↥(⨅ g₁ : G₁, (ρ₁.symmetricAlgebra g₁).fixedSubmodule) ⊗[K]
        ↥(⨅ g₂ : G₂, (ρ₂.symmetricAlgebra g₂).fixedSubmodule)) :
        Algebra.TensorProduct.map ρ₁.symmetricAlgebraInvariants.val
          ρ₂.symmetricAlgebraInvariants.val (_root_.TensorProduct.congr e₁ e₂ t) =
        TensorProduct.mapIncl _ _ t := by
      induction t using TensorProduct.inductionOn with
      | tmul _ _ => rfl
      | add _ _ hu hv => rw [map_add, map_add, map_add, hu, hv]
    refine ⟨_root_.TensorProduct.congr e₁ e₂ z₀, Subtype.ext ?_⟩
    change (SymmetricAlgebra.prodEquiv K M₁ M₂).symm
      (Algebra.TensorProduct.map _ _ (_root_.TensorProduct.congr e₁ e₂ z₀)) = p
    rw [hcongr z₀, ← externalTensorFixedSubmoduleEquiv_def, congrArg Subtype.val
      ((externalTensorFixedSubmoduleEquiv ρ₁.symmetricAlgebra ρ₂.symmetricAlgebra).apply_symm_apply
        _), AlgEquiv.symm_apply_apply]

/-- **External Künneth decomposition for invariant subalgebras** over any field $K$ (without
finiteness assumptions): $\mathrm{Sym}_K(M_1)^{G_1} \otimes_K \mathrm{Sym}_K(M_2)^{G_2}
\xrightarrow{\sim} \mathrm{Sym}_K(M_1 \times M_2)^{G_1 \times G_2}$. -/
noncomputable def symmetricAlgebraInvariantsProdMapEquiv :
    ρ₁.symmetricAlgebraInvariants ⊗[K] ρ₂.symmetricAlgebraInvariants ≃ₐ[K]
      (ρ₁.prodMap ρ₂).symmetricAlgebraInvariants :=
  AlgEquiv.ofBijective (symmetricAlgebraInvariantsProdMapHom ρ₁ ρ₂)
    (bijective_symmetricAlgebraInvariantsProdMapHom ρ₁ ρ₂)

/-- Underlying value of `symmetricAlgebraInvariantsProdMapEquiv ρ₁ ρ₂ z` in
`SymmetricAlgebra K (M₁ × M₂)`. -/
theorem symmetricAlgebraInvariantsProdMapEquiv_def
    (z : ρ₁.symmetricAlgebraInvariants ⊗[K] ρ₂.symmetricAlgebraInvariants) :
    (symmetricAlgebraInvariantsProdMapEquiv ρ₁ ρ₂ z : SymmetricAlgebra K (M₁ × M₂)) =
      (SymmetricAlgebra.prodEquiv K M₁ M₂).symm (Algebra.TensorProduct.map
        ρ₁.symmetricAlgebraInvariants.val ρ₂.symmetricAlgebraInvariants.val z) := by rfl

/-- Action of `symmetricAlgebraInvariantsProdMapEquiv ρ₁ ρ₂` on a pure tensor `a ⊗ₜ[K] b`. -/
@[simp, grind =] theorem symmetricAlgebraInvariantsProdMapEquiv_apply_tmul
    (a : ρ₁.symmetricAlgebraInvariants) (b : ρ₂.symmetricAlgebraInvariants) :
    (symmetricAlgebraInvariantsProdMapEquiv ρ₁ ρ₂ (a ⊗ₜ[K] b) : SymmetricAlgebra K (M₁ × M₂)) =
      SymmetricAlgebra.map K (LinearMap.inl K M₁ M₂) a.1 *
        SymmetricAlgebra.map K (LinearMap.inr K M₁ M₂) b.1 :=
  SymmetricAlgebra.prodEquiv_symm_tmul a.1 b.1

/-- Image of `(symmetricAlgebraInvariantsProdMapEquiv ρ₁ ρ₂).symm p` under inclusion into the
tensor product. -/
@[simp, grind =] theorem symmetricAlgebraInvariantsProdMapEquiv_symm_apply
    (p : (ρ₁.prodMap ρ₂).symmetricAlgebraInvariants) :
    Algebra.TensorProduct.map ρ₁.symmetricAlgebraInvariants.val ρ₂.symmetricAlgebraInvariants.val
      ((symmetricAlgebraInvariantsProdMapEquiv ρ₁ ρ₂).symm p) =
      SymmetricAlgebra.prodEquiv K M₁ M₂ p.1 := by
  apply (SymmetricAlgebra.prodEquiv K M₁ M₂).symm.injective; rw [AlgEquiv.symm_apply_apply]
  exact congrArg Subtype.val ((symmetricAlgebraInvariantsProdMapEquiv ρ₁ ρ₂).apply_symm_apply p)

/-- **Basic invariants of a Cartesian product representation** over any field $K$: polynomial
generators on $I_1$ and $I_2$ concatenate along $\mathrm{inl}, \mathrm{inr}$ on $I_1 \sqcup I_2$. -/
theorem bijective_aeval_symmetricAlgebraInvariants_prodMap {ι₁ ι₂ : Type*}
    {u : ι₁ → ρ₁.symmetricAlgebraInvariants} {v : ι₂ → ρ₂.symmetricAlgebraInvariants}
    (hu : Function.Bijective (MvPolynomial.aeval (R := K) u))
    (hv : Function.Bijective (MvPolynomial.aeval (R := K) v))
    {F : ι₁ ⊕ ι₂ → (ρ₁.prodMap ρ₂).symmetricAlgebraInvariants}
    (hF₁ : ∀ i, (F (.inl i) : SymmetricAlgebra K (M₁ × M₂)) =
      SymmetricAlgebra.map K (LinearMap.inl K M₁ M₂) (u i).1)
    (hF₂ : ∀ j, (F (.inr j) : SymmetricAlgebra K (M₁ × M₂)) =
      SymmetricAlgebra.map K (LinearMap.inr K M₁ M₂) (v j).1) :
    Function.Bijective (MvPolynomial.aeval (R := K) F) := by
  let e : MvPolynomial (ι₁ ⊕ ι₂) K ≃ₐ[K] (ρ₁.prodMap ρ₂).symmetricAlgebraInvariants :=
    (MvPolynomial.tensorEquivSum K ι₁ ι₂ K).symm.trans <|
      (Algebra.TensorProduct.congr (AlgEquiv.ofBijective _ hu)
        (AlgEquiv.ofBijective _ hv)).trans (symmetricAlgebraInvariantsProdMapEquiv ρ₁ ρ₂)
  have he : MvPolynomial.aeval (R := K) F = e.toAlgHom := MvPolynomial.algHom_ext fun s ↦
    Subtype.ext <| by
      rcases s with i | j
      · have hX : (MvPolynomial.tensorEquivSum K ι₁ ι₂ K).symm (.X (.inl i)) = .X i ⊗ₜ 1 := by
          rw [AlgEquiv.symm_apply_eq, MvPolynomial.tensorEquivSum_X_tmul_one]
        simp [e, hX, hF₁]
      · have hX : (MvPolynomial.tensorEquivSum K ι₁ ι₂ K).symm (.X (.inr j)) = 1 ⊗ₜ .X j := by
          rw [AlgEquiv.symm_apply_eq, MvPolynomial.tensorEquivSum_one_tmul_X]
        simp [e, hX, hF₂]
  exact he ▸ e.bijective

/-- Over any field $K$, `SymmetricAlgebra.prodEquiv K M₁ M₂` maps
$I_{G_1 \times G_2}(\rho_1 \times \rho_2)$ onto $I_{G_1}(\rho_1) \otimes_K \mathrm{Sym}_K(M_2) +
\mathrm{Sym}_K(M_1) \otimes_K I_{G_2}(\rho_2)$. -/
theorem map_prodEquiv_symmetricAlgebraHilbertIdeal :
    (ρ₁.prodMap ρ₂).symmetricAlgebraHilbertIdeal.map
        (SymmetricAlgebra.prodEquiv K M₁ M₂ :
          SymmetricAlgebra K (M₁ × M₂) →+* SymmetricAlgebra K M₁ ⊗[K] SymmetricAlgebra K M₂) =
      ρ₁.symmetricAlgebraHilbertIdeal.map
          (Algebra.TensorProduct.includeLeft :
            SymmetricAlgebra K M₁ →ₐ[K] SymmetricAlgebra K M₁ ⊗[K] SymmetricAlgebra K M₂) ⊔
        ρ₂.symmetricAlgebraHilbertIdeal.map
          (Algebra.TensorProduct.includeRight :
            SymmetricAlgebra K M₂ →ₐ[K] SymmetricAlgebra K M₁ ⊗[K] SymmetricAlgebra K M₂) := by
  set J : Ideal (SymmetricAlgebra K M₁ ⊗[K] SymmetricAlgebra K M₂) :=
    ρ₁.symmetricAlgebraHilbertIdeal.map
        (Algebra.TensorProduct.includeLeft :
          SymmetricAlgebra K M₁ →ₐ[K] SymmetricAlgebra K M₁ ⊗[K] SymmetricAlgebra K M₂) ⊔
      ρ₂.symmetricAlgebraHilbertIdeal.map
        (Algebra.TensorProduct.includeRight :
          SymmetricAlgebra K M₂ →ₐ[K] SymmetricAlgebra K M₁ ⊗[K] SymmetricAlgebra K M₂)
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [Ideal.map_le_iff_le_comap, (ρ₁.prodMap ρ₂).symmetricAlgebraHilbertIdeal_le_iff]
    intro p hp hp₀; rw [Ideal.mem_comap]
    let aug := Algebra.TensorProduct.productMap
      (SymmetricAlgebra.algebraMapInv : SymmetricAlgebra K M₁ →ₐ[K] K)
      (SymmetricAlgebra.algebraMapInv : SymmetricAlgebra K M₂ →ₐ[K] K)
    have hsub (z : ρ₁.symmetricAlgebraInvariants ⊗[K] ρ₂.symmetricAlgebraInvariants) :
        let w := Algebra.TensorProduct.map ρ₁.symmetricAlgebraInvariants.val
          ρ₂.symmetricAlgebraInvariants.val z
        w - algebraMap K (SymmetricAlgebra K M₁ ⊗[K] SymmetricAlgebra K M₂) (aug w) ∈ J := by
      induction z using TensorProduct.inductionOn with
      | add _ _ hx hy =>
        simp only [map_add] at hx hy ⊢; rw [add_sub_add_comm]; exact J.add_mem hx hy
      | tmul a b =>
        let c₁ := SymmetricAlgebra.algebraMapInv a.1; let c₂ := SymmetricAlgebra.algebraMapInv b.1
        have halg : algebraMap K (SymmetricAlgebra K M₁ ⊗[K] SymmetricAlgebra K M₂) (c₁ * c₂) =
            algebraMap K _ c₁ ⊗ₜ[K] algebraMap K _ c₂ := by
          rw [Algebra.TensorProduct.algebraMap_apply, mul_comm c₁ c₂, map_mul, ← Algebra.smul_def,
            smul_tmul, Algebra.smul_def, mul_one]
        have hdecomp : a.1 ⊗ₜ[K] b.1 -
            algebraMap K (SymmetricAlgebra K M₁ ⊗[K] SymmetricAlgebra K M₂) (c₁ * c₂) =
            (a.1 - algebraMap K _ c₁) ⊗ₜ[K] (1 : SymmetricAlgebra K M₂) * (1 ⊗ₜ[K] b.1) +
            (algebraMap K _ c₁ ⊗ₜ[K] (1 : SymmetricAlgebra K M₂)) *
              (1 ⊗ₜ[K] (b.1 - algebraMap K _ c₂)) := by
          rw [halg, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            mul_one, one_mul, mul_one, one_mul, sub_tmul, tmul_sub]; abel
        have haug : aug (Algebra.TensorProduct.map ρ₁.symmetricAlgebraInvariants.val
            ρ₂.symmetricAlgebraInvariants.val (a ⊗ₜ[K] b)) = c₁ * c₂ := by simp [aug, c₁, c₂]
        change a.1 ⊗ₜ[K] b.1 - algebraMap K (SymmetricAlgebra K M₁ ⊗[K] SymmetricAlgebra K M₂)
          (aug (Algebra.TensorProduct.map _ _ (a ⊗ₜ[K] b))) ∈ J
        rw [haug, hdecomp]
        exact J.add_mem
          (J.mul_mem_right _ (Ideal.mem_sup_left <| Ideal.mem_map_of_mem _ <|
            ρ₁.sub_algebraMap_algebraMapInv_mem_symmetricAlgebraHilbertIdeal a.2))
          (J.mul_mem_left _ (Ideal.mem_sup_right <| Ideal.mem_map_of_mem _ <|
            ρ₂.sub_algebraMap_algebraMapInv_mem_symmetricAlgebraHilbertIdeal b.2))
    have hthis := hsub ((symmetricAlgebraInvariantsProdMapEquiv ρ₁ ρ₂).symm ⟨p, hp⟩)
    dsimp only at hthis; rw [symmetricAlgebraInvariantsProdMapEquiv_symm_apply] at hthis
    have haug_comp : aug.comp (SymmetricAlgebra.prodEquiv K M₁ M₂).toAlgHom =
        SymmetricAlgebra.algebraMapInv :=
      SymmetricAlgebra.algHom_ext <| LinearMap.ext fun _ ↦ by
        simp [aug, SymmetricAlgebra.algebraMapInv_ι]
    have haug0 : aug (SymmetricAlgebra.prodEquiv K M₁ M₂ p) = 0 :=
      (AlgHom.congr_fun haug_comp p).trans (mem_irrelevant_iff_algebraMapInv_eq_zero.mp hp₀)
    rw [haug0, map_zero, sub_zero] at hthis; exact hthis
  · rw [Ideal.map_le_iff_le_comap, ρ₁.symmetricAlgebraHilbertIdeal_le_iff]
    intro p₁ hp₁ hp₁₀; rw [Ideal.mem_comap, Algebra.TensorProduct.includeLeft_apply]
    have hinl : SymmetricAlgebra.prodEquiv K M₁ M₂
        (SymmetricAlgebra.map K (LinearMap.inl K M₁ M₂) p₁) = p₁ ⊗ₜ[K] 1 :=
      (SymmetricAlgebra.prodEquiv K M₁ M₂).symm.injective <| by
        rw [AlgEquiv.symm_apply_apply, SymmetricAlgebra.prodEquiv_symm_tmul, map_one, mul_one]
    rw [← hinl]
    exact Ideal.mem_map_of_mem
      (SymmetricAlgebra.prodEquiv K M₁ M₂ :
        SymmetricAlgebra K (M₁ × M₂) →+* SymmetricAlgebra K M₁ ⊗[K] SymmetricAlgebra K M₂)
      ((ρ₁.prodMap ρ₂).mem_symmetricAlgebraHilbertIdeal_of_mem
        (map_inl_mem_prodMap_symmetricAlgebraInvariants ρ₁ ρ₂ hp₁)
        (map_mem_irrelevant (LinearMap.inl K M₁ M₂) hp₁₀))
  · rw [Ideal.map_le_iff_le_comap, ρ₂.symmetricAlgebraHilbertIdeal_le_iff]
    intro p₂ hp₂ hp₂₀; rw [Ideal.mem_comap, Algebra.TensorProduct.includeRight_apply]
    have hinr : SymmetricAlgebra.prodEquiv K M₁ M₂
        (SymmetricAlgebra.map K (LinearMap.inr K M₁ M₂) p₂) = 1 ⊗ₜ[K] p₂ :=
      (SymmetricAlgebra.prodEquiv K M₁ M₂).symm.injective <| by
        rw [AlgEquiv.symm_apply_apply, SymmetricAlgebra.prodEquiv_symm_tmul, map_one, one_mul]
    rw [← hinr]
    exact Ideal.mem_map_of_mem
      (SymmetricAlgebra.prodEquiv K M₁ M₂ :
        SymmetricAlgebra K (M₁ × M₂) →+* SymmetricAlgebra K M₁ ⊗[K] SymmetricAlgebra K M₂)
      ((ρ₁.prodMap ρ₂).mem_symmetricAlgebraHilbertIdeal_of_mem
        (map_inr_mem_prodMap_symmetricAlgebraInvariants ρ₁ ρ₂ hp₂)
        (map_mem_irrelevant (LinearMap.inr K M₁ M₂) hp₂₀))

/-- **External Künneth $K$-algebra isomorphism for coinvariant algebras**:
$\mathrm{Coinv}_K(\rho_1 \times \rho_2) \xrightarrow{\sim}
\mathrm{Coinv}_K(\rho_1) \otimes_K \mathrm{Coinv}_K(\rho_2)$. -/
noncomputable def coinvariantAlgebraProdMapAlgEquiv :
    (SymmetricAlgebra K (M₁ × M₂) ⧸ (ρ₁.prodMap ρ₂).symmetricAlgebraHilbertIdeal) ≃ₐ[K]
      (SymmetricAlgebra K M₁ ⧸ ρ₁.symmetricAlgebraHilbertIdeal) ⊗[K]
        (SymmetricAlgebra K M₂ ⧸ ρ₂.symmetricAlgebraHilbertIdeal) :=
  (Ideal.quotientEquivAlg (ρ₁.prodMap ρ₂).symmetricAlgebraHilbertIdeal _
    (SymmetricAlgebra.prodEquiv K M₁ M₂)
    (map_prodEquiv_symmetricAlgebraHilbertIdeal ρ₁ ρ₂).symm).trans
    (Algebra.TensorProduct.quotientTensorQuotientEquiv (A := K)
      ρ₁.symmetricAlgebraHilbertIdeal ρ₂.symmetricAlgebraHilbertIdeal).symm

/-- Action of `coinvariantAlgebraProdMapAlgEquiv ρ₁ ρ₂` on a coinvariant quotient class. -/
theorem coinvariantAlgebraProdMapAlgEquiv_def (p : SymmetricAlgebra K (M₁ × M₂)) :
    coinvariantAlgebraProdMapAlgEquiv ρ₁ ρ₂
        (Ideal.Quotient.mk (ρ₁.prodMap ρ₂).symmetricAlgebraHilbertIdeal p) =
      Algebra.TensorProduct.map
        (Ideal.Quotient.mkₐ K ρ₁.symmetricAlgebraHilbertIdeal)
        (Ideal.Quotient.mkₐ K ρ₂.symmetricAlgebraHilbertIdeal)
        (SymmetricAlgebra.prodEquiv K M₁ M₂ p) := by
  change (Algebra.TensorProduct.quotientTensorQuotientEquiv (A := K)
      ρ₁.symmetricAlgebraHilbertIdeal ρ₂.symmetricAlgebraHilbertIdeal).symm
      ((Ideal.Quotient.mkₐ K _) (SymmetricAlgebra.prodEquiv K M₁ M₂ p)) = _
  set z := SymmetricAlgebra.prodEquiv K M₁ M₂ p
  induction z using TensorProduct.inductionOn with
  | tmul u v =>
    change (Algebra.TensorProduct.quotientTensorQuotientEquiv (A := K)
        ρ₁.symmetricAlgebraHilbertIdeal ρ₂.symmetricAlgebraHilbertIdeal).symm
        (Ideal.Quotient.mk _ (u ⊗ₜ[K] v)) = _
    simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- Action of `(coinvariantAlgebraProdMapAlgEquiv ρ₁ ρ₂).symm` on a pure tensor of quotient
classes. -/
@[simp, grind =] theorem coinvariantAlgebraProdMapAlgEquiv_symm_tmul_mk
    (p₁ : SymmetricAlgebra K M₁) (p₂ : SymmetricAlgebra K M₂) :
    (coinvariantAlgebraProdMapAlgEquiv ρ₁ ρ₂).symm
        (Ideal.Quotient.mk ρ₁.symmetricAlgebraHilbertIdeal p₁ ⊗ₜ[K]
          Ideal.Quotient.mk ρ₂.symmetricAlgebraHilbertIdeal p₂) =
      Ideal.Quotient.mk (ρ₁.prodMap ρ₂).symmetricAlgebraHilbertIdeal
        (SymmetricAlgebra.map K (LinearMap.inl K M₁ M₂) p₁ *
          SymmetricAlgebra.map K (LinearMap.inr K M₁ M₂) p₂) := by
  simp [coinvariantAlgebraProdMapAlgEquiv, Ideal.quotientEquivAlg_symm, Ideal.quotientEquivAlg_mk]

/-- **External Künneth decomposition for coinvariant representations** over any field $K$ (without
finiteness assumptions): $\mathrm{Coinv}_K(\rho_1 \times \rho_2) \xrightarrow{\sim}
\mathrm{Coinv}_K(\rho_1) \boxtimes \mathrm{Coinv}_K(\rho_2)$. -/
noncomputable def coinvariantAlgebraProdMapEquiv :
    (ρ₁.prodMap ρ₂).coinvariantAlgebra.Equiv
      (ρ₁.coinvariantAlgebra.externalTensor ρ₂.coinvariantAlgebra) :=
  Equiv.mk (coinvariantAlgebraProdMapAlgEquiv ρ₁ ρ₂).toLinearEquiv fun g ↦ LinearMap.ext fun x ↦ by
    obtain ⟨z, rfl⟩ := (coinvariantAlgebraProdMapAlgEquiv ρ₁ ρ₂).symm.surjective x
    change coinvariantAlgebraProdMapAlgEquiv ρ₁ ρ₂ (((ρ₁.prodMap ρ₂).coinvariantAlgebra g)
        ((coinvariantAlgebraProdMapAlgEquiv ρ₁ ρ₂).symm z)) =
      (ρ₁.coinvariantAlgebra.externalTensor ρ₂.coinvariantAlgebra g)
        (coinvariantAlgebraProdMapAlgEquiv ρ₁ ρ₂ ((coinvariantAlgebraProdMapAlgEquiv ρ₁ ρ₂).symm z))
    rw [AlgEquiv.apply_symm_apply]
    apply (coinvariantAlgebraProdMapAlgEquiv ρ₁ ρ₂).symm.injective; rw [AlgEquiv.symm_apply_apply]
    induction z using TensorProduct.inductionOn with
    | add _ _ hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
    | tmul q₁ q₂ =>
      obtain ⟨p₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
      obtain ⟨p₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
      rw [coinvariantAlgebraProdMapAlgEquiv_symm_tmul_mk, coinvariantAlgebra_mk,
        externalTensor_apply_tmul, coinvariantAlgebra_mk, coinvariantAlgebra_mk,
        coinvariantAlgebraProdMapAlgEquiv_symm_tmul_mk]
      congr 1; rw [← SymmetricAlgebra.prodEquiv_symm_tmul, ← SymmetricAlgebra.prodEquiv_symm_tmul]
      apply (SymmetricAlgebra.prodEquiv K M₁ M₂).injective
      rw [AlgEquiv.apply_symm_apply, symmetricAlgebra_apply, prodMap_def,
        SymmetricAlgebra.prodEquiv_map_prodMap, AlgEquiv.apply_symm_apply]; simp

/-- Underlying linear equivalence of `Representation.coinvariantAlgebraProdMapEquiv`. -/
theorem coinvariantAlgebraProdMapEquiv_def : (coinvariantAlgebraProdMapEquiv ρ₁ ρ₂).toLinearEquiv =
    (coinvariantAlgebraProdMapAlgEquiv ρ₁ ρ₂).toLinearEquiv := by rfl

/-- Action of `(coinvariantAlgebraProdMapEquiv ρ₁ ρ₂).symm` on a pure tensor of quotient
classes. -/
@[simp, grind =] theorem coinvariantAlgebraProdMapEquiv_symm_tmul_mk
    (p₁ : SymmetricAlgebra K M₁) (p₂ : SymmetricAlgebra K M₂) :
    (coinvariantAlgebraProdMapEquiv ρ₁ ρ₂).symm
        (Ideal.Quotient.mk ρ₁.symmetricAlgebraHilbertIdeal p₁ ⊗ₜ[K]
          Ideal.Quotient.mk ρ₂.symmetricAlgebraHilbertIdeal p₂) =
      Ideal.Quotient.mk (ρ₁.prodMap ρ₂).symmetricAlgebraHilbertIdeal
        (SymmetricAlgebra.map K (LinearMap.inl K M₁ M₂) p₁ *
          SymmetricAlgebra.map K (LinearMap.inr K M₁ M₂) p₂) :=
  coinvariantAlgebraProdMapAlgEquiv_symm_tmul_mk ρ₁ ρ₂ p₁ p₂

/-- Action of `coinvariantAlgebraProdMapAlgEquiv ρ₁ ρ₂` on the class of a degree-one generator. -/
@[simp, grind =] theorem coinvariantAlgebraProdMapAlgEquiv_mk_ι (x : M₁ × M₂) :
    coinvariantAlgebraProdMapAlgEquiv ρ₁ ρ₂
        (Ideal.Quotient.mk (ρ₁.prodMap ρ₂).symmetricAlgebraHilbertIdeal
          (SymmetricAlgebra.ι K (M₁ × M₂) x)) =
      Ideal.Quotient.mk ρ₁.symmetricAlgebraHilbertIdeal (SymmetricAlgebra.ι K M₁ x.1) ⊗ₜ[K] 1 +
        1 ⊗ₜ[K] Ideal.Quotient.mk ρ₂.symmetricAlgebraHilbertIdeal
          (SymmetricAlgebra.ι K M₂ x.2) := by
  apply (coinvariantAlgebraProdMapAlgEquiv ρ₁ ρ₂).symm.injective
  rw [AlgEquiv.symm_apply_apply, map_add]
  have h₁ : (1 : SymmetricAlgebra K M₂ ⧸ ρ₂.symmetricAlgebraHilbertIdeal) =
      Ideal.Quotient.mk ρ₂.symmetricAlgebraHilbertIdeal 1 := rfl
  have h₂ : (1 : SymmetricAlgebra K M₁ ⧸ ρ₁.symmetricAlgebraHilbertIdeal) =
      Ideal.Quotient.mk ρ₁.symmetricAlgebraHilbertIdeal 1 := rfl
  rw [h₁, h₂, coinvariantAlgebraProdMapAlgEquiv_symm_tmul_mk,
    coinvariantAlgebraProdMapAlgEquiv_symm_tmul_mk, map_one, map_one, mul_one, one_mul,
    ← map_add (Ideal.Quotient.mk _)]
  congr 1; have hx : x = (x.1, 0) + (0, x.2) := Prod.ext (add_zero x.1).symm (zero_add x.2).symm
  conv_lhs => rw [hx, map_add]
  simp

/-- Action of `coinvariantAlgebraProdMapEquiv ρ₁ ρ₂` on the class of a degree-one generator. -/
@[simp, grind =] theorem coinvariantAlgebraProdMapEquiv_mk_ι (x : M₁ × M₂) :
    coinvariantAlgebraProdMapEquiv ρ₁ ρ₂
        (Ideal.Quotient.mk (ρ₁.prodMap ρ₂).symmetricAlgebraHilbertIdeal
          (SymmetricAlgebra.ι K (M₁ × M₂) x)) =
      Ideal.Quotient.mk ρ₁.symmetricAlgebraHilbertIdeal (SymmetricAlgebra.ι K M₁ x.1) ⊗ₜ[K] 1 +
        1 ⊗ₜ[K] Ideal.Quotient.mk ρ₂.symmetricAlgebraHilbertIdeal
          (SymmetricAlgebra.ι K M₂ x.2) :=
  coinvariantAlgebraProdMapAlgEquiv_mk_ι ρ₁ ρ₂ x
end Field

/-! ### Non-Vacuity and Separation Witness over $\mathbb{Q}$ -/
section SeparationWitness
private abbrev zmodTwoNegRat : Representation ℚ (Multiplicative (ZMod 2)) ℚ :=
  ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ)

/-- Under `(ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ)).prod ...` on $\mathbb{Q}^2$,
the degree-$2$ invariant subspace has dimension $3$. -/
theorem finrank_invariants_prod_cyclicTwoSign_deg_two :
    Module.finrank ℚ ↥(Subalgebra.toSubmodule
      ((ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ)).prod
        (ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ))).symmetricAlgebraInvariants ⊓
        homogeneousSubmodule ℚ (ℚ × ℚ) 2) = 3 := by
  have hle : homogeneousSubmodule ℚ (ℚ × ℚ) 2 ≤
      Subalgebra.toSubmodule (zmodTwoNegRat.prod zmodTwoNegRat).symmetricAlgebraInvariants := by
    intro p hp; rw [Subalgebra.mem_toSubmodule, mem_symmetricAlgebraInvariants]; intro g
    rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl
    · exact LinearMap.congr_fun (map_one (zmodTwoNegRat.prod zmodTwoNegRat).symmetricAlgebra) p
    · rw [symmetricAlgebra_apply]
      have hact (m : ℚ × ℚ) :
          SymmetricAlgebra.map ℚ ((zmodTwoNegRat.prod zmodTwoNegRat) (Multiplicative.ofAdd 1))
            (SymmetricAlgebra.ι ℚ (ℚ × ℚ) m) = (-1 : SymmetricAlgebra ℚ (ℚ × ℚ)) *
            AlgHom.id ℚ (SymmetricAlgebra ℚ (ℚ × ℚ)) (SymmetricAlgebra.ι ℚ (ℚ × ℚ) m) := by
        have hm : (zmodTwoNegRat.prod zmodTwoNegRat) (Multiplicative.ofAdd 1) m = -m := by
          ext <;> simp [zmodTwoNegRat]
        simp [hm]
      simpa using AlgHom.apply_eq_pow_mul_of_forall_ι_eq
        (AlgHom.id ℚ (SymmetricAlgebra ℚ (ℚ × ℚ))) _ (-1) hact hp
  rw [inf_of_le_right hle, TauCeti.SymmetricAlgebra.finrank_homogeneousSubmodule,
    Module.finrank_prod, Module.finrank_self, Nat.multichoose_eq]; decide

/-- Under `(ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ)).prodMap ...` on
$\mathbb{Q} \times \mathbb{Q}$, the degree-$2$ invariant subspace has dimension $2$. -/
theorem finrank_invariants_prodMap_cyclicTwoSign_deg_two :
    Module.finrank ℚ ↥(Subalgebra.toSubmodule
      ((ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ)).prodMap
        (ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ))).symmetricAlgebraInvariants ⊓
        homogeneousSubmodule ℚ (ℚ × ℚ) 2) = 2 := by
  let S := Subalgebra.toSubmodule
    (zmodTwoNegRat.prodMap zmodTwoNegRat).symmetricAlgebraInvariants ⊓
    homogeneousSubmodule ℚ (ℚ × ℚ) 2
  let X := SymmetricAlgebra.ι ℚ (ℚ × ℚ) (1, 0); let Y := SymmetricAlgebra.ι ℚ (ℚ × ℚ) (0, 1)
  have hXX_H : X * X ∈ homogeneousSubmodule ℚ (ℚ × ℚ) 2 :=
    SetLike.mul_mem_graded (ι_mem_homogeneousSubmodule _ _ _) (ι_mem_homogeneousSubmodule _ _ _)
  have hYY_H : Y * Y ∈ homogeneousSubmodule ℚ (ℚ × ℚ) 2 :=
    SetLike.mul_mem_graded (ι_mem_homogeneousSubmodule _ _ _) (ι_mem_homogeneousSubmodule _ _ _)
  have hXY_H : X * Y ∈ homogeneousSubmodule ℚ (ℚ × ℚ) 2 :=
    SetLike.mul_mem_graded (ι_mem_homogeneousSubmodule _ _ _) (ι_mem_homogeneousSubmodule _ _ _)
  have hnegX : SymmetricAlgebra.ι ℚ (ℚ × ℚ) (-1, 0) = -X := by
    simpa [X] using map_neg (SymmetricAlgebra.ι ℚ (ℚ × ℚ)) ((1, 0) : ℚ × ℚ)
  have hnegY : SymmetricAlgebra.ι ℚ (ℚ × ℚ) (0, -1) = -Y := by
    simpa [Y] using map_neg (SymmetricAlgebra.ι ℚ (ℚ × ℚ)) ((0, 1) : ℚ × ℚ)
  have hXX_inv : X * X ∈ (zmodTwoNegRat.prodMap zmodTwoNegRat).symmetricAlgebraInvariants := by
    rw [mem_symmetricAlgebraInvariants]; rintro ⟨g₁, g₂⟩; rw [symmetricAlgebra_apply, map_mul]
    rcases g₁.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
      simp [X, zmodTwoNegRat, hnegX]
  have hYY_inv : Y * Y ∈ (zmodTwoNegRat.prodMap zmodTwoNegRat).symmetricAlgebraInvariants := by
    rw [mem_symmetricAlgebraInvariants]; rintro ⟨g₁, g₂⟩; rw [symmetricAlgebra_apply, map_mul]
    rcases g₂.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
      simp [Y, zmodTwoNegRat, hnegY]
  let bM := (Module.Basis.singleton Unit ℚ).prod (Module.Basis.singleton Unit ℚ)
  have hspanH : Submodule.span ℚ {X * X, X * Y, Y * Y} = homogeneousSubmodule ℚ (ℚ × ℚ) 2 := by
    refine le_antisymm (Submodule.span_le.mpr fun p hp ↦ ?_) ?_
    · rcases hp with rfl | rfl | rfl <;> assumption
    · rw [← Submodule.range_subtype (homogeneousSubmodule ℚ (ℚ × ℚ) 2),
        ← Submodule.map_top (homogeneousSubmodule ℚ (ℚ × ℚ) 2).subtype,
        ← (bM.symmetricAlgebraHomogeneous 2).span_eq, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      rw [Submodule.coe_subtype, bM.coe_symmetricAlgebraHomogeneous_apply]
      obtain ⟨l, hl⟩ := Quotient.exists_rep s.1
      have hms : (s : Multiset (Unit ⊕ Unit)) = ↑l := hl.symm
      rcases List.length_eq_two.mp (by simpa [hms] using (Sym.card_coe (s := s))) with ⟨i, j, rfl⟩
      rw [hms]; rcases i with ⟨⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨⟩ <;>
        simpa [X, Y, bM, mul_comm Y X] using Submodule.subset_span (by simp)
  let ev₁ := SymmetricAlgebra.lift (LinearMap.fst ℚ ℚ ℚ)
  let ev₂ := SymmetricAlgebra.lift (LinearMap.snd ℚ ℚ ℚ)
  let ev₃ := SymmetricAlgebra.lift (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ)
  let e : S ≃ₗ[ℚ] ℚ × ℚ :=
    { toFun := fun p ↦ (ev₁ p.1, ev₂ p.1)
      map_add' := fun p q ↦ Prod.ext (map_add ev₁ p.1 q.1) (map_add ev₂ p.1 q.1)
      map_smul' := fun r p ↦ Prod.ext (map_smul ev₁ r p.1) (map_smul ev₂ r p.1)
      invFun := fun ab ↦ ⟨ab.1 • (X * X) + ab.2 • (Y * Y),
        add_mem (Submodule.smul_mem S ab.1 ⟨hXX_inv, hXX_H⟩)
          (Submodule.smul_mem S ab.2 ⟨hYY_inv, hYY_H⟩)⟩
      right_inv := fun _ ↦ Prod.ext (by simp [ev₁, X, Y]) (by simp [ev₂, X, Y])
      left_inv := fun p ↦ Subtype.ext <| by
        have hpInv := p.2.1
        obtain ⟨a, z₁, hz₁, hp₁⟩ := Submodule.mem_span_insert.mp (hspanH.symm ▸ p.2.2)
        obtain ⟨b, z₂, hz₂, rfl⟩ := Submodule.mem_span_insert.mp hz₁
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz₂
        change ev₁ p.1 • (X * X) + ev₂ p.1 • (Y * Y) = p.1; rw [hp₁] at hpInv ⊢
        have ha : ev₁ (a • (X * X) + (b • (X * Y) + c • (Y * Y))) = a := by simp [ev₁, X, Y]
        have hc : ev₂ (a • (X * X) + (b • (X * Y) + c • (Y * Y))) = c := by simp [ev₂, X, Y]
        have hfix := ((zmodTwoNegRat.prodMap zmodTwoNegRat).mem_symmetricAlgebraInvariants _).mp
          hpInv (Multiplicative.ofAdd 1, 1)
        have hact : (zmodTwoNegRat.prodMap zmodTwoNegRat).symmetricAlgebra
            (Multiplicative.ofAdd 1, 1) (a • (X * X) + (b • (X * Y) + c • (Y * Y))) =
            a • (X * X) + ((-b) • (X * Y) + c • (Y * Y)) := by
          rw [map_add, map_add, map_smul, map_smul, map_smul, symmetricAlgebra_apply,
            symmetricAlgebra_apply, symmetricAlgebra_apply, map_mul, map_mul, map_mul]
          simp [X, Y, zmodTwoNegRat, hnegX]
        have hev₃ := congrArg ev₃ (hact.symm.trans hfix)
        simp only [ev₃, X, Y, map_add, map_smul, map_mul, SymmetricAlgebra.lift_ι_apply,
          LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul] at hev₃
        have hb : b = 0 := by norm_num at hev₃; linarith
        rw [ha, hc]; simp [hb] }
  exact e.finrank_eq.trans (by rw [Module.finrank_prod, Module.finrank_self])

/-- Separation witness between `prodMap` ($C_2 \times C_2$) and `prod` ($C_2$) on degree-$2$
invariants of $\mathrm{Sym}_{\mathbb{Q}}(\mathbb{Q} \times \mathbb{Q})$. -/
theorem finrank_invariants_prodMap_ne_prod_cyclicTwoSign :
    Module.finrank ℚ ↥(Subalgebra.toSubmodule
      ((ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ)).prodMap
        (ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ))).symmetricAlgebraInvariants ⊓
        homogeneousSubmodule ℚ (ℚ × ℚ) 2) ≠
      Module.finrank ℚ ↥(Subalgebra.toSubmodule
        ((ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ)).prod
          (ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ))).symmetricAlgebraInvariants ⊓
          homogeneousSubmodule ℚ (ℚ × ℚ) 2) := by
  rw [finrank_invariants_prodMap_cyclicTwoSign_deg_two,
    finrank_invariants_prod_cyclicTwoSign_deg_two]; decide
end SeparationWitness
end ExternalKunneth
end Representation
