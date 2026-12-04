module

public import PaperLib.RepresentationTheory.SymmetricAlgebra.SemiInvariants
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.RepresentationTheory.Quotient
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Jacobian

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.LinearAlgebra.SymmetricAlgebra.KrullDimension
import TauCeti.RepresentationTheory.SymmetricAlgebra.Degrees
import TauCeti.RepresentationTheory.SymmetricAlgebra.FaithfulImage
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Primary Invariant Systems, Jacobian Nonvanishing, and Dade's Construction

For a representation `ρ : Representation R G M` of a monoid `G` on an `R`-module `M`, a *primary
invariant system* (homogeneous system of parameters) is an algebraically independent family
`P : ι → SymmetricAlgebra R M` of homogeneous `G`-invariants of strictly positive degrees
`d : ι → ℕ` over whose generated polynomial subalgebra `Algebra.adjoin R (Set.range P)` the full
symmetric algebra `SymmetricAlgebra R M` is finitely generated as a module. This module develops
the basic API, integrality equivalence, and functoriality of primary invariant systems, proves that
over any field `K` a finite-dimensional representation has primary index cardinality equal to
`Module.finrank K M`, establishes Jacobian nonvanishing over characteristic-zero integral domains,
and proves Dade's orbit-product theorem constructing uniform-degree primary invariant systems over
any infinite field (and hence over any field of characteristic zero) under standard Lean axioms.

## Main declarations

- `Representation.IsPrimaryInvariantSystem`: predicate that `(P, d)` is a homogeneous algebraically
  independent family of `G`-invariants of positive degrees with `SymmetricAlgebra R M` finite over
  `Algebra.adjoin R (Set.range P)`.
- `Representation.IsPrimaryInvariantSystem.adjoinEquiv`,
  `Representation.IsPrimaryInvariantSystem.invariantsSubmodule`,
  `Representation.IsPrimaryInvariantSystem.semiInvariantsSubmodule`: canonical `R`-algebra
  isomorphism with `MvPolynomial ι R` and `Algebra.adjoin R (Set.range P)`-submodule structures on
  invariants and character-twisted semi-invariants.
- `Representation.isPrimaryInvariantSystem_iff_isIntegral`,
  `Representation.isPrimaryInvariantSystem_of_bijective_aeval`,
  `Representation.isPrimaryInvariantSystem_comp_of_surjective`,
  `Representation.isPrimaryInvariantSystem_ofQuotient_iff`,
  `Representation.Equiv.isPrimaryInvariantSystem_iff`: integrality characterization, polynomial
  invariant ring specialization, surjective pullback invariance, trivial-subgroup quotient
  invariance, and equivariant isomorphism transport.
- `Representation.IsPrimaryInvariantSystem.finite_index`,
  `Representation.IsPrimaryInvariantSystem.natCard_eq_finrank`,
  `Representation.IsPrimaryInvariantSystem.card_eq_finrank`,
  `Representation.IsPrimaryInvariantSystem.jacobian_ne_zero`: Krull-dimension index cardinality
  equality and characteristic-zero Jacobian nonvanishing.
- `Representation.exists_orbitProduct_isPrimaryInvariantSystem`,
  `Representation.exists_orbitProduct_isPrimaryInvariantSystem_of_charZero`,
  `Representation.exists_isPrimaryInvariantSystem`,
  `Representation.exists_isPrimaryInvariantSystem_of_charZero`: Dade's orbit-product construction
  of primary invariant systems of uniform degree `Fintype.card G` over infinite and
  characteristic-zero fields.
-/

public section

open SymmetricAlgebra TauCeti.SymmetricAlgebra

namespace Representation

/-! ### 1. Primary Invariant Systems, Integrality, and Functoriality -/

section CommRing

variable {R G M : Type*} [CommRing R] [Monoid G] [AddCommMonoid M] [Module R M]

/-- A family `P : ι → SymmetricAlgebra R M` with degrees `d : ι → ℕ` is a *primary invariant
system* (homogeneous system of parameters) for `ρ` if every `d i > 0`, every `P i` is a
homogeneous `G`-invariant of degree `d i`, `P` is algebraically independent over `R`, and
`SymmetricAlgebra R M` is finitely generated over `Algebra.adjoin R (Set.range P)`. -/
def IsPrimaryInvariantSystem {ι : Type*} (ρ : Representation R G M)
    (P : ι → SymmetricAlgebra R M) (d : ι → ℕ) : Prop :=
  (∀ i, 0 < d i) ∧ (∀ i, P i ∈ ρ.symmetricAlgebraInvariants) ∧
    (∀ i, P i ∈ homogeneousSubmodule R M (d i)) ∧ AlgebraicIndependent R P ∧
    Module.Finite (Algebra.adjoin R (Set.range P)) (SymmetricAlgebra R M)

/-- Defining conjunction of `Representation.IsPrimaryInvariantSystem`. -/
theorem isPrimaryInvariantSystem_def {ι : Type*} (ρ : Representation R G M)
    (P : ι → SymmetricAlgebra R M) (d : ι → ℕ) :
    ρ.IsPrimaryInvariantSystem P d = ((∀ i, 0 < d i) ∧
      (∀ i, P i ∈ ρ.symmetricAlgebraInvariants) ∧
      (∀ i, P i ∈ homogeneousSubmodule R M (d i)) ∧
      AlgebraicIndependent R P ∧
      Module.Finite (Algebra.adjoin R (Set.range P)) (SymmetricAlgebra R M)) :=
  (rfl)

/-- Unfolding equivalence for `Representation.IsPrimaryInvariantSystem`. -/
@[simp, grind =] theorem isPrimaryInvariantSystem_iff {ι : Type*} (ρ : Representation R G M)
    (P : ι → SymmetricAlgebra R M) (d : ι → ℕ) :
    ρ.IsPrimaryInvariantSystem P d ↔ (∀ i, 0 < d i) ∧
      (∀ i, P i ∈ ρ.symmetricAlgebraInvariants) ∧
      (∀ i, P i ∈ homogeneousSubmodule R M (d i)) ∧
      AlgebraicIndependent R P ∧
      Module.Finite (Algebra.adjoin R (Set.range P)) (SymmetricAlgebra R M) :=
  Iff.rfl

namespace IsPrimaryInvariantSystem

variable {ι : Type*} {ρ : Representation R G M} {P : ι → SymmetricAlgebra R M} {d : ι → ℕ}

/-- Every degree `d i` of a primary invariant system is strictly positive. -/
theorem pos (hP : ρ.IsPrimaryInvariantSystem P d) (i : ι) : 0 < d i := hP.1 i

/-- Every member `P i` belongs to `ρ.symmetricAlgebraInvariants`. -/
theorem mem_invariants (hP : ρ.IsPrimaryInvariantSystem P d) (i : ι) :
    P i ∈ ρ.symmetricAlgebraInvariants := hP.2.1 i

/-- Every member `P i` is homogeneous of degree `d i`. -/
theorem mem_homogeneous (hP : ρ.IsPrimaryInvariantSystem P d) (i : ι) :
    P i ∈ homogeneousSubmodule R M (d i) := hP.2.2.1 i

/-- A primary invariant system `P` is algebraically independent over `R`. -/
theorem algebraicIndependent (hP : ρ.IsPrimaryInvariantSystem P d) : AlgebraicIndependent R P :=
  hP.2.2.2.1

/-- `SymmetricAlgebra R M` is module-finite over `Algebra.adjoin R (Set.range P)`. -/
theorem finite (hP : ρ.IsPrimaryInvariantSystem P d) :
    Module.Finite (Algebra.adjoin R (Set.range P)) (SymmetricAlgebra R M) := hP.2.2.2.2

/-- `SymmetricAlgebra R M` is integral over `Algebra.adjoin R (Set.range P)`. -/
theorem isIntegral (hP : ρ.IsPrimaryInvariantSystem P d) :
    Algebra.IsIntegral (Algebra.adjoin R (Set.range P)) (SymmetricAlgebra R M) := by
  have := hP.finite; infer_instance

/-- `Algebra.adjoin R (Set.range P)` is contained in `ρ.symmetricAlgebraInvariants`. -/
theorem adjoin_le_invariants (hP : ρ.IsPrimaryInvariantSystem P d) :
    Algebra.adjoin R (Set.range P) ≤ ρ.symmetricAlgebraInvariants :=
  Algebra.adjoin_le <| Set.range_subset_iff.mpr hP.mem_invariants

/-- Canonical `R`-algebra isomorphism `MvPolynomial ι R ≃ₐ[R] Algebra.adjoin R (Set.range P)`. -/
noncomputable def adjoinEquiv (hP : ρ.IsPrimaryInvariantSystem P d) :
    MvPolynomial ι R ≃ₐ[R] Algebra.adjoin R (Set.range P) := hP.algebraicIndependent.aevalEquiv

/-- Underlying `AlgebraicIndependent.aevalEquiv` definition of `adjoinEquiv`. -/
theorem adjoinEquiv_def (hP : ρ.IsPrimaryInvariantSystem P d) :
    hP.adjoinEquiv = hP.algebraicIndependent.aevalEquiv := (rfl)

/-- Coercing `hP.adjoinEquiv q` to `SymmetricAlgebra R M` evaluates `q` at `P`. -/
@[simp, grind =] theorem coe_adjoinEquiv_apply (hP : ρ.IsPrimaryInvariantSystem P d)
    (q : MvPolynomial ι R) : (hP.adjoinEquiv q : SymmetricAlgebra R M) = MvPolynomial.aeval P q :=
  hP.algebraicIndependent.algebraMap_aevalEquiv q

/-- `ρ.symmetricAlgebraInvariants` as an `Algebra.adjoin R (Set.range P)`-submodule. -/
noncomputable def invariantsSubmodule (hP : ρ.IsPrimaryInvariantSystem P d) :
    Submodule (Algebra.adjoin R (Set.range P)) (SymmetricAlgebra R M) where
  carrier := ρ.symmetricAlgebraInvariants
  zero_mem' := ρ.symmetricAlgebraInvariants.zero_mem
  add_mem' := ρ.symmetricAlgebraInvariants.add_mem
  smul_mem' a {_} hx := ρ.symmetricAlgebraInvariants.mul_mem (hP.adjoin_le_invariants a.2) hx

/-- Defining carrier of `IsPrimaryInvariantSystem.invariantsSubmodule`. -/
theorem invariantsSubmodule_def (hP : ρ.IsPrimaryInvariantSystem P d) :
    (hP.invariantsSubmodule : Set (SymmetricAlgebra R M)) = ρ.symmetricAlgebraInvariants := (rfl)

/-- Membership in `hP.invariantsSubmodule` coincides with `ρ.symmetricAlgebraInvariants`. -/
@[simp, grind =] theorem mem_invariantsSubmodule (hP : ρ.IsPrimaryInvariantSystem P d)
    (p : SymmetricAlgebra R M) : p ∈ hP.invariantsSubmodule ↔ p ∈ ρ.symmetricAlgebraInvariants :=
  Iff.rfl

/-- Scalar multiplication in `hP.invariantsSubmodule` coerces to multiplication in
`SymmetricAlgebra R M`. -/
@[grind =] theorem coe_smul_invariantsSubmodule (hP : ρ.IsPrimaryInvariantSystem P d)
    (a : Algebra.adjoin R (Set.range P)) (x : hP.invariantsSubmodule) :
    ((a • x : hP.invariantsSubmodule) : SymmetricAlgebra R M) = a.1 * x.1 := (rfl)

/-- `ρ.symmetricAlgebraSemiInvariants χ` as an `Algebra.adjoin R (Set.range P)`-submodule. -/
noncomputable def semiInvariantsSubmodule (hP : ρ.IsPrimaryInvariantSystem P d) (χ : G →* Rˣ) :
    Submodule (Algebra.adjoin R (Set.range P)) (SymmetricAlgebra R M) where
  carrier := ρ.symmetricAlgebraSemiInvariants χ
  zero_mem' := (ρ.symmetricAlgebraSemiInvariants χ).zero_mem
  add_mem' := (ρ.symmetricAlgebraSemiInvariants χ).add_mem
  smul_mem' a {_} hx :=
    ρ.mul_mem_symmetricAlgebraSemiInvariants_of_mem_invariants (hP.adjoin_le_invariants a.2) hx

/-- Defining carrier of `IsPrimaryInvariantSystem.semiInvariantsSubmodule`. -/
theorem semiInvariantsSubmodule_def (hP : ρ.IsPrimaryInvariantSystem P d) (χ : G →* Rˣ) :
    (hP.semiInvariantsSubmodule χ : Set (SymmetricAlgebra R M)) =
      ρ.symmetricAlgebraSemiInvariants χ := (rfl)

/-- Membership in `hP.semiInvariantsSubmodule χ` coincides with `symmetricAlgebraSemiInvariants`. -/
@[simp, grind =] theorem mem_semiInvariantsSubmodule (hP : ρ.IsPrimaryInvariantSystem P d)
    (χ : G →* Rˣ) (p : SymmetricAlgebra R M) :
    p ∈ hP.semiInvariantsSubmodule χ ↔ p ∈ ρ.symmetricAlgebraSemiInvariants χ := Iff.rfl

/-- Scalar multiplication in `hP.semiInvariantsSubmodule χ` coerces to multiplication in
`SymmetricAlgebra R M`. -/
@[grind =] theorem coe_smul_semiInvariantsSubmodule (hP : ρ.IsPrimaryInvariantSystem P d)
    (χ : G →* Rˣ) (a : Algebra.adjoin R (Set.range P)) (x : hP.semiInvariantsSubmodule χ) :
    ((a • x : hP.semiInvariantsSubmodule χ) : SymmetricAlgebra R M) = a.1 * x.1 := (rfl)

/-- At `χ = 1`, `hP.semiInvariantsSubmodule 1` equals `hP.invariantsSubmodule`. -/
@[simp, grind =] theorem semiInvariantsSubmodule_one (hP : ρ.IsPrimaryInvariantSystem P d) :
    hP.semiInvariantsSubmodule 1 = hP.invariantsSubmodule := by ext p; simp

/-- Reindexing a primary invariant system along `e : κ ≃ ι` yields a primary invariant system. -/
theorem reindex {κ : Type*} (hP : ρ.IsPrimaryInvariantSystem P d) (e : κ ≃ ι) :
    ρ.IsPrimaryInvariantSystem (P ∘ e) (d ∘ e) := by
  refine ⟨fun k ↦ hP.pos (e k), fun k ↦ hP.mem_invariants (e k),
    fun k ↦ hP.mem_homogeneous (e k), hP.algebraicIndependent.comp e e.injective, ?_⟩
  rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]; exact hP.finite

end IsPrimaryInvariantSystem

/-- When `M` is finitely generated over `R`, module-finiteness over `Algebra.adjoin R (Set.range P)`
in `IsPrimaryInvariantSystem` is equivalent to integrality over `Algebra.adjoin R (Set.range P)`. -/
theorem isPrimaryInvariantSystem_iff_isIntegral [Module.Finite R M] {ι : Type*}
    (ρ : Representation R G M) (P : ι → SymmetricAlgebra R M) (d : ι → ℕ) :
    ρ.IsPrimaryInvariantSystem P d ↔ (∀ i, 0 < d i) ∧
      (∀ i, P i ∈ ρ.symmetricAlgebraInvariants) ∧
      (∀ i, P i ∈ homogeneousSubmodule R M (d i)) ∧ AlgebraicIndependent R P ∧
      Algebra.IsIntegral (Algebra.adjoin R (Set.range P)) (SymmetricAlgebra R M) := by
  rw [isPrimaryInvariantSystem_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  have : Algebra.FiniteType (Algebra.adjoin R (Set.range P)) (SymmetricAlgebra R M) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  exact Algebra.IsIntegral.finite

/-- Every homogeneous polynomial generating system of a finite group acting on a finitely generated
module over a nontrivial commutative ring is a primary invariant system. -/
theorem isPrimaryInvariantSystem_of_bijective_aeval {G : Type*} [Group G] [Finite G] [Nontrivial R]
    [Module.Finite R M] (ρ : Representation R G M) {ι : Type*}
    {f : ι → ρ.symmetricAlgebraInvariants} {d : ι → ℕ}
    (hf : ∀ i, (f i : SymmetricAlgebra R M) ∈ homogeneousSubmodule R M (d i))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := R) f)) :
    ρ.IsPrimaryInvariantSystem (fun i ↦ (f i : SymmetricAlgebra R M)) d := by
  have hd : ∀ i, 0 < d i := fun i ↦ Nat.pos_of_ne_zero
    (ρ.ne_zero_of_injective_aeval_symmetricAlgebraInvariants hf hbij.injective i)
  have hadj : Algebra.adjoin R (Set.range fun i ↦ (f i : SymmetricAlgebra R M)) =
      ρ.symmetricAlgebraInvariants := by
    refine le_antisymm (Algebra.adjoin_le <| Set.range_subset_iff.mpr fun i ↦ (f i).2) fun x hx ↦ ?_
    obtain ⟨p, hp⟩ := hbij.surjective ⟨x, hx⟩; rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p, (DFunLike.congr_fun (MvPolynomial.comp_aeval (f := f)
      ρ.symmetricAlgebraInvariants.val) p).symm.trans (congrArg Subtype.val hp)⟩
  have hfin : Module.Finite (Algebra.adjoin R (Set.range fun i ↦ (f i : SymmetricAlgebra R M)))
      (SymmetricAlgebra R M) := by rw [hadj]; exact ρ.moduleFinite_symmetricAlgebraInvariants
  exact ⟨hd, fun i ↦ (f i).2, hf, AlgebraicIndependent.map' (f := ρ.symmetricAlgebraInvariants.val)
    hbij.injective Subtype.val_injective, hfin⟩

/-- Pulling back `ρ` along a surjective monoid homomorphism preserves primary invariant systems. -/
@[grind =] theorem isPrimaryInvariantSystem_comp_of_surjective {H : Type*} [Monoid H]
    (ρ : Representation R G M) (f : H →* G) (hf : Function.Surjective f) {ι : Type*}
    (P : ι → SymmetricAlgebra R M) (d : ι → ℕ) :
    IsPrimaryInvariantSystem (ρ.comp f) P d ↔ ρ.IsPrimaryInvariantSystem P d := by
  simp only [isPrimaryInvariantSystem_iff, ρ.symmetricAlgebraInvariants_comp_of_surjective f hf]

end CommRing

section QuotientAndEquiv

/-- Removing a normal subgroup acting trivially leaves primary invariant systems unchanged. -/
@[grind =] theorem isPrimaryInvariantSystem_ofQuotient_iff {R G M : Type*} [CommRing R] [Group G]
    [AddCommMonoid M] [Module R M] (ρ : Representation R G M) (S : Subgroup G) [S.Normal]
    [IsTrivial (ρ.comp S.subtype)] {ι : Type*} (P : ι → SymmetricAlgebra R M) (d : ι → ℕ) :
    (ρ.ofQuotient S).IsPrimaryInvariantSystem P d ↔ ρ.IsPrimaryInvariantSystem P d := by
  simp only [isPrimaryInvariantSystem_iff, ρ.symmetricAlgebraInvariants_ofQuotient S]

namespace Equiv

variable {R G M N : Type*} [CommRing R] [Monoid G] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] {ρ : Representation R G M} {σ : Representation R G N}

/-- Transporting a primary invariant system along an equivalence `e : ρ.Equiv σ`. -/
theorem isPrimaryInvariantSystem {ι : Type*} (e : ρ.Equiv σ) {P : ι → SymmetricAlgebra R M}
    {d : ι → ℕ} (hP : ρ.IsPrimaryInvariantSystem P d) :
    σ.IsPrimaryInvariantSystem (fun i ↦ SymmetricAlgebra.mapEquiv R e.toLinearEquiv (P i)) d := by
  let Φ := SymmetricAlgebra.mapEquiv R e.toLinearEquiv
  refine ⟨hP.pos, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · dsimp only; rw [SymmetricAlgebra.mapEquiv_apply]
    exact map_mem_symmetricAlgebraInvariants
      ⟨IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap⟩ (hP.mem_invariants i)
  · dsimp only; rw [SymmetricAlgebra.mapEquiv_apply]
    exact map_mem_homogeneousSubmodule e.toLinearMap (hP.mem_homogeneous i)
  · rw [AlgebraicIndependent]
    have hcomp : MvPolynomial.aeval (fun i ↦ Φ (P i)) = Φ.toAlgHom.comp (MvPolynomial.aeval P) := by
      ext i; simp
    exact hcomp ▸ Φ.injective.comp hP.algebraicIndependent
  · set R₀ := Algebra.adjoin R (Set.range P)
    set S₀ := Algebra.adjoin R (Set.range fun i ↦ Φ (P i))
    have hmap : R₀.map Φ.toAlgHom = S₀ := by rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl
    have := hP.finite; obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R₀) (M := SymmetricAlgebra R M)
    classical
    refine Module.Finite.of_fg_top ⟨s.image Φ, eq_top_iff.mpr fun y _ ↦ ?_⟩
    have hsub : ∀ z ∈ Submodule.span R₀ (s : Set (SymmetricAlgebra R M)),
        Φ z ∈ Submodule.span S₀ (↑(s.image Φ) : Set (SymmetricAlgebra R N)) := fun z hz ↦
      Submodule.span_induction
        (fun x hx ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem Φ hx)))
        (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
        (fun a _ _ hx ↦ by
          rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
          exact Submodule.smul_mem _ (⟨Φ a.1, hmap ▸ ⟨a.1, a.2, rfl⟩⟩ : S₀) hx) hz
    simpa only [AlgEquiv.apply_symm_apply] using hsub (Φ.symm y) (hs ▸ Submodule.mem_top)

/-- Equivalence of primary invariant systems along `e : ρ.Equiv σ`. -/
theorem isPrimaryInvariantSystem_iff {ι : Type*} (e : ρ.Equiv σ) (P : ι → SymmetricAlgebra R M)
    (d : ι → ℕ) :
    σ.IsPrimaryInvariantSystem (fun i ↦ SymmetricAlgebra.mapEquiv R e.toLinearEquiv (P i)) d ↔
      ρ.IsPrimaryInvariantSystem P d := by
  refine ⟨fun h ↦ ?_, e.isPrimaryInvariantSystem⟩; have hsymm := e.symm.isPrimaryInvariantSystem h
  have heq : (fun i ↦ SymmetricAlgebra.mapEquiv R e.symm.toLinearEquiv
      (SymmetricAlgebra.mapEquiv R e.toLinearEquiv (P i))) = P := by
    ext i; have h1 : SymmetricAlgebra.mapEquiv R e.symm.toLinearEquiv =
        (SymmetricAlgebra.mapEquiv R e.toLinearEquiv).symm := by
      rw [SymmetricAlgebra.mapEquiv_symm]; rfl
    rw [h1, AlgEquiv.symm_apply_apply]
  rwa [heq] at hsymm

end Equiv

end QuotientAndEquiv

/-! ### 2. Index Cardinality, Jacobian Nonvanishing, and Dade's Construction -/

section Jacobian

/-- **Jacobian nonvanishing:** over an integral domain `R` of characteristic zero, the Jacobian of
any primary invariant system `P : n → Sym_R(M)` with respect to any `R`-basis `b` is nonzero. -/
theorem IsPrimaryInvariantSystem.jacobian_ne_zero {R G M n : Type*} [CommRing R] [IsDomain R]
    [CharZero R] [Monoid G] [AddCommGroup M] [Module R M] [Fintype n] [DecidableEq n]
    {ρ : Representation R G M} {P : n → SymmetricAlgebra R M} {d : n → ℕ}
    (hP : ρ.IsPrimaryInvariantSystem P d) (b : Module.Basis n R M) : jacobian b P ≠ 0 := by
  have := hP.isIntegral; exact SymmetricAlgebra.jacobian_ne_zero b fun j ↦
    (Algebra.IsIntegral.isIntegral (ι R M (b j))).isAlgebraic

end Jacobian

section DimensionAndDade

namespace IsPrimaryInvariantSystem

variable {K G M ι : Type*} [Field K] [Monoid G] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] {ρ : Representation K G M} {P : ι → SymmetricAlgebra K M} {d : ι → ℕ}

private theorem enatCard_eq_finrank (hP : ρ.IsPrimaryInvariantSystem P d) :
    ENat.card ι = (Module.finrank K M : ℕ∞) := by
  set R₀ := Algebra.adjoin K (Set.range P); have := hP.isIntegral
  have : FaithfulSMul R₀ (SymmetricAlgebra K M) :=
    (faithfulSMul_iff_algebraMap_injective R₀ (SymmetricAlgebra K M)).mpr Subtype.val_injective
  have hdimS : ringKrullDim (SymmetricAlgebra K M) = ringKrullDim R₀ :=
    TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul
  have hdimP : ringKrullDim (MvPolynomial ι K) = ringKrullDim R₀ :=
    ringKrullDim_eq_of_ringEquiv hP.adjoinEquiv.toRingEquiv
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    ← hdimS, TauCeti.SymmetricAlgebra.ringKrullDim_eq_finrank K M] at hdimP
  exact WithBot.coe_inj.mp hdimP

/-- Over a field `K` with `FiniteDimensional K M`, the index type `ι` is finite. -/
theorem finite_index (hP : ρ.IsPrimaryInvariantSystem P d) : Finite ι := by
  rw [← ENat.card_lt_top, hP.enatCard_eq_finrank]; exact ENat.natCast_lt_top (Module.finrank K M)

/-- Over a field `K` with `FiniteDimensional K M`, `Nat.card ι = Module.finrank K M`. -/
theorem natCard_eq_finrank (hP : ρ.IsPrimaryInvariantSystem P d) :
    Nat.card ι = Module.finrank K M := by
  have := hP.finite_index; have h := hP.enatCard_eq_finrank
  rwa [ENat.card_eq_coe_natCard, Nat.cast_inj] at h

/-- Over a field `K` with `FiniteDimensional K M`, `Fintype.card ι = Module.finrank K M`. -/
theorem card_eq_finrank (hP : ρ.IsPrimaryInvariantSystem P d) [Fintype ι] :
    Fintype.card ι = Module.finrank K M :=
  Nat.card_eq_fintype_card.symm.trans hP.natCard_eq_finrank

end IsPrimaryInvariantSystem

private lemma exists_dade_vectors {K G M : Type*} [Field K] [Infinite K] [Group G] [Finite G]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] (ρ : Representation K G M) :
    ∀ k ≤ Module.finrank K M, ∃ m : Fin k → M,
      ∀ g : Fin k → G, LinearIndependent K (fun i : Fin k ↦ ρ (g i) (m i))
  | 0, _ => ⟨Fin.elim0, fun _ ↦ linearIndependent_empty_type⟩
  | k + 1, hk => by
    obtain ⟨m, hm⟩ := exists_dade_vectors ρ k (Nat.le_of_succ_le hk)
    let p : (Fin k → G) → Submodule K M :=
      fun g' ↦ Submodule.span K (Set.range fun j : Fin k ↦ ρ (g' j) (m j))
    have hp_ne_top : ∀ g' : Fin k → G, p g' ≠ ⊤ := fun g' htop ↦ by
      have hfr : Module.finrank K (p g') = k := by simpa using finrank_span_eq_card (hm g')
      rw [htop, finrank_top] at hfr; omega
    obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp_ne_top
    let m' : Fin (k + 1) → M := Fin.snoc m v; refine ⟨m', fun g ↦ ?_⟩
    let h := g (Fin.last k); let g' : Fin k → G := fun j ↦ h⁻¹ * g j.castSucc
    let u : Fin (k + 1) → M := Fin.snoc (fun j : Fin k ↦ ρ (g' j) (m j)) v
    have hu_li : LinearIndependent K u := by
      rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_castSucc] at hc
      have hlast : c (Fin.last k) = 0 := by
        by_contra hne
        have h1 : c (Fin.last k) • v = -∑ j : Fin k, c j.castSucc • u j.castSucc :=
          eq_neg_of_add_eq_zero_right ((Fin.snoc_last _ _ : u (Fin.last k) = v) ▸ hc)
        have heq : v = -(c (Fin.last k))⁻¹ • ∑ j : Fin k, c j.castSucc • u j.castSucc := by
          rw [neg_smul, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ hne, one_smul]
        refine hv g' (heq ▸ (p g').smul_mem _ (Submodule.sum_mem (p g') fun j _ ↦ ?_))
        rw [show u j.castSucc = ρ (g' j) (m j) from Fin.snoc_castSucc _ _ j]
        exact (p g').smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
      refine Fin.lastCases hlast fun j ↦ ?_; rw [hlast, zero_smul, add_zero] at hc
      have hsum_eq : (∑ i : Fin k, c i.castSucc • u i.castSucc) =
          ∑ i : Fin k, c i.castSucc • ρ (g' i) (m i) :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp only [u]; rw [Fin.snoc_castSucc]
      rw [hsum_eq] at hc; exact Fintype.linearIndependent_iff.mp (hm g') (fun i ↦ c i.castSucc) hc j
    let e : M ≃ₗ[K] M := LinearMap.GeneralLinearGroup.generalLinearEquiv K M (ρ.asGroupHom h)
    have heu : (fun i : Fin (k + 1) ↦ e (u i)) = fun i : Fin (k + 1) ↦ ρ (g i) (m' i) := by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · change ρ h (u (Fin.last k)) = ρ (g (Fin.last k)) (m' (Fin.last k)); simp [u, m', h]
      · change ρ h (u j.castSucc) = ρ (g j.castSucc) (m' j.castSucc)
        simp only [u, m', Fin.snoc_castSucc, g', ← mul_apply_eq_comp, ← map_mul,
          mul_inv_cancel_left]
    exact heu ▸ hu_li.map' e.toLinearMap e.ker

/-- **Dade's orbit-product primary invariant theorem:** over any infinite field `K`, every
finite-dimensional representation `ρ` of a finite group `G` admits vectors
`m : Fin (Module.finrank K M) → M` whose homogeneous orbit-product invariants
`P i = ∏ g : G, ι K M (ρ g (m i))` of uniform positive degree `Fintype.card G` form a primary
invariant system for `ρ`. -/
theorem exists_orbitProduct_isPrimaryInvariantSystem {K G M : Type*} [Field K] [Infinite K]
    [Group G] [Fintype G] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (ρ : Representation K G M) : ∃ m : Fin (Module.finrank K M) → M,
    ρ.IsPrimaryInvariantSystem (fun i ↦ ∏ g : G, ι K M (ρ g (m i))) (fun _ ↦ Fintype.card G) := by
  classical
  set n := Module.finrank K M; obtain ⟨m, hm⟩ := exists_dade_vectors ρ n le_rfl
  let P : Fin n → SymmetricAlgebra K M := fun i ↦ ∏ g : G, ι K M (ρ g (m i))
  let d : Fin n → ℕ := fun _ ↦ Fintype.card G; let Hsub := homogeneousSubmodule K M
  have hP_inv : ∀ i, P i ∈ ρ.symmetricAlgebraInvariants := fun i ↦ by
    rw [mem_symmetricAlgebraInvariants]; intro h; dsimp only [P]; rw [symmetricAlgebra_apply,
      map_prod, Finset.prod_congr rfl fun g _ ↦ by
        rw [SymmetricAlgebra.map_apply_ι, ← mul_apply_eq_comp, ← map_mul]]
    exact (Group.mulLeft_bijective h).prod_comp (fun g : G ↦ ι K M (ρ g (m i)))
  have hP_hom : ∀ i, P i ∈ Hsub (d i) := fun i ↦ by
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using
      SetLike.prod_mem_graded Hsub (F := Finset.univ) (fun _ : G ↦ 1)
        (fun g : G ↦ ι K M (ρ g (m i))) fun g _ ↦ ι_mem_homogeneousSubmodule K M (ρ g (m i))
  let J : Ideal (SymmetricAlgebra K M) := Ideal.span (Set.range P)
  let Spos : Ideal (SymmetricAlgebra K M) := (HomogeneousIdeal.irrelevant Hsub).toIdeal
  have hrad : Spos ≤ J.radical := by
    rw [Ideal.radical_eq_sInf]; refine le_sInf fun q ⟨hJq, hqp⟩ ↦ ?_; have := hqp
    have hex : ∀ i : Fin n, ∃ g : G, ι K M (ρ g (m i)) ∈ q := fun i ↦ by
      obtain ⟨g, -, hg⟩ := hqp.prod_mem_iff.mp (hJq (Ideal.subset_span ⟨i, rfl⟩)); exact ⟨g, hg⟩
    choose g hg using hex
    have hspan_top : Submodule.span K (Set.range fun i : Fin n ↦ ρ (g i) (m i)) = ⊤ := by
      rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
      · have : Subsingleton M := Module.finrank_zero_iff.mp hn0
        exact eq_top_iff.mpr fun x _ ↦ Subsingleton.elim x 0 ▸ Submodule.zero_mem _
      · have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
        exact (hm g).span_eq_top_of_card_eq_finrank (Fintype.card_fin n)
    have hrange_le : LinearMap.range (ι K M) ≤ q.restrictScalars K := by
      rintro _ ⟨x, rfl⟩; refine Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ hg i)
        (by rw [map_zero]; exact q.zero_mem)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact q.add_mem ha hb)
        (fun c _ _ ha ↦ by rw [map_smul, Algebra.smul_def]; exact q.mul_mem_left _ ha)
        (hspan_top ▸ Submodule.mem_top : x ∈ Submodule.span K (Set.range fun i ↦ ρ (g i) (m i)))
    dsimp only [Spos]; rw [HomogeneousIdeal.irrelevant_eq_span]
    refine Ideal.span_le.mpr fun p hp ↦ ?_
    simp only [Set.mem_iUnion, SetLike.mem_coe] at hp; obtain ⟨k, hk_pos, hpk⟩ := hp
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
    have hpow : LinearMap.range (ι K M) ^ (r + 1) ≤ q.restrictScalars K := by
      rw [pow_succ]; exact Submodule.mul_le.mpr fun a _ _ hb ↦ q.mul_mem_left a (hrange_le hb)
    exact hpow hpk
  have : IsNoetherianRing (SymmetricAlgebra K M) :=
    Algebra.FiniteType.isNoetherianRing K (SymmetricAlgebra K M)
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad Spos.fg_of_isNoetherianRing
  let R₀ := Algebra.adjoin K (Set.range P)
  have hfin : Module.Finite R₀ (SymmetricAlgebra K M) := by
    let W : Submodule K (SymmetricAlgebra K M) := ⨆ j : Fin N, Hsub j
    have hW_fg : W.FG := Submodule.fg_iSup (fun j : Fin N ↦ Hsub j) fun j ↦ by
      simpa only [Submodule.map_top, Submodule.range_subtype] using
        (Module.Finite.fg_top (R := K) (M := Hsub j)).map (Hsub j).subtype
    let U : Submodule R₀ (SymmetricAlgebra K M) :=
      Submodule.span R₀ (W : Set (SymmetricAlgebra K M))
    have hpow_Spos : ∀ k : ℕ, ∀ x ∈ Hsub k, k ≠ 0 → x ∈ Spos ^ k := by
      intro k x hx; change x ∈ LinearMap.range (ι K M) ^ k at hx
      induction hx using Submodule.pow_induction_on_left' with
      | algebraMap _ => intro hk0; exact absurd rfl hk0
      | add _ _ j _ _ iha ihb => intro hj0; exact (Spos ^ j).add_mem (iha hj0) (ihb hj0)
      | mem_mul m_el hm_el j y _ ihy =>
        intro _; have hm_Spos : m_el ∈ Spos := HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos
          (by simpa only [Hsub, homogeneousSubmodule, pow_one] using hm_el)
        rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · rw [Nat.succ_eq_add_one, zero_add, pow_one]; exact Spos.mul_mem_right y hm_Spos
        · rw [Nat.succ_eq_add_one, pow_succ']; exact Submodule.mul_mem_mul hm_Spos (ihy hj_pos.ne')
    have hpiece : ∀ k : ℕ, ∀ x ∈ Hsub k, x ∈ U := fun k ↦ by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro x hx; by_cases hkN : k < N
        · exact Submodule.subset_span (Submodule.mem_iSup_of_mem ⟨k, hkN⟩ hx)
        · have hJ_mem : x ∈ J := by
            rcases eq_or_ne k 0 with rfl | hk0
            · have hN0 : N = 0 := by omega
              exact (top_le_iff.mp (by simpa [hN0, pow_zero, Ideal.one_eq_top] using hN)) ▸
                Submodule.mem_top
            · exact hN (Ideal.pow_le_pow_right (Nat.le_of_not_lt hkN) (hpow_Spos k x hx hk0))
          obtain ⟨_, c, gP, hsum⟩ := Submodule.mem_span_set'.mp hJ_mem
          rw [← DirectSum.decompose_of_mem_same Hsub hx, ← GradedRing.proj_apply, ← hsum, map_sum]
          refine U.sum_mem fun j _ ↦ ?_; obtain ⟨i, hi_eq⟩ := (gP j).2
          have hg_hom : ((gP j : Set.range P) : SymmetricAlgebra K M) ∈ Hsub (Fintype.card G) :=
            hi_eq ▸ hP_hom i
          rw [smul_eq_mul, GradedRing.proj_apply, DirectSum.coe_decompose_mul_of_right_mem Hsub k
            hg_hom]; split_ifs with hcard_le
          · have hlt : k - Fintype.card G < k :=
              Nat.sub_lt (lt_of_lt_of_le Fintype.card_pos hcard_le) Fintype.card_pos
            let cj_part := DirectSum.decompose Hsub (c j) (k - Fintype.card G)
            have hsmul := U.smul_mem ⟨_, Algebra.subset_adjoin (gP j).2⟩
              (ih (k - Fintype.card G) hlt cj_part.1 cj_part.2)
            rwa [Subalgebra.smul_def, smul_eq_mul, mul_comm] at hsmul
          · exact U.zero_mem
    have hU_top : U = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      rw [← DirectSum.sum_support_decompose Hsub x]; exact U.sum_mem fun k _ ↦ hpiece k _ (by simp)
    exact Module.Finite.of_fg_top (hU_top ▸ hW_fg.span)
  have halg : AlgebraicIndependent K P := by
    rw [AlgebraicIndependent]
    let φ : MvPolynomial (Fin n) K →ₐ[K] R₀ := (MvPolynomial.aeval P).codRestrict R₀ fun q ↦ by
      change MvPolynomial.aeval P q ∈ Algebra.adjoin K (Set.range P)
      rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨q, rfl⟩
    have hφ_surj : Function.Surjective φ := fun ⟨y, hy⟩ ↦ by
      change y ∈ Algebra.adjoin K (Set.range P) at hy
      rw [Algebra.adjoin_range_eq_range_aeval] at hy; obtain ⟨q, rfl⟩ := hy; exact ⟨q, rfl⟩
    let ker := RingHom.ker φ.toRingHom; have : ker.IsPrime := RingHom.ker_isPrime φ.toRingHom
    have : Algebra.IsIntegral R₀ (SymmetricAlgebra K M) := inferInstance
    have : FaithfulSMul R₀ (SymmetricAlgebra K M) :=
      (faithfulSMul_iff_algebraMap_injective R₀ (SymmetricAlgebra K M)).mpr Subtype.val_injective
    have hdimR₀ : ringKrullDim R₀ = (n : WithBot ℕ∞) := by
      rw [← TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := R₀)
        (S := SymmetricAlgebra K M), TauCeti.SymmetricAlgebra.ringKrullDim_eq_finrank K M]
    have hdimQ : ringKrullDim (MvPolynomial (Fin n) K) = (n : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
        ENat.card_eq_coe_fintype_card, Fintype.card_fin]; rfl
    have hker_bot : ker = ⊥ := by
      by_contra hne
      have hdrop := TauCeti.ringKrullDim_quotient_add_one_le_of_lt (bot_lt_iff_ne_bot.mpr hne)
      rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hφ_surj),
        ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot (MvPolynomial (Fin n) K)),
        hdimR₀, hdimQ] at hdrop
      exact absurd hdrop (by norm_cast; simp)
    refine Subtype.val_injective.comp ((injective_iff_map_eq_zero φ).mpr fun q hq ↦ ?_)
    have hmem : q ∈ ker := hq; rwa [hker_bot, Ideal.mem_bot] at hmem
  exact ⟨m, fun _ ↦ Fintype.card_pos, hP_inv, hP_hom, halg, hfin⟩

/-- Over any field `K` of characteristic zero, every finite-dimensional representation `ρ` of a
finite group `G` admits vectors `m : Fin (Module.finrank K M) → M` whose homogeneous orbit-product
invariants `P i = ∏ g : G, ι K M (ρ g (m i))` of uniform degree `Fintype.card G` form a primary
invariant system for `ρ`. -/
theorem exists_orbitProduct_isPrimaryInvariantSystem_of_charZero {K G M : Type*} [Field K]
    [CharZero K] [Group G] [Fintype G] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (ρ : Representation K G M) : ∃ m : Fin (Module.finrank K M) → M,
    ρ.IsPrimaryInvariantSystem (fun i ↦ ∏ g : G, ι K M (ρ g (m i))) (fun _ ↦ Fintype.card G) :=
  ρ.exists_orbitProduct_isPrimaryInvariantSystem

/-- **Dade's primary invariant theorem:** over any infinite field `K`, every finite-dimensional
representation `ρ` of a finite group `G` admits a primary invariant system indexed by
`Fin (Module.finrank K M)`. -/
theorem exists_isPrimaryInvariantSystem {K G M : Type*} [Field K] [Infinite K] [Group G] [Finite G]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] (ρ : Representation K G M) :
    ∃ (P : Fin (Module.finrank K M) → SymmetricAlgebra K M) (d : Fin (Module.finrank K M) → ℕ),
      ρ.IsPrimaryInvariantSystem P d := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨m, hm⟩ := ρ.exists_orbitProduct_isPrimaryInvariantSystem; exact ⟨_, _, hm⟩

/-- Over any field `K` of characteristic zero, every finite-dimensional representation `ρ` of a
finite group `G` admits a primary invariant system indexed by `Fin (Module.finrank K M)`. -/
theorem exists_isPrimaryInvariantSystem_of_charZero {K G M : Type*} [Field K] [CharZero K]
    [Group G] [Finite G] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (ρ : Representation K G M) :
    ∃ (P : Fin (Module.finrank K M) → SymmetricAlgebra K M) (d : Fin (Module.finrank K M) → ℕ),
      ρ.IsPrimaryInvariantSystem P d :=
  ρ.exists_isPrimaryInvariantSystem

end DimensionAndDade

end Representation

end
