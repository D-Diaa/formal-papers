module

public import TauCeti.Algebra.Coalgebra.Subcomodule.Dual
public import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
public import TauCeti.Algebra.Coalgebra.Subcomodule.Comap
public import TauCeti.Algebra.Coalgebra.Subcomodule.DirectedUnion
public import Mathlib.Algebra.Module.Injective
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.Algebra.Coalgebra.Subcomodule.Basic
import TauCeti.Algebra.Coalgebra.Subcomodule.Lattice
import TauCeti.Algebra.Coalgebra.Comodule.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Dual
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Dual
import TauCeti.LinearAlgebra.Dual.Annihilator
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.ZMod.Defs
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.SupClosed
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Finite Subcomodule Dual Annihilator Colimit Bridge

This module bridges dual annihilators (`TauCeti.Subcomodule.dualAnnihilator` and
`Submodule.dualAnnihilator`), pullback subcomodules (`TauCeti.Subcomodule.comap`), and the
local finiteness / directed colimit theory (`TauCeti.Subcomodule.finiteSubcomodules` and
`TauCeti.Subcomodule.finiteSubcomoduleLift`) for comodules over coalgebras and Hopf algebras.

## Main declarations

* `dualAnnihilator_sSup_eq_iInf`, `dualAnnihilator_iSup_eq_iInf`,
  `dualAnnihilator_sSup_finiteSubcomodules_eq_iInf`,
  `iInf_finiteSubcomodules_dualAnnihilator_eq_bot`,
  `dualAnnihilator_subcomodule_eq_iInf_finite_le`, and
  `mem_dualAnnihilator_finiteSubcomodules_iff_eq_zero`: dual annihilators convert suprema into
  intersections, so over a projective coalgebra a functional vanishing on all finite subcomodules
  is zero, connecting directly with `TauCeti.Subcomodule.finiteSubcomoduleLift`.
* `finiteSubcomodules_comap_directedClosure`, `sSup_finiteSubcomodules_comap_eq_top`,
  `sSup_image_comap_finiteSubcomodules_eq_top`, `dualAnnihilator_map_eq_comap_dualMap`,
  `map_dualMap_dualAnnihilator_le`, and `dualAnnihilator_comap_adjoint_le`: directed closure of
  comap-pulled-back finite subcomodules and the adjoint duality between `map`, `comap`, and
  `LinearMap.dualMap` (with full equivalence over a field).
* `comoduleHomDualMap`, `subcomodule_dualAnnihilator_map_eq`,
  `subcomodule_dualAnnihilator_comap_eq`, `subcomodule_dualAnnihilator_sSup_toSubmodule`,
  `dualMap_subtype_surjective_of_injective`, `ker_dualMap_subtype_eq_dualAnnihilator`,
  `dualToFiniteSubcomoduleDuals_injective`, and `finiteDualAnnihilator_zmod2_witness`:
  dual comodule homomorphisms, injective splitting of restriction to subcomodules, and a
  concrete positive and negative witness on the regular comodule `ℚ[ZMod 2]`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main sections

- Section 1 (`dualAnnihilator_sSup_finiteSubcomodules_eq_iInf` and colimit lift):
  `\label{thm:dab-sup-colimit}`.
- Section 2 (`finiteSubcomodules_comap_directedClosure` and adjoint duality):
  `\label{thm:dab-comap-duality}`.
- Section 3 (`comoduleHomDualMap`, injective restriction, and `ℚ[ZMod 2]` witness):
  `\label{thm:dab-dual-witness}`.
-/

public section

open scoped TensorProduct

namespace Algebra.SubcomodBicrossedInterop

universe u v w x

section SemiringAnnihilator

variable {R : Type u} {C : Type v} {M : Type w}
variable [CommSemiring R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid M] [Module R M] [TauCeti.Comodule R C M]

/-- The dual annihilator of a binary join of subcomodules is the intersection of their dual
annihilators. -/
theorem dualAnnihilator_sup_eq_inf (N P : TauCeti.Subcomodule R C M) :
    (N ⊔ P).toSubmodule.dualAnnihilator =
      N.toSubmodule.dualAnnihilator ⊓ P.toSubmodule.dualAnnihilator := by
  rw [TauCeti.Subcomodule.sup_toSubmodule, Submodule.dualAnnihilator_sup_eq]

/-- The dual annihilator of an indexed supremum of subcomodules is the indexed infimum of
their dual annihilators. -/
theorem dualAnnihilator_iSup_eq_iInf {ι : Sort*} (N : ι → TauCeti.Subcomodule R C M) :
    (⨆ i, N i).toSubmodule.dualAnnihilator = ⨅ i, (N i).toSubmodule.dualAnnihilator := by
  rw [TauCeti.Subcomodule.iSup_toSubmodule, Submodule.dualAnnihilator_iSup_eq]

/-- The dual annihilator of the supremum of a set of subcomodules is the infimum of the dual
annihilators of its members. -/
theorem dualAnnihilator_sSup_eq_iInf (S : Set (TauCeti.Subcomodule R C M)) :
    (sSup S).toSubmodule.dualAnnihilator =
      ⨅ N ∈ S, N.toSubmodule.dualAnnihilator := by
  rw [TauCeti.Subcomodule.sSup_toSubmodule, Submodule.dualAnnihilator_iSup_eq]
  ext φ
  simp only [Submodule.mem_iInf, Subtype.forall]

/-- The dual annihilator of the supremum of all finite subcomodules equals the intersection of
their dual annihilators. -/
theorem dualAnnihilator_sSup_finiteSubcomodules_eq_iInf :
    (sSup (TauCeti.Subcomodule.finiteSubcomodules
        (R := R) (C := C) (M := M))).toSubmodule.dualAnnihilator =
      ⨅ N ∈ TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := M),
        N.toSubmodule.dualAnnihilator :=
  dualAnnihilator_sSup_eq_iInf _

/-- When the coefficient coalgebra is projective, the intersection of the dual annihilators of
all finite subcomodules is `⊥`. -/
theorem iInf_finiteSubcomodules_dualAnnihilator_eq_bot [Module.Projective R C] :
    (⨅ N ∈ TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := M),
      N.toSubmodule.dualAnnihilator) = ⊥ := by
  rw [← dualAnnihilator_sSup_finiteSubcomodules_eq_iInf,
    TauCeti.Subcomodule.sSup_finiteSubcomodules_eq_top,
    TauCeti.Subcomodule.top_toSubmodule, Submodule.dualAnnihilator_top]

/-- Every subcomodule over a projective coalgebra is the supremum of its finite
subcomodules. -/
theorem sSup_finiteSubcomodules_le_eq [Module.Projective R C]
    (Q : TauCeti.Subcomodule R C M) :
    sSup {N : TauCeti.Subcomodule R C M | N ≤ Q ∧ Module.Finite R N.toSubmodule} = Q := by
  apply le_antisymm
  · exact sSup_le fun _ hN ↦ hN.1
  · intro m hm
    obtain ⟨N, hNQ, hNfin, hmN⟩ := TauCeti.Subcomodule.exists_finite_le_of_mem hm
    have hle : N ≤ sSup {N : TauCeti.Subcomodule R C M | N ≤ Q ∧ Module.Finite R N.toSubmodule} :=
      le_sSup ⟨hNQ, hNfin⟩
    exact hle hmN

/-- The dual annihilator of any subcomodule over a projective coalgebra is the intersection of
the dual annihilators of the finite subcomodules contained in it. -/
theorem dualAnnihilator_subcomodule_eq_iInf_finite_le [Module.Projective R C]
    (Q : TauCeti.Subcomodule R C M) :
    Q.toSubmodule.dualAnnihilator =
      ⨅ N ∈ {N : TauCeti.Subcomodule R C M | N ≤ Q ∧ Module.Finite R N.toSubmodule},
        N.toSubmodule.dualAnnihilator := by
  conv_lhs => rw [← sSup_finiteSubcomodules_le_eq Q]
  exact dualAnnihilator_sSup_eq_iInf _

/-- A linear functional belongs to the intersection of the dual annihilators of all finite
subcomodules if and only if it is zero. -/
theorem mem_dualAnnihilator_finiteSubcomodules_iff_eq_zero [Module.Projective R C]
    {φ : Module.Dual R M} :
    φ ∈ (⨅ N ∈ TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := M),
      N.toSubmodule.dualAnnihilator) ↔ φ = 0 := by
  rw [iInf_finiteSubcomodules_dualAnnihilator_eq_bot, Submodule.mem_bot]

/-- Every linear functional on a comodule over a projective coalgebra agrees with the directed
colimit lift `TauCeti.Subcomodule.finiteSubcomoduleLift` of its restrictions to finite
subcomodules. -/
theorem dual_eq_finiteSubcomoduleLift [Module.Projective R C] (φ : Module.Dual R M) :
    φ = TauCeti.Subcomodule.finiteSubcomoduleLift
      (fun N : TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := M) ↦
        φ.comp (SMulMemClass.subtype N.1))
      (fun _ _ _ ↦ by
        ext ⟨m, _⟩
        rfl) :=
  TauCeti.Subcomodule.finiteSubcomoduleLift_unique _ _ φ fun _ ⟨_, _⟩ ↦ rfl

/-- A glued functional on a directed union of finite subcomodules is zero if and only if each
component functional on every finite subcomodule is zero. -/
theorem finiteSubcomoduleLift_dual_eq_zero_iff [Module.Projective R C]
    (f : ∀ N : TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := M), N.1 →ₗ[R] R)
    (hf : ∀ (N Q : TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := M))
      (hNQ : N.1 ≤ Q.1), f N = (f Q).comp (Submodule.inclusion hNQ)) :
    TauCeti.Subcomodule.finiteSubcomoduleLift f hf = 0 ↔ ∀ N, f N = 0 := by
  constructor
  · intro h N
    have hcomp := TauCeti.Subcomodule.finiteSubcomoduleLift_comp_subtype f hf N
    rw [h, LinearMap.zero_comp] at hcomp
    exact hcomp.symm
  · intro h
    symm
    apply TauCeti.Subcomodule.finiteSubcomoduleLift_unique
    intro N m
    simp [h N]

/-- The dual annihilator of the image of a subcomodule under a comodule morphism is the pullback
of the original dual annihilator under `LinearMap.dualMap`. -/
theorem dualAnnihilator_map_eq_comap_dualMap {N : Type x}
    [AddCommMonoid N] [Module R N] [TauCeti.Comodule R C N]
    (A : TauCeti.Subcomodule R C M) (f : TauCeti.Comodule.Hom R C M N) :
    (A.map f).toSubmodule.dualAnnihilator =
      A.toSubmodule.dualAnnihilator.comap f.toLinearMap.dualMap := by
  ext ψ
  simp only [Submodule.mem_dualAnnihilator, Submodule.mem_comap,
    TauCeti.Subcomodule.mem_toSubmodule, TauCeti.Subcomodule.mem_map,
    LinearMap.dualMap_apply, TauCeti.Comodule.Hom.coe_toLinearMap]
  constructor
  · intro h m hm
    exact h (f m) ⟨m, hm, rfl⟩
  · rintro h _ ⟨m, hm, rfl⟩
    exact h m hm

end SemiringAnnihilator

section ComapDuality

variable {R : Type u} {C : Type v} {M : Type w} {N : Type x}
variable [CommRing R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
variable [AddCommMonoid M] [Module R M] [TauCeti.Comodule R C M]
variable [AddCommMonoid N] [Module R N] [TauCeti.Comodule R C N]

/-- Finite subcomodules are closed under binary joins, and taking `comap` along a comodule
morphism preserves the resulting directed upper bound. -/
theorem finiteSubcomodules_comap_directedClosure
    (f : TauCeti.Comodule.Hom R C M N) {B₁ B₂ : TauCeti.Subcomodule R C N}
    (hB₁ : B₁ ∈ TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := N))
    (hB₂ : B₂ ∈ TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := N)) :
    B₁ ⊔ B₂ ∈ TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := N) ∧
      B₁.comap f ≤ (B₁ ⊔ B₂).comap f ∧ B₂.comap f ≤ (B₁ ⊔ B₂).comap f :=
  ⟨TauCeti.Subcomodule.supClosed_finiteSubcomodules hB₁ hB₂,
    TauCeti.Subcomodule.comap_mono f le_sup_left,
    TauCeti.Subcomodule.comap_mono f le_sup_right⟩

/-- When the domain comodule is noetherian, the join of two finite subcomodules, their pullbacks,
the join of their pullbacks, and the pullback of their join are all finite subcomodules, with
`B₁.comap f ⊔ B₂.comap f ≤ (B₁ ⊔ B₂).comap f`. -/
theorem finiteSubcomodules_comap_directedClosure_of_isNoetherian [IsNoetherian R M]
    (f : TauCeti.Comodule.Hom R C M N) {B₁ B₂ : TauCeti.Subcomodule R C N}
    (hB₁ : B₁ ∈ TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := N))
    (hB₂ : B₂ ∈ TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := N)) :
    B₁ ⊔ B₂ ∈ TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := N) ∧
      B₁.comap f ∈ TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := M) ∧
      B₂.comap f ∈ TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := M) ∧
      B₁.comap f ⊔ B₂.comap f ∈
        TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := M) ∧
      (B₁ ⊔ B₂).comap f ∈
        TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := M) ∧
      B₁.comap f ⊔ B₂.comap f ≤ (B₁ ⊔ B₂).comap f := by
  have h₁ : B₁.comap f ∈ TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := M) :=
    TauCeti.Subcomodule.mem_finiteSubcomodules.mpr (TauCeti.Subcomodule.comap_finite B₁ f)
  have h₂ : B₂.comap f ∈ TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := M) :=
    TauCeti.Subcomodule.mem_finiteSubcomodules.mpr (TauCeti.Subcomodule.comap_finite B₂ f)
  have h₁₂ : (B₁ ⊔ B₂).comap f ∈
      TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := M) :=
    TauCeti.Subcomodule.mem_finiteSubcomodules.mpr (TauCeti.Subcomodule.comap_finite (B₁ ⊔ B₂) f)
  exact ⟨TauCeti.Subcomodule.supClosed_finiteSubcomodules hB₁ hB₂, h₁, h₂,
    TauCeti.Subcomodule.supClosed_finiteSubcomodules h₁ h₂, h₁₂,
    sup_le (TauCeti.Subcomodule.comap_mono f le_sup_left)
      (TauCeti.Subcomodule.comap_mono f le_sup_right)⟩

/-- The family of pullbacks of finite subcomodules is directed under inclusion. -/
theorem directedOn_comap_finiteSubcomodules (f : TauCeti.Comodule.Hom R C M N) :
    DirectedOn (· ≤ ·) ((fun B : TauCeti.Subcomodule R C N ↦ B.comap f) ''
      TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := N)) := by
  rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩
  obtain ⟨hsup, hle₁, hle₂⟩ := finiteSubcomodules_comap_directedClosure f hB₁ hB₂
  exact ⟨(B₁ ⊔ B₂).comap f, ⟨B₁ ⊔ B₂, hsup, rfl⟩, hle₁, hle₂⟩

/-- Pulling back the supremum of all finite subcomodules of the codomain along a comodule
morphism gives `⊤`. -/
theorem sSup_finiteSubcomodules_comap_eq_top [Module.Projective R C]
    (f : TauCeti.Comodule.Hom R C M N) :
    (sSup (TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := N))).comap f = ⊤ := by
  rw [TauCeti.Subcomodule.sSup_finiteSubcomodules_eq_top, TauCeti.Subcomodule.comap_top]

/-- Over a projective coalgebra, the supremum of all pullbacks of finite subcomodules of the
codomain along a comodule morphism equals `⊤`. -/
theorem sSup_image_comap_finiteSubcomodules_eq_top [Module.Projective R C]
    (f : TauCeti.Comodule.Hom R C M N) :
    sSup ((fun B : TauCeti.Subcomodule R C N ↦ B.comap f) ''
      TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := N)) = ⊤ := by
  apply top_unique
  intro m _
  obtain ⟨A, hAfin, hmA⟩ :=
    TauCeti.Subcomodule.exists_finite_subcomodule_mem (R := R) (C := C) m
  have : Module.Finite R A.toSubmodule := hAfin
  have hmap : A.map f ∈ TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := N) :=
    TauCeti.Subcomodule.mem_finiteSubcomodules.mpr (TauCeti.Subcomodule.map_finite f A)
  have hle : (A.map f).comap f ≤
      sSup ((fun B : TauCeti.Subcomodule R C N ↦ B.comap f) ''
        TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := N)) :=
    le_sSup (Set.mem_image_of_mem _ hmap)
  exact hle (TauCeti.Subcomodule.le_comap_map A f hmA)

/-- The dual map image of a subcomodule's dual annihilator is contained in the dual annihilator
of its pullback subcomodule. -/
theorem map_dualMap_dualAnnihilator_le (B : TauCeti.Subcomodule R C N)
    (f : TauCeti.Comodule.Hom R C M N) :
    B.toSubmodule.dualAnnihilator.map f.toLinearMap.dualMap ≤
      (B.comap f).toSubmodule.dualAnnihilator := by
  rw [TauCeti.Subcomodule.comap_toSubmodule]
  exact Submodule.dualAnnihilator_map_dualMap_le B.toSubmodule f.toLinearMap

/-- Adjoint inclusion connecting subcomodule pullback with the dual map image of dual
annihilators. -/
theorem dualAnnihilator_comap_adjoint_le (A : TauCeti.Subcomodule R C M)
    (B : TauCeti.Subcomodule R C N) (f : TauCeti.Comodule.Hom R C M N)
    (hAB : A ≤ B.comap f) :
    B.toSubmodule.dualAnnihilator.map f.toLinearMap.dualMap ≤
      A.toSubmodule.dualAnnihilator :=
  (map_dualMap_dualAnnihilator_le B f).trans
    (Submodule.dualAnnihilator_anti (TauCeti.Subcomodule.toSubmodule_le_toSubmodule.mpr hAB))

end ComapDuality

section FieldComapDuality

variable {k : Type u} {C : Type v} {M : Type w} {N : Type x}
variable [Field k]
variable [AddCommGroup C] [Module k C] [Coalgebra k C]
variable [AddCommGroup M] [Module k M] [TauCeti.Comodule k C M]
variable [AddCommGroup N] [Module k N] [TauCeti.Comodule k C N]

/-- Over a field, the dual map image of a subcomodule's dual annihilator equals the dual
annihilator of its pullback subcomodule. -/
theorem map_dualMap_dualAnnihilator_eq (B : TauCeti.Subcomodule k C N)
    (f : TauCeti.Comodule.Hom k C M N) :
    B.toSubmodule.dualAnnihilator.map f.toLinearMap.dualMap =
      (B.comap f).toSubmodule.dualAnnihilator := by
  rw [TauCeti.Subcomodule.comap_toSubmodule]
  exact Submodule.dualAnnihilator_map_dualMap_eq B.toSubmodule f.toLinearMap

/-- Over a field, the dual map image of `B^⊥` lies in `A^⊥` if and only if `A` lies in
`B.comap f`. -/
theorem dualAnnihilator_comap_adjoint_iff (A : TauCeti.Subcomodule k C M)
    (B : TauCeti.Subcomodule k C N) (f : TauCeti.Comodule.Hom k C M N) :
    B.toSubmodule.dualAnnihilator.map f.toLinearMap.dualMap ≤
      A.toSubmodule.dualAnnihilator ↔ A ≤ B.comap f := by
  rw [map_dualMap_dualAnnihilator_eq, Subspace.dualAnnihilator_le_dualAnnihilator_iff,
    TauCeti.Subcomodule.toSubmodule_le_toSubmodule]

/-- Over a field, the dual map image of `B^⊥` lies in `A^⊥` if and only if `A.map f ≤ B`. -/
theorem dualAnnihilator_map_le_iff (A : TauCeti.Subcomodule k C M)
    (B : TauCeti.Subcomodule k C N) (f : TauCeti.Comodule.Hom k C M N) :
    B.toSubmodule.dualAnnihilator.map f.toLinearMap.dualMap ≤
      A.toSubmodule.dualAnnihilator ↔ A.map f ≤ B := by
  rw [dualAnnihilator_comap_adjoint_iff, TauCeti.Subcomodule.map_le_iff_le_comap]

end FieldComapDuality

private theorem dualTensorHom_rTensor_dualMap_apply
    {R : Type u} {H : Type v} {M : Type w} {N : Type x}
    [CommSemiring R] [AddCommMonoid H] [Module R H]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] N) (z : Module.Dual R N ⊗[R] H) (m : M) :
    dualTensorHom R M H (f.dualMap.rTensor H z) m = dualTensorHom R N H z (f m) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul α h => simp [LinearMap.rTensor_tmul, dualTensorHom_apply]

section DualComoduleHom

variable {R : Type u} {H : Type v} {M : Type w} {N : Type x}
variable [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable [AddCommMonoid M] [Module R M] [TauCeti.Comodule R H M]
variable [Module.Finite R M] [Module.Projective R M]
variable [AddCommMonoid N] [Module R N] [TauCeti.Comodule R H N]
variable [Module.Finite R N] [Module.Projective R N]

attribute [local instance] TauCeti.Comodule.dual

/-- The linear dual of a comodule morphism between finite projective comodules is a comodule
morphism between their dual comodules. -/
noncomputable def comoduleHomDualMap (f : TauCeti.Comodule.Hom R H M N) :
    TauCeti.Comodule.Hom R H (Module.Dual R N) (Module.Dual R M) where
  toLinearMap := f.toLinearMap.dualMap
  map_coact := by
    ext ψ
    apply (dualTensorHom_bijective (R := R) (M := M) (N := H)).1
    ext m
    simp only [LinearMap.comp_apply, TauCeti.Comodule.dual_coact]
    rw [← LinearMap.rTensor_def, dualTensorHom_rTensor_dualMap_apply,
      TauCeti.Comodule.dualTensorHom_dualCoact_apply,
      TauCeti.Comodule.dualTensorHom_dualCoact_apply]
    change HopfAlgebra.antipode R (TauCeti.Comodule.matrixCoefficient ψ (f m)) =
      HopfAlgebra.antipode R (TauCeti.Comodule.matrixCoefficient (ψ ∘ₗ f.toLinearMap) m)
    rw [TauCeti.Comodule.matrixCoefficient_map f ψ m]

/-- The underlying linear map of `comoduleHomDualMap f` is `f.toLinearMap.dualMap`. -/
@[simp]
theorem comoduleHomDualMap_toLinearMap (f : TauCeti.Comodule.Hom R H M N) :
    (comoduleHomDualMap f).toLinearMap = f.toLinearMap.dualMap := by
  unfold comoduleHomDualMap
  rfl

/-- Applying `comoduleHomDualMap f` to a functional is precomposition with `f`. -/
@[simp]
theorem comoduleHomDualMap_apply (f : TauCeti.Comodule.Hom R H M N) (ψ : Module.Dual R N) :
    comoduleHomDualMap f ψ = f.toLinearMap.dualMap ψ := by
  unfold comoduleHomDualMap
  rfl

/-- `comoduleHomDualMap` sends the identity comodule morphism to the identity. -/
theorem comoduleHomDualMap_id :
    comoduleHomDualMap (TauCeti.Comodule.Hom.id R H M) =
      TauCeti.Comodule.Hom.id R H (Module.Dual R M) := by
  apply TauCeti.Comodule.Hom.toLinearMap_injective
  simp [LinearMap.dualMap_id]

/-- `comoduleHomDualMap` is contravariantly functorial under composition. -/
@[simp]
theorem comoduleHomDualMap_comp {P : Type*} [AddCommMonoid P] [Module R P]
    [TauCeti.Comodule R H P] [Module.Finite R P] [Module.Projective R P]
    (g : TauCeti.Comodule.Hom R H N P) (f : TauCeti.Comodule.Hom R H M N) :
    comoduleHomDualMap (g.comp f) =
      (comoduleHomDualMap f).comp (comoduleHomDualMap g) := by
  apply TauCeti.Comodule.Hom.toLinearMap_injective
  simp [TauCeti.Comodule.Hom.comp_toLinearMap, LinearMap.dualMap_comp_dualMap]

/-- Matrix coefficients of `comoduleHomDualMap f` against point evaluations transform by the
antipode formula `TauCeti.Comodule.matrixCoefficient_dual_eval`. -/
theorem matrixCoefficient_dualMap_eval (f : TauCeti.Comodule.Hom R H M N)
    (ψ : Module.Dual R N) (m : M) :
    TauCeti.Comodule.matrixCoefficient (R := R) (C := H)
        (Module.Dual.eval R M m) (comoduleHomDualMap f ψ) =
      TauCeti.Comodule.matrixCoefficient (R := R) (C := H)
        (Module.Dual.eval R N (f m)) ψ := by
  rw [comoduleHomDualMap_apply, TauCeti.Comodule.matrixCoefficient_dual_eval,
    TauCeti.Comodule.matrixCoefficient_dual_eval]
  change HopfAlgebra.antipode R (TauCeti.Comodule.matrixCoefficient (ψ ∘ₗ f.toLinearMap) m) =
    HopfAlgebra.antipode R (TauCeti.Comodule.matrixCoefficient ψ (f m))
  rw [TauCeti.Comodule.matrixCoefficient_map f ψ m]

end DualComoduleHom

section FieldHopfDualAnnihilator

variable {k : Type u} {H : Type v} {M : Type w} {N : Type x}
variable [Field k] [Ring H] [HopfAlgebra k H]
variable [AddCommGroup M] [Module k M] [TauCeti.Comodule k H M] [FiniteDimensional k M]
variable [AddCommGroup N] [Module k N] [TauCeti.Comodule k H N] [FiniteDimensional k N]

attribute [local instance] TauCeti.Comodule.dual

/-- The dual-comodule annihilator of the image `A.map f` equals the pullback of `A.dualAnnihilator`
along `comoduleHomDualMap f`. -/
theorem subcomodule_dualAnnihilator_map_eq
    (A : TauCeti.Subcomodule k H M) (f : TauCeti.Comodule.Hom k H M N) :
    (A.map f).dualAnnihilator = A.dualAnnihilator.comap (comoduleHomDualMap f) := by
  apply TauCeti.Subcomodule.ext
  intro ψ
  rw [← TauCeti.Subcomodule.mem_toSubmodule, ← TauCeti.Subcomodule.mem_toSubmodule,
    TauCeti.Subcomodule.dualAnnihilator_toSubmodule, TauCeti.Subcomodule.comap_toSubmodule,
    TauCeti.Subcomodule.dualAnnihilator_toSubmodule, comoduleHomDualMap_toLinearMap,
    dualAnnihilator_map_eq_comap_dualMap]

/-- The dual-comodule annihilator of the pullback `B.comap f` equals the image of
`B.dualAnnihilator` under `comoduleHomDualMap f`. -/
theorem subcomodule_dualAnnihilator_comap_eq
    (B : TauCeti.Subcomodule k H N) (f : TauCeti.Comodule.Hom k H M N) :
    (B.comap f).dualAnnihilator = B.dualAnnihilator.map (comoduleHomDualMap f) := by
  apply TauCeti.Subcomodule.ext
  intro φ
  rw [← TauCeti.Subcomodule.mem_toSubmodule, ← TauCeti.Subcomodule.mem_toSubmodule,
    TauCeti.Subcomodule.dualAnnihilator_toSubmodule, TauCeti.Subcomodule.map_toSubmodule,
    TauCeti.Subcomodule.dualAnnihilator_toSubmodule, comoduleHomDualMap_toLinearMap,
    map_dualMap_dualAnnihilator_eq]

/-- Adjoint correspondence in the dual comodule: `B.dualAnnihilator.map (comoduleHomDualMap f)` is
contained in `A.dualAnnihilator` if and only if `A ≤ B.comap f`. -/
theorem subcomodule_dualAnnihilator_comap_adjoint_iff
    (A : TauCeti.Subcomodule k H M) (B : TauCeti.Subcomodule k H N)
    (f : TauCeti.Comodule.Hom k H M N) :
    B.dualAnnihilator.map (comoduleHomDualMap f) ≤ A.dualAnnihilator ↔ A ≤ B.comap f := by
  rw [← subcomodule_dualAnnihilator_comap_eq,
    TauCeti.Subcomodule.dualAnnihilator_le_dualAnnihilator_iff]

/-- The underlying submodule of the dual-comodule annihilator of `sSup S` is the intersection of
the underlying submodules of `P.dualAnnihilator` for `P ∈ S`. -/
theorem subcomodule_dualAnnihilator_sSup_toSubmodule (S : Set (TauCeti.Subcomodule k H M)) :
    (sSup S).dualAnnihilator.toSubmodule = ⨅ P ∈ S, P.dualAnnihilator.toSubmodule := by
  rw [TauCeti.Subcomodule.dualAnnihilator_toSubmodule, dualAnnihilator_sSup_eq_iInf]
  simp only [TauCeti.Subcomodule.dualAnnihilator_toSubmodule]

/-- A dual annihilator `Q.dualAnnihilator` is contained in `(sSup S).dualAnnihilator` if and
only if every member of `S` is contained in `Q`. -/
theorem subcomodule_dualAnnihilator_le_sSup_iff
    (S : Set (TauCeti.Subcomodule k H M)) (Q : TauCeti.Subcomodule k H M) :
    Q.dualAnnihilator ≤ (sSup S).dualAnnihilator ↔ ∀ P ∈ S, P ≤ Q := by
  rw [TauCeti.Subcomodule.dualAnnihilator_le_dualAnnihilator_iff, sSup_le_iff]

/-- Equality of dual annihilators characterizes suprema of subcomodules. -/
theorem subcomodule_dualAnnihilator_sSup_eq_iff
    (S : Set (TauCeti.Subcomodule k H M)) (Q : TauCeti.Subcomodule k H M) :
    (sSup S).dualAnnihilator = Q.dualAnnihilator ↔ sSup S = Q :=
  TauCeti.Subcomodule.dualAnnihilator_injective.eq_iff

/-- The underlying submodule of `Q.dualAnnihilator` equals the intersection of the annihilators
of all finite subcomodules contained in `Q`. -/
theorem subcomodule_dualAnnihilator_eq_iInf_finite_le (Q : TauCeti.Subcomodule k H M) :
    Q.dualAnnihilator.toSubmodule =
      ⨅ P ∈ {P : TauCeti.Subcomodule k H M | P ≤ Q ∧ Module.Finite k P.toSubmodule},
        P.dualAnnihilator.toSubmodule := by
  rw [TauCeti.Subcomodule.dualAnnihilator_toSubmodule,
    dualAnnihilator_subcomodule_eq_iInf_finite_le]
  simp only [TauCeti.Subcomodule.dualAnnihilator_toSubmodule]

end FieldHopfDualAnnihilator

section InjectiveRestriction

variable {R : Type u} {C : Type v} {M : Type w}
variable [CommRing R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommGroup M] [Module R M] [TauCeti.Comodule R C M]

/-- When the base ring `R` is self-injective, restriction of linear functionals to any
subcomodule is surjective. -/
theorem dualMap_subtype_surjective_of_injective [Module.Injective R R]
    (N : TauCeti.Subcomodule R C M) :
    Function.Surjective N.toSubmodule.subtype.dualMap := by
  intro ψ
  exact Module.Injective.extension_property R R N.toSubmodule M
    N.toSubmodule.subtype (Submodule.subtype_injective N.toSubmodule) ψ

end InjectiveRestriction

section FiniteSubcomoduleDualEmbedding

variable {R : Type u} {C : Type v} {M : Type w}
variable [CommSemiring R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid M] [Module R M] [TauCeti.Comodule R C M]

/-- The kernel of restriction of linear functionals to a subcomodule `N` is
`N.toSubmodule.dualAnnihilator`. -/
theorem ker_dualMap_subtype_eq_dualAnnihilator (N : TauCeti.Subcomodule R C M) :
    LinearMap.ker N.toSubmodule.subtype.dualMap = N.toSubmodule.dualAnnihilator := by
  rw [← Submodule.dualRestrict_def, Submodule.dualRestrict_ker_eq_dualAnnihilator]

/-- The product of restrictions of a linear functional on `M` to all finite subcomodules. -/
def dualToFiniteSubcomoduleDuals :
    Module.Dual R M →ₗ[R]
      (∀ N : TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := M),
        Module.Dual R N.1) :=
  LinearMap.pi fun N ↦ (SMulMemClass.subtype N.1).dualMap

/-- Unapplied defining equation for `dualToFiniteSubcomoduleDuals`. -/
theorem dualToFiniteSubcomoduleDuals_def :
    dualToFiniteSubcomoduleDuals (R := R) (C := C) (M := M) =
      LinearMap.pi fun N ↦ (SMulMemClass.subtype N.1).dualMap := by
  unfold dualToFiniteSubcomoduleDuals
  rfl

/-- Evaluation of `dualToFiniteSubcomoduleDuals` at a finite subcomodule `N` is restriction
along `SMulMemClass.subtype N.1`. -/
@[simp]
theorem dualToFiniteSubcomoduleDuals_apply (φ : Module.Dual R M)
    (N : TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := M)) :
    dualToFiniteSubcomoduleDuals (R := R) (C := C) (M := M) φ N =
      (SMulMemClass.subtype N.1).dualMap φ := by
  unfold dualToFiniteSubcomoduleDuals
  rfl

/-- The kernel of `dualToFiniteSubcomoduleDuals` is the intersection of the dual annihilators of
all finite subcomodules. -/
theorem ker_dualToFiniteSubcomoduleDuals :
    LinearMap.ker (dualToFiniteSubcomoduleDuals (R := R) (C := C) (M := M)) =
      ⨅ N ∈ TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := C) (M := M),
        N.toSubmodule.dualAnnihilator := by
  ext φ
  simp only [LinearMap.mem_ker, dualToFiniteSubcomoduleDuals_def, funext_iff,
    LinearMap.pi_apply, Subtype.forall, Submodule.mem_iInf,
    Submodule.mem_dualAnnihilator, TauCeti.Subcomodule.mem_toSubmodule]
  refine forall₂_congr fun N _ ↦ ?_
  rw [LinearMap.ext_iff]
  simp only [LinearMap.dualMap_apply, SMulMemClass.coe_subtype, Pi.zero_apply,
    LinearMap.zero_apply, Subtype.forall, eq_comm]

/-- Over a projective coalgebra, a linear functional on a comodule is uniquely determined by its
restrictions to all finite subcomodules. -/
theorem dualToFiniteSubcomoduleDuals_injective [Module.Projective R C] :
    Function.Injective (dualToFiniteSubcomoduleDuals (R := R) (C := C) (M := M)) := by
  intro φ ψ h
  ext m
  obtain ⟨N, hNfin, hmN⟩ :=
    TauCeti.Subcomodule.exists_finite_subcomodule_mem (R := R) (C := C) m
  have hN := congrFun h ⟨N, TauCeti.Subcomodule.mem_finiteSubcomodules.mpr hNfin⟩
  exact LinearMap.congr_fun hN ⟨m, hmN⟩

end FiniteSubcomoduleDualEmbedding

section ZMod2Witness

/-- The rational group algebra of `ZMod 2` is finite-dimensional over `ℚ`. -/
theorem monoidAlgebra_zmod2_finiteDimensional :
    FiniteDimensional ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) := by
  have : Finite (Multiplicative (ZMod 2)) :=
    Finite.of_equiv (ZMod 2) Multiplicative.toAdd.symm
  exact Module.Finite.of_basis (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ)

private noncomputable def zmod2GroupLikeSubcomodule (g : Multiplicative (ZMod 2)) :
    TauCeti.Subcomodule ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))
      (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) :=
  TauCeti.Subcomodule.ofSubmodule
    (Submodule.span ℚ {MonoidAlgebra.single g (1 : ℚ)})
    (fun m hm ↦ by
      rcases Submodule.mem_span_singleton.mp hm with ⟨r, rfl⟩
      rw [TauCeti.Comodule.instSelf_coact, map_smul, MonoidAlgebra.comul_single,
        CommSemiring.comul_apply]
      have hmap : _root_.TensorProduct.map
          (MonoidAlgebra.lsingle (R := ℚ) (S := ℚ) g)
          (MonoidAlgebra.lsingle (R := ℚ) (S := ℚ) g) ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) =
          MonoidAlgebra.single g (1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single g (1 : ℚ) := by
        simp [MonoidAlgebra.lsingle_apply]
      rw [hmap, TensorProduct.smul_tmul']
      refine ⟨⟨r • MonoidAlgebra.single g 1,
        Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)⟩ ⊗ₜ[ℚ]
          MonoidAlgebra.single g 1, ?_⟩
      simp)

private theorem mem_zmod2GroupLikeSubcomodule (g : Multiplicative (ZMod 2))
    (x : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) :
    x ∈ zmod2GroupLikeSubcomodule g ↔ ∃ r : ℚ, r • MonoidAlgebra.single g 1 = x := by
  rw [← TauCeti.Subcomodule.mem_toSubmodule, TauCeti.Subcomodule.toSubmodule_carrier,
    zmod2GroupLikeSubcomodule, TauCeti.Subcomodule.ofSubmodule_carrier,
    Submodule.mem_span_singleton]

attribute [local instance] TauCeti.Comodule.dual in
private noncomputable def zmod2DualGroupLikeSubcomodule
    (hfin : FiniteDimensional ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))
    (g : Multiplicative (ZMod 2)) :
    TauCeti.Subcomodule ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))
      (Module.Dual ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) :=
  have := hfin
  let b := MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ
  TauCeti.Subcomodule.ofSubmodule (Submodule.span ℚ {b.coord g}) fun φ hφ ↦ by
    rcases Submodule.mem_span_singleton.mp hφ with ⟨r, rfl⟩
    have hcoact : TauCeti.Comodule.coact
        (R := ℚ) (C := MonoidAlgebra ℚ (Multiplicative (ZMod 2)))
        (M := Module.Dual ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))
        (b.coord g) =
        b.coord g ⊗ₜ[ℚ] HopfAlgebra.antipode ℚ (MonoidAlgebra.single g (1 : ℚ)) := by
      let _ : Fintype (Multiplicative (ZMod 2)) :=
        Fintype.ofEquiv (ZMod 2) Multiplicative.toAdd.symm
      rw [TauCeti.Comodule.dual_coact (R := ℚ)
        (H := MonoidAlgebra ℚ (Multiplicative (ZMod 2)))
        (M := MonoidAlgebra ℚ (Multiplicative (ZMod 2)))]
      have hd := TauCeti.Comodule.dualCoact_eq_sum
        (H := MonoidAlgebra ℚ (Multiplicative (ZMod 2))) b (b.coord g)
      rw [hd, Finset.sum_eq_single g]
      · have hmc : TauCeti.Comodule.matrixCoefficient
            (R := ℚ) (C := MonoidAlgebra ℚ (Multiplicative (ZMod 2)))
            (b.coord g) (b g) = MonoidAlgebra.single g (1 : ℚ) := by
          rw [TauCeti.Comodule.matrixCoefficient_def, TauCeti.Comodule.instSelf_coact,
            MonoidAlgebra.basis_apply, MonoidAlgebra.comul_single, CommSemiring.comul_apply]
          have hmap : _root_.TensorProduct.map
              (MonoidAlgebra.lsingle (R := ℚ) (S := ℚ) g)
              (MonoidAlgebra.lsingle (R := ℚ) (S := ℚ) g) ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) =
              MonoidAlgebra.single g (1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single g (1 : ℚ) := by
            simp [MonoidAlgebra.lsingle_apply]
          rw [hmap, _root_.TensorProduct.map_tmul, LinearMap.id_apply,
            _root_.TensorProduct.lid_tmul]
          have hcoord : b.coord g (MonoidAlgebra.single g (1 : ℚ)) = 1 := by
            rw [← MonoidAlgebra.basis_apply ℚ g, b.coord_apply, b.repr_self,
              Finsupp.single_eq_same]
          rw [hcoord, one_smul]
        rw [hmc]
        congr 1
        exact b.ext fun i ↦ by
          simp [b.coord_apply, Finsupp.single_apply, eq_comm]
      · intro j _ hj
        have hmc : TauCeti.Comodule.matrixCoefficient
            (R := ℚ) (C := MonoidAlgebra ℚ (Multiplicative (ZMod 2)))
            (b.coord g) (b j) = 0 := by
          rw [TauCeti.Comodule.matrixCoefficient_def, TauCeti.Comodule.instSelf_coact,
            MonoidAlgebra.basis_apply, MonoidAlgebra.comul_single, CommSemiring.comul_apply]
          have hmap : _root_.TensorProduct.map
              (MonoidAlgebra.lsingle (R := ℚ) (S := ℚ) j)
              (MonoidAlgebra.lsingle (R := ℚ) (S := ℚ) j) ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) =
              MonoidAlgebra.single j (1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single j (1 : ℚ) := by
            simp [MonoidAlgebra.lsingle_apply]
          rw [hmap, _root_.TensorProduct.map_tmul, LinearMap.id_apply,
            _root_.TensorProduct.lid_tmul]
          have hcoord : b.coord g (MonoidAlgebra.single j (1 : ℚ)) = 0 := by
            rw [← MonoidAlgebra.basis_apply ℚ j, b.coord_apply, b.repr_self,
              Finsupp.single_eq_of_ne hj.symm]
          rw [hcoord, zero_smul]
        rw [hmc, map_zero, TensorProduct.tmul_zero]
      · intro hg
        exact (hg (Finset.mem_univ g)).elim
    rw [map_smul, hcoact, TensorProduct.smul_tmul']
    refine ⟨⟨r • b.coord g,
      Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)⟩ ⊗ₜ[ℚ]
        HopfAlgebra.antipode ℚ (MonoidAlgebra.single g (1 : ℚ)), ?_⟩
    simp

attribute [local instance] TauCeti.Comodule.dual in
private theorem mem_zmod2DualGroupLikeSubcomodule
    (hfin : FiniteDimensional ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))
    (g : Multiplicative (ZMod 2))
    (φ : Module.Dual ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) :
    φ ∈ zmod2DualGroupLikeSubcomodule hfin g ↔
      ∃ r : ℚ, r • (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ).coord g = φ := by
  have := hfin
  rw [← TauCeti.Subcomodule.mem_toSubmodule, TauCeti.Subcomodule.toSubmodule_carrier,
    zmod2DualGroupLikeSubcomodule, TauCeti.Subcomodule.ofSubmodule_carrier,
    Submodule.mem_span_singleton]

private theorem zmod2_elem_cases (g : Multiplicative (ZMod 2)) :
    g = Multiplicative.ofAdd (0 : ZMod 2) ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hz g.toAdd with h | h
  · left; exact congrArg Multiplicative.ofAdd h
  · right; exact congrArg Multiplicative.ofAdd h

attribute [local instance] TauCeti.Comodule.dual in
/-- Concrete positive and negative dual-annihilator witness on the regular comodule
`MonoidAlgebra ℚ (Multiplicative (ZMod 2))`: it admits proper nontrivial subcomodules `N₀, N₁`
with strict chain `⊥ < N₀ < ⊤`, complementary dual annihilators `W₁ = N₀.dualAnnihilator` and
`W₀ = N₁.dualAnnihilator`, bidual recovery `N₀.dualAnnihilator.dualCoannihilator = N₀`, strict
inclusion reversal `dualAnnihilator_le_dualAnnihilator_iff`, and negative separation
`¬ (N₀.dualAnnihilator ≤ N₁.dualAnnihilator)` reflecting `¬ (N₁ ≤ N₀)`. -/
theorem finiteDualAnnihilator_zmod2_witness :
    have : FiniteDimensional ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) :=
      monoidAlgebra_zmod2_finiteDimensional
    ∃ (N₀ N₁ : TauCeti.Subcomodule ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))
        (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))
      (W₀ W₁ : TauCeti.Subcomodule ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))
        (Module.Dual ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))),
      (⊥ < N₀ ∧ N₀ < ⊤) ∧ (⊥ < N₁ ∧ N₁ < ⊤) ∧
      (⊥ < W₀ ∧ W₀ < ⊤) ∧ (⊥ < W₁ ∧ W₁ < ⊤) ∧
      N₀.dualAnnihilator = W₁ ∧ N₁.dualAnnihilator = W₀ ∧
      N₀.dualAnnihilator.dualCoannihilator = N₀ ∧
      N₀ ⊔ N₁ = ⊤ ∧
      (N₀.dualAnnihilator ≤ N₁.dualAnnihilator ↔ N₁ ≤ N₀) ∧
      ¬ (N₁ ≤ N₀) ∧
      ¬ (N₀.dualAnnihilator ≤ N₁.dualAnnihilator) := by
  have hfin : FiniteDimensional ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) :=
    monoidAlgebra_zmod2_finiteDimensional
  let g₀ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (0 : ZMod 2)
  let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hne : g₀ ≠ g₁ := by decide
  let b := MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ
  let N₀ := zmod2GroupLikeSubcomodule g₀
  let N₁ := zmod2GroupLikeSubcomodule g₁
  let W₀ := zmod2DualGroupLikeSubcomodule hfin g₀
  let W₁ := zmod2DualGroupLikeSubcomodule hfin g₁
  have h01 : MonoidAlgebra.single g₁ (1 : ℚ) ∉ N₀ := by
    intro hmem
    rcases (mem_zmod2GroupLikeSubcomodule g₀ _).mp hmem with ⟨r, hr⟩
    have hcoeff := congrArg (fun x : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) ↦ x.coeff g₁) hr
    simp [MonoidAlgebra.coeff_single, hne] at hcoeff
  have h10 : MonoidAlgebra.single g₀ (1 : ℚ) ∉ N₁ := by
    intro hmem
    rcases (mem_zmod2GroupLikeSubcomodule g₁ _).mp hmem with ⟨r, hr⟩
    have hcoeff := congrArg (fun x : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) ↦ x.coeff g₀) hr
    simp [MonoidAlgebra.coeff_single, hne.symm] at hcoeff
  have hN₀bot : ⊥ < N₀ := bot_lt_iff_ne_bot.mpr fun h ↦ by
    have hm : MonoidAlgebra.single g₀ (1 : ℚ) ∈ N₀ :=
      (mem_zmod2GroupLikeSubcomodule g₀ _).mpr ⟨1, one_smul _ _⟩
    rw [h, TauCeti.Subcomodule.mem_bot] at hm
    have hc := congrArg (fun x : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) ↦ x.coeff g₀) hm
    simp [MonoidAlgebra.coeff_single] at hc
  have hN₀top : N₀ < ⊤ := lt_top_iff_ne_top.mpr fun h ↦
    h01 (h ▸ TauCeti.Subcomodule.mem_top _)
  have hN₁bot : ⊥ < N₁ := bot_lt_iff_ne_bot.mpr fun h ↦ by
    have hm : MonoidAlgebra.single g₁ (1 : ℚ) ∈ N₁ :=
      (mem_zmod2GroupLikeSubcomodule g₁ _).mpr ⟨1, one_smul _ _⟩
    rw [h, TauCeti.Subcomodule.mem_bot] at hm
    have hc := congrArg (fun x : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) ↦ x.coeff g₁) hm
    simp [MonoidAlgebra.coeff_single] at hc
  have hN₁top : N₁ < ⊤ := lt_top_iff_ne_top.mpr fun h ↦
    h10 (h ▸ TauCeti.Subcomodule.mem_top _)
  have hann0 : N₀.dualAnnihilator = W₁ := by
    apply TauCeti.Subcomodule.ext
    intro φ
    rw [TauCeti.Subcomodule.mem_dualAnnihilator, mem_zmod2DualGroupLikeSubcomodule hfin]
    constructor
    · intro h
      refine ⟨φ (MonoidAlgebra.single g₁ 1), b.ext fun g ↦ ?_⟩
      rcases zmod2_elem_cases g with rfl | rfl
      · have hm : MonoidAlgebra.single g₀ (1 : ℚ) ∈ N₀ :=
          (mem_zmod2GroupLikeSubcomodule g₀ _).mpr ⟨1, one_smul _ _⟩
        rw [MonoidAlgebra.basis_apply, h _ hm, LinearMap.smul_apply,
          ← MonoidAlgebra.basis_apply ℚ g₀, b.coord_apply, b.repr_self,
          Finsupp.single_eq_of_ne hne.symm, smul_zero]
      · rw [LinearMap.smul_apply, b.coord_apply, b.repr_self, Finsupp.single_eq_same,
          smul_eq_mul, mul_one, MonoidAlgebra.basis_apply]
    · rintro ⟨r, rfl⟩ m hm
      rcases (mem_zmod2GroupLikeSubcomodule g₀ m).mp hm with ⟨s, rfl⟩
      rw [map_smul, LinearMap.smul_apply, ← MonoidAlgebra.basis_apply ℚ g₀,
        b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hne.symm, smul_zero, smul_zero]
  have hann1 : N₁.dualAnnihilator = W₀ := by
    apply TauCeti.Subcomodule.ext
    intro φ
    rw [TauCeti.Subcomodule.mem_dualAnnihilator, mem_zmod2DualGroupLikeSubcomodule hfin]
    constructor
    · intro h
      refine ⟨φ (MonoidAlgebra.single g₀ 1), b.ext fun g ↦ ?_⟩
      rcases zmod2_elem_cases g with rfl | rfl
      · rw [LinearMap.smul_apply, b.coord_apply, b.repr_self, Finsupp.single_eq_same,
          smul_eq_mul, mul_one, MonoidAlgebra.basis_apply]
      · have hm : MonoidAlgebra.single g₁ (1 : ℚ) ∈ N₁ :=
          (mem_zmod2GroupLikeSubcomodule g₁ _).mpr ⟨1, one_smul _ _⟩
        rw [MonoidAlgebra.basis_apply, h _ hm, LinearMap.smul_apply,
          ← MonoidAlgebra.basis_apply ℚ g₁, b.coord_apply, b.repr_self,
          Finsupp.single_eq_of_ne hne, smul_zero]
    · rintro ⟨r, rfl⟩ m hm
      rcases (mem_zmod2GroupLikeSubcomodule g₁ m).mp hm with ⟨s, rfl⟩
      rw [map_smul, LinearMap.smul_apply, ← MonoidAlgebra.basis_apply ℚ g₁,
        b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hne, smul_zero, smul_zero]
  have hW₀bot : ⊥ < W₀ := by
    rw [← hann1]
    exact bot_lt_iff_ne_bot.mpr (mt TauCeti.Subcomodule.dualAnnihilator_eq_bot_iff.mp hN₁top.ne)
  have hW₀top : W₀ < ⊤ := by
    rw [← hann1]
    exact lt_top_iff_ne_top.mpr (mt TauCeti.Subcomodule.dualAnnihilator_eq_top_iff.mp hN₁bot.ne')
  have hW₁bot : ⊥ < W₁ := by
    rw [← hann0]
    exact bot_lt_iff_ne_bot.mpr (mt TauCeti.Subcomodule.dualAnnihilator_eq_bot_iff.mp hN₀top.ne)
  have hW₁top : W₁ < ⊤ := by
    rw [← hann0]
    exact lt_top_iff_ne_top.mpr (mt TauCeti.Subcomodule.dualAnnihilator_eq_top_iff.mp hN₀bot.ne')
  have hsup : N₀ ⊔ N₁ = ⊤ := by
    apply top_unique
    intro x _
    let _ : Fintype (Multiplicative (ZMod 2)) :=
      Fintype.ofEquiv (ZMod 2) Multiplicative.toAdd.symm
    have hsum : x = b.repr x g₀ • MonoidAlgebra.single g₀ 1 +
        b.repr x g₁ • MonoidAlgebra.single g₁ 1 := by
      have hr : ∑ i : Multiplicative (ZMod 2), b.repr x i • b i = x := b.sum_repr x
      have hpair : ∑ i : Multiplicative (ZMod 2), b.repr x i • b i =
          b.repr x g₀ • b g₀ + b.repr x g₁ • b g₁ := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ) (fun i ↦ i = g₀)]
        have hleft : ∑ i ∈ Finset.univ.filter (fun i ↦ i = g₀), b.repr x i • b i =
            b.repr x g₀ • b g₀ := by
          simp [Finset.filter_eq']
        have hright : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i = g₀), b.repr x i • b i =
            b.repr x g₁ • b g₁ := by
          have hfilt : Finset.univ.filter (fun i : Multiplicative (ZMod 2) ↦ ¬ i = g₀) =
              {g₁} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            rcases zmod2_elem_cases i with rfl | rfl
            · exact ⟨fun h ↦ (h rfl).elim, fun h ↦ (hne h).elim⟩
            · exact ⟨fun _ ↦ rfl, fun _ ↦ hne.symm⟩
          rw [hfilt, Finset.sum_singleton]
        rw [hleft, hright]
      have hxpair : x = b.repr x g₀ • b g₀ + b.repr x g₁ • b g₁ := hr.symm.trans hpair
      simpa only [b, MonoidAlgebra.basis_apply] using hxpair
    rw [hsum]
    exact TauCeti.Subcomodule.mem_sup.mpr
      ⟨b.repr x g₀ • MonoidAlgebra.single g₀ 1,
        (mem_zmod2GroupLikeSubcomodule g₀ _).mpr ⟨_, rfl⟩,
        b.repr x g₁ • MonoidAlgebra.single g₁ 1,
        (mem_zmod2GroupLikeSubcomodule g₁ _).mpr ⟨_, rfl⟩, rfl⟩
  have hnotle : ¬ (N₁ ≤ N₀) := fun h ↦
    h01 (h ((mem_zmod2GroupLikeSubcomodule g₁ _).mpr ⟨1, one_smul _ _⟩))
  have hrev : (N₀.dualAnnihilator ≤ N₁.dualAnnihilator ↔ N₁ ≤ N₀) :=
    TauCeti.Subcomodule.dualAnnihilator_le_dualAnnihilator_iff
  refine ⟨N₀, N₁, W₀, W₁, ⟨hN₀bot, hN₀top⟩, ⟨hN₁bot, hN₁top⟩, ⟨hW₀bot, hW₀top⟩,
    ⟨hW₁bot, hW₁top⟩, hann0, hann1,
    TauCeti.Subcomodule.dualAnnihilator_dualCoannihilator N₀, hsup, hrev, hnotle,
    fun h ↦ hnotle (hrev.mp h)⟩

end ZMod2Witness

end Algebra.SubcomodBicrossedInterop
