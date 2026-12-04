/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.SetTheory.Cardinal.Order
import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Subgroups of Free Abelian Groups and Splitting via Free-Group Abelianizations

This module packages arbitrary-rank Dedekind freeness for additive subgroups of `I →₀ ℤ`, the
canonical multiplicative equivalence `FreeGroup.abelianizationEquivFinsupp` identifying
`Abelianization (FreeGroup I)` with `Multiplicative (I →₀ ℤ)`, and the resulting section and
complement splitting theorems for abelian groups whose quotients embed into
`Abelianization (FreeGroup I)`.

## Main Results

* `AddSubgroup.exists_basis_finsupp_int` and `AddSubgroup.exists_addEquiv_finsupp_int`: every
  additive subgroup of `I →₀ ℤ` admits a `ℤ`-basis indexed by a subset `J : Set I` and is
  additively equivalent to `J →₀ ℤ`.
* `AddSubgroup.exists_section_of_injective_finsupp_int`: every surjection `A →+ B` of additive
  abelian groups splits whenever `B` embeds into `I →₀ ℤ`.
* `FreeGroup.abelianizationEquivFinsupp`: the canonical multiplicative equivalence
  `Abelianization (FreeGroup I) ≃* Multiplicative (I →₀ ℤ)`.
* `FreeGroup.exists_section_of_injective_abelianization`: every surjection `A →* B` from a
  commutative group splits whenever `B` embeds into `Abelianization (FreeGroup I)`.
* `FreeGroup.exists_complement_of_quotient_injective_abelianization`,
  `FreeGroup.exists_complement_of_ker_eq`, and `FreeGroup.exists_complement_in_comm_subgroup`:
  splitting of kernels and commutator intersections inside abelian subgroups via maps into
  `Abelianization (FreeGroup I)`.
* `FreeGroup.surjective_lift_id`: every group is a quotient of the free group on its underlying
  type via `FreeGroup.lift id`.
-/

public section

open scoped Cardinal

universe u v w

namespace AddSubgroup

/-- Every additive subgroup of a free abelian group `I →₀ ℤ` of arbitrary rank admits a `ℤ`-basis
indexed by a subset `J : Set I`. -/
theorem exists_basis_finsupp_int {I : Type u} (S : AddSubgroup (I →₀ ℤ)) :
    ∃ J : Set I, Nonempty (Module.Basis J ℤ S.toIntSubmodule) := by
  have : Module.Free ℤ S.toIntSubmodule :=
    Submodule.free_of_isPrincipalIdealRing S.toIntSubmodule
  let b := Module.Free.chooseBasis ℤ S.toIntSubmodule
  have hcard : #(Module.Free.ChooseBasisIndex ℤ S.toIntSubmodule) ≤ #I := by
    calc
      #(Module.Free.ChooseBasisIndex ℤ S.toIntSubmodule)
          = Module.rank ℤ S.toIntSubmodule := b.mk_eq_rank''
      _ ≤ Module.rank ℤ (I →₀ ℤ) := Submodule.rank_le S.toIntSubmodule
      _ = #I := by simp
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hcard
  refine ⟨Set.range f, ⟨b.reindex (Equiv.ofInjective f f.injective)⟩⟩

/-- Every additive subgroup `S` of a free abelian group `I →₀ ℤ` of arbitrary rank is additively
equivalent to `J →₀ ℤ` for some subset `J : Set I`. -/
theorem exists_addEquiv_finsupp_int {I : Type u} (S : AddSubgroup (I →₀ ℤ)) :
    ∃ J : Set I, Nonempty (S ≃+ (J →₀ ℤ)) := by
  obtain ⟨J, ⟨b⟩⟩ := exists_basis_finsupp_int S
  exact ⟨J, ⟨b.repr.toAddEquiv⟩⟩

/-- Every surjective homomorphism `π : A →+ B` of additive abelian groups admits a section
whenever `B` embeds into a free abelian group `I →₀ ℤ`. -/
theorem exists_section_of_injective_finsupp_int {I : Type u} {A : Type v} {B : Type w}
    [AddCommGroup A] [AddCommGroup B] (π : A →+ B) (hπ : Function.Surjective π)
    (ι : B →+ (I →₀ ℤ)) (hι : Function.Injective ι) :
    ∃ s : B →+ A, π.comp s = AddMonoidHom.id B := by
  have : Module.Free ℤ B :=
    Module.Free.of_injective_of_projective_of_isPrincipalIdealRing ι.toIntLinearMap hι
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π.toIntLinearMap LinearMap.id hπ
  refine ⟨s.toAddMonoidHom, ?_⟩
  ext b
  exact LinearMap.congr_fun hs b

end AddSubgroup

namespace FreeGroup

/-- The canonical multiplicative equivalence between the abelianization of `FreeGroup I` and
`Multiplicative (I →₀ ℤ)`, sending the class of generator `FreeGroup.of i` to
`Multiplicative.ofAdd (Finsupp.single i 1)`. -/
noncomputable def abelianizationEquivFinsupp (I : Type u) :
    Group.Abelianization (FreeGroup I) ≃* Multiplicative (I →₀ ℤ) :=
  let toFun : Group.Abelianization (FreeGroup I) →* Multiplicative (I →₀ ℤ) :=
    Group.Abelianization.lift
      (FreeGroup.lift fun i ↦ Multiplicative.ofAdd (Finsupp.single i (1 : ℤ)))
  let invAdd : (I →₀ ℤ) →+ Additive (Group.Abelianization (FreeGroup I)) :=
    (FreeAbelianGroup.lift fun i ↦
      Additive.ofMul (Group.Abelianization.of (FreeGroup.of i))).comp Finsupp.toFreeAbelianGroup
  let invFun : Multiplicative (I →₀ ℤ) →* Group.Abelianization (FreeGroup I) :=
    AddMonoidHom.toMultiplicativeLeft invAdd
  { toFun := toFun
    invFun := invFun
    left_inv := fun x ↦ by
      have hcomp : invFun.comp toFun = MonoidHom.id (Group.Abelianization (FreeGroup I)) := by
        apply Group.Abelianization.hom_ext
        apply FreeGroup.ext_hom
        intro i
        simp [toFun, invFun, invAdd, Finsupp.toFreeAbelianGroup_single]
      exact DFunLike.congr_fun hcomp x
    right_inv := fun y ↦ by
      have hcomp : toFun.comp invFun = MonoidHom.id (Multiplicative (I →₀ ℤ)) := by
        apply AddMonoidHom.toMultiplicative.symm.injective
        apply Finsupp.addHom_ext'
        intro i
        apply AddMonoidHom.ext_int
        change Multiplicative.toAdd (toFun (invFun (Multiplicative.ofAdd (Finsupp.single i 1)))) =
          Finsupp.single i 1
        simp [toFun, invFun, invAdd, Finsupp.toFreeAbelianGroup_single]
      exact DFunLike.congr_fun hcomp y
    map_mul' := toFun.map_mul }

/-- The underlying homomorphism of `abelianizationEquivFinsupp I` is the universal lift sending
each generator `FreeGroup.of i` to `Multiplicative.ofAdd (Finsupp.single i 1)`. -/
theorem abelianizationEquivFinsupp_toMonoidHom (I : Type u) :
    (abelianizationEquivFinsupp I).toMonoidHom =
      Group.Abelianization.lift
        (FreeGroup.lift fun i ↦ Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))) := by
  rfl

/-- `abelianizationEquivFinsupp` sends the abelianized generator `FreeGroup.of i` to the basis
element `Multiplicative.ofAdd (Finsupp.single i 1)`. -/
@[simp, grind =]
theorem abelianizationEquivFinsupp_of {I : Type u} (i : I) :
    abelianizationEquivFinsupp I (Group.Abelianization.of (FreeGroup.of i)) =
      Multiplicative.ofAdd (Finsupp.single i 1) := by
  simp [abelianizationEquivFinsupp]

/-- The inverse of `abelianizationEquivFinsupp` sends `Multiplicative.ofAdd (Finsupp.single i n)`
to `Abelianization.of (FreeGroup.of i) ^ n`. -/
@[simp, grind =]
theorem abelianizationEquivFinsupp_symm_single {I : Type u} (i : I) (n : ℤ) :
    (abelianizationEquivFinsupp I).symm (Multiplicative.ofAdd (Finsupp.single i n)) =
      Group.Abelianization.of (FreeGroup.of i) ^ n := by
  simp [abelianizationEquivFinsupp, Finsupp.toFreeAbelianGroup_single]

/-- Every surjective group homomorphism `π : A →* B` from a commutative group splits whenever `B`
embeds into `Abelianization (FreeGroup I)`. -/
theorem exists_section_of_injective_abelianization {I : Type u} {A : Type v} {B : Type w}
    [Group A] [IsMulCommutative A] [Group B] (π : A →* B) (hπ : Function.Surjective π)
    (ι : B →* Group.Abelianization (FreeGroup I)) (hι : Function.Injective ι) :
    ∃ s : B →* A, π.comp s = MonoidHom.id B := by
  let _ : CommGroup A :=
    { ‹Group A› with mul_comm := fun x y ↦ IsMulCommutative.is_comm.comm x y }
  let _ : CommGroup B :=
    { ‹Group B› with
      mul_comm := fun x y ↦ by
        obtain ⟨a, rfl⟩ := hπ x
        obtain ⟨b, rfl⟩ := hπ y
        rw [← π.map_mul, IsMulCommutative.is_comm.comm a b, π.map_mul] }
  let ι' : Additive B →+ (I →₀ ℤ) :=
    MonoidHom.toAdditiveLeft ((abelianizationEquivFinsupp I).toMonoidHom.comp ι)
  have hι' : Function.Injective ι' :=
    (abelianizationEquivFinsupp I).injective.comp hι
  obtain ⟨s, hs⟩ :=
    AddSubgroup.exists_section_of_injective_finsupp_int
      (MonoidHom.toAdditive π) hπ ι' hι'
  refine ⟨MonoidHom.toAdditive.symm s, ?_⟩
  ext b
  exact DFunLike.congr_fun hs (Additive.ofMul b)

/-- If a quotient `A ⧸ K` of a commutative group `A` embeds into `Abelianization (FreeGroup I)`,
then `K` admits a complement subgroup `B` in `A`. -/
theorem exists_complement_of_quotient_injective_abelianization {I : Type u} {A : Type v}
    [Group A] [IsMulCommutative A] (K : Subgroup A)
    (ι : A ⧸ K →* Group.Abelianization (FreeGroup I)) (hι : Function.Injective ι) :
    ∃ B : Subgroup A, K ⊓ B = ⊥ ∧ K ⊔ B = ⊤ := by
  obtain ⟨s, hs⟩ :=
    exists_section_of_injective_abelianization
      (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K) ι hι
  refine ⟨s.range, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro x ⟨hxK, q, rfl⟩
    have hq : q = 1 := by
      have h1 : QuotientGroup.mk' K (s q) = 1 := (QuotientGroup.eq_one_iff (s q)).mpr hxK
      simpa [MonoidHom.comp_apply] using (DFunLike.congr_fun hs q).symm.trans h1
    simp [hq]
  · rw [eq_top_iff]
    intro a _
    let b : A := s (QuotientGroup.mk' K a)
    have hb : b ∈ s.range := ⟨QuotientGroup.mk' K a, rfl⟩
    have hab : a * b⁻¹ ∈ K := by
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' K (a * b⁻¹) = 1
      rw [(QuotientGroup.mk' K).map_mul, (QuotientGroup.mk' K).map_inv]
      have hsb : QuotientGroup.mk' K b = QuotientGroup.mk' K a :=
        DFunLike.congr_fun hs (QuotientGroup.mk' K a)
      rw [hsb, mul_inv_cancel]
    have hdecomp : (a * b⁻¹) * b = a := inv_mul_cancel_right a b
    rw [← hdecomp]
    exact Subgroup.mul_mem_sup hab hb

/-- For any homomorphism `φ : G →* Abelianization (FreeGroup I)` and any abelian subgroup `A ≤ G`,
the intersection `A ⊓ φ.ker` admits a complement `B ≤ A` inside `A`. -/
theorem exists_complement_of_ker_eq {I : Type u} {G : Type v} [Group G]
    (φ : G →* Group.Abelianization (FreeGroup I)) (A : Subgroup G) [IsMulCommutative A] :
    ∃ B : Subgroup G, B ≤ A ∧ (A ⊓ φ.ker) ⊓ B = ⊥ ∧ (A ⊓ φ.ker) ⊔ B = A := by
  let ψ : A →* Group.Abelianization (FreeGroup I) := φ.comp A.subtype
  obtain ⟨B₀, hinf, hsup⟩ :=
    exists_complement_of_quotient_injective_abelianization
      ψ.ker (QuotientGroup.kerLift ψ) (QuotientGroup.kerLift_injective ψ)
  refine ⟨B₀.map A.subtype, Subgroup.map_subtype_le B₀, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro g ⟨⟨hgA, hgker⟩, ⟨a, haB₀, rfl⟩⟩
    have haKer : a ∈ ψ.ker := hgker
    have haBot : a ∈ ψ.ker ⊓ B₀ := ⟨haKer, haB₀⟩
    rw [hinf] at haBot
    exact congrArg Subtype.val haBot
  · refine le_antisymm (sup_le inf_le_left (Subgroup.map_subtype_le B₀)) ?_
    intro g hgA
    have hmem : (⟨g, hgA⟩ : A) ∈ ψ.ker ⊔ B₀ := by
      rw [hsup]
      trivial
    have hmap : A.subtype ⟨g, hgA⟩ ∈ (ψ.ker ⊔ B₀).map A.subtype :=
      Subgroup.mem_map_of_mem A.subtype hmem
    rw [Subgroup.map_sup] at hmap
    have hle : ψ.ker.map A.subtype ⊔ B₀.map A.subtype ≤ (A ⊓ φ.ker) ⊔ B₀.map A.subtype := by
      refine sup_le_sup ?_ le_rfl
      rintro x ⟨a, ha, rfl⟩
      exact ⟨a.2, ha⟩
    exact hle hmap

/-- If `φ : G →* Abelianization (FreeGroup I)` has kernel equal to `commutator G`, then for every
abelian subgroup `A ≤ G` the intersection `A ⊓ commutator G` admits a complement `B ≤ A` inside
`A`. -/
theorem exists_complement_in_comm_subgroup {I : Type u} {G : Type v} [Group G]
    (φ : G →* Group.Abelianization (FreeGroup I)) (hker : φ.ker = _root_.commutator G)
    (A : Subgroup G) [IsMulCommutative A] :
    ∃ B : Subgroup G, B ≤ A ∧
      (A ⊓ _root_.commutator G) ⊓ B = ⊥ ∧ (A ⊓ _root_.commutator G) ⊔ B = A := by
  simpa [hker] using exists_complement_of_ker_eq φ A

/-- Every group `G` is a quotient of `FreeGroup G` via `FreeGroup.lift id`. -/
theorem surjective_lift_id (G : Type u) [Group G] :
    Function.Surjective (FreeGroup.lift (id : G → G)) :=
  fun g ↦ ⟨FreeGroup.of g, by simp⟩

end FreeGroup
