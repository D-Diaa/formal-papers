/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.PFun

import Mathlib.Data.Fintype.BigOperators

/-!
# Partial Transformation Monoids and Green's Relations

This module formalizes the partial transformation monoid $\mathcal{P}(X)$
(`Semigroup.PFunTrans X`) of all partial self-maps $\rho : X \rightharpoonup X$ under
diagram-order composition, together with its algebraic structure, idempotents, von Neumann
regularity, Green's relations, and concrete separation witnesses, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Carrier and algebraic structure (`Semigroup.PFunTrans`)**:
   - Partial self-maps `PFunTrans X` equipped with diagram-order multiplication
     $(\rho \sigma)(x) = \sigma(\rho(x))$, identity $1_X = \mathrm{id}_X$, and absorbing zero $0$
     (the empty partial map), forming a `MonoidWithZero` (hence `Monoid`, `SemigroupWithZero`, and
     `MulZeroOneClass`).
   - Domain (`PFunTrans.dom`), range (`PFunTrans.ran`), kernel relation
     (`PFunTrans.kerRel`), fixed-point set (`PFunTrans.fixedPoints`), and classical
     equivalence `PFunTrans.equivFunOption` with $X \to \mathrm{Option}\,X$, yielding
     `Finite` and `Fintype` instances.
2. **Idempotents, regularity, and Green's relations**:
   - Idempotent characterization (`PFunTrans.isIdempotentElem_iff`): $\rho^2 = \rho$ if and
     only if every value in $\mathrm{im}(\rho)$ is fixed by $\rho$.
   - Von Neumann regularity (`PFunTrans.isRegular`): $\mathcal{P}(X)$ is regular for every
     type $X$.
   - Green's $\mathcal{L}$-preorder and $\mathcal{L}$-equivalence (`PFunTrans.greenLLE_iff`,
     `PFunTrans.greenL_iff`): $\rho \le_{\mathcal{L}} \sigma \iff \mathrm{im}(\rho) \subseteq
     \mathrm{im}(\sigma)$ and $\rho \mathrel{\mathcal{L}} \sigma \iff \mathrm{im}(\rho) =
     \mathrm{im}(\sigma)$.
   - Green's $\mathcal{R}$-preorder, $\mathcal{R}$-equivalence, and $\mathcal{H}$-equivalence
     (`PFunTrans.greenRLE_iff`, `PFunTrans.greenR_iff`,
     `PFunTrans.greenR_iff_dom_and_ker`, `PFunTrans.greenH_iff`): characterization of
     $\le_{\mathcal{R}}$, $\mathcal{R}$, and $\mathcal{H}$ via domains and kernel relations.
3. **Concrete `[Nontrivial]` separation witnesses**:
   - Explicit witnesses on `PFunTrans (Fin 2)` separating $\mathcal{L}$, $\mathcal{R}$, and
     $\mathcal{D}$, and witnessing nontriviality and regularity.

## Main definitions

- `Semigroup.PFunTrans`: partial transformation monoid $\mathcal{P}(X)$ on a type `X`.
- `Semigroup.PFunTrans.instMonoid`, `Semigroup.PFunTrans.instZero`,
  `Semigroup.PFunTrans.instInhabited`, `Semigroup.PFunTrans.instMonoidWithZero`:
  algebraic instances on `PFunTrans X` under diagram-order composition.
- `Semigroup.PFunTrans.dom`, `Semigroup.PFunTrans.ran`, `Semigroup.PFunTrans.kerRel`,
  `Semigroup.PFunTrans.fixedPoints`: domain, range, kernel relation, and fixed-point set.
- `Semigroup.PFunTrans.equivFunOption`, `Semigroup.PFunTrans.instFinite`,
  `Semigroup.PFunTrans.instFintype`: equivalence with `X → Option X` and finiteness instances.

## Main results

- `Semigroup.PFunTrans.card_partialTrans`: $|\mathcal{P}(X)| = (|X| + 1)^{|X|}$ for finite `X`.
- `Semigroup.PFunTrans.isIdempotentElem_iff`,
  `Semigroup.PFunTrans.isIdempotentElem_iff_ran_subset_fixedPoints`,
  `Semigroup.PFunTrans.IsIdempotentElem.ran_subset_dom`: idempotent characterizations.
- `Semigroup.PFunTrans.isRegular`: von Neumann regularity of `PFunTrans X`.
- `Semigroup.PFunTrans.greenLLE_iff`, `Semigroup.PFunTrans.greenL_iff`,
  `Semigroup.PFunTrans.greenRLE_iff`, `Semigroup.PFunTrans.greenRLE_iff_dom_and_eq`,
  `Semigroup.PFunTrans.greenR_iff`, `Semigroup.PFunTrans.greenR_iff_dom_and_ker`,
  `Semigroup.PFunTrans.greenH_iff`: characterizations of Green's relations on `PFunTrans X`.
- `Semigroup.nontrivial_partialTrans_fin2`, `Semigroup.isRegular_partialTrans_fin2`,
  `Semigroup.exists_greenL_and_not_greenR_partialTrans_fin2`,
  `Semigroup.exists_greenR_and_not_greenL_partialTrans_fin2`,
  `Semigroup.exists_greenD_and_not_greenL_and_not_greenR_partialTrans_fin2`:
  concrete separation witnesses on `PFunTrans (Fin 2)`.

## References

- J. M. Howie, *Fundamentals of Semigroup Theory* (1995), London Mathematical Society Monographs,
  New Series 12, Chapters 2 and 3, ISBN 0-19-851194-9.
- O. Ganyushkin and V. Mazorchuk, *Classical Finite Transformation Semigroups: An Introduction*
  (2009), Algebra and Applications 9, Chapters 2 and 3, doi:10.1007/978-1-84800-281-4, ISBN
  978-1-84800-280-7.

## Tags

partial transformation monoid, semigroup, Green's relations, regular semigroup, idempotent
-/

public section

namespace Semigroup

/-! ### 1. Carrier, Algebraic Instances, and Basic Operations -/

/-- The partial transformation monoid $\mathcal{P}(X)$ of partial self-maps on a type $X$,
equipped with diagram-order composition $(\rho \sigma)(x) = \sigma(\rho(x))$. -/
@[ext] structure PFunTrans (X : Type*) where
  /-- The underlying partial function `X →. X`. -/
  toPFun : X →. X

namespace PFunTrans

section CarrierAndInstances

variable {X : Type*}

/-- Accessing `toPFun` on `PFunTrans.mk f` returns `f`. -/
lemma mk_toPFun (f : X →. X) : (⟨f⟩ : PFunTrans X).toPFun = f := rfl

/-- Graph-membership extensionality for `PFunTrans X`. -/
theorem ext_mem {ρ σ : PFunTrans X}
    (h : ∀ x y : X, y ∈ ρ.toPFun x ↔ y ∈ σ.toPFun x) : ρ = σ :=
  PFunTrans.ext (PFun.ext h)

/-- Graph-membership extensionality equivalence for `PFunTrans X`. -/
theorem ext_iff_mem {ρ σ : PFunTrans X} :
    ρ = σ ↔ ∀ x y : X, y ∈ ρ.toPFun x ↔ y ∈ σ.toPFun x :=
  ⟨fun h _ _ ↦ h ▸ Iff.rfl, ext_mem⟩

/-- Monoid structure on `PFunTrans X` under diagram-order composition
`(ρ * σ).toPFun = PFun.comp σ.toPFun ρ.toPFun` and identity `1 = ⟨PFun.id X⟩`. -/
instance instMonoid (X : Type*) : Monoid (PFunTrans X) where
  mul ρ σ := ⟨PFun.comp σ.toPFun ρ.toPFun⟩
  mul_assoc ρ σ τ := PFunTrans.ext (PFun.comp_assoc τ.toPFun σ.toPFun ρ.toPFun).symm
  one := ⟨PFun.id X⟩
  one_mul ρ := PFunTrans.ext (PFun.comp_id ρ.toPFun)
  mul_one ρ := PFunTrans.ext (PFun.id_comp ρ.toPFun)

/-- Absorbing zero element `0` on `PFunTrans X`, given by the everywhere-undefined partial
map. -/
instance instZero (X : Type*) : Zero (PFunTrans X) :=
  ⟨⟨fun _ ↦ Part.none⟩⟩

/-- Canonical `Inhabited` instance on `PFunTrans X` given by `1`. -/
instance instInhabited (X : Type*) : Inhabited (PFunTrans X) := ⟨1⟩

/-- The underlying partial function of a product `ρ * σ` is `PFun.comp σ.toPFun ρ.toPFun`. -/
@[grind =]
theorem mul_toPFun (ρ σ : PFunTrans X) :
    (ρ * σ).toPFun = PFun.comp σ.toPFun ρ.toPFun := rfl

/-- The underlying partial function of `1 : PFunTrans X` is `PFun.id X`. -/
@[grind =]
theorem one_toPFun (X : Type*) : (1 : PFunTrans X).toPFun = PFun.id X := rfl

/-- The underlying partial function of `0 : PFunTrans X` is `fun _ ↦ Part.none`. -/
@[grind =]
theorem zero_toPFun (X : Type*) :
    (0 : PFunTrans X).toPFun = fun _ ↦ Part.none := rfl

/-- Graph membership in a diagram-order product `ρ * σ`. -/
@[simp, grind =]
theorem mem_mul_iff {ρ σ : PFunTrans X} {x y : X} :
    y ∈ (ρ * σ).toPFun x ↔ ∃ z : X, z ∈ ρ.toPFun x ∧ y ∈ σ.toPFun z :=
  ⟨fun ⟨⟨hx, hz⟩, h⟩ ↦ ⟨_, ⟨hx, rfl⟩, ⟨hz, h⟩⟩, fun ⟨_, h₁, h₂⟩ ↦ Part.mem_bind h₁ h₂⟩

/-- Graph membership in the identity partial transformation `1`. -/
@[simp, grind =]
theorem mem_one_iff {x y : X} : y ∈ (1 : PFunTrans X).toPFun x ↔ y = x := by
  simp only [one_toPFun, PFun.id_apply, Part.mem_some_iff]

/-- Graph membership in the empty partial transformation `0` is always false. -/
@[simp, grind =]
theorem mem_zero_iff {x y : X} : y ∈ (0 : PFunTrans X).toPFun x ↔ False := by
  simp only [zero_toPFun, Part.notMem_none]

/-- `MonoidWithZero` (hence `SemigroupWithZero` and `MulZeroOneClass`) structure on
`PFunTrans X`. -/
instance instMonoidWithZero (X : Type*) : MonoidWithZero (PFunTrans X) where
  zero_mul ρ := ext_mem fun x y ↦ by simp only [mem_mul_iff, mem_zero_iff, false_and, exists_false]
  mul_zero ρ := ext_mem fun x y ↦ by simp only [mem_mul_iff, mem_zero_iff, and_false, exists_false]

end CarrierAndInstances

section DomainRangeKernelAndFintype

variable {X : Type*}

/-- The domain $\mathrm{dom}(\rho) = \{x \in X \mid \rho(x)\text{ is defined}\}$ of a partial
transformation $\rho \in \mathcal{P}(X)$. -/
@[expose] def dom (ρ : PFunTrans X) : Set X := ρ.toPFun.Dom

/-- Definitional unfolding of `PFunTrans.dom`. -/
lemma dom_def (ρ : PFunTrans X) : ρ.dom = ρ.toPFun.Dom := rfl

/-- Membership in `ρ.dom` holds iff `ρ` is defined at `x`. -/
@[simp, grind =]
theorem mem_dom_iff {ρ : PFunTrans X} {x : X} :
    x ∈ ρ.dom ↔ ∃ y : X, y ∈ ρ.toPFun x :=
  PFun.mem_dom ρ.toPFun x

/-- The range $\mathrm{im}(\rho) = \{y \in X \mid \exists x \in \mathrm{dom}(\rho),\;
\rho(x) = y\}$ of a partial transformation $\rho \in \mathcal{P}(X)$. -/
@[expose] def ran (ρ : PFunTrans X) : Set X := ρ.toPFun.ran

/-- Definitional unfolding of `PFunTrans.ran`. -/
lemma ran_def (ρ : PFunTrans X) : ρ.ran = ρ.toPFun.ran := rfl

/-- Membership in `ρ.ran` holds iff `y` lies in the image of `ρ`. -/
@[simp, grind =]
theorem mem_ran_iff {ρ : PFunTrans X} {y : X} :
    y ∈ ρ.ran ↔ ∃ x : X, y ∈ ρ.toPFun x := Iff.rfl

/-- The kernel relation $\ker(\rho) = \{(x, y) \in \mathrm{dom}(\rho) \times \mathrm{dom}(\rho)
\mid \rho(x) = \rho(y)\}$ of a partial transformation $\rho \in \mathcal{P}(X)$. -/
@[expose] def kerRel (ρ : PFunTrans X) (x y : X) : Prop :=
  ∃ z : X, z ∈ ρ.toPFun x ∧ z ∈ ρ.toPFun y

/-- Definitional unfolding of `PFunTrans.kerRel`. -/
lemma kerRel_def (ρ : PFunTrans X) (x y : X) :
    ρ.kerRel x y = ∃ z : X, z ∈ ρ.toPFun x ∧ z ∈ ρ.toPFun y := rfl

/-- Characterization of `PFunTrans.kerRel`. -/
@[simp, grind =]
theorem mem_kerRel_iff {ρ : PFunTrans X} {x y : X} :
    ρ.kerRel x y ↔ ∃ z : X, z ∈ ρ.toPFun x ∧ z ∈ ρ.toPFun y := Iff.rfl

/-- Symmetry of `PFunTrans.kerRel`. -/
theorem kerRel_symm {ρ : PFunTrans X} {x y : X} (h : ρ.kerRel x y) : ρ.kerRel y x :=
  let ⟨z, hzx, hzy⟩ := h; ⟨z, hzy, hzx⟩

/-- Transitivity of `PFunTrans.kerRel`. -/
theorem kerRel_trans {ρ : PFunTrans X} {x y z : X}
    (hxy : ρ.kerRel x y) (hyz : ρ.kerRel y z) : ρ.kerRel x z := by
  obtain ⟨w₁, hwx, hwy₁⟩ := hxy
  obtain ⟨w₂, hwy₂, hwz⟩ := hyz
  obtain rfl := Part.mem_unique hwy₁ hwy₂
  exact ⟨w₁, hwx, hwz⟩

/-- Reflexivity of `ρ.kerRel` at `x` is equivalent to `x ∈ ρ.dom`. -/
@[grind =]
theorem kerRel_self_iff {ρ : PFunTrans X} {x : X} : ρ.kerRel x x ↔ x ∈ ρ.dom := by
  simp only [mem_kerRel_iff, and_self, mem_dom_iff]

/-- When `x ∈ ρ.dom`, `ρ.kerRel x y` is equivalent to `ρ.toPFun x = ρ.toPFun y`. -/
theorem kerRel_iff_eq_of_mem_dom {ρ : PFunTrans X} {x y : X}
    (hx : x ∈ ρ.dom) : ρ.kerRel x y ↔ ρ.toPFun x = ρ.toPFun y := by
  refine ⟨fun ⟨z, hzx, hzy⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact (Part.eq_some_iff.mpr hzx).trans (Part.eq_some_iff.mpr hzy).symm
  · obtain ⟨z, hzx⟩ := mem_dom_iff.mp hx
    exact ⟨z, hzx, h ▸ hzx⟩

/-- The fixed-point set $\mathrm{Fix}(\rho) = \{x \in \mathrm{dom}(\rho) \mid \rho(x) = x\}$ of a
partial transformation $\rho \in \mathcal{P}(X)$. -/
@[expose] def fixedPoints (ρ : PFunTrans X) : Set X := {x : X | x ∈ ρ.toPFun x}

/-- Definitional unfolding of `PFunTrans.fixedPoints`. -/
lemma fixedPoints_def (ρ : PFunTrans X) :
    ρ.fixedPoints = {x : X | x ∈ ρ.toPFun x} := rfl

/-- Membership in `ρ.fixedPoints` holds iff `x ∈ ρ.toPFun x`. -/
@[simp, grind =]
theorem mem_fixedPoints_iff {ρ : PFunTrans X} {x : X} :
    x ∈ ρ.fixedPoints ↔ x ∈ ρ.toPFun x := Iff.rfl

/-- The domain of the identity partial transformation `1` is `Set.univ`. -/
@[simp, grind =]
theorem dom_one (X : Type*) : (1 : PFunTrans X).dom = Set.univ := by
  ext x; simp only [mem_dom_iff, mem_one_iff, exists_eq, Set.mem_univ]

/-- The range of the identity partial transformation `1` is `Set.univ`. -/
@[simp, grind =]
theorem ran_one (X : Type*) : (1 : PFunTrans X).ran = Set.univ := by
  ext y; simp only [mem_ran_iff, mem_one_iff, exists_eq', Set.mem_univ]

/-- The domain of the empty partial transformation `0` is `∅`. -/
@[simp, grind =]
theorem dom_zero (X : Type*) : (0 : PFunTrans X).dom = ∅ := by
  ext x; simp only [mem_dom_iff, mem_zero_iff, exists_false, Set.mem_empty_iff_false]

/-- The range of the empty partial transformation `0` is `∅`. -/
@[simp, grind =]
theorem ran_zero (X : Type*) : (0 : PFunTrans X).ran = ∅ := by
  ext y; simp only [mem_ran_iff, mem_zero_iff, exists_false, Set.mem_empty_iff_false]

/-- The domain of `ρ * σ` is the preimage of `σ.dom` under `ρ`. -/
theorem dom_mul (ρ σ : PFunTrans X) : (ρ * σ).dom = ρ.toPFun.preimage σ.dom := by
  ext x
  simp only [mem_dom_iff, mem_mul_iff, PFun.mem_preimage]
  exact ⟨fun ⟨y, z, hxz, hzy⟩ ↦ ⟨z, ⟨y, hzy⟩, hxz⟩, fun ⟨z, ⟨y, hzy⟩, hxz⟩ ↦ ⟨y, z, hxz, hzy⟩⟩

/-- The range of `ρ * σ` is the image of `ρ.ran` under `σ`. -/
theorem ran_mul (ρ σ : PFunTrans X) : (ρ * σ).ran = σ.toPFun.image ρ.ran := by
  ext y
  simp only [mem_ran_iff, mem_mul_iff, PFun.mem_image]
  exact ⟨fun ⟨x, z, hxz, hzy⟩ ↦ ⟨z, ⟨x, hxz⟩, hzy⟩, fun ⟨z, ⟨x, hxz⟩, hzy⟩ ↦ ⟨x, z, hxz, hzy⟩⟩

/-- The domain of `ρ * σ` is contained in the domain of `ρ`. -/
@[simp]
theorem dom_mul_subset (ρ σ : PFunTrans X) : (ρ * σ).dom ⊆ ρ.dom := fun _ hx ↦ by
  obtain ⟨y, hy⟩ := mem_dom_iff.mp hx
  obtain ⟨z, hxz, -⟩ := mem_mul_iff.mp hy
  exact mem_dom_iff.mpr ⟨z, hxz⟩

/-- The range of `ρ * σ` is contained in the range of `σ`. -/
@[simp]
theorem ran_mul_subset (ρ σ : PFunTrans X) : (ρ * σ).ran ⊆ σ.ran := fun _ hy ↦ by
  obtain ⟨x, hx⟩ := mem_ran_iff.mp hy
  obtain ⟨z, -, hzy⟩ := mem_mul_iff.mp hx
  exact mem_ran_iff.mpr ⟨z, hzy⟩

/-- Classical equivalence between `PFunTrans X` and `X → Option X`. -/
@[expose] noncomputable def equivFunOption (X : Type*) : PFunTrans X ≃ (X → Option X) :=
  ⟨fun (ρ : PFunTrans X) x ↦ Part.equivOption (ρ.toPFun x),
   fun f ↦ ⟨fun x ↦ (Part.equivOption).symm (f x)⟩,
   fun ρ ↦ PFunTrans.ext (funext fun x ↦ (Part.equivOption).symm_apply_apply (ρ.toPFun x)),
   fun f ↦ funext fun x ↦ (Part.equivOption).apply_symm_apply (f x)⟩

/-- Definitional unfolding of `PFunTrans.equivFunOption`. -/
lemma equivFunOption_def (X : Type*) :
    equivFunOption X =
      ⟨fun ρ x ↦ Part.equivOption (ρ.toPFun x),
       fun f ↦ ⟨fun x ↦ (Part.equivOption).symm (f x)⟩,
       fun ρ ↦ PFunTrans.ext (funext fun x ↦ (Part.equivOption).symm_apply_apply (ρ.toPFun x)),
       fun f ↦ funext fun x ↦ (Part.equivOption).apply_symm_apply (f x)⟩ := rfl

/-- Graph membership in `(equivFunOption X).symm f`. -/
@[simp, grind =]
theorem mem_equivFunOption_symm_iff {f : X → Option X} {x y : X} :
    y ∈ ((equivFunOption X).symm f).toPFun x ↔ f x = some y := by
  change y ∈ Part.ofOption (f x) ↔ f x = some y
  rw [Part.mem_ofOption, Option.mem_def]

/-- Evaluation of `equivFunOption X ρ x` equals `some y` iff `y ∈ ρ.toPFun x`. -/
@[simp, grind =]
theorem equivFunOption_apply_eq_some_iff {ρ : PFunTrans X} {x y : X} :
    equivFunOption X ρ x = some y ↔ y ∈ ρ.toPFun x := by
  rw [← Option.mem_def, ← Part.mem_ofOption]
  exact (Part.equivOption.symm_apply_apply (ρ.toPFun x)).symm ▸ Iff.rfl

/-- Evaluation of `equivFunOption X ρ x` equals `none` iff `x ∉ ρ.dom`. -/
@[simp, grind =]
theorem equivFunOption_apply_eq_none_iff {ρ : PFunTrans X} {x : X} :
    equivFunOption X ρ x = none ↔ x ∉ ρ.dom := by
  rw [Option.eq_none_iff_forall_ne_some]
  simp only [ne_eq, equivFunOption_apply_eq_some_iff, mem_dom_iff, not_exists]

/-- `PFunTrans X` is finite whenever `X` is finite. -/
instance instFinite (X : Type*) [Finite X] : Finite (PFunTrans X) :=
  Finite.of_equiv (X → Option X) (equivFunOption X).symm

/-- `Fintype` instance on `PFunTrans X` for finite `X`. -/
noncomputable instance instFintype (X : Type*) [Fintype X] :
    Fintype (PFunTrans X) := by
  classical
  exact Fintype.ofEquiv (X → Option X) (equivFunOption X).symm

/-- Cardinality of `PFunTrans X` for a finite type `X`:
$|\mathcal{P}(X)| = (|X| + 1)^{|X|}$. -/
theorem card_partialTrans (X : Type*) [Fintype X] :
    Fintype.card (PFunTrans X) = (Fintype.card X + 1) ^ Fintype.card X := by
  classical
  rw [Fintype.card_congr (equivFunOption X), Fintype.card_fun, Fintype.card_option]

/-- `PFunTrans X` is nontrivial whenever `X` is nonempty. -/
instance instNontrivial (X : Type*) [Nonempty X] : Nontrivial (PFunTrans X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have hmem : x ∈ (0 : PFunTrans X).toPFun x := h ▸ (mem_one_iff.mpr rfl)
  exact (mem_zero_iff.mp hmem)

end DomainRangeKernelAndFintype

/-! ### 2. Idempotents, Regularity, and Green's Relations -/

section GreenAndRegularity

variable {X : Type*}

/-- A partial transformation $\rho \in \mathcal{P}(X)$ is idempotent ($\rho^2 = \rho$) if and only
if every element in the image of $\rho$ is fixed by $\rho$. -/
theorem isIdempotentElem_iff {ρ : PFunTrans X} :
    IsIdempotentElem ρ ↔ ∀ x y : X, y ∈ ρ.toPFun x → y ∈ ρ.toPFun y := by
  rw [IsIdempotentElem, PFunTrans.ext_iff]
  simp only [PFun.ext_iff, mem_mul_iff]
  refine ⟨fun h x y hy ↦ ?_, fun h x z ↦ ⟨?_, fun hz ↦ ⟨z, hz, h x z hz⟩⟩⟩
  · obtain ⟨w, hxw, hwy⟩ := (h x y).mpr hy
    obtain rfl := Part.mem_unique hy hxw
    exact hwy
  · rintro ⟨y, hxy, hyz⟩
    obtain rfl := Part.mem_unique hyz (h x y hxy)
    exact hxy

/-- A partial transformation $\rho \in \mathcal{P}(X)$ is idempotent iff
$\mathrm{im}(\rho) \subseteq \mathrm{Fix}(\rho)$. -/
theorem isIdempotentElem_iff_ran_subset_fixedPoints {ρ : PFunTrans X} :
    IsIdempotentElem ρ ↔ ρ.ran ⊆ ρ.fixedPoints := by
  rw [isIdempotentElem_iff]
  exact ⟨fun h y ⟨x, hxy⟩ ↦ h x y hxy, fun h x y hxy ↦ h ⟨x, hxy⟩⟩

/-- For any idempotent partial transformation $\rho \in \mathcal{P}(X)$,
$\mathrm{im}(\rho) \subseteq \mathrm{dom}(\rho)$. -/
theorem IsIdempotentElem.ran_subset_dom {ρ : PFunTrans X} (h : IsIdempotentElem ρ) :
    ρ.ran ⊆ ρ.dom :=
  fun y ⟨x, hxy⟩ ↦ mem_dom_iff.mpr ⟨y, isIdempotentElem_iff.mp h x y hxy⟩

/-- Every partial transformation monoid $\mathcal{P}(X)$ is von Neumann regular. -/
theorem isRegular (X : Type*) : IsRegular (PFunTrans X) := by
  classical
  intro ρ
  let σ : PFunTrans X :=
    ⟨fun y ↦ ⟨∃ x : X, y ∈ ρ.toPFun x, fun h ↦ h.choose⟩⟩
  refine ⟨σ, ext_mem fun x z ↦ ?_⟩
  simp only [mem_mul_iff, σ, Part.mem_mk_iff]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨u, ⟨y, hxy, h, rfl⟩, huz⟩
    obtain rfl := Part.mem_unique huz h.choose_spec
    exact hxy
  · have h : ∃ x' : X, z ∈ ρ.toPFun x' := ⟨x, hz⟩
    exact ⟨h.choose, ⟨z, hz, ⟨h, rfl⟩⟩, h.choose_spec⟩

/-- In $\mathcal{P}(X)$, Green's left preorder $\rho \le_{\mathcal{L}} \sigma$ holds if and only
if $\mathrm{im}(\rho) \subseteq \mathrm{im}(\sigma)$. -/
theorem greenLLE_iff {ρ σ : PFunTrans X} : GreenLLE ρ σ ↔ ρ.ran ⊆ σ.ran := by
  classical
  rw [greenLLE_monoid_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨u, rfl⟩ y ⟨x, hx⟩
    obtain ⟨z, -, hy⟩ := mem_mul_iff.mp hx
    exact ⟨z, hy⟩
  · let u : PFunTrans X :=
      ⟨fun x ↦ ⟨∃ y : X, y ∈ ρ.toPFun x, fun hx ↦ (h ⟨x, hx.choose_spec⟩).choose⟩⟩
    refine ⟨u, ext_mem fun x y ↦ ?_⟩
    simp only [mem_mul_iff, u, Part.mem_mk_iff]
    refine ⟨?_, fun hxy ↦ ?_⟩
    · rintro ⟨z, ⟨hx, rfl⟩, hyz⟩
      have hy' : hx.choose ∈ σ.toPFun (h ⟨x, hx.choose_spec⟩).choose :=
        (h ⟨x, hx.choose_spec⟩).choose_spec
      obtain rfl := Part.mem_unique hyz hy'
      exact hx.choose_spec
    · have hx : ∃ y' : X, y' ∈ ρ.toPFun x := ⟨y, hxy⟩
      refine ⟨(h ⟨x, hx.choose_spec⟩).choose, ⟨hx, rfl⟩, ?_⟩
      obtain rfl := Part.mem_unique hxy hx.choose_spec
      exact (h ⟨x, hx.choose_spec⟩).choose_spec

/-- In $\mathcal{P}(X)$, Green's $\mathcal{L}$-relation $\rho \mathrel{\mathcal{L}} \sigma$ holds
if and only if $\mathrm{im}(\rho) = \mathrm{im}(\sigma)$. -/
theorem greenL_iff {ρ σ : PFunTrans X} : GreenL ρ σ ↔ ρ.ran = σ.ran := by
  rw [Semigroup.greenL_iff, PFunTrans.greenLLE_iff, PFunTrans.greenLLE_iff,
    Set.Subset.antisymm_iff]

/-- In $\mathcal{P}(X)$, Green's right preorder $\rho \le_{\mathcal{R}} \sigma$ holds if and only
if $\mathrm{dom}(\rho) \subseteq \mathrm{dom}(\sigma)$ and whenever $(x, y) \in \ker(\sigma)$
with $x \in \mathrm{dom}(\rho)$, we have $(x, y) \in \ker(\rho)$. -/
theorem greenRLE_iff {ρ σ : PFunTrans X} :
    GreenRLE ρ σ ↔
      ρ.dom ⊆ σ.dom ∧ ∀ x y : X, σ.kerRel x y → x ∈ ρ.dom → ρ.kerRel x y := by
  classical
  rw [greenRLE_monoid_iff]
  refine ⟨?_, fun ⟨hdom, hker⟩ ↦ ?_⟩
  · rintro ⟨u, rfl⟩
    refine ⟨dom_mul_subset σ u, fun x y ⟨z, hzx, hzy⟩ hx ↦ ?_⟩
    obtain ⟨w, hwx⟩ := mem_dom_iff.mp hx
    obtain ⟨z', hzx', hwz'⟩ := mem_mul_iff.mp hwx
    obtain rfl := Part.mem_unique hzx hzx'
    exact ⟨w, hwx, mem_mul_iff.mpr ⟨z, hzy, hwz'⟩⟩
  · let u : PFunTrans X :=
      ⟨fun z ↦ ⟨∃ x : X, z ∈ σ.toPFun x ∧ x ∈ ρ.dom,
        fun h ↦ (ρ.toPFun h.choose).get h.choose_spec.2⟩⟩
    refine ⟨u, ext_mem fun x w ↦ ?_⟩
    simp only [mem_mul_iff, u, Part.mem_mk_iff]
    refine ⟨?_, fun hxw ↦ ?_⟩
    · rintro ⟨z, hzx, ⟨h, rfl⟩⟩
      obtain ⟨w', hwc, hwx'⟩ := hker h.choose x ⟨z, h.choose_spec.1, hzx⟩ h.choose_spec.2
      obtain rfl := Part.mem_unique (Part.get_mem h.choose_spec.2) hwc
      exact hwx'
    · have hx : x ∈ ρ.dom := mem_dom_iff.mpr ⟨w, hxw⟩
      obtain ⟨z, hzx⟩ := mem_dom_iff.mp (hdom hx)
      have h : ∃ x' : X, z ∈ σ.toPFun x' ∧ x' ∈ ρ.dom := ⟨x, hzx, hx⟩
      refine ⟨z, hzx, ⟨h, ?_⟩⟩
      obtain ⟨w', hwx', hwc⟩ := hker x h.choose ⟨z, hzx, h.choose_spec.1⟩ hx
      obtain rfl := Part.mem_unique hxw hwx'
      exact Part.mem_unique (Part.get_mem h.choose_spec.2) hwc

/-- Equivalent domain-and-fiber formulation of Green's right preorder
$\rho \le_{\mathcal{R}} \sigma$ in $\mathcal{P}(X)$. -/
theorem greenRLE_iff_dom_and_eq {ρ σ : PFunTrans X} :
    GreenRLE ρ σ ↔
      ρ.dom ⊆ σ.dom ∧ ∀ x y : X, σ.toPFun x = σ.toPFun y → ρ.toPFun x = ρ.toPFun y := by
  rw [greenRLE_iff]
  refine and_congr_right fun hdom ↦ ⟨fun hker x y heq ↦ ?_, fun heq x y ⟨z, hzx, hzy⟩ hx ↦ ?_⟩
  · by_cases hx : x ∈ ρ.dom
    · obtain ⟨z, hzx⟩ := mem_dom_iff.mp (hdom hx)
      have hzy : z ∈ σ.toPFun y := heq ▸ hzx
      obtain ⟨w, hwx, hwy⟩ := hker x y ⟨z, hzx, hzy⟩ hx
      exact (kerRel_iff_eq_of_mem_dom hx).mp ⟨w, hwx, hwy⟩
    · by_cases hy : y ∈ ρ.dom
      · obtain ⟨z, hzy⟩ := mem_dom_iff.mp (hdom hy)
        have hzx : z ∈ σ.toPFun x := heq.symm ▸ hzy
        obtain ⟨w, hwy, hwx⟩ := hker y x ⟨z, hzy, hzx⟩ hy
        exact ((kerRel_iff_eq_of_mem_dom hy).mp ⟨w, hwy, hwx⟩).symm
      · exact (Part.eq_none_iff'.mpr hx).trans (Part.eq_none_iff'.mpr hy).symm
  · have hσ : σ.toPFun x = σ.toPFun y :=
      (Part.eq_some_iff.mpr hzx).trans (Part.eq_some_iff.mpr hzy).symm
    obtain ⟨w, hwx⟩ := mem_dom_iff.mp hx
    exact ⟨w, hwx, heq x y hσ ▸ hwx⟩

/-- In $\mathcal{P}(X)$, Green's $\mathcal{R}$-relation $\rho \mathrel{\mathcal{R}} \sigma$ holds
if and only if $\ker(\rho) = \ker(\sigma)$. -/
theorem greenR_iff {ρ σ : PFunTrans X} :
    GreenR ρ σ ↔ ∀ x y : X, PFunTrans.kerRel ρ x y ↔ PFunTrans.kerRel σ x y := by
  rw [Semigroup.greenR_iff, PFunTrans.greenRLE_iff, PFunTrans.greenRLE_iff]
  refine ⟨fun ⟨⟨hdom1, hker1⟩, ⟨hdom2, hker2⟩⟩ x y ↦
      ⟨fun ⟨z, hzx, hzy⟩ ↦ ?_, fun ⟨z, hzx, hzy⟩ ↦ ?_⟩,
    fun h ↦ ⟨⟨fun x hx ↦ ?_, ?_⟩, ⟨fun x hx ↦ ?_, ?_⟩⟩⟩
  · exact hker2 x y ⟨z, hzx, hzy⟩ (hdom1 (mem_dom_iff.mpr ⟨z, hzx⟩))
  · exact hker1 x y ⟨z, hzx, hzy⟩ (hdom2 (mem_dom_iff.mpr ⟨z, hzx⟩))
  · exact kerRel_self_iff.mp ((h x x).mp (kerRel_self_iff.mpr hx))
  · exact fun x y hxy _ ↦ (h x y).mpr hxy
  · exact kerRel_self_iff.mp ((h x x).mpr (kerRel_self_iff.mpr hx))
  · exact fun x y hxy _ ↦ (h x y).mp hxy

/-- In $\mathcal{P}(X)$, $\rho \mathrel{\mathcal{R}} \sigma$ holds if and only if
$\mathrm{dom}(\rho) = \mathrm{dom}(\sigma)$ and for all $x, y \in \mathrm{dom}(\rho)$,
$\rho(x) = \rho(y) \iff \sigma(x) = \sigma(y)$. -/
theorem greenR_iff_dom_and_ker {ρ σ : PFunTrans X} :
    GreenR ρ σ ↔
      ρ.dom = σ.dom ∧
        ∀ x y : X, x ∈ ρ.dom → y ∈ ρ.dom →
          (ρ.toPFun x = ρ.toPFun y ↔ σ.toPFun x = σ.toPFun y) := by
  rw [PFunTrans.greenR_iff]
  refine ⟨fun h ↦ ⟨Set.ext fun x ↦ ?_, fun x y hx _ ↦ ?_⟩, fun ⟨hdom, hker⟩ x y ↦ ?_⟩
  · simpa only [kerRel_self_iff] using h x x
  · have hx' : x ∈ σ.dom := kerRel_self_iff.mp ((h x x).mp (kerRel_self_iff.mpr hx))
    rw [← kerRel_iff_eq_of_mem_dom hx, ← kerRel_iff_eq_of_mem_dom hx', h x y]
  · by_cases hxy : x ∈ ρ.dom ∧ y ∈ ρ.dom
    · have hx' : x ∈ σ.dom := hdom ▸ hxy.1
      rw [kerRel_iff_eq_of_mem_dom hxy.1, kerRel_iff_eq_of_mem_dom hx',
        hker x y hxy.1 hxy.2]
    · refine ⟨fun ⟨z, hzx, hzy⟩ ↦ (hxy ⟨mem_dom_iff.mpr ⟨z, hzx⟩,
          mem_dom_iff.mpr ⟨z, hzy⟩⟩).elim,
        fun ⟨z, hzx, hzy⟩ ↦ (hxy ⟨hdom ▸ mem_dom_iff.mpr ⟨z, hzx⟩,
          hdom ▸ mem_dom_iff.mpr ⟨z, hzy⟩⟩).elim⟩

/-- In $\mathcal{P}(X)$, Green's $\mathcal{H}$-relation $\rho \mathrel{\mathcal{H}} \sigma$ holds
if and only if $\mathrm{im}(\rho) = \mathrm{im}(\sigma)$ and $\ker(\rho) = \ker(\sigma)$. -/
theorem greenH_iff {ρ σ : PFunTrans X} :
    GreenH ρ σ ↔
      ρ.ran = σ.ran ∧ ∀ x y : X, PFunTrans.kerRel ρ x y ↔ PFunTrans.kerRel σ x y := by
  rw [Semigroup.greenH_iff, PFunTrans.greenL_iff, PFunTrans.greenR_iff]

end GreenAndRegularity

end PFunTrans

/-! ### 3. Concrete `[Nontrivial]` Separation Witnesses -/

section Witnesses

private def fin2Id0 : PFunTrans (Fin 2) :=
  ⟨fun i ↦ if i = 0 then Part.some 0 else Part.none⟩

private def fin2Id1 : PFunTrans (Fin 2) :=
  ⟨fun i ↦ if i = 1 then Part.some 1 else Part.none⟩

private def fin2Const0 : PFunTrans (Fin 2) :=
  ⟨fun _ ↦ Part.some 0⟩

private def fin2Const1 : PFunTrans (Fin 2) :=
  ⟨fun _ ↦ Part.some 1⟩

private def fin2Swap01 : PFunTrans (Fin 2) :=
  ⟨fun i ↦ if i = 0 then Part.some 1 else Part.none⟩

private lemma mem_fin2Id0_iff {x y : Fin 2} : y ∈ fin2Id0.toPFun x ↔ x = 0 ∧ y = 0 := by
  fin_cases x <;> simp [fin2Id0, eq_comm]

private lemma mem_fin2Id1_iff {x y : Fin 2} : y ∈ fin2Id1.toPFun x ↔ x = 1 ∧ y = 1 := by
  fin_cases x <;> simp [fin2Id1]

private lemma mem_fin2Const0_iff {x y : Fin 2} : y ∈ fin2Const0.toPFun x ↔ y = 0 := by
  simp [fin2Const0]

private lemma mem_fin2Const1_iff {x y : Fin 2} : y ∈ fin2Const1.toPFun x ↔ y = 1 := by
  simp [fin2Const1]

private lemma mem_fin2Swap01_iff {x y : Fin 2} : y ∈ fin2Swap01.toPFun x ↔ x = 0 ∧ y = 1 := by
  fin_cases x <;> simp [fin2Swap01, eq_comm]

/-- The partial transformation monoid `PFunTrans (Fin 2)` is nontrivial. -/
theorem nontrivial_partialTrans_fin2 : Nontrivial (PFunTrans (Fin 2)) :=
  inferInstance

/-- The partial transformation monoid `PFunTrans (Fin 2)` is von Neumann regular. -/
theorem isRegular_partialTrans_fin2 : IsRegular (PFunTrans (Fin 2)) :=
  PFunTrans.isRegular (Fin 2)

/-- On `Fin 2`, the partial identity on `{0}` and the constant map to `0` are `GreenL`-related
but not `GreenR`-related. -/
theorem exists_greenL_and_not_greenR_partialTrans_fin2 :
    ∃ ρ σ : PFunTrans (Fin 2), GreenL ρ σ ∧ ¬ GreenR ρ σ := by
  refine ⟨fin2Id0, fin2Const0, ?_, ?_⟩
  · rw [PFunTrans.greenL_iff]
    ext y
    simp only [PFunTrans.mem_ran_iff, mem_fin2Id0_iff, mem_fin2Const0_iff, exists_and_right,
      exists_eq, true_and, exists_const]
  · rw [PFunTrans.greenR_iff]
    intro h
    have h1 : fin2Const0.kerRel 1 1 := ⟨0, mem_fin2Const0_iff.mpr rfl, mem_fin2Const0_iff.mpr rfl⟩
    obtain ⟨z, hz, -⟩ := (h 1 1).mpr h1
    exact absurd (mem_fin2Id0_iff.mp hz).1 (by decide)

/-- On `Fin 2`, the constant maps to `0` and `1` are `GreenR`-related but not `GreenL`-related. -/
theorem exists_greenR_and_not_greenL_partialTrans_fin2 :
    ∃ ρ σ : PFunTrans (Fin 2), GreenR ρ σ ∧ ¬ GreenL ρ σ := by
  refine ⟨fin2Const0, fin2Const1, ?_, ?_⟩
  · rw [PFunTrans.greenR_iff]
    intro x y
    simp only [PFunTrans.mem_kerRel_iff, mem_fin2Const0_iff, mem_fin2Const1_iff, exists_eq_left]
  · rw [PFunTrans.greenL_iff]
    intro h
    have h0 : (0 : Fin 2) ∈ fin2Const1.ran :=
      h ▸ PFunTrans.mem_ran_iff.mpr ⟨0, mem_fin2Const0_iff.mpr rfl⟩
    obtain ⟨x, hx⟩ := PFunTrans.mem_ran_iff.mp h0
    exact absurd (mem_fin2Const1_iff.mp hx) (by decide)

/-- On `Fin 2`, the partial identities on `{0}` and `{1}` are `GreenD`-related while failing both
`GreenL` and `GreenR`. -/
theorem exists_greenD_and_not_greenL_and_not_greenR_partialTrans_fin2 :
    ∃ ρ σ : PFunTrans (Fin 2), GreenD ρ σ ∧ ¬ GreenL ρ σ ∧ ¬ GreenR ρ σ := by
  refine ⟨fin2Id0, fin2Id1, exists_greenL_and_greenR_iff.mpr ⟨fin2Swap01, ?_, ?_⟩, ?_, ?_⟩
  · rw [PFunTrans.greenR_iff]
    intro x y
    simp only [PFunTrans.mem_kerRel_iff, mem_fin2Id0_iff, mem_fin2Swap01_iff]
    fin_cases x <;> fin_cases y <;> simp
  · rw [PFunTrans.greenL_iff]
    ext y
    simp only [PFunTrans.mem_ran_iff, mem_fin2Swap01_iff, mem_fin2Id1_iff, exists_and_right,
      exists_eq, true_and]
  · rw [PFunTrans.greenL_iff]
    intro h
    have h0 : (0 : Fin 2) ∈ fin2Id1.ran :=
      h ▸ PFunTrans.mem_ran_iff.mpr ⟨0, mem_fin2Id0_iff.mpr ⟨rfl, rfl⟩⟩
    obtain ⟨x, hx⟩ := PFunTrans.mem_ran_iff.mp h0
    exact absurd (mem_fin2Id1_iff.mp hx).2 (by decide)
  · rw [PFunTrans.greenR_iff]
    intro h
    have h0 : fin2Id0.kerRel 0 0 :=
      ⟨0, mem_fin2Id0_iff.mpr ⟨rfl, rfl⟩, mem_fin2Id0_iff.mpr ⟨rfl, rfl⟩⟩
    obtain ⟨z, hz, -⟩ := (h 0 0).mp h0
    exact absurd (mem_fin2Id1_iff.mp hz).1 (by decide)

end Witnesses

end Semigroup
