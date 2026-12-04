/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.FundamentalSemigroup
public import PaperLib.GroupTheory.Semigroup.OrderTransformation
import Mathlib.Data.Finset.Sort

/-!
# Singular Order-Preserving Transformation Semigroups on Finite Chains

This module develops the singular order-preserving transformation semigroup
$\mathrm{Sing}(\mathcal{O}_X)$ on a finite ordered type $X$, reusing the order-preserving
transformation monoid `Semigroup.orderPreserving` from
`PaperLib.GroupTheory.Semigroup.OrderTransformation`, proved unconditionally under standard Lean
axioms:

1. **Clamping retractions (`Semigroup.orderRetract`)**: canonical monotone idempotent retractions
   onto nonempty subsets of a finite linear order, together with the fact that the only bijective
   monotone self-map on a finite chain is `id`.
2. **Singular subsemigroup (`Semigroup.singularOrderPreserving`)**: the subsemigroup of monotone
   non-bijective transformations in `(Function.End X)ᵐᵒᵖ`, equal to
   `(orderPreserving X).toSubsemigroup ⊓ singularEndOp X`.
3. **Regularity and Gomes–Howie Green's relations**: von Neumann regularity on finite linear
   orders, idempotent ranges for all nonempty proper subsets, characterizations of
   $\le_{\mathcal{L}}$, $\mathcal{L}$, $\le_{\mathcal{R}}$, $\mathcal{R}$, $\mathcal{H}$
   (combinatoriality and fundamentality), $\le_{\mathcal{J}}$, $\mathcal{J}$, and $\mathcal{D}$.
4. **Reductivity and order-isomorphism transport**: unconditional left reductivity, the
   exact `Nat.card X ≠ 2` criterion for right reductivity with `Fin 2` and `Fin 3` witnesses, and
   `MulEquiv` transport along `OrderIso`.

## Main definitions

- `Semigroup.orderRetract`: canonical monotone clamping retraction onto a nonempty subset of a
  finite linear order.
- `Semigroup.singularOrderPreserving`: the singular order-preserving transformation semigroup
  $\mathrm{Sing}(\mathcal{O}_X)$ on a finite preordered type `X`.
- `Semigroup.instFiniteSingularOrderPreserving`: finiteness of
  `Semigroup.singularOrderPreserving X`.
- `OrderIso.singularOrderPreservingMulEquiv`: conjugation semigroup isomorphism induced by an
  order isomorphism `e : X ≃o Y`.

## Main results

- `Semigroup.isFundamental_orderPreserving`: `Semigroup.orderPreserving X` is fundamental on
  finite linear orders.
- `Semigroup.orderRetract_mem`, `Semigroup.orderRetract_apply_of_mem`,
  `Semigroup.range_orderRetract`, `Semigroup.orderRetract_apply_orderRetract`,
  `Semigroup.orderRetract_idem`, `Semigroup.monotone_orderRetract`,
  `Semigroup.isIdempotentElem_op_orderRetract`, `Semigroup.monotone_bijective_iff_eq_id`:
  clamping retraction properties and finite-chain rigidity of monotone bijections.
- `Semigroup.singularOrderPreserving_le_orderPreserving`,
  `Semigroup.singularOrderPreserving_eq_inf_singularEndOp`: subsemigroup characterizations.
- `Semigroup.isRegular_singularOrderPreserving`,
  `Semigroup.isRegularSubsemigroup_singularOrderPreserving`,
  `Semigroup.exists_idempotent_singularOrderPreserving_with_range`: von Neumann regularity and
  idempotent realization of nonempty proper subsets.
- `Semigroup.singularOrderPreserving_greenLLE_iff_range_subset`,
  `Semigroup.singularOrderPreserving_greenL_iff_range_eq`,
  `Semigroup.singularOrderPreserving_greenRLE_iff_ker_le`,
  `Semigroup.singularOrderPreserving_greenR_iff_ker_eq`,
  `Semigroup.singularOrderPreserving_greenH_iff_eq`,
  `Semigroup.isCombinatorial_singularOrderPreserving`,
  `Semigroup.isFundamental_singularOrderPreserving`,
  `Semigroup.singularOrderPreserving_greenJLE_iff_ncard_range_le`,
  `Semigroup.singularOrderPreserving_greenJ_iff_ncard_range_eq`,
  `Semigroup.singularOrderPreserving_greenD_iff_ncard_range_eq`: Gomes–Howie characterizations
  of Green's relations on `Semigroup.singularOrderPreserving X`.
- `Semigroup.isLeftReductive_singularOrderPreserving`,
  `Semigroup.isRightReductive_singularOrderPreserving_of_three_le_card`,
  `Semigroup.isRightReductive_singularOrderPreserving_iff`,
  `Semigroup.not_isRightReductive_singularOrderPreserving_fin2`,
  `Semigroup.nontrivial_singularOrderPreserving_fin2`,
  `Semigroup.nontrivial_singularOrderPreserving_fin3`,
  `Semigroup.isRightReductive_singularOrderPreserving_fin3`: left/right reductivity and finite-chain
  witnesses.

## Implementation notes

All proofs use only standard Lean axioms.

## References

- G. M. S. Gomes and J. M. Howie, *On the ranks of certain semigroups of order-preserving
  transformations*, Semigroup Forum **45** (1992), 272–282, `doi:10.1007/bf03025769`.
- O. Ganyushkin and V. Mazorchuk, *Classical Finite Transformation Semigroups: An Introduction*,
  Algebra and Applications **9**, Springer-Verlag London, 2009, `doi:10.1007/978-1-84800-281-4`,
  `ISBN 978-1-84800-280-7`.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  `doi:10.1093/oso/9780198511946.001.0001`, `ISBN 0-19-851194-9`.
- P. M. Higgins, *Techniques of Semigroup Theory*, Oxford University Press, 1992,
  `doi:10.1093/oso/9780198535775.001.0001`, `ISBN 978-0-19-853577-5`.

## Tags

semigroup, singular order-preserving transformations, clamping retraction, Green's relations,
von Neumann regular, reductivity
-/

public section

namespace Semigroup

/-! ### 1. Fundamentality of Order-Preserving Transformations and Clamping Retractions -/

/-- `Semigroup.orderPreserving X` on any finite linear order `X` is fundamental. -/
theorem isFundamental_orderPreserving (X : Type*) [LinearOrder X] [Finite X] :
    IsFundamental (orderPreserving X) :=
  (isCombinatorial_orderPreserving X).isFundamental

section OrderRetract

variable {X : Type*} [LinearOrder X] [Finite X]

/-- Canonical monotone clamping retraction $r_A : X \to X$ onto a nonempty subset $A \subseteq X$
of a finite linear order `X`, sending $x$ to $\min\{a \in A \mid x \le a\}$ if nonempty and to
$\max A$ otherwise. -/
noncomputable def orderRetract {A : Set X} (hA : A.Nonempty) : Function.End X :=
  fun x ↦
    let _ := Classical.propDecidable ({a ∈ A | x ≤ a}.Nonempty)
    if hx : {a ∈ A | x ≤ a}.Nonempty then
      ({a ∈ A | x ≤ a}.toFinite.toFinset).min'
        (({a ∈ A | x ≤ a}.toFinite.toFinset_nonempty).mpr hx)
    else
      (A.toFinite.toFinset).max' ((A.toFinite.toFinset_nonempty).mpr hA)

/-- Definitional unfolding of `Semigroup.orderRetract`. -/
lemma orderRetract_def {A : Set X} (hA : A.Nonempty) (x : X) :
    orderRetract hA x =
      (let _ := Classical.propDecidable ({a ∈ A | x ≤ a}.Nonempty)
       if hx : {a ∈ A | x ≤ a}.Nonempty then
         ({a ∈ A | x ≤ a}.toFinite.toFinset).min'
           (({a ∈ A | x ≤ a}.toFinite.toFinset_nonempty).mpr hx)
       else
         (A.toFinite.toFinset).max' ((A.toFinite.toFinset_nonempty).mpr hA)) := by
  unfold orderRetract; rfl

/-- Every value of `Semigroup.orderRetract hA` lies in $A$. -/
theorem orderRetract_mem {A : Set X} (hA : A.Nonempty) (x : X) : orderRetract hA x ∈ A := by
  rw [orderRetract_def]; split_ifs with hx
  · exact ((Set.Finite.mem_toFinset _).mp (Finset.min'_mem ({a ∈ A | x ≤ a}.toFinite.toFinset)
      (({a ∈ A | x ≤ a}.toFinite.toFinset_nonempty).mpr hx))).1
  · exact (Set.Finite.mem_toFinset _).mp (Finset.max'_mem _ _)

/-- `Semigroup.orderRetract hA` fixes every element of $A$ pointwise. -/
theorem orderRetract_apply_of_mem {A : Set X} (hA : A.Nonempty) {a : X} (ha : a ∈ A) :
    orderRetract hA a = a := by
  have hx : {b ∈ A | a ≤ b}.Nonempty := ⟨a, ha, le_rfl⟩
  rw [orderRetract_def]; split_ifs
  have hmem_min := (Set.Finite.mem_toFinset _).mp (Finset.min'_mem
    ({b ∈ A | a ≤ b}.toFinite.toFinset) (({b ∈ A | a ≤ b}.toFinite.toFinset_nonempty).mpr hx))
  have ha_fin : a ∈ {b ∈ A | a ≤ b}.toFinite.toFinset :=
    (Set.Finite.mem_toFinset _).mpr ⟨ha, le_rfl⟩
  exact le_antisymm (Finset.min'_le _ a ha_fin) hmem_min.2

/-- The range of `Semigroup.orderRetract hA` equals $A$. -/
@[simp, grind =] theorem range_orderRetract {A : Set X} (hA : A.Nonempty) :
    Set.range (orderRetract hA) = A :=
  Set.ext fun y ↦ ⟨fun ⟨x, hx⟩ ↦ hx ▸ orderRetract_mem hA x,
    fun hy ↦ ⟨y, orderRetract_apply_of_mem hA hy⟩⟩

/-- Applying `Semigroup.orderRetract hA` twice is the same as applying it once. -/
@[simp, grind =] theorem orderRetract_apply_orderRetract {A : Set X} (hA : A.Nonempty) (x : X) :
    orderRetract hA (orderRetract hA x) = orderRetract hA x :=
  orderRetract_apply_of_mem hA (orderRetract_mem hA x)

/-- `Semigroup.orderRetract hA` is idempotent under composition. -/
theorem orderRetract_idem {A : Set X} (hA : A.Nonempty) :
    orderRetract hA ∘ orderRetract hA = orderRetract hA :=
  funext (orderRetract_apply_orderRetract hA)

/-- `Semigroup.orderRetract hA` is monotone on any finite linear order `X`. -/
theorem monotone_orderRetract {A : Set X} (hA : A.Nonempty) : Monotone (orderRetract hA) := by
  intro x y hxy
  have hsub : {a ∈ A | y ≤ a} ⊆ {a ∈ A | x ≤ a} := fun a ⟨ha, hya⟩ ↦ ⟨ha, le_trans hxy hya⟩
  by_cases hy : {a ∈ A | y ≤ a}.Nonempty
  · have hx : {a ∈ A | x ≤ a}.Nonempty := hy.mono hsub
    have hy_mem : orderRetract hA y ∈ {a ∈ A | y ≤ a} := by
      rw [orderRetract_def]; split_ifs
      exact (Set.Finite.mem_toFinset _).mp (Finset.min'_mem _ _)
    have hy_in_x : orderRetract hA y ∈ {a ∈ A | x ≤ a}.toFinite.toFinset :=
      (Set.Finite.mem_toFinset _).mpr (hsub hy_mem)
    rw [orderRetract_def]; split_ifs; exact Finset.min'_le _ _ hy_in_x
  · have hx_in_A : orderRetract hA x ∈ A.toFinite.toFinset :=
      (Set.Finite.mem_toFinset _).mpr (orderRetract_mem hA x)
    conv_rhs => rw [orderRetract_def]
    split_ifs; exact Finset.le_max' _ _ hx_in_A

/-- `MulOpposite.op (orderRetract hA)` is an idempotent in `(Function.End X)ᵐᵒᵖ`. -/
theorem isIdempotentElem_op_orderRetract {A : Set X} (hA : A.Nonempty) :
    IsIdempotentElem (MulOpposite.op (orderRetract hA)) :=
  MulOpposite.unop_injective (orderRetract_idem hA)

/-- On a finite linear order `X`, a monotone self-map $\alpha : X \to X$ is bijective iff
$\alpha = \mathrm{id}$. -/
theorem monotone_bijective_iff_eq_id {α : Function.End X} (hα : Monotone α) :
    Function.Bijective α ↔ α = id := by
  refine ⟨fun hbij ↦ ?_, fun h ↦ h ▸ Function.bijective_id⟩
  let e : X ≃o X := StrictMono.orderIsoOfSurjective α (hα.strictMono_of_injective hbij.1) hbij.2
  have h1 : (⟨MulOpposite.op α, hα⟩ : orderPreserving X) = 1 :=
    isUnit_orderPreserving_iff_eq_one.mp (isUnit_orderPreserving_iff.mpr ⟨e, fun _ ↦ rfl⟩)
  exact MulOpposite.op_injective (congrArg Subtype.val h1)

end OrderRetract

/-! ### 2. The Singular Order-Preserving Transformation Semigroup -/

section SingularOrderPreserving

/-- The *singular order-preserving transformation semigroup* $\mathrm{Sing}(\mathcal{O}_X)$ on a
finite preordered type `X`, consisting of all monotone non-bijective transformations in
`(Function.End X)ᵐᵒᵖ`. -/
@[expose] def singularOrderPreserving (X : Type*) [Preorder X] [Finite X] :
    Subsemigroup (Function.End X)ᵐᵒᵖ where
  carrier := {a : (Function.End X)ᵐᵒᵖ | Monotone a.unop ∧ ¬ Function.Bijective a.unop}
  mul_mem' {a b} ha hb :=
    ⟨hb.1.comp ha.1, fun hbij ↦ by
      have hbij' : Function.Bijective (b.unop ∘ a.unop) := hbij
      exact ha.2 (Finite.injective_iff_bijective.mp hbij'.1.of_comp)⟩

/-- Definitional unfolding of `Semigroup.singularOrderPreserving`. -/
lemma singularOrderPreserving_def (X : Type*) [Preorder X] [Finite X] :
    (singularOrderPreserving X : Set (Function.End X)ᵐᵒᵖ) =
      {a | Monotone a.unop ∧ ¬ Function.Bijective a.unop} :=
  rfl

/-- Membership characterization for `Semigroup.singularOrderPreserving`. -/
@[simp, grind =] theorem mem_singularOrderPreserving_iff {X : Type*} [Preorder X] [Finite X]
    {a : (Function.End X)ᵐᵒᵖ} :
    a ∈ singularOrderPreserving X ↔ Monotone a.unop ∧ ¬ Function.Bijective a.unop :=
  Iff.rfl

/-- Membership characterization for `MulOpposite.op α` in `Semigroup.singularOrderPreserving X`. -/
theorem mem_singularOrderPreserving_op_iff {X : Type*} [Preorder X] [Finite X]
    {α : Function.End X} :
    MulOpposite.op α ∈ singularOrderPreserving X ↔ Monotone α ∧ ¬ Function.Bijective α :=
  Iff.rfl

/-- On a finite linear order `X`, `MulOpposite.op α` belongs to
`Semigroup.singularOrderPreserving X` iff $\alpha$ is monotone and $\alpha \ne \mathrm{id}$. -/
theorem mem_singularOrderPreserving_op_iff_ne_id {X : Type*} [LinearOrder X] [Finite X]
    {α : Function.End X} :
    MulOpposite.op α ∈ singularOrderPreserving X ↔ Monotone α ∧ α ≠ id :=
  and_congr_right fun hα ↦ not_congr (monotone_bijective_iff_eq_id hα)

/-- `Semigroup.singularOrderPreserving X` is a subsemigroup of
`(Semigroup.orderPreserving X).toSubsemigroup`. -/
theorem singularOrderPreserving_le_orderPreserving (X : Type*) [Preorder X] [Finite X] :
    singularOrderPreserving X ≤ (orderPreserving X).toSubsemigroup :=
  fun _ ha ↦ ha.1

/-- `Semigroup.singularOrderPreserving X` is the intersection of
`(Semigroup.orderPreserving X).toSubsemigroup` with the singular transformation semigroup
`Semigroup.singularEndOp X`. -/
theorem singularOrderPreserving_eq_inf_singularEndOp (X : Type*) [Preorder X] [Finite X] :
    singularOrderPreserving X = (orderPreserving X).toSubsemigroup ⊓ singularEndOp X := by
  ext a
  rw [Subsemigroup.mem_inf, Submonoid.mem_toSubsemigroup, mem_orderPreserving_iff,
    mem_singularOrderPreserving_iff]
  refine and_congr_right fun _ ↦ ?_
  simpa only [MulOpposite.op_unop] using
    (mem_singularEndOp_iff_not_bijective (X := X) (α := a.unop)).symm

/-- `Semigroup.singularOrderPreserving X` is finite whenever `X` is finite. -/
instance instFiniteSingularOrderPreserving (X : Type*) [Preorder X] [Finite X] :
    Finite (singularOrderPreserving X) :=
  Finite.of_injective (fun (a : singularOrderPreserving X) (x : X) ↦ a.1.unop x)
    fun _ _ h ↦ Subtype.ext (MulOpposite.unop_injective h)

end SingularOrderPreserving

/-! ### 3. Von Neumann Regularity and Gomes–Howie Green's Relations -/

section RegularityAndGreen

variable {X : Type*} [LinearOrder X] [Finite X]

private noncomputable def minPreimage (β : Function.End X) (w : Set.range β) : X :=
  have hw : {x : X | β x = w.1}.Nonempty := let ⟨x, hx⟩ := w.2; ⟨x, hx⟩
  ({x : X | β x = w.1}.toFinite.toFinset).min'
    (({x : X | β x = w.1}.toFinite.toFinset_nonempty).mpr hw)

private noncomputable def orderSection [Nonempty X] (β : Function.End X) : Function.End X :=
  let hB : (Set.range β).Nonempty := Set.range_nonempty β
  fun z ↦ minPreimage β ⟨orderRetract hB z, orderRetract_mem hB z⟩

private lemma apply_orderSection_eq_orderRetract [Nonempty X] (β : Function.End X) (z : X) :
    β (orderSection β z) = orderRetract (Set.range_nonempty β) z := by
  let w : Set.range β :=
    ⟨orderRetract (Set.range_nonempty β) z, orderRetract_mem (Set.range_nonempty β) z⟩
  have hw : {x : X | β x = w.1}.Nonempty := let ⟨x, hx⟩ := w.2; ⟨x, hx⟩
  have hmem := Finset.min'_mem ({x : X | β x = w.1}.toFinite.toFinset)
    (({x : X | β x = w.1}.toFinite.toFinset_nonempty).mpr hw)
  exact (Set.Finite.mem_toFinset _).mp hmem

private lemma apply_orderSection_of_mem_range [Nonempty X] {β : Function.End X}
    {y : X} (hy : y ∈ Set.range β) : β (orderSection β y) = y := by
  rw [apply_orderSection_eq_orderRetract β y,
    orderRetract_apply_of_mem (Set.range_nonempty β) hy]

private lemma monotone_orderSection [Nonempty X] {β : Function.End X}
    (hβ : Monotone β) : Monotone (orderSection β) := by
  intro z₁ z₂ hz
  by_contra hnot
  have hlt : orderSection β z₂ < orderSection β z₁ := lt_of_not_ge hnot
  have hw_le := monotone_orderRetract (Set.range_nonempty β) hz
  have hw_ge : orderRetract (Set.range_nonempty β) z₂ ≤
      orderRetract (Set.range_nonempty β) z₁ := by
    rw [← apply_orderSection_eq_orderRetract β z₂, ← apply_orderSection_eq_orderRetract β z₁]
    exact hβ (le_of_lt hlt)
  have hw_eq := le_antisymm hw_le hw_ge
  have hx₂_mem : orderSection β z₂ ∈
      {x : X | β x = orderRetract (Set.range_nonempty β) z₁}.toFinite.toFinset := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hw_eq]
    exact apply_orderSection_eq_orderRetract β z₂
  exact lt_irrefl _ (lt_of_le_of_lt (Finset.min'_le _ _ hx₂_mem) hlt)

private lemma not_bijective_orderSection_of_not_bijective [Nonempty X] {β : Function.End X}
    (hnbij : ¬ Function.Bijective β) : ¬ Function.Bijective (orderSection β) := by
  intro hbij
  have hnsurj : ¬ Function.Surjective β := fun h ↦ hnbij (Finite.surjective_iff_bijective.mp h)
  have hex : ∃ y₀ : X, y₀ ∉ Set.range β := by by_contra hall; push Not at hall; exact hnsurj hall
  obtain ⟨y₀, hy₀⟩ := hex
  let w₀ := orderRetract (Set.range_nonempty β) y₀
  have hw₀_ne : w₀ ≠ y₀ := fun hEq ↦ hy₀ (hEq ▸ orderRetract_mem (Set.range_nonempty β) y₀)
  exact hw₀_ne (hbij.1 (congrArg (minPreimage β)
    (Subtype.ext (orderRetract_apply_orderRetract (Set.range_nonempty β) y₀))))

private lemma nontrivial_of_mem_singularOrderPreserving (a : singularOrderPreserving X) :
    Nontrivial X := by
  by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
  exact a.2.2 ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨y, Subsingleton.elim _ _⟩⟩

variable (X) in
/-- On any finite linear order `X`, `Semigroup.singularOrderPreserving X` is von Neumann
regular. -/
theorem isRegular_singularOrderPreserving : IsRegular (singularOrderPreserving X) := by
  intro a
  have : Nonempty X := (nontrivial_of_mem_singularOrderPreserving a).to_nonempty
  refine ⟨⟨MulOpposite.op (orderSection a.1.unop), monotone_orderSection a.2.1,
      not_bijective_orderSection_of_not_bijective a.2.2⟩,
    Subtype.ext (MulOpposite.unop_injective (funext fun x ↦
      apply_orderSection_of_mem_range ⟨x, rfl⟩))⟩

variable (X) in
/-- On any finite linear order `X`, `Semigroup.singularOrderPreserving X` is a regular
subsemigroup of `(Function.End X)ᵐᵒᵖ`. -/
theorem isRegularSubsemigroup_singularOrderPreserving :
    IsRegularSubsemigroup (singularOrderPreserving X) := by
  rw [isRegularSubsemigroup_iff]
  intro a ha
  obtain ⟨x, hx⟩ := isRegular_singularOrderPreserving X ⟨a, ha⟩
  exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

/-- Every nonempty proper subset $A \subsetneq X$ of a finite linear order `X` is the range of an
idempotent in `Semigroup.singularOrderPreserving X`. -/
theorem exists_idempotent_singularOrderPreserving_with_range {A : Set X}
    (hA : A.Nonempty) (hA_ne : A ≠ Set.univ) :
    ∃ e : singularOrderPreserving X, IsIdempotentElem e ∧ Set.range e.1.unop = A := by
  have hnbij : ¬ Function.Bijective (orderRetract hA) := fun hbij ↦
    hA_ne ((range_orderRetract hA).symm.trans hbij.2.range_eq)
  exact ⟨⟨MulOpposite.op (orderRetract hA), monotone_orderRetract hA, hnbij⟩,
    Subtype.ext (isIdempotentElem_op_orderRetract hA), range_orderRetract hA⟩

private lemma ncard_range_le_of_greenJLE_endOp {Y : Type*} [Finite Y] {α β : Function.End Y}
    (h : GreenJLE (MulOpposite.op α) (MulOpposite.op β)) :
    (Set.range α).ncard ≤ (Set.range β).ncard := by
  obtain ⟨u, v, huv⟩ := greenJLE_monoid_iff.mp h
  have hsub : Set.range α ⊆ v.unop '' Set.range β := fun _ ⟨x, hx⟩ ↦
    ⟨β (u.unop x), ⟨u.unop x, rfl⟩,
      (congrArg (fun γ : (Function.End Y)ᵐᵒᵖ ↦ γ.unop x) huv).trans hx⟩
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))

private lemma exists_monotone_factor_of_ncard_range_le [Nonempty X] {α β : Function.End X}
    (hα : Monotone α) (hβ : Monotone β)
    (hcard : (Set.range α).ncard ≤ (Set.range β).ncard) :
    ∃ p q : Function.End X,
      Monotone p ∧ Monotone q ∧ (∀ x : X, q (β (p x)) = α x) ∧
        (¬ Function.Bijective α → ¬ Function.Bijective p ∧ ¬ Function.Bijective q) := by
  -- Step 1: Identify the finite ranges `A` and `B` with initial segments `Fin r` and `Fin s`.
  let A := Set.range α; let B := Set.range β
  have hB_ne : B.Nonempty := Set.range_nonempty β
  let A_fin := A.toFinite.toFinset; let B_fin := B.toFinite.toFinset
  let r := A_fin.card; let s := B_fin.card
  have hAr : A.ncard = r := Set.ncard_eq_toFinset_card A A.toFinite
  have hBs : B.ncard = s := Set.ncard_eq_toFinset_card B B.toFinite
  have hrs : r ≤ s := by change A.ncard ≤ B.ncard at hcard; omega
  have hr_pos : 0 < r := Finset.card_pos.mpr
    ((A.toFinite.toFinset_nonempty).mpr (Set.range_nonempty α))
  let eA : Fin r ≃o A_fin := A_fin.orderIsoOfFin rfl
  let eB : Fin s ≃o B_fin := B_fin.orderIsoOfFin rfl
  let ι : Fin r → Fin s := Fin.castLE hrs
  let π : Fin s → Fin r := fun j ↦ ⟨min j.1 (r - 1), by omega⟩
  have hπ_mono : Monotone π := fun _ _ hj ↦ Fin.mk_le_mk.mpr (min_le_min_right (r - 1) hj)
  have hπι : ∀ i : Fin r, π (ι i) = i := fun i ↦
    Fin.ext (Nat.min_eq_left (show i.1 ≤ r - 1 by have := i.2; omega))
  -- Step 2: Lift `ι` and `π` to monotone maps `p` and `q` via `orderSection` and `orderRetract`.
  let toA : X → A_fin := fun x ↦ ⟨α x, (Set.Finite.mem_toFinset _).mpr ⟨x, rfl⟩⟩
  let p : Function.End X := fun x ↦ orderSection β (eB (ι (eA.symm (toA x)))).1
  have hp_mono : Monotone p := fun _ _ hxy ↦
    monotone_orderSection hβ (eB.monotone (eA.symm.monotone (hα hxy)))
  let toB : X → B_fin := fun z ↦
    ⟨orderRetract hB_ne z, (Set.Finite.mem_toFinset _).mpr (orderRetract_mem hB_ne z)⟩
  let q : Function.End X := fun z ↦ (eA (π (eB.symm (toB z)))).1
  have hq_mono : Monotone q := fun _ _ hzw ↦
    eA.monotone (hπ_mono (eB.symm.monotone (monotone_orderRetract hB_ne hzw)))
  -- Step 3: Verify `q (β (p x)) = α x` and singular inheritance when `α` is non-bijective.
  refine ⟨p, q, hp_mono, hq_mono, fun x ↦ ?_, fun hnbij ↦ ⟨?_, ?_⟩⟩
  · let i : Fin r := eA.symm (toA x)
    have hyB : (eB (ι i)).1 ∈ B := (Set.Finite.mem_toFinset _).mp (eB (ι i)).2
    have htoB_eq : toB (β (p x)) = eB (ι i) := Subtype.ext <| by
      change orderRetract hB_ne (β (p x)) = (eB (ι i)).1
      rw [apply_orderSection_of_mem_range hyB, orderRetract_apply_of_mem hB_ne hyB]
    change (eA (π (eB.symm (toB (β (p x)))))).1 = α x
    rw [htoB_eq, eB.symm_apply_apply, hπι i]
    exact congrArg Subtype.val (eA.apply_symm_apply (toA x))
  · intro hp_bij
    exact hnbij (Finite.injective_iff_bijective.mp fun x₁ x₂ hx ↦
      hp_bij.1 (congrArg (fun u ↦ orderSection β (eB (ι (eA.symm u))).1)
        (Subtype.ext hx : toA x₁ = toA x₂)))
  · intro hq_bij
    exact hnbij (Finite.surjective_iff_bijective.mp fun y ↦ by
      obtain ⟨z, rfl⟩ := hq_bij.2 y
      exact (Set.Finite.mem_toFinset _).mp (eA (π (eB.symm (toB z)))).2)

/-- **Gomes–Howie ($\le_{\mathcal{L}}$)**: in `Semigroup.singularOrderPreserving X` on a finite
linear order `X`, `GreenLLE a b` holds iff `Set.range a.1.unop ⊆ Set.range b.1.unop`. -/
theorem singularOrderPreserving_greenLLE_iff_range_subset {a b : singularOrderPreserving X} :
    GreenLLE a b ↔ Set.range a.1.unop ⊆ Set.range b.1.unop :=
  (IsRegularSubsemigroup.greenLLE_iff (T := singularOrderPreserving X)
    (isRegularSubsemigroup_singularOrderPreserving X)).trans endOp_greenLLE_iff_range_subset

/-- **Gomes–Howie ($\mathcal{L}$)**: in `Semigroup.singularOrderPreserving X` on a finite linear
order `X`, `GreenL a b` holds iff `Set.range a.1.unop = Set.range b.1.unop`. -/
theorem singularOrderPreserving_greenL_iff_range_eq {a b : singularOrderPreserving X} :
    GreenL a b ↔ Set.range a.1.unop = Set.range b.1.unop := by
  rw [greenL_iff, singularOrderPreserving_greenLLE_iff_range_subset,
    singularOrderPreserving_greenLLE_iff_range_subset, Set.Subset.antisymm_iff]

/-- **Gomes–Howie ($\le_{\mathcal{R}}$)**: in `Semigroup.singularOrderPreserving X` on a finite
linear order `X`, `GreenRLE a b` holds iff `Setoid.ker b.1.unop ≤ Setoid.ker a.1.unop`. -/
theorem singularOrderPreserving_greenRLE_iff_ker_le {a b : singularOrderPreserving X} :
    GreenRLE a b ↔ Setoid.ker b.1.unop ≤ Setoid.ker a.1.unop :=
  (IsRegularSubsemigroup.greenRLE_iff (T := singularOrderPreserving X)
    (isRegularSubsemigroup_singularOrderPreserving X)).trans endOp_greenRLE_iff_ker_le

/-- **Gomes–Howie ($\mathcal{R}$)**: in `Semigroup.singularOrderPreserving X` on a finite linear
order `X`, `GreenR a b` holds iff `Setoid.ker a.1.unop = Setoid.ker b.1.unop`. -/
theorem singularOrderPreserving_greenR_iff_ker_eq {a b : singularOrderPreserving X} :
    GreenR a b ↔ Setoid.ker a.1.unop = Setoid.ker b.1.unop := by
  rw [greenR_iff, singularOrderPreserving_greenRLE_iff_ker_le,
    singularOrderPreserving_greenRLE_iff_ker_le, le_antisymm_iff, and_comm]

/-- **Gomes–Howie ($\mathcal{H}$)**: in `Semigroup.singularOrderPreserving X` on a finite linear
order `X`, Green's $\mathcal{H}$-relation is equality. -/
theorem singularOrderPreserving_greenH_iff_eq {a b : singularOrderPreserving X} :
    GreenH a b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ GreenH.refl a⟩
  have hEq : (⟨a.1, a.2.1⟩ : orderPreserving X) = ⟨b.1, b.2.1⟩ :=
    orderPreserving_eq_of_range_eq_of_ker_eq
      (singularOrderPreserving_greenL_iff_range_eq.mp h.1)
      (singularOrderPreserving_greenR_iff_ker_eq.mp h.2)
  exact Subtype.ext (congrArg (Subtype.val : orderPreserving X → _) hEq)

variable (X) in
/-- `Semigroup.singularOrderPreserving X` on any finite linear order `X` is combinatorial. -/
theorem isCombinatorial_singularOrderPreserving :
    IsCombinatorial (singularOrderPreserving X) :=
  fun _ _ h ↦ singularOrderPreserving_greenH_iff_eq.mp h

variable (X) in
/-- `Semigroup.singularOrderPreserving X` on any finite linear order `X` is fundamental. -/
theorem isFundamental_singularOrderPreserving :
    IsFundamental (singularOrderPreserving X) :=
  (isCombinatorial_singularOrderPreserving X).isFundamental

/-- **Gomes–Howie ($\le_{\mathcal{J}}$)**: in `Semigroup.singularOrderPreserving X` on a finite
linear order `X`, `GreenJLE a b` holds iff `(Set.range a.1.unop).ncard ≤
(Set.range b.1.unop).ncard`. -/
theorem singularOrderPreserving_greenJLE_iff_ncard_range_le {a b : singularOrderPreserving X} :
    GreenJLE a b ↔ (Set.range a.1.unop).ncard ≤ (Set.range b.1.unop).ncard := by
  refine ⟨fun h ↦ ncard_range_le_of_greenJLE_endOp
      (h.map (⟨Subtype.val, fun _ _ ↦ rfl⟩ : singularOrderPreserving X →ₙ* (Function.End X)ᵐᵒᵖ)),
    fun hcard ↦ ?_⟩
  have hNT : Nontrivial X := nontrivial_of_mem_singularOrderPreserving a
  have : Nonempty X := hNT.to_nonempty
  obtain ⟨p, q, hp, hq, hpq, hsing⟩ := exists_monotone_factor_of_ncard_range_le a.2.1 b.2.1 hcard
  obtain ⟨hp_nbij, hq_nbij⟩ := hsing a.2.2
  refine ⟨WithOne.coe ⟨MulOpposite.op p, hp, hp_nbij⟩,
    WithOne.coe ⟨MulOpposite.op q, hq, hq_nbij⟩, ?_⟩
  rw [← WithOne.coe_mul, ← WithOne.coe_mul, WithOne.coe_inj]
  exact Subtype.ext (MulOpposite.unop_injective (funext hpq))

/-- **Gomes–Howie ($\mathcal{J}$)**: in `Semigroup.singularOrderPreserving X` on a finite linear
order `X`, `GreenJ a b` holds iff `(Set.range a.1.unop).ncard = (Set.range b.1.unop).ncard`. -/
theorem singularOrderPreserving_greenJ_iff_ncard_range_eq {a b : singularOrderPreserving X} :
    GreenJ a b ↔ (Set.range a.1.unop).ncard = (Set.range b.1.unop).ncard := by
  rw [greenJ_iff, singularOrderPreserving_greenJLE_iff_ncard_range_le,
    singularOrderPreserving_greenJLE_iff_ncard_range_le, le_antisymm_iff]

/-- **Gomes–Howie ($\mathcal{D}$)**: in `Semigroup.singularOrderPreserving X` on a finite linear
order `X`, `GreenD a b` holds iff `(Set.range a.1.unop).ncard = (Set.range b.1.unop).ncard`. -/
theorem singularOrderPreserving_greenD_iff_ncard_range_eq {a b : singularOrderPreserving X} :
    GreenD a b ↔ (Set.range a.1.unop).ncard = (Set.range b.1.unop).ncard :=
  isStable_of_finite.greenD_iff_greenJ.trans singularOrderPreserving_greenJ_iff_ncard_range_eq

end RegularityAndGreen

/-! ### 4. Left and Right Reductivity -/

section Reductivity

variable {X : Type*} [LinearOrder X] [Finite X]

variable (X) in
/-- For every finite linear order `X`, `Semigroup.singularOrderPreserving X` is unconditionally
left reductive. -/
theorem isLeftReductive_singularOrderPreserving :
    IsLeftReductive (singularOrderPreserving X) := by
  intro a b hab
  have : Nontrivial X := nontrivial_of_mem_singularOrderPreserving a
  obtain ⟨u₀, v₀, huv₀⟩ := exists_pair_ne X
  refine Subtype.ext (MulOpposite.unop_injective (funext fun z ↦ ?_))
  let cz : singularOrderPreserving X :=
    ⟨MulOpposite.op (fun _ : X ↦ z), monotone_const, fun hbij ↦ huv₀ (hbij.1 rfl)⟩
  change (cz * a).1.unop z = (cz * b).1.unop z
  exact congrArg (fun γ : singularOrderPreserving X ↦ γ.1.unop z) (hab cz)

/-- Whenever a finite linear order `X` has at least $3$ elements,
`Semigroup.singularOrderPreserving X` is right reductive. -/
theorem isRightReductive_singularOrderPreserving_of_three_le_card
    (h : 3 ≤ Nat.card X) : IsRightReductive (singularOrderPreserving X) := by
  intro a b hab
  refine Subtype.ext (MulOpposite.unop_injective (funext fun z ↦ ?_))
  let A : Set X := {a.1.unop z, b.1.unop z}
  have hA_ne : A.Nonempty := ⟨a.1.unop z, Or.inl rfl⟩
  have hA_card : A.ncard ≤ 2 :=
    (Set.ncard_insert_le (a.1.unop z) {b.1.unop z}).trans (by rw [Set.ncard_singleton])
  have hA_proper : A ≠ Set.univ := fun hEq ↦ by
    have huniv : (Set.univ : Set X).ncard = Nat.card X := Set.ncard_univ X
    rw [hEq, huniv] at hA_card
    omega
  have hnbij : ¬ Function.Bijective (orderRetract hA_ne) := fun hbij ↦
    hA_proper ((range_orderRetract hA_ne).symm.trans hbij.2.range_eq)
  let ξ : singularOrderPreserving X :=
    ⟨MulOpposite.op (orderRetract hA_ne), monotone_orderRetract hA_ne, hnbij⟩
  have hval := congrArg (fun γ : singularOrderPreserving X ↦ γ.1.unop z) (hab ξ)
  change orderRetract hA_ne (a.1.unop z) = orderRetract hA_ne (b.1.unop z) at hval
  rwa [orderRetract_apply_of_mem hA_ne (Or.inl rfl),
    orderRetract_apply_of_mem hA_ne (Or.inr rfl)] at hval

/-- On a finite linear order `X`, `Semigroup.singularOrderPreserving X` is right reductive iff
`Nat.card X ≠ 2`. -/
theorem isRightReductive_singularOrderPreserving_iff :
    IsRightReductive (singularOrderPreserving X) ↔ Nat.card X ≠ 2 := by
  refine ⟨fun hRR hcard ↦ ?_, fun hne ↦ ?_⟩
  · -- Step 1: When `Nat.card X = 2`, every singular monotone self-map is constant.
    let U : Finset X := (Set.univ : Set X).toFinite.toFinset
    have hUcard : U.card = 2 := by rw [← Set.ncard_eq_toFinset_card, Set.ncard_univ, hcard]
    let φ : Fin 2 ≃o U := U.orderIsoOfFin hUcard
    let x₀ : X := (φ 0).1; let x₁ : X := (φ 1).1
    have hx₀₁ : x₀ < x₁ := φ.strictMono (by decide : (0 : Fin 2) < 1)
    have hexh : ∀ z : X, z = x₀ ∨ z = x₁ := fun z ↦ by
      let zU : U := ⟨z, (Set.Finite.mem_toFinset _).mpr trivial⟩
      match hi : φ.symm zU with
      | ⟨0, _⟩ =>
        exact Or.inl (congrArg Subtype.val ((φ.apply_symm_apply zU).symm.trans (congrArg φ hi)))
      | ⟨1, _⟩ =>
        exact Or.inr (congrArg Subtype.val ((φ.apply_symm_apply zU).symm.trans (congrArg φ hi)))
    have hconst : ∀ ξ : singularOrderPreserving X, ξ.1.unop x₀ = ξ.1.unop x₁ := fun ξ ↦ by
      by_contra hne_val
      have hlt : ξ.1.unop x₀ < ξ.1.unop x₁ := lt_of_le_of_ne (ξ.2.1 (le_of_lt hx₀₁)) hne_val
      have hv0 : ξ.1.unop x₀ = x₀ := by
        rcases hexh (ξ.1.unop x₀) with h0 | h1
        · exact h0
        · rcases hexh (ξ.1.unop x₁) with k0 | k1
          · rw [h1, k0] at hlt; exact absurd (lt_trans hlt hx₀₁) (lt_irrefl _)
          · rw [h1, k1] at hlt; exact absurd hlt (lt_irrefl _)
      have hv1 : ξ.1.unop x₁ = x₁ := by
        rcases hexh (ξ.1.unop x₁) with k0 | k1
        · rw [hv0, k0] at hlt; exact absurd hlt (lt_irrefl _)
        · exact k1
      have hid : ξ.1.unop = id := funext fun z ↦ by
        rcases hexh z with rfl | rfl <;> simp only [id_eq, hv0, hv1]
      exact ξ.2.2 (hid ▸ Function.bijective_id)
    -- Step 2: Distinct constant maps witness the failure of right reductivity.
    let c₀ : singularOrderPreserving X :=
      ⟨MulOpposite.op (fun _ : X ↦ x₀), monotone_const, fun hbij ↦ ne_of_lt hx₀₁ (hbij.1 rfl)⟩
    let c₁ : singularOrderPreserving X :=
      ⟨MulOpposite.op (fun _ : X ↦ x₁), monotone_const, fun hbij ↦ ne_of_lt hx₀₁ (hbij.1 rfl)⟩
    have hc_eq : c₀ = c₁ := hRR fun ξ ↦
      Subtype.ext (MulOpposite.unop_injective (funext fun _ ↦ hconst ξ))
    exact ne_of_lt hx₀₁ (congrArg (fun γ : singularOrderPreserving X ↦ γ.1.unop x₀) hc_eq)
  · -- Step 3: Conversely, `Nat.card X ≤ 1` makes the semigroup empty and `3 ≤ Nat.card X` holds.
    rcases (show Nat.card X ≤ 1 ∨ 3 ≤ Nat.card X by omega) with hle1 | hge3
    · intro a _ _
      have : Nontrivial X := nontrivial_of_mem_singularOrderPreserving a
      obtain ⟨x, y, hxy⟩ := exists_pair_ne X
      have hpair : ({x, y} : Set X).ncard = 2 := Set.ncard_pair hxy
      have hle_univ : ({x, y} : Set X).ncard ≤ Nat.card X := by
        rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      omega
    · exact isRightReductive_singularOrderPreserving_of_three_le_card hge3

/-- Negative witness: `Semigroup.singularOrderPreserving (Fin 2)` is not right reductive. -/
theorem not_isRightReductive_singularOrderPreserving_fin2 :
    ¬ IsRightReductive (singularOrderPreserving (Fin 2)) := by
  rw [isRightReductive_singularOrderPreserving_iff, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

private lemma nontrivial_singularOrderPreserving_fin {n : ℕ} (hn : 2 ≤ n) :
    Nontrivial (singularOrderPreserving (Fin n)) := by
  let z0 : Fin n := ⟨0, by omega⟩; let z1 : Fin n := ⟨1, by omega⟩
  have h01 : z0 ≠ z1 := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  exact ⟨⟨⟨MulOpposite.op (fun _ : Fin n ↦ z0), monotone_const, fun h ↦ h01 (h.1 rfl)⟩,
    ⟨MulOpposite.op (fun _ : Fin n ↦ z1), monotone_const, fun h ↦ h01 (h.1 rfl)⟩,
    fun h ↦ h01 (congrArg (fun γ : singularOrderPreserving (Fin n) ↦ γ.1.unop z0) h)⟩⟩

/-- `Semigroup.singularOrderPreserving (Fin 2)` is nontrivial (containing two distinct constant
maps). -/
theorem nontrivial_singularOrderPreserving_fin2 : Nontrivial (singularOrderPreserving (Fin 2)) :=
  nontrivial_singularOrderPreserving_fin (by decide)

/-- Positive witness: `Semigroup.singularOrderPreserving (Fin 3)` is nontrivial. -/
theorem nontrivial_singularOrderPreserving_fin3 : Nontrivial (singularOrderPreserving (Fin 3)) :=
  nontrivial_singularOrderPreserving_fin (by decide)

/-- Positive witness: `Semigroup.singularOrderPreserving (Fin 3)` is right reductive. -/
theorem isRightReductive_singularOrderPreserving_fin3 :
    IsRightReductive (singularOrderPreserving (Fin 3)) :=
  isRightReductive_singularOrderPreserving_of_three_le_card
    (by rw [Nat.card_eq_fintype_card, Fintype.card_fin])

end Reductivity

end Semigroup

/-! ### 5. Transport Along Order Isomorphisms -/

namespace OrderIso

/-- Transport of singular order-preserving transformation semigroups along an order isomorphism
`e : X ≃o Y`, conjugating `α` to `y ↦ e (α (e.symm y))`. -/
@[expose] def singularOrderPreservingMulEquiv {X Y : Type*} [Preorder X] [Preorder Y]
    [Finite X] [Finite Y] (e : X ≃o Y) :
    Semigroup.singularOrderPreserving X ≃* Semigroup.singularOrderPreserving Y where
  toFun α := ⟨MulOpposite.op (fun y ↦ e (α.1.unop (e.symm y))),
    e.monotone.comp (α.2.1.comp e.symm.monotone), fun hbij ↦ α.2.2 <|
      (funext fun x ↦ by simp only [Function.comp_apply, symm_apply_apply] :
        α.1.unop = e.symm ∘ (fun y ↦ e (α.1.unop (e.symm y))) ∘ e) ▸
      e.symm.bijective.comp (hbij.comp e.bijective)⟩
  invFun β := ⟨MulOpposite.op (fun x ↦ e.symm (β.1.unop (e x))),
    e.symm.monotone.comp (β.2.1.comp e.monotone), fun hbij ↦ β.2.2 <|
      (funext fun y ↦ by simp only [Function.comp_apply, apply_symm_apply] :
        β.1.unop = e ∘ (fun x ↦ e.symm (β.1.unop (e x))) ∘ e.symm) ▸
      e.bijective.comp (hbij.comp e.symm.bijective)⟩
  left_inv α := Subtype.ext (MulOpposite.unop_injective (funext fun x ↦ by
    change e.symm (e (α.1.unop (e.symm (e x)))) = α.1.unop x; simp only [symm_apply_apply]))
  right_inv β := Subtype.ext (MulOpposite.unop_injective (funext fun y ↦ by
    change e (e.symm (β.1.unop (e (e.symm y)))) = β.1.unop y; simp only [apply_symm_apply]))
  map_mul' α β := Subtype.ext (MulOpposite.unop_injective (funext fun y ↦ by
    change e (β.1.unop (α.1.unop (e.symm y))) = e (β.1.unop (e.symm (e (α.1.unop (e.symm y)))))
    rw [symm_apply_apply]))

/-- Pointwise evaluation of `OrderIso.singularOrderPreservingMulEquiv`. -/
@[simp, grind =] theorem singularOrderPreservingMulEquiv_apply {X Y : Type*} [Preorder X]
    [Preorder Y] [Finite X] [Finite Y] (e : X ≃o Y)
    (α : Semigroup.singularOrderPreserving X) (y : Y) :
    (e.singularOrderPreservingMulEquiv α).1.unop y = e (α.1.unop (e.symm y)) := rfl

/-- Pointwise evaluation of `(OrderIso.singularOrderPreservingMulEquiv e).symm`. -/
@[simp, grind =] theorem singularOrderPreservingMulEquiv_symm_apply {X Y : Type*} [Preorder X]
    [Preorder Y] [Finite X] [Finite Y] (e : X ≃o Y)
    (β : Semigroup.singularOrderPreserving Y) (x : X) :
    (e.singularOrderPreservingMulEquiv.symm β).1.unop x = e.symm (β.1.unop (e x)) := rfl

end OrderIso

end
