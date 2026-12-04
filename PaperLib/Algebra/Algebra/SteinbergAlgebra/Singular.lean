module

public import PaperLib.Algebra.Algebra.SteinbergAlgebra.Basic
public import PaperLib.RingTheory.TwoSidedIdeal.Mul
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Singular Functions, Nowhere-Dense Supports, and S-Simplicity of Steinberg Algebras

This module develops the theory of singular functions, the two-sided ideal of singular elements,
$S$-simplicity, and Hausdorff vanishing for Steinberg convolution algebras
`PaperLib.Algebra.SteinbergAlgebra R C` over a commutative ring `R`, proved in Lean with standard
Lean axioms:

- **Singular functions and nowhere-dense supports**
  (`PaperLib.Algebra.SteinbergAlgebra.IsSingular`): an element `f : SteinbergAlgebra R C` is
  singular when `interior (Function.support ⇑f) = ∅`. Because the boundary `closure B \ B` of
  every open set `B` is closed and nowhere dense, every `f : SteinbergAlgebra R C` is locally
  constant on the open dense complement of a closed nowhere-dense set, so `f.IsSingular` is
  equivalent to nowhere-denseness of `Function.support ⇑f`.
- **Two-sided ideal structure** (`PaperLib.Algebra.SteinbergAlgebra.singularSubmodule`,
  `PaperLib.Algebra.SteinbergAlgebra.singularTwoSidedIdeal`,
  `PaperLib.Algebra.SteinbergAlgebra.singularIdeal`): singular elements are closed under addition,
  subtraction, `R`-scalar multiplication, and left and right convolution by arbitrary elements of
  `SteinbergAlgebra R C` (reduced via `SteinbergAlgebra.induction_on` to compact open bisection
  indicators using local source/target translation homeomorphisms). Under `[CompactSpace C]` and
  `[PaperLib.CategoryTheory.IsCommutativeArrows C]`, `singularTwoSidedIdeal R C` coincides with
  `singularIdeal R C` via `TwoSidedIdeal.asIdeal`.
- **Singular ideals and $S$-simplicity**
  (`PaperLib.Algebra.SteinbergAlgebra.IsSingularTwoSidedIdeal`,
  `PaperLib.Algebra.SteinbergAlgebra.IsSSimple`,
  `PaperLib.Algebra.SteinbergAlgebra.IsSingularIdeal`): a singular two-sided ideal is a nonzero
  two-sided ideal strictly contained in `singularTwoSidedIdeal R C`, and `IsSSimple R C` asserts
  that no such ideal exists; over compact commutative-arrow ample groupoids this transfers across
  `TwoSidedIdeal.ringEquivIdeal` to ordinary ideals.
- **Hausdorff vanishing and discrete group benchmarks**
  (`PaperLib.Algebra.SteinbergAlgebra.isLocallyConstant`,
  `PaperLib.Algebra.SteinbergAlgebra.isClopen_support`,
  `PaperLib.Algebra.SteinbergAlgebra.singularTwoSidedIdeal_eq_bot_of_t2Space`,
  `PaperLib.Algebra.SteinbergAlgebra.isSSimple_of_t2Space`): when `Quiver.Total C` is Hausdorff,
  every element of `SteinbergAlgebra R C` is locally constant with clopen support,
  `singularTwoSidedIdeal R C = ⊥`, and `IsSSimple R C` holds, illustrated on `SingleObj G` for
  discrete groups `G` and on `SingleObj (Multiplicative (ZMod 2))` over `ℚ`.

## Main definitions

- `PaperLib.Algebra.SteinbergAlgebra.IsSingular`,
  `PaperLib.Algebra.SteinbergAlgebra.singularSubmodule`,
  `PaperLib.Algebra.SteinbergAlgebra.singularTwoSidedIdeal`,
  `PaperLib.Algebra.SteinbergAlgebra.singularIdeal`,
  `PaperLib.Algebra.SteinbergAlgebra.IsSingularTwoSidedIdeal`,
  `PaperLib.Algebra.SteinbergAlgebra.IsSSimple`,
  `PaperLib.Algebra.SteinbergAlgebra.IsSingularIdeal`.

## Main results

- `PaperLib.Algebra.SteinbergAlgebra.exists_isClosed_isNowhereDense_locallyConstant_compl`,
  `PaperLib.Algebra.SteinbergAlgebra.isSingular_iff_isNowhereDense_support`: open-dense local
  constancy and nowhere-dense support characterization of singular elements.
- `PaperLib.Algebra.SteinbergAlgebra.IsSingular.mul_right`,
  `PaperLib.Algebra.SteinbergAlgebra.IsSingular.mul_left`,
  `PaperLib.Algebra.SteinbergAlgebra.asIdeal_singularTwoSidedIdeal`: invariance under left and right
  convolution and coincidence of `singularTwoSidedIdeal` with `singularIdeal`.
- `PaperLib.Algebra.SteinbergAlgebra.isSSimple_iff_forall`,
  `PaperLib.Algebra.SteinbergAlgebra.ringEquivIdeal_isSingularTwoSidedIdeal_iff`,
  `PaperLib.Algebra.SteinbergAlgebra.isSSimple_iff_not_exists_isSingularIdeal`,
  `PaperLib.Algebra.SteinbergAlgebra.isSSimple_iff_forall_ideal`: characterization of $S$-simplicity
  via two-sided ideals and ordinary ideals in the commutative case.
- `PaperLib.Algebra.SteinbergAlgebra.isLocallyConstant`,
  `PaperLib.Algebra.SteinbergAlgebra.isClopen_support`,
  `PaperLib.Algebra.SteinbergAlgebra.isSingular_iff_eq_zero_of_t2Space`,
  `PaperLib.Algebra.SteinbergAlgebra.singularTwoSidedIdeal_eq_bot_of_t2Space`,
  `PaperLib.Algebra.SteinbergAlgebra.singularIdeal_eq_bot_of_t2Space`,
  `PaperLib.Algebra.SteinbergAlgebra.isSSimple_of_t2Space`,
  `PaperLib.Algebra.SteinbergAlgebra.singularTwoSidedIdeal_singleObj_eq_bot`,
  `PaperLib.Algebra.SteinbergAlgebra.isSSimple_singleObj`,
  `PaperLib.Algebra.SteinbergAlgebra.singleObj_discrete_group_benchmark`,
  `PaperLib.Algebra.SteinbergAlgebra.singleObj_zmod_two_rat_benchmark`: Hausdorff vanishing and
  discrete group benchmarks.

## References

- J. Renault, *A Groupoid Approach to C\*-Algebras*, Lecture Notes in Mathematics 793, Springer,
  1980. DOI: 10.1007/bfb0091072.
- A. L. T. Paterson, *Groupoids, Inverse Semigroups, and their Operator Algebras*, Progress in
  Mathematics 170, Birkhäuser, 1999. DOI: 10.1007/978-1-4612-1774-9.
- L. O. Clark, R. Exel, E. Pardo, A. Sims, and C. Starling, *Simplicity of algebras associated to
  non-Hausdorff groupoids*, Transactions of the American Mathematical Society, 2019.
  DOI: 10.1090/tran/7840.
- B. Steinberg and N. Szakács, *Simplicity of inverse semigroup and étale groupoid algebras*,
  Advances in Mathematics, 2021. DOI: 10.1016/j.aim.2021.107611.
-/

public section

open _root_.CategoryTheory Topology

namespace PaperLib

open scoped PaperLib.CategoryTheory

namespace Algebra

namespace SteinbergAlgebra

/-! ### Total-Arrow Groupoid Inversion Helpers -/

section TotalArrowHelpers

private theorem total_comp_comp_inv {C : Type*} [Category C] [IsGroupoid C]
    (a b : Quiver.Total C) (h : a.right = b.left) (h' : (a.comp b h).right = b.right) :
    (a.comp b h).comp ⟨b.right, b.left, inv b.hom⟩ h' = a := by
  obtain ⟨x, y, f⟩ := a
  obtain ⟨y', z, g⟩ := b
  dsimp only at h
  subst h
  simp [Quiver.Total.comp_def]

private theorem total_comp_inv_comp_right {C : Type*} [Category C] [IsGroupoid C]
    (c a : Quiver.Total C) (h : c.right = a.right)
    (h' : (c.comp ⟨a.right, a.left, inv a.hom⟩ h).right = a.left) :
    (c.comp ⟨a.right, a.left, inv a.hom⟩ h).comp a h' = c := by
  obtain ⟨x, z, f⟩ := c
  obtain ⟨y, z', g⟩ := a
  dsimp only at h
  subst h
  simp [Quiver.Total.comp_def]

private theorem total_comp_inv_comp_inv {C : Type*} [Category C] [IsGroupoid C]
    (a b : Quiver.Total C) (h : b.left = a.left)
    (h' : a.right = ((⟨b.right, b.left, inv b.hom⟩ : Quiver.Total C).comp a h).right) :
    a.comp ⟨((⟨b.right, b.left, inv b.hom⟩ : Quiver.Total C).comp a h).right,
      ((⟨b.right, b.left, inv b.hom⟩ : Quiver.Total C).comp a h).left,
      inv ((⟨b.right, b.left, inv b.hom⟩ : Quiver.Total C).comp a h).hom⟩ h' = b := by
  obtain ⟨x, z, f⟩ := a
  obtain ⟨x', y, g⟩ := b
  dsimp only at h
  subst h
  have hc : (⟨y, x', inv g⟩ : Quiver.Total C).comp ⟨x', z, f⟩ rfl = ⟨y, z, inv g ≫ f⟩ := by
    simp
  rw [Quiver.Total.comp_congr rfl (congrArg (fun u : Quiver.Total C ↦
    (⟨u.right, u.left, inv u.hom⟩ : Quiver.Total C)) hc) _ rfl]
  simp

private theorem total_inv_comp_eq_of_comp_inv_eq {C : Type*} [Category C] [IsGroupoid C]
    (a b c : Quiver.Total C) (h : a.right = b.right) (hbc : c.left = a.left)
    (heq : a.comp ⟨b.right, b.left, inv b.hom⟩ h = c) :
    b = (⟨c.right, c.left, inv c.hom⟩ : Quiver.Total C).comp a hbc := by
  subst heq
  obtain ⟨x, z, f⟩ := a
  obtain ⟨y, z', g⟩ := b
  dsimp only at h
  subst h
  have hc : (⟨x, z, f⟩ : Quiver.Total C).comp ⟨z, y, inv g⟩ rfl = ⟨x, y, f ≫ inv g⟩ := by
    simp
  rw [Quiver.Total.comp_congr (congrArg (fun u : Quiver.Total C ↦
    (⟨u.right, u.left, inv u.hom⟩ : Quiver.Total C)) hc) rfl _ rfl]
  simp

end TotalArrowHelpers

/-! ### Singular Functions and Nowhere-Dense Supports -/

section SingularPredicate

variable {R C : Type*} [CommRing R] [Quiver C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)]

/-- An element `f : SteinbergAlgebra R C` is singular if its set-theoretic support has empty
interior in `Quiver.Total C`. -/
@[expose] def IsSingular (f : SteinbergAlgebra R C) : Prop :=
  interior (Function.support (f : Quiver.Total C → R)) = ∅

/-- Definitional unfolding of `PaperLib.Algebra.SteinbergAlgebra.IsSingular`. -/
theorem isSingular_def (f : SteinbergAlgebra R C) :
    f.IsSingular = (interior (Function.support (f : Quiver.Total C → R)) = ∅) := rfl

/-- Explicit empty-interior characterization of `PaperLib.Algebra.SteinbergAlgebra.IsSingular`. -/
@[simp, grind =]
theorem isSingular_iff {f : SteinbergAlgebra R C} :
    f.IsSingular ↔ interior (Function.support (f : Quiver.Total C → R)) = ∅ := Iff.rfl

/-- The zero element of `SteinbergAlgebra R C` is singular. -/
@[simp high]
theorem isSingular_zero : (0 : SteinbergAlgebra R C).IsSingular := by
  rw [isSingular_iff]
  have hsupp : Function.support ((0 : SteinbergAlgebra R C) : Quiver.Total C → R) = ∅ := by
    ext γ
    simp
  rw [hsupp, interior_empty]

/-- Negation preserves singularity of elements in `SteinbergAlgebra R C`. -/
theorem IsSingular.neg {f : SteinbergAlgebra R C} (hf : f.IsSingular) : (-f).IsSingular := by
  rw [isSingular_iff] at hf ⊢
  have hsupp : Function.support ((-f : SteinbergAlgebra R C) : Quiver.Total C → R) =
      Function.support (f : Quiver.Total C → R) := by
    ext γ
    simp
  rwa [hsupp]

/-- Negation does not change whether an element of `SteinbergAlgebra R C` is singular. -/
theorem isSingular_neg_iff {f : SteinbergAlgebra R C} : (-f).IsSingular ↔ f.IsSingular :=
  ⟨fun h ↦ neg_neg f ▸ h.neg, IsSingular.neg⟩

/-- Scalar multiplication by `r : R` preserves singularity in `SteinbergAlgebra R C`. -/
theorem IsSingular.smul {f : SteinbergAlgebra R C} (hf : f.IsSingular) (r : R) :
    (r • f).IsSingular := by
  rw [isSingular_iff] at hf ⊢
  have hsub : Function.support ((r • f : SteinbergAlgebra R C) : Quiver.Total C → R) ⊆
      Function.support (f : Quiver.Total C → R) := by
    intro γ hγ
    simp only [Function.mem_support, smul_apply, smul_eq_mul, ne_eq] at hγ ⊢
    exact fun hf0 ↦ hγ (by simp [hf0])
  exact Set.eq_empty_of_subset_empty (hf ▸ interior_mono hsub)

/-- For any open set `B` in a topological space, its boundary `closure B \ B` is closed. -/
theorem isClosed_closure_sdiff {X : Type*} [TopologicalSpace X] {B : Set X} (hB : IsOpen B) :
    IsClosed (closure B \ B) :=
  hB.frontier_eq ▸ isClosed_frontier

/-- For any open set `B` in a topological space, its boundary `closure B \ B` is nowhere dense. -/
theorem isNowhereDense_closure_sdiff {X : Type*} [TopologicalSpace X] {B : Set X}
    (hB : IsOpen B) : IsNowhereDense (closure B \ B) := by
  rw [(isClosed_closure_sdiff hB).isNowhereDense_iff, ← hB.frontier_eq, ← frontier_compl]
  exact interior_frontier hB.isClosed_compl

/-- Every element `f : SteinbergAlgebra R C` is locally constant on the open dense complement of
a closed nowhere-dense subset `D` of `Quiver.Total C`. -/
theorem exists_isClosed_isNowhereDense_locallyConstant_compl (f : SteinbergAlgebra R C) :
    ∃ D : Set (Quiver.Total C), IsClosed D ∧ IsNowhereDense D ∧
      ∀ γ ∈ Dᶜ, ∃ W : Set (Quiver.Total C), IsOpen W ∧ γ ∈ W ∧ ∀ η ∈ W, f η = f γ := by
  classical
  obtain ⟨F, hF, c, rfl⟩ := f.exists_finset_sum_indicator
  refine ⟨⋃ B ∈ F, (closure B \ B), isClosed_biUnion_finset fun B hB ↦
      isClosed_closure_sdiff (hF B hB).2.isOpen,
    IsNowhereDense.biUnion fun B hB ↦ isNowhereDense_closure_sdiff (hF B hB).2.isOpen, ?_⟩
  intro γ hγ
  simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and] at hγ
  refine ⟨⋂ B ∈ F, if γ ∈ B then B else (closure B)ᶜ,
    isOpen_biInter_finset fun B hB ↦ ?_, Set.mem_iInter₂.mpr fun B hB ↦ ?_, fun η hη ↦ ?_⟩
  · split_ifs
    · exact (hF B hB).2.isOpen
    · exact isClosed_closure.isOpen_compl
  · split_ifs with hγB
    · exact hγB
    · intro hcl
      exact hγ B hB ⟨hcl, hγB⟩
  · simp only [Set.mem_iInter₂] at hη
    simp only [sum_apply, smul_apply, coe_indicator]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    have hηB := hη B.1 B.2
    have hiff : η ∈ B.1 ↔ γ ∈ B.1 := by
      split_ifs at hηB with hγB
      · exact ⟨fun _ ↦ hγB, fun _ ↦ hηB⟩
      · exact ⟨fun hη1 ↦ (hηB (subset_closure hη1)).elim, fun hγ1 ↦ (hγB hγ1).elim⟩
    by_cases hγB : γ ∈ B.1
    · rw [Set.indicator_of_mem hγB, Set.indicator_of_mem (hiff.mpr hγB)]
      simp only [Pi.one_apply]
    · rw [Set.indicator_of_notMem hγB, Set.indicator_of_notMem (hiff.not.mpr hγB)]

/-- An element `f : SteinbergAlgebra R C` is singular if and only if its support is nowhere dense
in `Quiver.Total C`. -/
theorem isSingular_iff_isNowhereDense_support {f : SteinbergAlgebra R C} :
    f.IsSingular ↔ IsNowhereDense (Function.support (f : Quiver.Total C → R)) := by
  constructor
  · intro hf
    rw [isSingular_iff] at hf
    obtain ⟨D, -, hDnd, hloc⟩ := exists_isClosed_isNowhereDense_locallyConstant_compl f
    refine hDnd.mono fun γ hγ ↦ ?_
    by_contra hγD
    obtain ⟨W, hWo, hγW, hWconst⟩ := hloc γ hγD
    have hWsub : W ⊆ Function.support (f : Quiver.Total C → R) := by
      intro η hηW
      simp only [Function.mem_support, ne_eq] at hγ ⊢
      rwa [hWconst η hηW]
    have hγint : γ ∈ interior (Function.support (f : Quiver.Total C → R)) :=
      interior_maximal hWsub hWo hγW
    rw [hf] at hγint
    exact hγint
  · intro hnd
    rw [isSingular_iff]
    exact Set.eq_empty_of_subset_empty (hnd ▸ interior_mono subset_closure)

/-- The sum of two singular elements in `SteinbergAlgebra R C` is singular. -/
theorem IsSingular.add {f g : SteinbergAlgebra R C} (hf : f.IsSingular) (hg : g.IsSingular) :
    (f + g).IsSingular := by
  rw [isSingular_iff_isNowhereDense_support] at hf hg ⊢
  have hsub : Function.support ((f + g : SteinbergAlgebra R C) : Quiver.Total C → R) ⊆
      Function.support (f : Quiver.Total C → R) ∪ Function.support (g : Quiver.Total C → R) := by
    intro γ hγ
    simpa [add_apply] using Function.support_add (f : Quiver.Total C → R) g hγ
  exact (hf.union hg).mono hsub

/-- The difference of two singular elements in `SteinbergAlgebra R C` is singular. -/
theorem IsSingular.sub {f g : SteinbergAlgebra R C} (hf : f.IsSingular) (hg : g.IsSingular) :
    (f - g).IsSingular := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

end SingularPredicate

/-- The `R`-submodule of singular elements in `SteinbergAlgebra R C`. -/
@[expose] def singularSubmodule (R : Type*) (C : Type*) [CommRing R] [Quiver C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] : Submodule R (SteinbergAlgebra R C) where
  carrier := {f : SteinbergAlgebra R C | f.IsSingular}
  zero_mem' := isSingular_zero
  add_mem' hf hg := hf.add hg
  smul_mem' r _ hf := hf.smul r

/-- Definitional unfolding of `PaperLib.Algebra.SteinbergAlgebra.singularSubmodule`. -/
theorem singularSubmodule_def (R : Type*) (C : Type*) [CommRing R] [Quiver C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] :
    (singularSubmodule R C : Set (SteinbergAlgebra R C)) = {f | f.IsSingular} := rfl

section SingularSubmoduleMem

variable {R C : Type*} [CommRing R] [Quiver C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)]

/-- Membership characterization for `PaperLib.Algebra.SteinbergAlgebra.singularSubmodule`. -/
@[simp, grind =]
theorem mem_singularSubmodule_iff {f : SteinbergAlgebra R C} :
    f ∈ singularSubmodule R C ↔ f.IsSingular := Iff.rfl

end SingularSubmoduleMem

/-! ### Two-Sided Ideal Structure of Singular Functions -/

section SingularTwoSidedIdeal

variable {R C : Type*} [CommRing R] [Category C] [IsGroupoid C] [TopologicalSpace C]
  [T2Space C] [TopologicalSpace (Quiver.Total C)] [TauCeti.IsTopologicalGroupoid C]

/-- Right convolution by the indicator of a compact open bisection preserves singularity. -/
theorem IsSingular.mul_indicator_right {f : SteinbergAlgebra R C} (hf : f.IsSingular)
    {B : Set (Quiver.Total C)} (hBc : IsCompact B)
    (hBo : PaperLib.CategoryTheory.IsOpenBisection B) :
    (f * indicator R B hBc hBo).IsSingular := by
  let fL : B → C := B.domRestrict Quiver.Total.left
  let hfL := hBo.isOpenEmbedding_left
  let eBl : B ≃ₜ Set.range fL := hfL.toIsEmbedding.toHomeomorph
  let fR : B → C := B.domRestrict Quiver.Total.right
  let hfR := hBo.isOpenEmbedding_right
  let eBr : B ≃ₜ Set.range fR := hfR.toIsEmbedding.toHomeomorph
  let O_ll : Set (Quiver.Total C) := Quiver.Total.left ⁻¹' Set.range fL
  let O_lr : Set (Quiver.Total C) := Quiver.Total.left ⁻¹' Set.range fR
  have hO_lr : IsOpen O_lr :=
    hfR.isOpen_range.preimage TauCeti.IsTopologicalGroupoid.continuous_source
  let β : O_ll → B := fun γ ↦ eBl.symm ⟨γ.1.left, γ.2⟩
  have hβ_cont : Continuous β := eBl.symm.continuous.comp
    ((TauCeti.IsTopologicalGroupoid.continuous_source.comp continuous_subtype_val).subtype_mk
      fun γ ↦ γ.2)
  have hβ_left (γ : O_ll) : (β γ).1.left = γ.1.left :=
    congrArg Subtype.val (eBl.apply_symm_apply ⟨γ.1.left, γ.2⟩)
  let α : O_lr → B := fun η ↦ eBr.symm ⟨η.1.left, η.2⟩
  have hα_cont : Continuous α := eBr.symm.continuous.comp
    ((TauCeti.IsTopologicalGroupoid.continuous_source.comp continuous_subtype_val).subtype_mk
      fun η ↦ η.2)
  have hα_right (η : O_lr) : (α η).1.right = η.1.left :=
    congrArg Subtype.val (eBr.apply_symm_apply ⟨η.1.left, η.2⟩)
  let τ_val : O_ll → Quiver.Total C := fun γ ↦
    (⟨(β γ).1.right, (β γ).1.left, inv (β γ).1.hom⟩ : Quiver.Total C).comp γ.1 (hβ_left γ)
  have hτ_left (γ : O_ll) : (τ_val γ).left = (β γ).1.right := Quiver.Total.comp_left _ _ _
  have hτ_mem (γ : O_ll) : τ_val γ ∈ O_lr := ⟨β γ, (hτ_left γ).symm⟩
  have hτ_cont : Continuous τ_val := TauCeti.IsTopologicalGroupoid.continuous_comp.comp
    (((TauCeti.IsTopologicalGroupoid.continuous_inverse.comp
      (continuous_subtype_val.comp hβ_cont)).prodMk continuous_subtype_val).subtype_mk
        fun γ ↦ hβ_left γ)
  let σ_val : O_lr → Quiver.Total C := fun η ↦ (α η).1.comp η.1 (hα_right η)
  have hσ_left (η : O_lr) : (σ_val η).left = (α η).1.left := Quiver.Total.comp_left _ _ _
  have hσ_mem (η : O_lr) : σ_val η ∈ O_ll := ⟨α η, (hσ_left η).symm⟩
  have hσ_cont : Continuous σ_val := TauCeti.IsTopologicalGroupoid.continuous_comp.comp
    (((continuous_subtype_val.comp hα_cont).prodMk continuous_subtype_val).subtype_mk hα_right)
  let φ : O_ll ≃ₜ O_lr :=
    { toFun γ := ⟨τ_val γ, hτ_mem γ⟩
      invFun η := ⟨σ_val η, hσ_mem η⟩
      left_inv γ := by
        apply Subtype.ext
        have hα_eq : α ⟨τ_val γ, hτ_mem γ⟩ = β γ :=
          eBr.injective (Subtype.ext ((hα_right ⟨τ_val γ, hτ_mem γ⟩).trans (hτ_left γ)))
        have hcomp : σ_val ⟨τ_val γ, hτ_mem γ⟩ =
            (β γ).1.comp (τ_val γ) (hτ_left γ).symm :=
          Quiver.Total.comp_congr (congrArg Subtype.val hα_eq) rfl _ _
        exact hcomp.trans (Quiver.Total.comp_inv_comp (β γ).1 γ.1 (hβ_left γ) (hτ_left γ).symm)
      right_inv η := by
        apply Subtype.ext
        have hβ_eq : β ⟨σ_val η, hσ_mem η⟩ = α η :=
          eBl.injective (Subtype.ext ((hβ_left ⟨σ_val η, hσ_mem η⟩).trans (hσ_left η)))
        have hβinv : (⟨(β ⟨σ_val η, hσ_mem η⟩).1.right, (β ⟨σ_val η, hσ_mem η⟩).1.left,
            inv (β ⟨σ_val η, hσ_mem η⟩).1.hom⟩ : Quiver.Total C) =
            ⟨(α η).1.right, (α η).1.left, inv (α η).1.hom⟩ :=
          congrArg (fun b : B ↦ (⟨b.1.right, b.1.left, inv b.1.hom⟩ : Quiver.Total C)) hβ_eq
        have hcomp : τ_val ⟨σ_val η, hσ_mem η⟩ =
            (⟨(α η).1.right, (α η).1.left, inv (α η).1.hom⟩ : Quiver.Total C).comp
              (σ_val η) (hσ_left η).symm :=
          Quiver.Total.comp_congr hβinv rfl _ _
        exact hcomp.trans (Quiver.Total.inv_comp_comp (α η).1 η.1 (hα_right η) (hσ_left η).symm)
      continuous_toFun := hτ_cont.subtype_mk hτ_mem
      continuous_invFun := hσ_cont.subtype_mk hσ_mem }
  have hmul_out {γ : Quiver.Total C} (hγ : γ ∉ O_ll) :
      (f * indicator R B hBc hBo) γ = 0 := by
    rw [mul_apply]
    refine finsum_eq_zero_of_forall_eq_zero fun η ↦ ?_
    have hnot : γ.comp ⟨η.1.right, η.1.left, inv η.1.hom⟩ η.2.symm ∉ B := by
      intro hmem
      have hξl : (γ.comp ⟨η.1.right, η.1.left, inv η.1.hom⟩ η.2.symm).left = γ.left :=
        Quiver.Total.comp_left _ _ _
      exact hγ ⟨⟨_, hmem⟩, hξl⟩
    rw [indicator_of_notMem hnot, mul_zero]
  have hmul_in (γ : O_ll) : (f * indicator R B hBc hBo) γ.1 = f (φ γ).1 := by
    rw [mul_apply]
    let η₀ : {η : Quiver.Total C // η.right = γ.1.right} :=
      ⟨(φ γ).1, Quiver.Total.comp_right _ _ _⟩
    rw [finsum_eq_single _ η₀]
    · have harg : γ.1.comp ⟨η₀.1.right, η₀.1.left, inv η₀.1.hom⟩ η₀.2.symm = (β γ).1 :=
        total_comp_inv_comp_inv γ.1 (β γ).1 (hβ_left γ) η₀.2.symm
      rw [harg, indicator_of_mem (β γ).2, mul_one]
    · intro η hηne
      by_cases hmem : γ.1.comp ⟨η.1.right, η.1.left, inv η.1.hom⟩ η.2.symm ∈ B
      · have hξl : (γ.1.comp ⟨η.1.right, η.1.left, inv η.1.hom⟩ η.2.symm).left = γ.1.left :=
          Quiver.Total.comp_left _ _ _
        have heq : γ.1.comp ⟨η.1.right, η.1.left, inv η.1.hom⟩ η.2.symm = (β γ).1 :=
          hBo.injOn_left hmem (β γ).2 (hξl.trans (hβ_left γ).symm)
        have hηeq : η.1 = η₀.1 :=
          total_inv_comp_eq_of_comp_inv_eq γ.1 η.1 (β γ).1 η.2.symm (hβ_left γ) heq
        exact (hηne (Subtype.ext hηeq)).elim
      · rw [indicator_of_notMem hmem, mul_zero]
  rw [isSingular_iff, Set.eq_empty_iff_forall_notMem]
  intro γ hγint
  let W : Set (Quiver.Total C) :=
    interior (Function.support ((f * indicator R B hBc hBo : SteinbergAlgebra R C) :
      Quiver.Total C → R))
  have hW_sub : W ⊆ O_ll := fun x hxW ↦ by
    by_contra hxO
    have hxsupp := interior_subset hxW
    simp only [Function.mem_support, ne_eq] at hxsupp
    exact hxsupp (hmul_out hxO)
  let W' : Set O_ll := Subtype.val ⁻¹' W
  have hW'_open : IsOpen W' := isOpen_interior.preimage continuous_subtype_val
  let U : Set (Quiver.Total C) := Subtype.val '' (φ '' W')
  have hU_open : IsOpen U := hO_lr.isOpenMap_subtype_val _ (φ.isOpenMap W' hW'_open)
  have hU_sub : U ⊆ Function.support (f : Quiver.Total C → R) := by
    rintro _ ⟨_, ⟨x, hxW', rfl⟩, rfl⟩
    have hxsupp := interior_subset hxW'
    simp only [Function.mem_support, ne_eq] at hxsupp ⊢
    rwa [← hmul_in x]
  have hU_empty : U = ∅ := by
    have hU_int : U ⊆ interior (Function.support (f : Quiver.Total C → R)) :=
      interior_maximal hU_sub hU_open
    rw [isSingular_iff.mp hf] at hU_int
    exact Set.subset_empty_iff.mp hU_int
  have hmemU : (φ ⟨γ, hW_sub hγint⟩).1 ∈ U :=
    ⟨φ ⟨γ, hW_sub hγint⟩, ⟨⟨γ, hW_sub hγint⟩, hγint, rfl⟩, rfl⟩
  rw [hU_empty] at hmemU
  exact hmemU

/-- Left convolution by the indicator of a compact open bisection preserves singularity. -/
theorem IsSingular.mul_indicator_left {f : SteinbergAlgebra R C} (hf : f.IsSingular)
    {B : Set (Quiver.Total C)} (hBc : IsCompact B)
    (hBo : PaperLib.CategoryTheory.IsOpenBisection B) :
    (indicator R B hBc hBo * f).IsSingular := by
  let fL : B → C := B.domRestrict Quiver.Total.left
  let hfL := hBo.isOpenEmbedding_left
  let eBl : B ≃ₜ Set.range fL := hfL.toIsEmbedding.toHomeomorph
  let fR : B → C := B.domRestrict Quiver.Total.right
  let hfR := hBo.isOpenEmbedding_right
  let eBr : B ≃ₜ Set.range fR := hfR.toIsEmbedding.toHomeomorph
  let O_rr : Set (Quiver.Total C) := Quiver.Total.right ⁻¹' Set.range fR
  let O_rl : Set (Quiver.Total C) := Quiver.Total.right ⁻¹' Set.range fL
  have hO_rl : IsOpen O_rl :=
    hfL.isOpen_range.preimage TauCeti.IsTopologicalGroupoid.continuous_target
  let α : O_rr → B := fun γ ↦ eBr.symm ⟨γ.1.right, γ.2⟩
  have hα_cont : Continuous α := eBr.symm.continuous.comp
    ((TauCeti.IsTopologicalGroupoid.continuous_target.comp continuous_subtype_val).subtype_mk
      fun γ ↦ γ.2)
  have hα_right (γ : O_rr) : (α γ).1.right = γ.1.right :=
    congrArg Subtype.val (eBr.apply_symm_apply ⟨γ.1.right, γ.2⟩)
  let β : O_rl → B := fun ξ ↦ eBl.symm ⟨ξ.1.right, ξ.2⟩
  have hβ_cont : Continuous β := eBl.symm.continuous.comp
    ((TauCeti.IsTopologicalGroupoid.continuous_target.comp continuous_subtype_val).subtype_mk
      fun ξ ↦ ξ.2)
  have hβ_left (ξ : O_rl) : (β ξ).1.left = ξ.1.right :=
    congrArg Subtype.val (eBl.apply_symm_apply ⟨ξ.1.right, ξ.2⟩)
  let lam_val : O_rr → Quiver.Total C := fun γ ↦
    γ.1.comp ⟨(α γ).1.right, (α γ).1.left, inv (α γ).1.hom⟩ (hα_right γ).symm
  have hlam_right (γ : O_rr) : (lam_val γ).right = (α γ).1.left := Quiver.Total.comp_right _ _ _
  have hlam_mem (γ : O_rr) : lam_val γ ∈ O_rl := ⟨α γ, (hlam_right γ).symm⟩
  have hlam_cont : Continuous lam_val := TauCeti.IsTopologicalGroupoid.continuous_comp.comp
    ((continuous_subtype_val.prodMk (TauCeti.IsTopologicalGroupoid.continuous_inverse.comp
      (continuous_subtype_val.comp hα_cont))).subtype_mk fun γ ↦ (hα_right γ).symm)
  let inv_val : O_rl → Quiver.Total C := fun ξ ↦ ξ.1.comp (β ξ).1 (hβ_left ξ).symm
  have hinv_right (ξ : O_rl) : (inv_val ξ).right = (β ξ).1.right := Quiver.Total.comp_right _ _ _
  have hinv_mem (ξ : O_rl) : inv_val ξ ∈ O_rr := ⟨β ξ, (hinv_right ξ).symm⟩
  have hinv_cont : Continuous inv_val := TauCeti.IsTopologicalGroupoid.continuous_comp.comp
    ((continuous_subtype_val.prodMk (continuous_subtype_val.comp hβ_cont)).subtype_mk
      fun ξ ↦ (hβ_left ξ).symm)
  let ψ : O_rr ≃ₜ O_rl :=
    { toFun γ := ⟨lam_val γ, hlam_mem γ⟩
      invFun ξ := ⟨inv_val ξ, hinv_mem ξ⟩
      left_inv γ := by
        apply Subtype.ext
        have hβ_eq : β ⟨lam_val γ, hlam_mem γ⟩ = α γ :=
          eBl.injective (Subtype.ext ((hβ_left ⟨lam_val γ, hlam_mem γ⟩).trans (hlam_right γ)))
        have hcomp : inv_val ⟨lam_val γ, hlam_mem γ⟩ =
            (lam_val γ).comp (α γ).1 (hlam_right γ) :=
          Quiver.Total.comp_congr rfl (congrArg Subtype.val hβ_eq) _ _
        exact hcomp.trans (total_comp_inv_comp_right γ.1 (α γ).1 (hα_right γ).symm
          (hlam_right γ))
      right_inv ξ := by
        apply Subtype.ext
        have hα_eq : α ⟨inv_val ξ, hinv_mem ξ⟩ = β ξ :=
          eBr.injective (Subtype.ext ((hα_right ⟨inv_val ξ, hinv_mem ξ⟩).trans (hinv_right ξ)))
        have hαinv : (⟨(α ⟨inv_val ξ, hinv_mem ξ⟩).1.right, (α ⟨inv_val ξ, hinv_mem ξ⟩).1.left,
            inv (α ⟨inv_val ξ, hinv_mem ξ⟩).1.hom⟩ : Quiver.Total C) =
            ⟨(β ξ).1.right, (β ξ).1.left, inv (β ξ).1.hom⟩ :=
          congrArg (fun b : B ↦ (⟨b.1.right, b.1.left, inv b.1.hom⟩ : Quiver.Total C)) hα_eq
        have hcomp : lam_val ⟨inv_val ξ, hinv_mem ξ⟩ =
            (inv_val ξ).comp ⟨(β ξ).1.right, (β ξ).1.left, inv (β ξ).1.hom⟩
              (hinv_right ξ) :=
          Quiver.Total.comp_congr rfl hαinv _ _
        exact hcomp.trans (total_comp_comp_inv ξ.1 (β ξ).1 (hβ_left ξ).symm (hinv_right ξ))
      continuous_toFun := hlam_cont.subtype_mk hlam_mem
      continuous_invFun := hinv_cont.subtype_mk hinv_mem }
  have hmul_out {γ : Quiver.Total C} (hγ : γ ∉ O_rr) :
      (indicator R B hBc hBo * f) γ = 0 := by
    rw [mul_apply]
    refine finsum_eq_zero_of_forall_eq_zero fun η ↦ ?_
    have hnot : η.1 ∉ B := fun hmem ↦ hγ ⟨⟨η.1, hmem⟩, η.2⟩
    rw [indicator_of_notMem hnot, zero_mul]
  have hmul_in (γ : O_rr) : (indicator R B hBc hBo * f) γ.1 = f (ψ γ).1 := by
    rw [mul_apply]
    let η₀ : {η : Quiver.Total C // η.right = γ.1.right} := ⟨(α γ).1, hα_right γ⟩
    rw [finsum_eq_single _ η₀]
    · rw [indicator_of_mem (α γ).2, one_mul]
      rfl
    · intro η hηne
      have hnot : η.1 ∉ B := fun hmem ↦
        hηne (Subtype.ext (hBo.injOn_right hmem (α γ).2 (η.2.trans (hα_right γ).symm)))
      rw [indicator_of_notMem hnot, zero_mul]
  rw [isSingular_iff, Set.eq_empty_iff_forall_notMem]
  intro γ hγint
  let W : Set (Quiver.Total C) :=
    interior (Function.support ((indicator R B hBc hBo * f : SteinbergAlgebra R C) :
      Quiver.Total C → R))
  have hW_sub : W ⊆ O_rr := fun x hxW ↦ by
    by_contra hxO
    have hxsupp := interior_subset hxW
    simp only [Function.mem_support, ne_eq] at hxsupp
    exact hxsupp (hmul_out hxO)
  let W' : Set O_rr := Subtype.val ⁻¹' W
  have hW'_open : IsOpen W' := isOpen_interior.preimage continuous_subtype_val
  let U : Set (Quiver.Total C) := Subtype.val '' (ψ '' W')
  have hU_open : IsOpen U := hO_rl.isOpenMap_subtype_val _ (ψ.isOpenMap W' hW'_open)
  have hU_sub : U ⊆ Function.support (f : Quiver.Total C → R) := by
    rintro _ ⟨_, ⟨x, hxW', rfl⟩, rfl⟩
    have hxsupp := interior_subset hxW'
    simp only [Function.mem_support, ne_eq] at hxsupp ⊢
    rwa [← hmul_in x]
  have hU_empty : U = ∅ := by
    have hU_int : U ⊆ interior (Function.support (f : Quiver.Total C → R)) :=
      interior_maximal hU_sub hU_open
    rw [isSingular_iff.mp hf] at hU_int
    exact Set.subset_empty_iff.mp hU_int
  have hmemU : (ψ ⟨γ, hW_sub hγint⟩).1 ∈ U :=
    ⟨ψ ⟨γ, hW_sub hγint⟩, ⟨⟨γ, hW_sub hγint⟩, hγint, rfl⟩, rfl⟩
  rw [hU_empty] at hmemU
  exact hmemU

/-- Right convolution by any element of `SteinbergAlgebra R C` preserves singularity. -/
theorem IsSingular.mul_right {f : SteinbergAlgebra R C} (hf : f.IsSingular)
    (g : SteinbergAlgebra R C) : (f * g).IsSingular := by
  refine g.induction_on (p := fun g ↦ (f * g).IsSingular) ?_ ?_ ?_ ?_
  · rw [mul_zero]; exact isSingular_zero
  · intro B hBc hBo; exact hf.mul_indicator_right hBc hBo
  · intro g₁ g₂ hg₁ hg₂; rw [mul_add]; exact hg₁.add hg₂
  · intro r g₁ hg₁; rw [mul_smul_comm]; exact hg₁.smul r

/-- Left convolution by any element of `SteinbergAlgebra R C` preserves singularity. -/
theorem IsSingular.mul_left {f : SteinbergAlgebra R C} (hf : f.IsSingular)
    (g : SteinbergAlgebra R C) : (g * f).IsSingular := by
  refine g.induction_on (p := fun g ↦ (g * f).IsSingular) ?_ ?_ ?_ ?_
  · rw [zero_mul]; exact isSingular_zero
  · intro B hBc hBo; exact hf.mul_indicator_left hBc hBo
  · intro g₁ g₂ hg₁ hg₂; rw [add_mul]; exact hg₁.add hg₂
  · intro r g₁ hg₁; rw [smul_mul_assoc]; exact hg₁.smul r

end SingularTwoSidedIdeal

/-- The two-sided ideal `singularTwoSidedIdeal R C` of singular functions in
`SteinbergAlgebra R C`. -/
@[expose] noncomputable def singularTwoSidedIdeal (R : Type*) (C : Type*) [CommRing R] [Category C]
    [IsGroupoid C] [TopologicalSpace C] [T2Space C] [TopologicalSpace (Quiver.Total C)]
    [TauCeti.IsTopologicalGroupoid C] : TwoSidedIdeal (SteinbergAlgebra R C) :=
  TwoSidedIdeal.mk' {f : SteinbergAlgebra R C | f.IsSingular}
    isSingular_zero
    (fun hf hg ↦ hf.add hg)
    (fun hf ↦ hf.neg)
    (fun {g _} hf ↦ hf.mul_left g)
    (fun {_ g} hf ↦ hf.mul_right g)

/-- Definitional unfolding of `PaperLib.Algebra.SteinbergAlgebra.singularTwoSidedIdeal`. -/
theorem singularTwoSidedIdeal_def (R : Type*) (C : Type*) [CommRing R] [Category C]
    [IsGroupoid C] [TopologicalSpace C] [T2Space C] [TopologicalSpace (Quiver.Total C)]
    [TauCeti.IsTopologicalGroupoid C] :
    singularTwoSidedIdeal R C =
      TwoSidedIdeal.mk' {f : SteinbergAlgebra R C | f.IsSingular}
        isSingular_zero
        (fun hf hg ↦ hf.add hg)
        (fun hf ↦ hf.neg)
        (fun {g _} hf ↦ hf.mul_left g)
        (fun {_ g} hf ↦ hf.mul_right g) := rfl

section SingularTwoSidedIdealMem

variable {R C : Type*} [CommRing R] [Category C] [IsGroupoid C] [TopologicalSpace C]
  [T2Space C] [TopologicalSpace (Quiver.Total C)] [TauCeti.IsTopologicalGroupoid C]

/-- An element belongs to `singularTwoSidedIdeal R C` if and only if it is singular. -/
@[simp, grind =]
theorem mem_singularTwoSidedIdeal_iff {f : SteinbergAlgebra R C} :
    f ∈ singularTwoSidedIdeal R C ↔ f.IsSingular := by
  rw [singularTwoSidedIdeal_def, TwoSidedIdeal.mem_mk']
  exact Iff.rfl

end SingularTwoSidedIdealMem

/-- Over an ample groupoid with compact Hausdorff object space, the singular functions form an
`Ideal (SteinbergAlgebra R C)`. -/
@[expose] noncomputable def singularIdeal (R : Type*) (C : Type*) [CommRing R] [Category C]
    [IsGroupoid C] [TopologicalSpace C] [T2Space C] [TopologicalSpace (Quiver.Total C)]
    [PaperLib.CategoryTheory.IsAmpleGroupoid C] [CompactSpace C] :
    Ideal (SteinbergAlgebra R C) where
  carrier := {f : SteinbergAlgebra R C | f.IsSingular}
  zero_mem' := isSingular_zero
  add_mem' hf hg := hf.add hg
  smul_mem' g _ hf := hf.mul_left g

/-- Definitional unfolding of the underlying set of
`PaperLib.Algebra.SteinbergAlgebra.singularIdeal`. -/
theorem singularIdeal_def (R : Type*) (C : Type*) [CommRing R] [Category C] [IsGroupoid C]
    [TopologicalSpace C] [T2Space C] [TopologicalSpace (Quiver.Total C)]
    [PaperLib.CategoryTheory.IsAmpleGroupoid C] [CompactSpace C] :
    (singularIdeal R C : Set (SteinbergAlgebra R C)) = {f | f.IsSingular} := rfl

section SingularIdealCommutative

variable {R C : Type*} [CommRing R] [Category C] [IsGroupoid C] [TopologicalSpace C]
  [T2Space C] [TopologicalSpace (Quiver.Total C)] [PaperLib.CategoryTheory.IsAmpleGroupoid C]
  [CompactSpace C]

/-- An element belongs to `singularIdeal R C` if and only if it is singular. -/
@[simp, grind =]
theorem mem_singularIdeal_iff {f : SteinbergAlgebra R C} :
    f ∈ singularIdeal R C ↔ f.IsSingular := Iff.rfl

/-- Converting `singularTwoSidedIdeal R C` to a left ideal via `TwoSidedIdeal.asIdeal` yields
`singularIdeal R C`. -/
theorem asIdeal_singularTwoSidedIdeal :
    (singularTwoSidedIdeal R C).asIdeal = singularIdeal R C := by
  ext f
  rw [TwoSidedIdeal.mem_asIdeal, mem_singularTwoSidedIdeal_iff, mem_singularIdeal_iff]

end SingularIdealCommutative

/-! ### Singular Ideals and S-Simplicity -/

section SSimplicity

variable {R C : Type*} [CommRing R] [Category C] [IsGroupoid C] [TopologicalSpace C]
  [T2Space C] [TopologicalSpace (Quiver.Total C)] [TauCeti.IsTopologicalGroupoid C]

/-- A two-sided ideal `J` of `SteinbergAlgebra R C` is a singular ideal if it is nonzero and
strictly contained in `singularTwoSidedIdeal R C`. -/
@[expose] def IsSingularTwoSidedIdeal (J : TwoSidedIdeal (SteinbergAlgebra R C)) : Prop :=
  J ≠ ⊥ ∧ J < singularTwoSidedIdeal R C

/-- Definitional unfolding of `PaperLib.Algebra.SteinbergAlgebra.IsSingularTwoSidedIdeal`. -/
theorem isSingularTwoSidedIdeal_def (J : TwoSidedIdeal (SteinbergAlgebra R C)) :
    IsSingularTwoSidedIdeal J = (J ≠ ⊥ ∧ J < singularTwoSidedIdeal R C) := rfl

/-- Explicit characterization of `PaperLib.Algebra.SteinbergAlgebra.IsSingularTwoSidedIdeal`. -/
@[grind =]
theorem isSingularTwoSidedIdeal_iff {J : TwoSidedIdeal (SteinbergAlgebra R C)} :
    IsSingularTwoSidedIdeal J ↔ J ≠ ⊥ ∧ J < singularTwoSidedIdeal R C := Iff.rfl

end SSimplicity

/-- The Steinberg algebra `SteinbergAlgebra R C` is $S$-simple if it admits no singular two-sided
ideal, i.e., no nonzero two-sided ideal strictly contained in `singularTwoSidedIdeal R C`. -/
@[expose] def IsSSimple (R : Type*) (C : Type*) [CommRing R] [Category C] [IsGroupoid C]
    [TopologicalSpace C] [T2Space C] [TopologicalSpace (Quiver.Total C)]
    [TauCeti.IsTopologicalGroupoid C] : Prop :=
  ¬ ∃ J : TwoSidedIdeal (SteinbergAlgebra R C), IsSingularTwoSidedIdeal J

/-- Definitional unfolding of `PaperLib.Algebra.SteinbergAlgebra.IsSSimple`. -/
theorem isSSimple_def (R : Type*) (C : Type*) [CommRing R] [Category C] [IsGroupoid C]
    [TopologicalSpace C] [T2Space C] [TopologicalSpace (Quiver.Total C)]
    [TauCeti.IsTopologicalGroupoid C] :
    IsSSimple R C = ¬ ∃ J : TwoSidedIdeal (SteinbergAlgebra R C), IsSingularTwoSidedIdeal J := rfl

section SSimplicityLemmas

variable {R C : Type*} [CommRing R] [Category C] [IsGroupoid C] [TopologicalSpace C]
  [T2Space C] [TopologicalSpace (Quiver.Total C)] [TauCeti.IsTopologicalGroupoid C]

/-- Characterization of `PaperLib.Algebra.SteinbergAlgebra.IsSSimple` by nonexistence of a
singular two-sided ideal. -/
@[grind =]
theorem isSSimple_iff :
    IsSSimple R C ↔ ¬ ∃ J : TwoSidedIdeal (SteinbergAlgebra R C), IsSingularTwoSidedIdeal J :=
  Iff.rfl

/-- `SteinbergAlgebra R C` is $S$-simple if and only if every two-sided ideal contained in
`singularTwoSidedIdeal R C` is either `⊥` or `singularTwoSidedIdeal R C`. -/
theorem isSSimple_iff_forall :
    IsSSimple R C ↔
      ∀ J : TwoSidedIdeal (SteinbergAlgebra R C),
        J ≤ singularTwoSidedIdeal R C → J = ⊥ ∨ J = singularTwoSidedIdeal R C := by
  rw [isSSimple_iff]
  constructor
  · intro h J hJ
    rcases lt_or_eq_of_le hJ with hlt | heq
    · exact Or.inl (by by_contra hne; exact h ⟨J, hne, hlt⟩)
    · exact Or.inr heq
  · rintro h ⟨J, hne, hlt⟩
    rcases h J hlt.le with rfl | heq
    · exact hne rfl
    · exact hlt.ne heq

end SSimplicityLemmas

section SSimplicityCommutative

variable {R C : Type*} [CommRing R] [Category C] [IsGroupoid C] [TopologicalSpace C]
  [T2Space C] [TopologicalSpace (Quiver.Total C)] [PaperLib.CategoryTheory.IsAmpleGroupoid C]
  [CompactSpace C]

/-- Over a compact ample groupoid, an ideal `J : Ideal (SteinbergAlgebra R C)` is singular if it is
nonzero and strictly contained in `singularIdeal R C`. -/
@[expose] def IsSingularIdeal (J : Ideal (SteinbergAlgebra R C)) : Prop :=
  J ≠ ⊥ ∧ J < singularIdeal R C

/-- Definitional unfolding of `PaperLib.Algebra.SteinbergAlgebra.IsSingularIdeal`. -/
theorem isSingularIdeal_def (J : Ideal (SteinbergAlgebra R C)) :
    IsSingularIdeal J = (J ≠ ⊥ ∧ J < singularIdeal R C) := rfl

/-- Explicit characterization of `PaperLib.Algebra.SteinbergAlgebra.IsSingularIdeal`. -/
@[grind =]
theorem isSingularIdeal_iff {J : Ideal (SteinbergAlgebra R C)} :
    IsSingularIdeal J ↔ J ≠ ⊥ ∧ J < singularIdeal R C := Iff.rfl

variable [PaperLib.CategoryTheory.IsCommutativeArrows C]

/-- Under `[CompactSpace C]` and `[PaperLib.CategoryTheory.IsCommutativeArrows C]`, the ring
isomorphism `TwoSidedIdeal.ringEquivIdeal` preserves singularity of ideals. -/
@[grind =]
theorem ringEquivIdeal_isSingularTwoSidedIdeal_iff
    {J : TwoSidedIdeal (SteinbergAlgebra R C)} :
    IsSingularIdeal (TwoSidedIdeal.ringEquivIdeal J) ↔ IsSingularTwoSidedIdeal J := by
  simp only [isSingularIdeal_iff, isSingularTwoSidedIdeal_iff, TwoSidedIdeal.ringEquivIdeal_apply]
  have hbot : J.asIdeal ≠ ⊥ ↔ J ≠ ⊥ := by
    rw [← TwoSidedIdeal.bot_asIdeal]
    exact not_congr TwoSidedIdeal.asIdeal_injective.eq_iff
  have hlt : J.asIdeal < singularIdeal R C ↔ J < singularTwoSidedIdeal R C := by
    rw [← asIdeal_singularTwoSidedIdeal]
    exact TwoSidedIdeal.orderIsoIdeal.lt_iff_lt
  exact and_congr hbot hlt

/-- Over a compact commutative-arrow ample groupoid, `IsSSimple R C` holds if and only if
`SteinbergAlgebra R C` admits no singular `Ideal`. -/
theorem isSSimple_iff_not_exists_isSingularIdeal :
    IsSSimple R C ↔ ¬ ∃ J : Ideal (SteinbergAlgebra R C), IsSingularIdeal J := by
  rw [isSSimple_iff]
  refine not_congr ?_
  constructor
  · rintro ⟨J, hJ⟩
    exact ⟨TwoSidedIdeal.ringEquivIdeal J, ringEquivIdeal_isSingularTwoSidedIdeal_iff.mpr hJ⟩
  · rintro ⟨J, hJ⟩
    refine ⟨TwoSidedIdeal.ringEquivIdeal.symm J, ?_⟩
    rw [← ringEquivIdeal_isSingularTwoSidedIdeal_iff, RingEquiv.apply_symm_apply]
    exact hJ

/-- Over a compact commutative-arrow ample groupoid, `IsSSimple R C` holds if and only if every
`Ideal` contained in `singularIdeal R C` is either `⊥` or `singularIdeal R C`. -/
theorem isSSimple_iff_forall_ideal :
    IsSSimple R C ↔
      ∀ J : Ideal (SteinbergAlgebra R C),
        J ≤ singularIdeal R C → J = ⊥ ∨ J = singularIdeal R C := by
  rw [isSSimple_iff_not_exists_isSingularIdeal]
  constructor
  · intro h J hJ
    rcases lt_or_eq_of_le hJ with hlt | heq
    · exact Or.inl (by by_contra hne; exact h ⟨J, hne, hlt⟩)
    · exact Or.inr heq
  · rintro h ⟨J, hne, hlt⟩
    rcases h J hlt.le with rfl | heq
    · exact hne rfl
    · exact hlt.ne heq

end SSimplicityCommutative

/-! ### Hausdorff Vanishing and Discrete Group Benchmarks -/

section HausdorffVanishing

variable {R C : Type*} [CommRing R] [Quiver C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [T2Space (Quiver.Total C)]

/-- When `Quiver.Total C` is Hausdorff, every element of `SteinbergAlgebra R C` is locally
constant. -/
theorem isLocallyConstant (f : SteinbergAlgebra R C) :
    IsLocallyConstant (f : Quiver.Total C → R) := by
  classical
  obtain ⟨F, hF, c, rfl⟩ := f.exists_finset_sum_indicator
  refine (IsLocallyConstant.iff_exists_open _).mpr fun γ ↦ ?_
  refine ⟨⋂ B ∈ F, if γ ∈ B then B else Bᶜ,
    isOpen_biInter_finset fun B hB ↦ ?_, Set.mem_iInter₂.mpr fun B _ ↦ ?_, fun η hη ↦ ?_⟩
  · split_ifs
    · exact (hF B hB).2.isOpen
    · exact (hF B hB).1.isClosed.isOpen_compl
  · split_ifs with hγB
    · exact hγB
    · exact hγB
  · simp only [Set.mem_iInter₂] at hη
    simp only [sum_apply, smul_apply, coe_indicator]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    have hηB := hη B.1 B.2
    by_cases hγB : γ ∈ B.1
    · simp only [hγB, ↓reduceIte] at hηB
      rw [Set.indicator_of_mem hγB, Set.indicator_of_mem hηB]
      simp only [Pi.one_apply]
    · simp only [hγB, ↓reduceIte] at hηB
      rw [Set.indicator_of_notMem hγB, Set.indicator_of_notMem hηB]

/-- When `Quiver.Total C` is Hausdorff and `R` carries the discrete topology, every element of
`SteinbergAlgebra R C` is continuous. -/
theorem continuous_of_discreteTopology [TopologicalSpace R] [DiscreteTopology R]
    (f : SteinbergAlgebra R C) : Continuous (f : Quiver.Total C → R) :=
  (IsLocallyConstant.iff_continuous _).mp (isLocallyConstant f)

/-- When `Quiver.Total C` is Hausdorff, the support of every element of `SteinbergAlgebra R C`
is clopen. -/
theorem isClopen_support (f : SteinbergAlgebra R C) :
    IsClopen (Function.support (f : Quiver.Total C → R)) := by
  have hf := isLocallyConstant f
  refine ⟨isOpen_compl_iff.mp ?_, ?_⟩
  · convert hf {0} using 1
    ext γ
    simp
  · convert hf ({0}ᶜ) using 1
    ext γ
    simp

/-- When `Quiver.Total C` is Hausdorff, the only singular element of `SteinbergAlgebra R C` is
`0`. -/
@[simp high]
theorem isSingular_iff_eq_zero_of_t2Space {f : SteinbergAlgebra R C} :
    f.IsSingular ↔ f = 0 := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · rw [isSingular_iff, (isClopen_support f).isOpen.interior_eq] at hf
    ext γ
    by_contra hne
    have hmem : γ ∈ Function.support (f : Quiver.Total C → R) := hne
    rw [hf] at hmem
    exact hmem
  · rintro rfl
    exact isSingular_zero

end HausdorffVanishing

section HausdorffVanishingIdeal

variable {R C : Type*} [CommRing R] [Category C] [IsGroupoid C] [TopologicalSpace C]
  [T2Space C] [TopologicalSpace (Quiver.Total C)] [TauCeti.IsTopologicalGroupoid C]
  [T2Space (Quiver.Total C)]

/-- When `Quiver.Total C` is Hausdorff, the singular two-sided ideal vanishes:
`singularTwoSidedIdeal R C = ⊥`. -/
@[simp]
theorem singularTwoSidedIdeal_eq_bot_of_t2Space :
    singularTwoSidedIdeal R C = ⊥ := by
  ext f
  simp

/-- Every Hausdorff ample/topological groupoid Steinberg algebra is vacuously $S$-simple. -/
theorem isSSimple_of_t2Space : IsSSimple R C := by
  rw [isSSimple_iff_forall]
  intro J hJ
  rw [singularTwoSidedIdeal_eq_bot_of_t2Space, le_bot_iff] at hJ
  exact Or.inl hJ

end HausdorffVanishingIdeal

section HausdorffVanishingIdealUnital

variable {R C : Type*} [CommRing R] [Category C] [IsGroupoid C] [TopologicalSpace C]
  [T2Space C] [TopologicalSpace (Quiver.Total C)] [PaperLib.CategoryTheory.IsAmpleGroupoid C]
  [CompactSpace C] [T2Space (Quiver.Total C)]

/-- Over a compact Hausdorff groupoid, `singularIdeal R C = ⊥`. -/
@[simp]
theorem singularIdeal_eq_bot_of_t2Space :
    singularIdeal R C = ⊥ := by
  ext f
  simp

end HausdorffVanishingIdealUnital

section ConcreteBenchmarks

/-- For any discrete group `G` viewed as a one-object ample groupoid `SingleObj G`, the singular
two-sided ideal vanishes: `singularTwoSidedIdeal R (SingleObj G) = ⊥`. -/
theorem singularTwoSidedIdeal_singleObj_eq_bot (R G : Type*) [CommRing R] [Group G]
    [TopologicalSpace G] [DiscreteTopology G] :
    singularTwoSidedIdeal R (SingleObj G) = ⊥ :=
  singularTwoSidedIdeal_eq_bot_of_t2Space

/-- For any discrete group `G` viewed as a one-object ample groupoid `SingleObj G`,
`SteinbergAlgebra R (SingleObj G)` is $S$-simple. -/
theorem isSSimple_singleObj (R G : Type*) [CommRing R] [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : IsSSimple R (SingleObj G) :=
  isSSimple_of_t2Space

/-- Concrete benchmark for a discrete group `G` over a nontrivial commutative ring `R`:
`SteinbergAlgebra R (SingleObj G)` is nontrivial and Hausdorff with vanishing singular two-sided
ideal and $S$-simplicity, and whenever `G` is nontrivial there exists a generator indicator
distinct from `0` and `1`. -/
theorem singleObj_discrete_group_benchmark (R G : Type*) [CommRing R] [Nontrivial R] [Group G]
    [TopologicalSpace G] [DiscreteTopology G] :
    Nontrivial (SteinbergAlgebra R (SingleObj G)) ∧
      T2Space (Quiver.Total (SingleObj G)) ∧
      singularTwoSidedIdeal R (SingleObj G) = ⊥ ∧
      IsSSimple R (SingleObj G) ∧
      (Nontrivial G → ∃ e : SteinbergAlgebra R (SingleObj G), e ≠ 0 ∧ e ≠ 1) := by
  refine ⟨inferInstance, inferInstance, singularTwoSidedIdeal_singleObj_eq_bot R G,
    isSSimple_singleObj R G, ?_⟩
  intro hG
  obtain ⟨g, hg1⟩ := exists_ne (1 : G)
  let a : Quiver.Total (SingleObj G) := ⟨SingleObj.star G, SingleObj.star G, g⟩
  let a₀ : Quiver.Total (SingleObj G) := ⟨SingleObj.star G, SingleObj.star G, 𝟙 _⟩
  have hga₀ : a ≠ a₀ := fun h ↦ hg1 (congrArg Quiver.Total.hom h)
  let e : SteinbergAlgebra R (SingleObj G) :=
    indicator R {a} isCompact_singleton
      (PaperLib.CategoryTheory.isOpenBisection_singleton_singleObj a)
  refine ⟨e, ?_, ?_⟩
  · intro he0
    refine one_ne_zero (α := R) ?_
    simpa [e, indicator_of_mem (Set.mem_singleton a)] using DFunLike.congr_fun he0 a
  · intro he1
    have ha₀_mem : a₀ ∈ PaperLib.CategoryTheory.unitArrowSet (SingleObj G) :=
      ⟨SingleObj.star G, rfl⟩
    have h01 := DFunLike.congr_fun he1 a₀
    rw [indicator_of_notMem (Set.mem_singleton_iff.not.mpr hga₀.symm),
      one_apply, Set.indicator_of_mem ha₀_mem, Pi.one_apply] at h01
    exact zero_ne_one h01

/-- Concrete benchmark on `SingleObj (Multiplicative (ZMod 2))` over `ℚ`: a nontrivial commutative
Hausdorff Steinberg algebra with `singularTwoSidedIdeal = ⊥`, `singularIdeal = ⊥`, `IsSSimple`,
and a nontrivial involution `e * e = 1` distinct from `0` and `1`. -/
theorem singleObj_zmod_two_rat_benchmark :
    Nontrivial (SteinbergAlgebra ℚ (SingleObj (Multiplicative (ZMod 2)))) ∧
      T2Space (Quiver.Total (SingleObj (Multiplicative (ZMod 2)))) ∧
      singularTwoSidedIdeal ℚ (SingleObj (Multiplicative (ZMod 2))) = ⊥ ∧
      singularIdeal ℚ (SingleObj (Multiplicative (ZMod 2))) = ⊥ ∧
      IsSSimple ℚ (SingleObj (Multiplicative (ZMod 2))) ∧
      ∃ e : SteinbergAlgebra ℚ (SingleObj (Multiplicative (ZMod 2))),
        e ≠ 0 ∧ e ≠ 1 ∧ e * e = 1 := by
  refine ⟨inferInstance, inferInstance,
    singularTwoSidedIdeal_singleObj_eq_bot ℚ (Multiplicative (ZMod 2)),
    singularIdeal_eq_bot_of_t2Space,
    isSSimple_singleObj ℚ (Multiplicative (ZMod 2)), ?_⟩
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let a : Quiver.Total (SingleObj (Multiplicative (ZMod 2))) :=
    ⟨SingleObj.star _, SingleObj.star _, g⟩
  let a₀ : Quiver.Total (SingleObj (Multiplicative (ZMod 2))) :=
    ⟨SingleObj.star _, SingleObj.star _, 𝟙 _⟩
  have hga₀ : a ≠ a₀ := fun h ↦
    one_ne_zero (Multiplicative.ofAdd.injective (congrArg Quiver.Total.hom h))
  let e : SteinbergAlgebra ℚ (SingleObj (Multiplicative (ZMod 2))) :=
    indicator ℚ {a} isCompact_singleton
      (PaperLib.CategoryTheory.isOpenBisection_singleton_singleObj a)
  refine ⟨e, ?_, ?_, ?_⟩
  · intro he0
    refine one_ne_zero (α := ℚ) ?_
    simpa [e, indicator_of_mem (Set.mem_singleton a)] using DFunLike.congr_fun he0 a
  · intro he1
    have ha₀_mem :
        a₀ ∈ PaperLib.CategoryTheory.unitArrowSet (SingleObj (Multiplicative (ZMod 2))) :=
      ⟨SingleObj.star _, rfl⟩
    have h01 := DFunLike.congr_fun he1 a₀
    rw [indicator_of_notMem (Set.mem_singleton_iff.not.mpr hga₀.symm),
      one_apply, Set.indicator_of_mem ha₀_mem, Pi.one_apply] at h01
    exact zero_ne_one h01
  · dsimp only [e]
    rw [indicator_mul_indicator, one_def]
    have haa : a.comp a rfl = a₀ := by
      have hgg : g * g = 1 := by rw [← ofAdd_add]; decide
      apply (TauCeti.OneObjectGroupoid.arrowHomeomorph (Multiplicative (ZMod 2))).injective
      rw [TauCeti.OneObjectGroupoid.arrowHomeomorph_comp,
        TauCeti.OneObjectGroupoid.arrowHomeomorph_apply,
        TauCeti.OneObjectGroupoid.arrowHomeomorph_apply]
      exact hgg
    have hmul_eq : PaperLib.CategoryTheory.bisectionMul ({a} : Set _) ({a} : Set _) =
        PaperLib.CategoryTheory.unitArrowSet (SingleObj (Multiplicative (ZMod 2))) := by
      ext ξ
      simp only [PaperLib.CategoryTheory.mem_bisectionMul_iff, Set.mem_singleton_iff,
        PaperLib.CategoryTheory.mem_unitArrowSet_iff]
      exact ⟨by rintro ⟨_, rfl, _, rfl, _, rfl⟩; exact ⟨SingleObj.star _, haa.symm⟩,
        by rintro ⟨⟨⟩, rfl⟩; exact ⟨a, rfl, a, rfl, rfl, haa⟩⟩
    ext γ
    simp [hmul_eq]

end ConcreteBenchmarks

end SteinbergAlgebra

end Algebra

end PaperLib
