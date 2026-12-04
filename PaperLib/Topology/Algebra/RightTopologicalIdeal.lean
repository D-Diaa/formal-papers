module

public import PaperLib.Combinatorics.CentralSet.IdealKernel

import Mathlib.Data.ZMod.Basic

/-!
# Closed Right Ideals and Additive Right Topological Semigroups

This module extends `PaperLib.Combinatorics.CentralSet.IdealKernel` and
`PaperLib.Topology.Algebra.CompactRightTopological` with the theory of minimal closed right
ideals, principal closed right ideals, and additive right topological semigroups:

1. **Right topological additive semigroups**: `AddSemigroup.IsRightTopological`, its equivalence
   `AddSemigroup.isRightTopological_iff`, the `SeparatelyContinuousAdd` instance, and the bridge
   `AddSemigroup.IsRightTopological.toMultiplicative` to `IsRightTopologicalSemigroup`.
2. **Minimal closed right ideals and principal closed right ideals**:
   `Semigroup.IsMinimalClosedRightIdeal` (`@[to_additive]`) and
   `Semigroup.principalClosedRightIdeal` (`@[to_additive]`) with full definitional/characterization
   APIs, disjointness (`eq_or_disjoint`), and `principalClosedRightIdeal_mul_subset`.
3. **Compact right topological closed-right-ideal theory**: closures of right ideals remain right
   ideals, every closed right ideal in a compact semigroup contains a minimal closed right ideal
   (via Zorn's lemma), every minimal closed right ideal equals `principalClosedRightIdeal x` for
   each of its elements, left multiplication by a unit with continuous left translations preserves
   minimal closed right ideals and principal closed right ideals, every minimal closed right ideal
   is `principalClosedRightIdeal e` for a minimal idempotent `e ∈ Semigroup.minimalIdeal S` and
   lies inside `closure (Semigroup.minimalIdeal S)`, and the set of generators of minimal closed
   right ideals is a right ideal.
4. **Additive counterparts and `[Nontrivial]` separation witnesses**: closed right ideal theory and
   `AddSemigroup.minimalIdeal` bridges for `AddSemigroup.IsRightTopological`, plus separation
   witnesses on `LeftZeroSemigroup (Fin 2)` and `ℤ`.

## Main declarations

- `AddSemigroup.IsRightTopological`, `AddSemigroup.isRightTopological_iff`,
  `AddSemigroup.IsRightTopological.of_separatelyContinuousAdd`,
  `AddSemigroup.IsRightTopological.toMultiplicative`.
- `Semigroup.IsMinimalClosedRightIdeal`, `AddSemigroup.IsMinimalClosedRightIdeal`,
  `Semigroup.principalClosedRightIdeal`, `AddSemigroup.principalClosedRightIdeal`.
- `Semigroup.IsRightIdeal.closure`, `Semigroup.isRightIdeal_principalClosedRightIdeal`,
  `Semigroup.exists_isMinimalClosedRightIdeal_subset`,
  `Semigroup.exists_isMinimalClosedRightIdeal`,
  `Semigroup.principalClosedRightIdeal_eq_of_isMinimalClosedRightIdeal`,
  `Semigroup.IsMinimalClosedRightIdeal.mul_left_unit`,
  `Semigroup.principalClosedRightIdeal_mul_left_unit`,
  `Semigroup.isMinimalRightIdeal_principalRightIdeal_iff_mem_minimalIdeal`,
  `Semigroup.exists_isMinimalIdempotentElem_principalClosedRightIdeal_eq`,
  `Semigroup.isMinimalClosedRightIdeal_subset_closure_minimalIdeal`,
  `Semigroup.isRightIdeal_setOf_isMinimalClosedRightIdeal_principalClosedRightIdeal`.
- `AddSemigroup.IsRightIdeal.closure`, `AddSemigroup.isRightIdeal_principalClosedRightIdeal`,
  `AddSemigroup.exists_isMinimalClosedRightIdeal_subset`,
  `AddSemigroup.exists_isMinimalClosedRightIdeal`,
  `AddSemigroup.principalClosedRightIdeal_eq_of_isMinimalClosedRightIdeal`,
  `AddSemigroup.isTwoSidedIdeal_minimalIdeal_of_isRightTopological`,
  `AddSemigroup.minimalIdeal_nonempty_of_isRightTopological`,
  `AddSemigroup.isMinimalClosedRightIdeal_subset_closure_minimalIdeal`.
- `Semigroup.exists_nontrivial_rightTopologicalIdeal_witnesses`.
-/

@[expose] public section

open Filter Set Topology

/-! ### 1. Right Topological Additive Semigroups -/

namespace AddSemigroup

/-- An additive semigroup `S` equipped with a topology is *right topological* if right addition
`x ↦ x + y` is continuous for every fixed `y : S`. -/
class IsRightTopological (S : Type*) [AddSemigroup S] [TopologicalSpace S] : Prop where
  /-- Right addition by any fixed element `y : S` is continuous. -/
  continuous_add_right (y : S) : Continuous (· + y)

/-- Equivalence characterization of `AddSemigroup.IsRightTopological`. -/
@[simp, grind =]
theorem isRightTopological_iff {S : Type*} [AddSemigroup S] [TopologicalSpace S] :
    IsRightTopological S ↔ ∀ y : S, Continuous (· + y) :=
  ⟨fun h ↦ h.continuous_add_right, fun h ↦ ⟨h⟩⟩

/-- Every additive semigroup with separately continuous addition is right topological. -/
instance IsRightTopological.of_separatelyContinuousAdd {S : Type*} [AddSemigroup S]
    [TopologicalSpace S] [SeparatelyContinuousAdd S] : IsRightTopological S where
  continuous_add_right := continuous_add_const

/-- Passing to `Multiplicative S` turns a right topological additive semigroup into a
multiplicative right topological semigroup (`IsRightTopologicalSemigroup`). -/
theorem IsRightTopological.toMultiplicative {S : Type*} [AddSemigroup S] [TopologicalSpace S]
    [hS : IsRightTopological S] : IsRightTopologicalSemigroup (Multiplicative S) where
  continuous_mul_right y := hS.continuous_add_right (Multiplicative.toAdd y)

end AddSemigroup

/-! ### 2. Minimal Closed Right Ideals and Principal Closed Right Ideals -/

namespace Semigroup

section ClosedIdealDefs

variable {S : Type*} [Mul S]

variable (S) in
/-- A subset `R ⊆ S` is a *minimal closed right ideal* if `R` is a closed right ideal and every
closed right ideal `K ⊆ R` equals `R`. -/
@[to_additive /-- A subset `R ⊆ S` is a *minimal closed additive right ideal* if `R` is a closed
additive right ideal and every closed additive right ideal `K ⊆ R` equals `R`. -/]
def IsMinimalClosedRightIdeal [TopologicalSpace S] (R : Set S) : Prop :=
  IsRightIdeal S R ∧ IsClosed R ∧ ∀ ⦃K : Set S⦄, K ⊆ R → IsRightIdeal S K → IsClosed K → K = R

variable (S) in
/-- Definitional unfolding of `Semigroup.IsMinimalClosedRightIdeal`. -/
@[to_additive /-- Definitional unfolding of `AddSemigroup.IsMinimalClosedRightIdeal`. -/]
theorem isMinimalClosedRightIdeal_def [TopologicalSpace S] (R : Set S) :
    IsMinimalClosedRightIdeal S R =
      (IsRightIdeal S R ∧ IsClosed R ∧
        ∀ ⦃K : Set S⦄, K ⊆ R → IsRightIdeal S K → IsClosed K → K = R) := rfl

/-- Characterization of `Semigroup.IsMinimalClosedRightIdeal`. -/
@[to_additive (attr := simp, grind =) /-- Characterization of
`AddSemigroup.IsMinimalClosedRightIdeal`. -/]
theorem isMinimalClosedRightIdeal_iff [TopologicalSpace S] {R : Set S} :
    IsMinimalClosedRightIdeal S R ↔
      IsRightIdeal S R ∧ IsClosed R ∧
        ∀ ⦃K : Set S⦄, K ⊆ R → IsRightIdeal S K → IsClosed K → K = R := Iff.rfl

/-- Every minimal closed right ideal is a right ideal. -/
@[to_additive /-- Every minimal closed additive right ideal is an additive right ideal. -/]
theorem IsMinimalClosedRightIdeal.isRightIdeal [TopologicalSpace S] {R : Set S}
    (hR : IsMinimalClosedRightIdeal S R) : IsRightIdeal S R := hR.1

/-- Every minimal closed right ideal is closed. -/
@[to_additive /-- Every minimal closed additive right ideal is closed. -/]
theorem IsMinimalClosedRightIdeal.isClosed [TopologicalSpace S] {R : Set S}
    (hR : IsMinimalClosedRightIdeal S R) : IsClosed R := hR.2.1

/-- Every minimal closed right ideal is nonempty. -/
@[to_additive /-- Every minimal closed additive right ideal is nonempty. -/]
theorem IsMinimalClosedRightIdeal.nonempty [TopologicalSpace S] {R : Set S}
    (hR : IsMinimalClosedRightIdeal S R) : R.Nonempty := hR.1.nonempty

/-- Right multiplication preserves membership in a minimal closed right ideal. -/
@[to_additive /-- Right addition preserves membership in a minimal closed additive right ideal. -/]
theorem IsMinimalClosedRightIdeal.mul_mem [TopologicalSpace S] {R : Set S}
    (hR : IsMinimalClosedRightIdeal S R) {p : S} (hp : p ∈ R) (s : S) : p * s ∈ R :=
  hR.1.mul_mem hp s

/-- Any closed right ideal contained in a minimal closed right ideal `R` equals `R`. -/
@[to_additive /-- Any closed additive right ideal contained in a minimal closed additive right
ideal `R` equals `R`. -/]
theorem IsMinimalClosedRightIdeal.eq_of_subset [TopologicalSpace S] {R K : Set S}
    (hR : IsMinimalClosedRightIdeal S R) (hKR : K ⊆ R) (hK : IsRightIdeal S K)
    (hKcl : IsClosed K) : K = R := hR.2.2 hKR hK hKcl

/-- Two minimal closed right ideals `R₁, R₂ ⊆ S` are either equal or disjoint. -/
@[to_additive /-- Two minimal closed additive right ideals `R₁, R₂ ⊆ S` are either equal or
disjoint. -/]
theorem IsMinimalClosedRightIdeal.eq_or_disjoint [TopologicalSpace S] {R₁ R₂ : Set S}
    (hR₁ : IsMinimalClosedRightIdeal S R₁) (hR₂ : IsMinimalClosedRightIdeal S R₂) :
    R₁ = R₂ ∨ Disjoint R₁ R₂ := by
  by_cases hdisj : Disjoint R₁ R₂
  · exact Or.inr hdisj
  · rw [Set.not_disjoint_iff_nonempty_inter] at hdisj
    have hinter : IsRightIdeal S (R₁ ∩ R₂) :=
      ⟨hdisj, fun _ hp s ↦ ⟨hR₁.mul_mem hp.1 s, hR₂.mul_mem hp.2 s⟩⟩
    have hcl : IsClosed (R₁ ∩ R₂) := hR₁.isClosed.inter hR₂.isClosed
    exact Or.inl <|
      (hR₁.eq_of_subset Set.inter_subset_left hinter hcl).symm.trans
        (hR₂.eq_of_subset Set.inter_subset_right hinter hcl)

/-- The *principal closed right ideal* `r(x) = closure (x * S)` generated by `x : S`. -/
@[to_additive /-- The *principal closed additive right ideal* `r(x) = closure (x + S)` generated by
`x : S`. -/]
def principalClosedRightIdeal [TopologicalSpace S] (x : S) : Set S :=
  closure (principalRightIdeal x)

/-- Definitional unfolding of `Semigroup.principalClosedRightIdeal`. -/
@[to_additive /-- Definitional unfolding of `AddSemigroup.principalClosedRightIdeal`. -/]
theorem principalClosedRightIdeal_def [TopologicalSpace S] (x : S) :
    principalClosedRightIdeal x = closure (principalRightIdeal x) := rfl

/-- In a monoid equipped with a topology, `x ∈ principalClosedRightIdeal x`. -/
@[to_additive /-- In an additive monoid equipped with a topology,
`x ∈ principalClosedRightIdeal x`. -/]
theorem self_mem_principalClosedRightIdeal {M : Type*} [Monoid M] [TopologicalSpace M] (x : M) :
    x ∈ principalClosedRightIdeal x :=
  subset_closure ⟨1, mul_one x⟩

/-- In a semigroup equipped with a topology, `principalClosedRightIdeal x` is closed. -/
@[to_additive /-- In an additive semigroup equipped with a topology,
`principalClosedRightIdeal x` is closed. -/]
theorem isClosed_principalClosedRightIdeal [TopologicalSpace S] (x : S) :
    IsClosed (principalClosedRightIdeal x) := isClosed_closure

/-- For any `x y : S`, `principalClosedRightIdeal (x * y) ⊆ principalClosedRightIdeal x`. -/
@[to_additive /-- For any `x y : S`, `principalClosedRightIdeal (x + y) ⊆
principalClosedRightIdeal x`. -/]
theorem principalClosedRightIdeal_mul_subset {S : Type*} [Semigroup S] [TopologicalSpace S]
    (x y : S) : principalClosedRightIdeal (x * y) ⊆ principalClosedRightIdeal x := by
  refine closure_mono fun z hz ↦ ?_
  rcases mem_principalRightIdeal_iff.mp hz with ⟨s, rfl⟩
  exact ⟨y * s, (mul_assoc x y s).symm⟩

end ClosedIdealDefs

/-! ### 3. Closed Right Ideals in Compact Right Topological Semigroups -/

section ClosedRightIdeals

variable {S : Type*} [Semigroup S] [TopologicalSpace S]

/-- In a right topological semigroup, the closure of a right ideal is again a right ideal. -/
theorem IsRightIdeal.closure [IsRightTopologicalSemigroup S] {R : Set S}
    (hR : IsRightIdeal S R) : IsRightIdeal S (closure R) := by
  refine ⟨hR.nonempty.closure, fun x hx s ↦ ?_⟩
  exact MapsTo.closure_of_continuousOn (fun _ hy ↦ hR.mul_mem hy s)
    (IsRightTopologicalSemigroup.continuous_mul_right s).continuousOn hx

/-- Every principal closed right ideal `principalClosedRightIdeal x` in a right topological
semigroup is a closed right ideal. -/
theorem isRightIdeal_principalClosedRightIdeal [IsRightTopologicalSemigroup S] (x : S) :
    IsRightIdeal S (principalClosedRightIdeal x) := by
  have : Nonempty S := ⟨x⟩
  exact (isRightIdeal_principalRightIdeal x).closure

/-- Every closed right ideal `I` of a compact semigroup contains a minimal closed right ideal
`R ⊆ I`. -/
@[to_additive /-- Every closed additive right ideal `I` of a compact additive semigroup contains a
minimal closed additive right ideal `R ⊆ I`. -/]
theorem exists_isMinimalClosedRightIdeal_subset [CompactSpace S] {I : Set S}
    (hI : IsRightIdeal S I) (hIcl : IsClosed I) :
    ∃ R ⊆ I, IsMinimalClosedRightIdeal S R := by
  let F : Set (Set S) := {K | K ⊆ I ∧ IsRightIdeal S K ∧ IsClosed K}
  have hzorn : ∀ c ⊆ F, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ F, ∀ s ∈ c, lb ⊆ s := by
    intro c hcF hchain hcne
    have : Nonempty c := hcne.to_subtype
    have hdir : Directed (· ⊇ ·) (fun s : c ↦ (s : Set S)) := by
      rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
      rcases hchain.total hs₁ hs₂ with h12 | h21
      · exact ⟨⟨s₁, hs₁⟩, Subset.rfl, h12⟩
      · exact ⟨⟨s₂, hs₂⟩, h21, Subset.rfl⟩
    have hne_inter : (⋂ s : c, (s : Set S)).Nonempty :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun s : c ↦ (s : Set S)) hdir (fun s ↦ (hcF s.2).2.1.nonempty)
        (fun s ↦ (hcF s.2).2.2.isCompact) (fun s ↦ (hcF s.2).2.2)
    rcases hcne with ⟨s₀, hs₀⟩
    refine ⟨⋂ s ∈ c, s, ⟨(biInter_subset_of_mem hs₀).trans (hcF hs₀).1,
      ⟨by rwa [biInter_eq_iInter], fun p hp r ↦ ?_⟩,
      isClosed_biInter fun s hs ↦ (hcF hs).2.2⟩, fun s hs ↦ biInter_subset_of_mem hs⟩
    rw [mem_iInter₂] at hp ⊢
    exact fun s hs ↦ (hcF hs).2.1.mul_mem (hp s hs) r
  obtain ⟨R, hRI, hRmin⟩ := zorn_superset_nonempty F hzorn I ⟨Subset.rfl, hI, hIcl⟩
  obtain ⟨_, hRideal, hRcl⟩ := hRmin.prop
  refine ⟨R, hRI, hRideal, hRcl, fun K hKR hK hKcl ↦
    Subset.antisymm hKR (hRmin.le_of_le ⟨hKR.trans hRI, hK, hKcl⟩ hKR)⟩

/-- Every nonempty compact semigroup contains a minimal closed right ideal. -/
@[to_additive /-- Every nonempty compact additive semigroup contains a minimal closed additive
right ideal. -/]
theorem exists_isMinimalClosedRightIdeal [Nonempty S] [CompactSpace S] :
    ∃ R : Set S, IsMinimalClosedRightIdeal S R := by
  obtain ⟨R, -, hR⟩ := exists_isMinimalClosedRightIdeal_subset (isRightIdeal_univ (S := S))
    isClosed_univ
  exact ⟨R, hR⟩

/-- If `R` is a minimal closed right ideal of a right topological semigroup, then
`principalClosedRightIdeal x = R` for every `x ∈ R`. -/
theorem principalClosedRightIdeal_eq_of_isMinimalClosedRightIdeal
    [IsRightTopologicalSemigroup S] {R : Set S} (hR : IsMinimalClosedRightIdeal S R) {x : S}
    (hx : x ∈ R) : principalClosedRightIdeal x = R := by
  have hsub : principalClosedRightIdeal x ⊆ R := by
    refine closure_minimal ?_ hR.isClosed
    rintro _ ⟨s, rfl⟩
    exact hR.mul_mem hx s
  exact hR.eq_of_subset hsub (isRightIdeal_principalClosedRightIdeal x)
    (isClosed_principalClosedRightIdeal x)

/-- Left multiplication by a unit `u` whose left action and inverse left action are continuous
maps minimal closed right ideals to minimal closed right ideals. -/
theorem IsMinimalClosedRightIdeal.mul_left_unit {M : Type*} [Monoid M] [TopologicalSpace M]
    (u : Mˣ) (hu : Continuous ((u : M) * ·)) (hu_inv : Continuous (((u⁻¹ : Mˣ) : M) * ·))
    {R : Set M} (hR : IsMinimalClosedRightIdeal M R) :
    IsMinimalClosedRightIdeal M (((u : M) * ·) '' R) := by
  let e : M ≃ₜ M :=
    { toFun := ((u : M) * ·)
      invFun := (((u⁻¹ : Mˣ) : M) * ·)
      left_inv := fun y ↦ by simp [← mul_assoc]
      right_inv := fun y ↦ by simp [← mul_assoc]
      continuous_toFun := hu
      continuous_invFun := hu_inv }
  refine ⟨⟨hR.nonempty.image _, ?_⟩, e.isClosedMap R hR.isClosed, fun K hKsub hK hKcl ↦ ?_⟩
  · rintro _ ⟨p, hpR, rfl⟩ s
    exact ⟨p * s, hR.mul_mem hpR s, (mul_assoc (u : M) p s).symm⟩
  · let K' : Set M := e.symm '' K
    have hK'sub : K' ⊆ R := by
      rintro _ ⟨y, hyK, rfl⟩
      rcases hKsub hyK with ⟨p, hpR, hp_eq⟩
      have he_eq : e p = y := hp_eq
      exact (e.symm_apply_eq.mpr he_eq.symm) ▸ hpR
    have hK'ideal : IsRightIdeal M K' := by
      refine ⟨hK.nonempty.image _, ?_⟩
      rintro _ ⟨y, hyK, rfl⟩ s
      exact ⟨y * s, hK.mul_mem hyK s, (mul_assoc ((u⁻¹ : Mˣ) : M) y s).symm⟩
    have hK'cl : IsClosed K' := e.symm.isClosedMap K hKcl
    have hK'eq : K' = R := hR.eq_of_subset hK'sub hK'ideal hK'cl
    have happ : ∀ x : M, (u : M) * e.symm x = x := e.apply_symm_apply
    rw [← hK'eq, Set.image_image]
    ext y
    simp only [Set.mem_image, happ, exists_eq_right]

/-- If left multiplication by `u` and `u⁻¹` are continuous, then
`principalClosedRightIdeal ((u : M) * x) = ((u : M) * ·) '' principalClosedRightIdeal x`. -/
theorem principalClosedRightIdeal_mul_left_unit {M : Type*} [Monoid M] [TopologicalSpace M]
    (u : Mˣ) (hu : Continuous ((u : M) * ·)) (hu_inv : Continuous (((u⁻¹ : Mˣ) : M) * ·))
    (x : M) :
    principalClosedRightIdeal ((u : M) * x) = ((u : M) * ·) '' principalClosedRightIdeal x := by
  let e : M ≃ₜ M :=
    { toFun := ((u : M) * ·)
      invFun := (((u⁻¹ : Mˣ) : M) * ·)
      left_inv := fun y ↦ by simp [← mul_assoc]
      right_inv := fun y ↦ by simp [← mul_assoc]
      continuous_toFun := hu
      continuous_invFun := hu_inv }
  rw [principalClosedRightIdeal_def, principalClosedRightIdeal_def]
  have hcl : e '' closure (principalRightIdeal x) = closure (e '' principalRightIdeal x) :=
    e.image_closure _
  rw [show ((u : M) * ·) '' closure (principalRightIdeal x) =
      e '' closure (principalRightIdeal x) from rfl, hcl]
  refine congrArg closure ?_
  ext y
  simp only [mem_principalRightIdeal_iff, Set.mem_image]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨x * s, ⟨s, rfl⟩, (mul_assoc (u : M) x s).symm.trans hs⟩,
    fun ⟨_, ⟨s, rfl⟩, hy⟩ ↦ ⟨s, (mul_assoc (u : M) x s).trans hy⟩⟩

end ClosedRightIdeals

/-! ### 4. Minimal Closed Right Ideals and the Smallest Two-Sided Ideal `minimalIdeal S` -/

section CompactT2MinimalIdeal

variable {S : Type*} [Semigroup S] [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [IsRightTopologicalSemigroup S]

/-- In a compact Hausdorff right topological monoid `M`, `principalRightIdeal x` is a minimal
right ideal if and only if `x ∈ minimalIdeal M`. -/
theorem isMinimalRightIdeal_principalRightIdeal_iff_mem_minimalIdeal {M : Type*} [Monoid M]
    [TopologicalSpace M] [CompactSpace M] [T2Space M] [IsRightTopologicalSemigroup M] {x : M} :
    IsMinimalRightIdeal M (principalRightIdeal x) ↔ x ∈ minimalIdeal M := by
  constructor
  · intro hx
    rw [minimalIdeal_eq_sUnion_isMinimalRightIdeal]
    exact Set.mem_sUnion.mpr ⟨principalRightIdeal x, hx, 1, mul_one x⟩
  · intro hx
    rw [minimalIdeal_eq_sUnion_isMinimalRightIdeal] at hx
    rcases Set.mem_sUnion.mp hx with ⟨R, hR, hxR⟩
    have hsub : principalRightIdeal x ⊆ R := by
      rintro _ ⟨s, rfl⟩
      exact hR.mul_mem hxR s
    rw [hR.eq_of_subset hsub (isRightIdeal_principalRightIdeal x)]
    exact hR

/-- Every minimal closed right ideal `R` of a compact Hausdorff right topological semigroup `S`
equals `principalClosedRightIdeal e` for a minimal idempotent `e ∈ minimalIdeal S`. -/
theorem exists_isMinimalIdempotentElem_principalClosedRightIdeal_eq {R : Set S}
    (hR : IsMinimalClosedRightIdeal S R) :
    ∃ e : S, IsMinimalIdempotentElem e ∧ e ∈ minimalIdeal S ∧
      R = principalClosedRightIdeal e := by
  obtain ⟨R₀, hR₀sub, hR₀min⟩ := exists_isMinimalRightIdeal_subset hR.isRightIdeal
  obtain ⟨e, he_min, rfl⟩ := isMinimalRightIdeal_iff_exists_principalRightIdeal.mp hR₀min
  have hcl_sub : principalClosedRightIdeal e ⊆ R := closure_minimal hR₀sub hR.isClosed
  have heq : principalClosedRightIdeal e = R :=
    hR.eq_of_subset hcl_sub (isRightIdeal_principalClosedRightIdeal e)
      (isClosed_principalClosedRightIdeal e)
  have heK : e ∈ minimalIdeal S := (isMinimalIdempotentElem_iff_mem_minimalIdeal.mp he_min).1
  exact ⟨e, he_min, heK, heq.symm⟩

/-- Every minimal closed right ideal of a compact Hausdorff right topological semigroup `S` is
contained in `closure (minimalIdeal S)`. -/
theorem isMinimalClosedRightIdeal_subset_closure_minimalIdeal {R : Set S}
    (hR : IsMinimalClosedRightIdeal S R) :
    R ⊆ closure (minimalIdeal S) := by
  obtain ⟨e, -, heK, rfl⟩ := exists_isMinimalIdempotentElem_principalClosedRightIdeal_eq hR
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨s, rfl⟩
  exact subset_closure (isTwoSidedIdeal_minimalIdeal.mul_right heK s)

omit [T2Space S] in
/-- The set `{x : S | IsMinimalClosedRightIdeal S (principalClosedRightIdeal x)}` of elements
generating minimal closed right ideals is a right ideal of `S`. -/
theorem isRightIdeal_setOf_isMinimalClosedRightIdeal_principalClosedRightIdeal [Nonempty S] :
    IsRightIdeal S {x : S | IsMinimalClosedRightIdeal S (principalClosedRightIdeal x)} := by
  obtain ⟨R, hR⟩ := exists_isMinimalClosedRightIdeal (S := S)
  obtain ⟨x₀, hx₀R⟩ := hR.nonempty
  have hx₀ : x₀ ∈ {x : S | IsMinimalClosedRightIdeal S (principalClosedRightIdeal x)} := by
    change IsMinimalClosedRightIdeal S (principalClosedRightIdeal x₀)
    rwa [principalClosedRightIdeal_eq_of_isMinimalClosedRightIdeal hR hx₀R]
  refine ⟨⟨x₀, hx₀⟩, fun x hx y ↦ ?_⟩
  change IsMinimalClosedRightIdeal S (principalClosedRightIdeal (x * y))
  have hx' : IsMinimalClosedRightIdeal S (principalClosedRightIdeal x) := hx
  have hsub : principalClosedRightIdeal (x * y) ⊆ principalClosedRightIdeal x :=
    principalClosedRightIdeal_mul_subset x y
  have heq : principalClosedRightIdeal (x * y) = principalClosedRightIdeal x :=
    hx'.eq_of_subset hsub (isRightIdeal_principalClosedRightIdeal (x * y))
      (isClosed_principalClosedRightIdeal (x * y))
  rwa [heq]

end CompactT2MinimalIdeal

end Semigroup

/-! ### 5. Additive Right Topological Ideal Theory (`AddSemigroup`) -/

namespace AddSemigroup

section AdditiveClosedRightIdeals

variable {S : Type*} [AddSemigroup S] [TopologicalSpace S] [IsRightTopological S]

/-- In a right topological additive semigroup, the closure of a right ideal is again a right
ideal. -/
theorem IsRightIdeal.closure {R : Set S} (hR : IsRightIdeal S R) : IsRightIdeal S (closure R) := by
  refine ⟨hR.nonempty.closure, fun x hx s ↦ ?_⟩
  exact MapsTo.closure_of_continuousOn (fun _ hy ↦ hR.add_mem hy s)
    (IsRightTopological.continuous_add_right s).continuousOn hx

/-- Every principal closed additive right ideal in a right topological additive semigroup is an
additive right ideal. -/
theorem isRightIdeal_principalClosedRightIdeal (x : S) :
    IsRightIdeal S (principalClosedRightIdeal x) := by
  have : Nonempty S := ⟨x⟩
  exact (isRightIdeal_principalRightIdeal x).closure

/-- If `R` is a minimal closed additive right ideal of a right topological additive semigroup, then
`principalClosedRightIdeal x = R` for every `x ∈ R`. -/
theorem principalClosedRightIdeal_eq_of_isMinimalClosedRightIdeal {R : Set S}
    (hR : IsMinimalClosedRightIdeal S R) {x : S} (hx : x ∈ R) :
    principalClosedRightIdeal x = R := by
  have hsub : principalClosedRightIdeal x ⊆ R := by
    refine closure_minimal ?_ hR.isClosed
    rintro _ ⟨s, rfl⟩
    exact hR.add_mem hx s
  exact hR.eq_of_subset hsub (isRightIdeal_principalClosedRightIdeal x)
    (isClosed_principalClosedRightIdeal x)

/-- In a right topological additive semigroup, `AddSemigroup.minimalIdeal S` is
an additive two-sided ideal. -/
theorem isTwoSidedIdeal_minimalIdeal_of_isRightTopological :
    IsTwoSidedIdeal (minimalIdeal S) := by
  let _ : IsRightTopologicalSemigroup (Multiplicative S) := IsRightTopological.toMultiplicative
  exact isTwoSidedIdeal_minimalIdeal

/-- In a nonempty compact Hausdorff right topological additive semigroup,
`AddSemigroup.minimalIdeal S` is nonempty. -/
theorem minimalIdeal_nonempty_of_isRightTopological [Nonempty S] [CompactSpace S] [T2Space S] :
    (minimalIdeal S).Nonempty := by
  let _ : IsRightTopologicalSemigroup (Multiplicative S) := IsRightTopological.toMultiplicative
  exact minimalIdeal_nonempty

/-- Every minimal closed additive right ideal of a compact Hausdorff right topological additive
semigroup `S` is contained in `closure (AddSemigroup.minimalIdeal S)`. -/
theorem isMinimalClosedRightIdeal_subset_closure_minimalIdeal [CompactSpace S] [T2Space S]
    {R : Set S} (hR : IsMinimalClosedRightIdeal S R) :
    R ⊆ closure (minimalIdeal S) := by
  let _ : IsRightTopologicalSemigroup (Multiplicative S) := IsRightTopological.toMultiplicative
  have _ : CompactSpace (Multiplicative S) := ‹CompactSpace S›
  have _ : T2Space (Multiplicative S) := ‹T2Space S›
  have hR' : Semigroup.IsMinimalClosedRightIdeal (Multiplicative S)
      (Multiplicative.toAdd ⁻¹' R) := by
    refine ⟨isRightIdeal_multiplicative_iff.mpr hR.isRightIdeal, hR.isClosed,
      fun K hKR hK hKcl ↦ ?_⟩
    exact hR.eq_of_subset hKR (isRightIdeal_multiplicative_iff.mp hK) hKcl
  have hsub := Semigroup.isMinimalClosedRightIdeal_subset_closure_minimalIdeal hR'
  intro x hx
  have hx' := hsub hx
  rw [← preimage_minimalIdeal_multiplicative] at hx'
  exact hx'

end AdditiveClosedRightIdeals

end AddSemigroup

/-! ### 6. `[Nontrivial]` Positive and Negative Separation Witnesses -/

namespace Semigroup

section Witnesses

/-- `[Nontrivial]` positive and negative witnesses on `LeftZeroSemigroup (Fin 2)` and `ℤ`:
`LeftZeroSemigroup (Fin 2)` admits two distinct minimal closed right ideals `{⟨0⟩}` and `{⟨1⟩}`
while `Set.univ` fails minimality, and in `(ℤ, *)`, `{0}` is a proper two-sided ideal whereas
`{1}` is not a two-sided ideal. -/
theorem exists_nontrivial_rightTopologicalIdeal_witnesses :
    (∃ (S : Type) (_ : Semigroup S) (_ : TopologicalSpace S) (_ : CompactSpace S) (_ : T2Space S)
        (_ : IsRightTopologicalSemigroup S) (_ : Nontrivial S) (R₁ R₂ : Set S),
        R₁ ≠ R₂ ∧ IsMinimalClosedRightIdeal S R₁ ∧ IsMinimalClosedRightIdeal S R₂ ∧
        ¬ IsMinimalClosedRightIdeal S (Set.univ : Set S)) ∧
      (IsTwoSidedIdeal ({0} : Set ℤ) ∧ ({0} : Set ℤ) ≠ Set.univ ∧
        ¬ IsTwoSidedIdeal ({1} : Set ℤ)) := by
  let _ : TopologicalSpace (LeftZeroSemigroup (Fin 2)) := ⊥
  have _ : DiscreteTopology (LeftZeroSemigroup (Fin 2)) := ⟨rfl⟩
  have _ : IsRightTopologicalSemigroup (LeftZeroSemigroup (Fin 2)) :=
    ⟨fun _ ↦ continuous_of_discreteTopology⟩
  have hmin : ∀ a : LeftZeroSemigroup (Fin 2),
      IsMinimalClosedRightIdeal (LeftZeroSemigroup (Fin 2)) ({a} : Set _) := fun a ↦ by
    refine ⟨⟨Set.singleton_nonempty a, fun p hp s ↦ ?_⟩, isClosed_discrete _, fun K hKsub hK _ ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp hp, LeftZeroSemigroup.mul_eq]
      exact Set.mem_singleton a
    · obtain ⟨y, hyK⟩ := hK.nonempty
      rw [Set.mem_singleton_iff.mp (hKsub hyK)] at hyK
      exact Set.Subset.antisymm hKsub (Set.singleton_subset_iff.mpr hyK)
  have hne : ({⟨0⟩} : Set (LeftZeroSemigroup (Fin 2))) ≠ {⟨1⟩} := by
    intro h
    have h0 : (⟨0⟩ : LeftZeroSemigroup (Fin 2)) ∈ ({⟨1⟩} : Set _) := h ▸ Set.mem_singleton _
    exact absurd (congrArg LeftZeroSemigroup.val (Set.mem_singleton_iff.mp h0)) (by decide)
  have huniv : ¬ IsMinimalClosedRightIdeal (LeftZeroSemigroup (Fin 2))
      (Set.univ : Set (LeftZeroSemigroup (Fin 2))) := fun h ↦ by
    have heq := h.eq_of_subset (Set.subset_univ _) (hmin ⟨0⟩).isRightIdeal (hmin ⟨0⟩).isClosed
    have h1 : (⟨1⟩ : LeftZeroSemigroup (Fin 2)) ∈ ({⟨0⟩} : Set _) := heq ▸ Set.mem_univ _
    exact absurd (congrArg LeftZeroSemigroup.val (Set.mem_singleton_iff.mp h1)) (by decide)
  refine ⟨⟨LeftZeroSemigroup (Fin 2), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, {⟨0⟩}, {⟨1⟩}, hne, hmin ⟨0⟩, hmin ⟨1⟩, huniv⟩, ?_⟩
  refine ⟨⟨fun s p hp ↦ by rw [Set.mem_singleton_iff.mp hp, mul_zero]; rfl,
    fun p s hp ↦ by rw [Set.mem_singleton_iff.mp hp, zero_mul]; rfl⟩, ?_, fun h ↦ ?_⟩
  · intro heq
    have h1 : (1 : ℤ) ∈ ({0} : Set ℤ) := heq ▸ Set.mem_univ 1
    exact absurd (Set.mem_singleton_iff.mp h1) (by decide)
  · have h2 : (2 : ℤ) * 1 ∈ ({1} : Set ℤ) := h.1 2 1 (Set.mem_singleton 1)
    rw [mul_one, Set.mem_singleton_iff] at h2
    exact absurd h2 (by decide)

end Witnesses

end Semigroup
