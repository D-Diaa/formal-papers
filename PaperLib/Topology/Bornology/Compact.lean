module

public import PaperLib.Topology.Bornology.Equiv
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Compact and Relatively Compact Topological Bornologies

This module develops the unbundled functoriality, base characterization, bounded-space criteria,
refinement order, and separation sharpness theory of `Bornology.inCompact` (subsets contained in a
compact set) and `Bornology.relativelyCompact` (subsets with compact closure on an `R0Space`):

1. **Compact and relatively compact bornology functoriality and refinement**:
   - Compact subsets form a bornology base for `Bornology.inCompact X`
     (`Bornology.isBase_isCompact_inCompact`), and `BoundedSpace` for `Bornology.inCompact` (or
     `Bornology.relativelyCompact` on an `R0Space`) is equivalent to `CompactSpace X`.
   - Continuous maps pull back `Bornology.inCompact` cobounded sets and bundle to
     `LocallyBoundedMap.ofContinuousInCompact` respecting identities and composition.
   - On any `R0Space X`, `Bornology.relativelyCompact X ≤ Bornology.inCompact X`. Continuous maps
     from an `R0Space X` into an `R1Space Y` preserve relative compactness and bundle to
     `LocallyBoundedMap.ofContinuousRelativelyCompact`.
   - On any `R1Space X`, `BornologyEquiv.relativelyCompactInCompact X` packages the identity as a
     natural bornological equivalence between `relativelyCompact X` and `inCompact X`.

2. **Sharpness of the $R_0$ and $R_1$ separation hypotheses**:
   - `Bornology.ParticularPointNat` equips `ℕ` with the particular-point topology at `⟨0⟩`: a
     nontrivial `T0Space` failing `R0Space` in which `closure {⟨0⟩} = Set.univ` is noncompact.
   - `Bornology.MultiInfinityNat` equips `ℕ ⊕ ℕ` with isolated points `inl n` and countably many
     points at infinity `inr k` with cofinite neighborhoods in `Set.range inl`: a nontrivial
     `T1Space` failing `R1Space`. The continuous map `Bornology.multiInfinityInclusion` from
     `OnePoint ℕ` maps `Set.univ` to a dense compact subset with noncompact closure `Set.univ`,
     witnessing failure of `relativelyCompact` local boundedness between $T_1$ spaces and strict
     refinement `relativelyCompact < inCompact`.

## Main declarations

- `Bornology.isBase_isCompact_inCompact`, `Bornology.boundedSpace_inCompact_iff_compactSpace`,
  `Bornology.boundedSpace_relativelyCompact_iff_compactSpace`,
  `Bornology.relativelyCompact_le_inCompact`.
- `Continuous.comap_cobounded_inCompact_le`, `LocallyBoundedMap.ofContinuousInCompact`,
  `Continuous.comap_cobounded_relativelyCompact_le`,
  `LocallyBoundedMap.ofContinuousRelativelyCompact`, `BornologyEquiv.relativelyCompactInCompact`.
- `Bornology.ParticularPointNat`, `Bornology.not_r0Space_particularPointNat`,
  `Bornology.not_isCompact_closure_singleton_zero_particularPointNat`.
- `Bornology.MultiInfinityNat`, `Bornology.multiInfinityInclusion`,
  `Bornology.not_isBounded_relativelyCompact_image_multiInfinityInclusion`,
  `Bornology.relativelyCompact_lt_inCompact_multiInfinityNat`.
-/

@[expose] public section

open Filter Function Set
open scoped OnePoint Topology

/-! ### Compact and relatively compact bornology bases, refinement, and continuous functoriality -/

namespace Bornology

section InCompactAndRelativelyCompact

/-- Compact subsets of a topological space `X` form a bornology base for `Bornology.inCompact X`. -/
theorem isBase_isCompact_inCompact (X : Type*) [TopologicalSpace X] :
    @IsBase X (inCompact X) {K : Set X | IsCompact K} :=
  (@isBase_iff_isBounded_iff X (inCompact X) _).2 fun _ ↦ inCompact.isBounded_iff

/-- `Bornology.inCompact X` makes `X` a `BoundedSpace` if and only if `X` is compact. -/
@[simp, grind =]
theorem boundedSpace_inCompact_iff_compactSpace {X : Type*} [TopologicalSpace X] :
    @BoundedSpace X (inCompact X) ↔ CompactSpace X := by
  rw [← @isBounded_univ X (inCompact X), inCompact.isBounded_iff, ← isCompact_univ_iff]
  exact ⟨fun ⟨_, hK, hsub⟩ ↦ univ_subset_iff.1 hsub ▸ hK, fun h ↦ ⟨univ, h, Subset.rfl⟩⟩

/-- On an $R_0$ space `X`, `Bornology.relativelyCompact X` is a `BoundedSpace` iff `X` is compact.
-/
@[simp, grind =]
theorem boundedSpace_relativelyCompact_iff_compactSpace {X : Type*} [TopologicalSpace X]
    [R0Space X] : @BoundedSpace X (relativelyCompact X) ↔ CompactSpace X := by
  rw [← @isBounded_univ X (relativelyCompact X), relativelyCompact.isBounded_iff, closure_univ,
    ← isCompact_univ_iff]

/-- On any $R_0$ topological space `X`, `Bornology.relativelyCompact X` refines
`Bornology.inCompact X` since every set with compact closure is contained in its compact closure. -/
theorem relativelyCompact_le_inCompact (X : Type*) [TopologicalSpace X] [R0Space X] :
    relativelyCompact X ≤ inCompact X :=
  le_iff_isBounded.2 fun _ hs ↦
    inCompact.isBounded_iff.2 ⟨closure _, relativelyCompact.isBounded_iff.1 hs, subset_closure⟩

end InCompactAndRelativelyCompact

end Bornology

section ContinuousFunctoriality

/-- Every continuous map `f : X → Y` between topological spaces pulls back the cobounded filter of
`Bornology.inCompact Y` inside that of `Bornology.inCompact X`. -/
theorem Continuous.comap_cobounded_inCompact_le {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) :
    (@Bornology.cobounded Y (Bornology.inCompact Y)).comap f ≤
      @Bornology.cobounded X (Bornology.inCompact X) :=
  (@Bornology.IsBase.comap_cobounded_le_iff X Y (Bornology.inCompact X) (Bornology.inCompact Y) _
      (Bornology.isBase_isCompact_inCompact X) f).2 fun K hK ↦
    Bornology.inCompact.isBounded_iff.2 ⟨f '' K, hK.image hf, Subset.rfl⟩

/-- Every continuous map `f : X → Y` from an $R_0$ space `X` into an $R_1$ space `Y` pulls back the
cobounded filter of `Bornology.relativelyCompact Y` inside that of `Bornology.relativelyCompact X`.
-/
theorem Continuous.comap_cobounded_relativelyCompact_le {X Y : Type*} [TopologicalSpace X]
    [R0Space X] [TopologicalSpace Y] [R1Space Y] {f : X → Y} (hf : Continuous f) :
    (@Bornology.cobounded Y (Bornology.relativelyCompact Y)).comap f ≤
      @Bornology.cobounded X (Bornology.relativelyCompact X) := by
  rw [Bornology.relativelyCompact_eq_inCompact (X := Y)]
  exact hf.comap_cobounded_inCompact_le.trans (Bornology.relativelyCompact_le_inCompact X)

end ContinuousFunctoriality

namespace LocallyBoundedMap

section InCompact
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Bundle a continuous map `f : X → Y` as a `LocallyBoundedMap` for `Bornology.inCompact`. -/
def ofContinuousInCompact {f : X → Y} (hf : Continuous f) :
    @LocallyBoundedMap X Y (Bornology.inCompact X) (Bornology.inCompact Y) :=
  @LocallyBoundedMap.mk X Y (Bornology.inCompact X) (Bornology.inCompact Y) f
    hf.comap_cobounded_inCompact_le

/-- Explicit constructor equation for `LocallyBoundedMap.ofContinuousInCompact`. -/
theorem ofContinuousInCompact_def {f : X → Y} (hf : Continuous f) :
    ofContinuousInCompact hf =
      @LocallyBoundedMap.mk X Y (Bornology.inCompact X) (Bornology.inCompact Y) f
        hf.comap_cobounded_inCompact_le := rfl

/-- Coercion of `LocallyBoundedMap.ofContinuousInCompact hf` recovers `f`. -/
@[simp, grind =]
theorem coe_ofContinuousInCompact {f : X → Y} (hf : Continuous f) :
    ⇑(ofContinuousInCompact hf) = f := rfl

/-- Pointwise evaluation of `LocallyBoundedMap.ofContinuousInCompact hf`. -/
@[simp, grind =]
theorem ofContinuousInCompact_apply {f : X → Y} (hf : Continuous f) (x : X) :
    ofContinuousInCompact hf x = f x := rfl

/-- `LocallyBoundedMap.ofContinuousInCompact` preserves identity maps. -/
@[simp]
theorem ofContinuousInCompact_id (T : Type*) [TopologicalSpace T] :
    ofContinuousInCompact (@continuous_id T _) =
      @LocallyBoundedMap.id T (Bornology.inCompact T) := rfl

/-- `LocallyBoundedMap.ofContinuousInCompact` preserves composition of continuous maps. -/
theorem ofContinuousInCompact_comp {g : Y → Z} {f : X → Y} (hg : Continuous g)
    (hf : Continuous f) :
    ofContinuousInCompact (hg.comp hf) =
      @LocallyBoundedMap.comp X Y Z (Bornology.inCompact X) (Bornology.inCompact Y)
        (Bornology.inCompact Z) (ofContinuousInCompact hg) (ofContinuousInCompact hf) := rfl
end InCompact

section RelativelyCompact
variable {X Y Z : Type*} [TopologicalSpace X] [R0Space X] [TopologicalSpace Y] [R1Space Y]
  [TopologicalSpace Z] [R1Space Z]

/-- Bundle a continuous map `f : X → Y` from an $R_0$ space `X` to an $R_1$ space `Y` as a
`LocallyBoundedMap` from `Bornology.relativelyCompact X` to `Bornology.relativelyCompact Y`. -/
def ofContinuousRelativelyCompact {f : X → Y} (hf : Continuous f) :
    @LocallyBoundedMap X Y (Bornology.relativelyCompact X) (Bornology.relativelyCompact Y) :=
  @LocallyBoundedMap.mk X Y (Bornology.relativelyCompact X) (Bornology.relativelyCompact Y) f
    hf.comap_cobounded_relativelyCompact_le

/-- Explicit constructor equation for `LocallyBoundedMap.ofContinuousRelativelyCompact`. -/
theorem ofContinuousRelativelyCompact_def {f : X → Y} (hf : Continuous f) :
    ofContinuousRelativelyCompact hf =
      @LocallyBoundedMap.mk X Y (Bornology.relativelyCompact X) (Bornology.relativelyCompact Y) f
        hf.comap_cobounded_relativelyCompact_le := rfl

/-- Coercion of `LocallyBoundedMap.ofContinuousRelativelyCompact hf` recovers `f`. -/
@[simp, grind =]
theorem coe_ofContinuousRelativelyCompact {f : X → Y} (hf : Continuous f) :
    ⇑(ofContinuousRelativelyCompact hf) = f := rfl

/-- Pointwise evaluation of `LocallyBoundedMap.ofContinuousRelativelyCompact hf`. -/
@[simp, grind =]
theorem ofContinuousRelativelyCompact_apply {f : X → Y} (hf : Continuous f) (x : X) :
    ofContinuousRelativelyCompact hf x = f x := rfl

/-- `LocallyBoundedMap.ofContinuousRelativelyCompact` preserves identity maps on $R_1$ spaces. -/
@[simp]
theorem ofContinuousRelativelyCompact_id (T : Type*) [TopologicalSpace T] [R1Space T] :
    ofContinuousRelativelyCompact (@continuous_id T _) =
      @LocallyBoundedMap.id T (Bornology.relativelyCompact T) := rfl

/-- `LocallyBoundedMap.ofContinuousRelativelyCompact` preserves composition of continuous maps. -/
theorem ofContinuousRelativelyCompact_comp {g : Y → Z} {f : X → Y} (hg : Continuous g)
    (hf : Continuous f) :
    ofContinuousRelativelyCompact (hg.comp hf) =
      @LocallyBoundedMap.comp X Y Z (Bornology.relativelyCompact X)
        (Bornology.relativelyCompact Y) (Bornology.relativelyCompact Z)
        (ofContinuousRelativelyCompact hg) (ofContinuousRelativelyCompact hf) := rfl
end RelativelyCompact

end LocallyBoundedMap

namespace BornologyEquiv

section RelativelyCompactInCompact

/-- On an $R_1$ topological space `X`, the identity map is a bornological equivalence between
`Bornology.relativelyCompact X` and `Bornology.inCompact X`. -/
def relativelyCompactInCompact (X : Type*) [TopologicalSpace X] [R1Space X] :
    @BornologyEquiv X X (Bornology.relativelyCompact X) (Bornology.inCompact X) :=
  @BornologyEquiv.mk X X (Bornology.relativelyCompact X) (Bornology.inCompact X) (Equiv.refl X)
    (by rw [Bornology.relativelyCompact_eq_inCompact]; exact Filter.comap_id.le)
    (by rw [Bornology.relativelyCompact_eq_inCompact]; exact Filter.comap_id.le)

/-- Underlying `Equiv` of `BornologyEquiv.relativelyCompactInCompact X` is `Equiv.refl X`. -/
theorem relativelyCompactInCompact_def (X : Type*) [TopologicalSpace X] [R1Space X] :
    @BornologyEquiv.toEquiv X X (Bornology.relativelyCompact X) (Bornology.inCompact X)
      (relativelyCompactInCompact X) = Equiv.refl X := rfl

/-- Coercion of `BornologyEquiv.relativelyCompactInCompact X` to a function is `id`. -/
@[simp, grind =]
theorem coe_relativelyCompactInCompact (X : Type*) [TopologicalSpace X] [R1Space X] :
    ⇑(relativelyCompactInCompact X) = id := rfl

/-- Pointwise evaluation of `BornologyEquiv.relativelyCompactInCompact X`. -/
@[simp, grind =]
theorem relativelyCompactInCompact_apply {X : Type*} [TopologicalSpace X] [R1Space X] (x : X) :
    relativelyCompactInCompact X x = x := rfl

/-- Pointwise evaluation of `(BornologyEquiv.relativelyCompactInCompact X).symm`. -/
@[simp, grind =]
theorem relativelyCompactInCompact_symm_apply {X : Type*} [TopologicalSpace X] [R1Space X]
    (x : X) :
    @BornologyEquiv.symm X X (Bornology.relativelyCompact X) (Bornology.inCompact X)
      (relativelyCompactInCompact X) x = x := rfl

/-- Naturality of `BornologyEquiv.relativelyCompactInCompact` along continuous maps between $R_1$
topological spaces. -/
theorem relativelyCompactInCompact_naturality {X Y : Type*} [TopologicalSpace X] [R1Space X]
    [TopologicalSpace Y] [R1Space Y] {f : X → Y} (hf : Continuous f) :
    @LocallyBoundedMap.comp X Y Y (Bornology.relativelyCompact X)
      (Bornology.relativelyCompact Y) (Bornology.inCompact Y)
      (@BornologyEquiv.toLocallyBoundedMap Y Y (Bornology.relativelyCompact Y)
        (Bornology.inCompact Y) (relativelyCompactInCompact Y))
      (LocallyBoundedMap.ofContinuousRelativelyCompact hf) =
    @LocallyBoundedMap.comp X X Y (Bornology.relativelyCompact X)
      (Bornology.inCompact X) (Bornology.inCompact Y)
      (LocallyBoundedMap.ofContinuousInCompact hf)
      (@BornologyEquiv.toLocallyBoundedMap X X (Bornology.relativelyCompact X)
        (Bornology.inCompact X) (relativelyCompactInCompact X)) := rfl

end RelativelyCompactInCompact

end BornologyEquiv

/-! ### Sharpness of $R_0$ and $R_1$ hypotheses for relative compactness -/

namespace Bornology

section ParticularPointCounterexample

/-- Copy of `ℕ` equipped with the particular-point topology at `⟨0⟩`, whose open subsets are `∅`
and all subsets containing `⟨0⟩`. -/
@[ext]
structure ParticularPointNat where
  /-- Underlying natural number of a point in `ParticularPointNat`. -/
  val : ℕ

/-- Canonical bijection between `ParticularPointNat` and `ℕ`. -/
def ParticularPointNat.equivNat : ParticularPointNat ≃ ℕ :=
  ⟨ParticularPointNat.val, ParticularPointNat.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Explicit constructor equation for `ParticularPointNat.equivNat`. -/
theorem ParticularPointNat.equivNat_def :
    ParticularPointNat.equivNat =
      ⟨ParticularPointNat.val, ParticularPointNat.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Evaluation of `ParticularPointNat.equivNat` extracts `val`. -/
@[simp, grind =]
theorem ParticularPointNat.equivNat_apply (x : ParticularPointNat) :
    ParticularPointNat.equivNat x = x.val := rfl

/-- Evaluation of `ParticularPointNat.equivNat.symm` wraps a natural number. -/
@[simp, grind =]
theorem ParticularPointNat.equivNat_symm_apply (n : ℕ) :
    ParticularPointNat.equivNat.symm n = ⟨n⟩ := rfl

/-- `ParticularPointNat` is nontrivial (`⟨0⟩ ≠ ⟨1⟩`). -/
instance instNontrivialParticularPointNat : Nontrivial ParticularPointNat :=
  ParticularPointNat.equivNat.symm.injective.nontrivial

/-- The particular-point topology on `ParticularPointNat` at `⟨0⟩`: `U` is open iff `U = ∅` or
`⟨0⟩ ∈ U`. -/
instance instTopologicalSpaceParticularPointNat : TopologicalSpace ParticularPointNat where
  IsOpen U := U = ∅ ∨ ⟨0⟩ ∈ U
  isOpen_univ := Or.inr (mem_univ _)
  isOpen_inter U V hU hV := by
    rcases hU with rfl | hU0
    · exact Or.inl (empty_inter V)
    · rcases hV with rfl | hV0
      · exact Or.inl (inter_empty U)
      · exact Or.inr ⟨hU0, hV0⟩
  isOpen_sUnion S hS := by
    by_cases h : ∃ U ∈ S, (⟨0⟩ : ParticularPointNat) ∈ U
    · rcases h with ⟨U, hUS, h0U⟩; exact Or.inr (mem_sUnion.2 ⟨U, hUS, h0U⟩)
    · push Not at h
      refine Or.inl (eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_)
      rcases mem_sUnion.1 hx with ⟨U, hUS, hxU⟩
      rcases hS U hUS with rfl | h0U
      · exact hxU
      · exact h U hUS h0U

/-- Open sets in `ParticularPointNat` are precisely `∅` and subsets containing `⟨0⟩`. -/
@[simp, grind =]
theorem isOpen_particularPointNat_iff {U : Set ParticularPointNat} :
    IsOpen U ↔ U = ∅ ∨ ⟨0⟩ ∈ U := Iff.rfl

/-- `ParticularPointNat` satisfies the $T_0$ separation axiom. -/
instance instT0SpaceParticularPointNat : T0Space ParticularPointNat where
  t0 x y hxy := by
    have hopen := inseparable_iff_forall_isOpen.1 hxy
    have hy : y ∈ ({⟨0⟩, x} : Set ParticularPointNat) :=
      (hopen {⟨0⟩, x} (Or.inr (mem_insert _ _))).1 (mem_insert_of_mem _ (mem_singleton x))
    have hx : x ∈ ({⟨0⟩, y} : Set ParticularPointNat) :=
      (hopen {⟨0⟩, y} (Or.inr (mem_insert _ _))).2 (mem_insert_of_mem _ (mem_singleton y))
    rcases hy with rfl | rfl
    · rcases hx with rfl | rfl <;> rfl
    · rfl

/-- In `ParticularPointNat`, the topological closure of `{⟨0⟩}` is the whole space `Set.univ`. -/
theorem closure_singleton_zero_particularPointNat :
    closure ({⟨0⟩} : Set ParticularPointNat) = univ := by
  rw [← compl_empty_iff]
  rcases isOpen_particularPointNat_iff.1 isClosed_closure.isOpen_compl with h | h0
  · exact h
  · exact False.elim (h0 (subset_closure (mem_singleton _)))

/-- In `ParticularPointNat`, `closure {⟨0⟩}` is not compact, witnessed by the open cover
`n ↦ {⟨0⟩, ⟨n + 1⟩}` admitting no finite subcover. -/
theorem not_isCompact_closure_singleton_zero_particularPointNat :
    ¬ IsCompact (closure ({⟨0⟩} : Set ParticularPointNat)) := by
  rw [closure_singleton_zero_particularPointNat]
  intro hK
  let U : ℕ → Set ParticularPointNat := fun n ↦ {⟨0⟩, ⟨n + 1⟩}
  have hUopen : ∀ n, IsOpen (U n) := fun _ ↦ Or.inr (mem_insert _ _)
  have hcov : (univ : Set ParticularPointNat) ⊆ ⋃ n, U n := by
    rintro ⟨m⟩ -
    cases m with
    | zero => exact mem_iUnion_of_mem 0 (mem_insert _ _)
    | succ n => exact mem_iUnion_of_mem n (mem_insert_of_mem _ (mem_singleton _))
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUopen hcov
  let N : ℕ := t.sup fun n ↦ n + 1
  rcases mem_iUnion₂.1 (ht (mem_univ (⟨N + 1⟩ : ParticularPointNat))) with ⟨n, hnt, h0 | hsucc⟩
  · exact Nat.succ_ne_zero N (congrArg ParticularPointNat.val h0)
  · have hle : n + 1 ≤ N := Finset.le_sup (f := fun k ↦ k + 1) hnt
    have heq : N + 1 = n + 1 := congrArg ParticularPointNat.val hsucc
    omega

/-- `ParticularPointNat` fails the $R_0$ separation axiom. -/
theorem not_r0Space_particularPointNat : ¬ R0Space ParticularPointNat := fun h ↦
  not_isCompact_closure_singleton_zero_particularPointNat (@isCompact_closure_singleton _ _ h ⟨0⟩)

end ParticularPointCounterexample

section MultiInfinityCounterexample

/-- Disjoint union `ℕ ⊕ ℕ` representing isolated natural numbers `inl n` together with countably
many points at infinity `inr k` whose open neighborhoods contain cofinite subsets of
`Set.range inl`. -/
@[ext]
structure MultiInfinityNat where
  /-- Underlying sum element `Sum.inl n` (isolated point) or `Sum.inr k` (`k`-th infinity point). -/
  val : ℕ ⊕ ℕ

/-- Isolated natural-number point `n` in `MultiInfinityNat`. -/
def MultiInfinityNat.inl (n : ℕ) : MultiInfinityNat := ⟨Sum.inl n⟩

/-- The `k`-th point at infinity in `MultiInfinityNat`. -/
def MultiInfinityNat.inr (k : ℕ) : MultiInfinityNat := ⟨Sum.inr k⟩

/-- Definitional equation for `MultiInfinityNat.inl`. -/
theorem MultiInfinityNat.inl_def (n : ℕ) : MultiInfinityNat.inl n = ⟨Sum.inl n⟩ := rfl

/-- Definitional equation for `MultiInfinityNat.inr`. -/
theorem MultiInfinityNat.inr_def (k : ℕ) : MultiInfinityNat.inr k = ⟨Sum.inr k⟩ := rfl

/-- Underlying `val` of `MultiInfinityNat.inl n` is `Sum.inl n`. -/
@[simp, grind =]
theorem MultiInfinityNat.val_inl (n : ℕ) : (MultiInfinityNat.inl n).val = Sum.inl n := rfl

/-- Underlying `val` of `MultiInfinityNat.inr k` is `Sum.inr k`. -/
@[simp, grind =]
theorem MultiInfinityNat.val_inr (k : ℕ) : (MultiInfinityNat.inr k).val = Sum.inr k := rfl

/-- `MultiInfinityNat.inl` is injective. -/
@[simp, grind =]
theorem MultiInfinityNat.inl_inj {m n : ℕ} :
    MultiInfinityNat.inl m = MultiInfinityNat.inl n ↔ m = n := by simp [MultiInfinityNat.ext_iff]

/-- `MultiInfinityNat.inr` is injective. -/
@[simp, grind =]
theorem MultiInfinityNat.inr_inj {j k : ℕ} :
    MultiInfinityNat.inr j = MultiInfinityNat.inr k ↔ j = k := by simp [MultiInfinityNat.ext_iff]

/-- Isolated points `inl n` and infinity points `inr k` are disjoint. -/
@[simp]
theorem MultiInfinityNat.inl_ne_inr {n k : ℕ} :
    MultiInfinityNat.inl n ≠ MultiInfinityNat.inr k := by simp [MultiInfinityNat.ext_iff]

/-- Infinity points `inr k` and isolated points `inl n` are disjoint. -/
@[simp]
theorem MultiInfinityNat.inr_ne_inl {k n : ℕ} :
    MultiInfinityNat.inr k ≠ MultiInfinityNat.inl n := by simp [MultiInfinityNat.ext_iff]

/-- Canonical bijection between `MultiInfinityNat` and `ℕ ⊕ ℕ`. -/
def MultiInfinityNat.equivSum : MultiInfinityNat ≃ ℕ ⊕ ℕ :=
  ⟨MultiInfinityNat.val, MultiInfinityNat.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Explicit constructor equation for `MultiInfinityNat.equivSum`. -/
theorem MultiInfinityNat.equivSum_def :
    MultiInfinityNat.equivSum =
      ⟨MultiInfinityNat.val, MultiInfinityNat.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Evaluation of `MultiInfinityNat.equivSum` extracts `val`. -/
@[simp, grind =]
theorem MultiInfinityNat.equivSum_apply (x : MultiInfinityNat) :
    MultiInfinityNat.equivSum x = x.val := rfl

/-- Evaluation of `MultiInfinityNat.equivSum.symm` wraps a sum element. -/
@[simp, grind =]
theorem MultiInfinityNat.equivSum_symm_apply (s : ℕ ⊕ ℕ) :
    MultiInfinityNat.equivSum.symm s = ⟨s⟩ := rfl

/-- `MultiInfinityNat` is nontrivial (`inl 0 ≠ inl 1`). -/
instance instNontrivialMultiInfinityNat : Nontrivial MultiInfinityNat :=
  ⟨⟨MultiInfinityNat.inl 0, MultiInfinityNat.inl 1, by simp⟩⟩

/-- Topology on `MultiInfinityNat` in which every `inl n` is isolated and a subset `U` containing
any `inr k` omits only finitely many points `inl n`. -/
instance instTopologicalSpaceMultiInfinityNat : TopologicalSpace MultiInfinityNat where
  IsOpen U := ∀ k : ℕ, MultiInfinityNat.inr k ∈ U → {n : ℕ | MultiInfinityNat.inl n ∉ U}.Finite
  isOpen_univ _ _ := by simp
  isOpen_inter U V hU hV k hk :=
    ((hU k hk.1).union (hV k hk.2)).subset fun n hn ↦ by
      by_cases hnU : MultiInfinityNat.inl n ∈ U
      · exact Or.inr fun hnV ↦ hn ⟨hnU, hnV⟩
      · exact Or.inl hnU
  isOpen_sUnion S hS k hk := by
    rcases mem_sUnion.1 hk with ⟨U, hUS, hkU⟩
    exact (hS U hUS k hkU).subset fun n hn hnU ↦ hn (mem_sUnion.2 ⟨U, hUS, hnU⟩)

/-- Characterization of open sets in `MultiInfinityNat`. -/
@[simp, grind =]
theorem isOpen_multiInfinityNat_iff {U : Set MultiInfinityNat} :
    IsOpen U ↔
      ∀ k : ℕ, MultiInfinityNat.inr k ∈ U → {n : ℕ | MultiInfinityNat.inl n ∉ U}.Finite := Iff.rfl

/-- `MultiInfinityNat` is a $T_1$ topological space (hence also an $R_0$ space). -/
instance instT1SpaceMultiInfinityNat : T1Space MultiInfinityNat where
  t1 x := isOpen_compl_iff.1 <| isOpen_multiInfinityNat_iff.2 fun _ _ ↦
    Set.Subsingleton.finite fun a ha b hb ↦ by
      rw [mem_ofPred_eq, notMem_compl_iff, mem_singleton_iff] at ha hb
      exact MultiInfinityNat.inl_inj.1 (ha.trans hb.symm)

/-- `MultiInfinityNat` fails the $R_1$ separation axiom since distinct infinity points `inr 0` and
`inr 1` do not specialize one another yet admit no disjoint open neighborhoods. -/
theorem not_r1Space_multiInfinityNat : ¬ R1Space MultiInfinityNat := by
  intro hR1
  rcases @specializes_or_disjoint_nhds _ _ hR1
      (MultiInfinityNat.inr 0) (MultiInfinityNat.inr 1) with hspec | hdisj
  · exact MultiInfinityNat.inr_inj.not.2 (by decide) (specializes_iff_eq.1 hspec)
  · rw [(nhds_basis_opens _).disjoint_iff (nhds_basis_opens _)] at hdisj
    rcases hdisj with ⟨U, ⟨h0U, hUopen⟩, V, ⟨h1V, hVopen⟩, hUV⟩
    obtain ⟨n, hn⟩ := ((hUopen 0 h0U).union (hVopen 1 h1V)).infinite_compl.nonempty
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, Classical.not_not] at hn
    exact Set.disjoint_left.1 hUV hn.1 hn.2

/-- Inclusion map `OnePoint ℕ → MultiInfinityNat` sending `(n : ℕ)` to `inl n` and `∞` to `inr 0`.
-/
def multiInfinityInclusion (x : OnePoint ℕ) : MultiInfinityNat :=
  OnePoint.elim x (MultiInfinityNat.inr 0) MultiInfinityNat.inl

/-- Definitional equation for `Bornology.multiInfinityInclusion`. -/
theorem multiInfinityInclusion_def (x : OnePoint ℕ) :
    multiInfinityInclusion x = OnePoint.elim x (MultiInfinityNat.inr 0) MultiInfinityNat.inl := rfl

/-- Evaluation of `Bornology.multiInfinityInclusion` at `(n : OnePoint ℕ)`. -/
@[simp, grind =]
theorem multiInfinityInclusion_coe (n : ℕ) :
    multiInfinityInclusion (n : OnePoint ℕ) = MultiInfinityNat.inl n := rfl

/-- Evaluation of `Bornology.multiInfinityInclusion` at `∞`. -/
@[simp, grind =]
theorem multiInfinityInclusion_infty :
    multiInfinityInclusion (∞ : OnePoint ℕ) = MultiInfinityNat.inr 0 := rfl

/-- The inclusion `Bornology.multiInfinityInclusion : OnePoint ℕ → MultiInfinityNat` is continuous.
-/
theorem continuous_multiInfinityInclusion : Continuous multiInfinityInclusion :=
  continuous_def.2 fun _ hU ↦ ⟨fun hinf ↦ (hU 0 hinf).isCompact, isOpen_discrete _⟩

/-- In `OnePoint ℕ`, `Set.univ` has compact closure (so `Set.univ` is bounded in
`Bornology.relativelyCompact (OnePoint ℕ)`). -/
theorem isCompact_closure_univ_onePoint_nat : IsCompact (closure (univ : Set (OnePoint ℕ))) := by
  rw [closure_univ]; exact isCompact_univ

/-- The image `Set.range multiInfinityInclusion` is dense in `MultiInfinityNat`. -/
theorem closure_range_multiInfinityInclusion :
    closure (range multiInfinityInclusion) = univ := by
  refine eq_univ_iff_forall.2 fun x ↦ mem_closure_iff.2 fun U hU hxU ↦ ?_
  rcases x with ⟨n | k⟩
  · exact ⟨MultiInfinityNat.inl n, hxU, (n : OnePoint ℕ), rfl⟩
  · obtain ⟨n, hn⟩ := (hU k hxU).infinite_compl.nonempty
    simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_not] at hn
    exact ⟨MultiInfinityNat.inl n, hn, (n : OnePoint ℕ), rfl⟩

/-- `MultiInfinityNat` is noncompact: the open cover `k ↦ Set.range inl ∪ {inr k}` admits no finite
subcover. -/
theorem not_isCompact_univ_multiInfinityNat : ¬ IsCompact (univ : Set MultiInfinityNat) := by
  intro hK
  let U : ℕ → Set MultiInfinityNat :=
    fun k ↦ range MultiInfinityNat.inl ∪ {MultiInfinityNat.inr k}
  have hUopen : ∀ k, IsOpen (U k) := fun _ _ _ ↦
    finite_empty.subset fun n hn ↦ hn (Or.inl ⟨n, rfl⟩)
  have hcov : (univ : Set MultiInfinityNat) ⊆ ⋃ k, U k := by
    rintro ⟨n | k⟩ -
    · exact mem_iUnion_of_mem 0 (Or.inl ⟨n, rfl⟩)
    · exact mem_iUnion_of_mem k (Or.inr (mem_singleton _))
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUopen hcov
  let M : ℕ := t.sup fun k ↦ k + 1
  rcases mem_iUnion₂.1 (ht (mem_univ (MultiInfinityNat.inr M))) with ⟨k, hkt, ⟨n, hn⟩ | hsing⟩
  · exact MultiInfinityNat.inl_ne_inr hn
  · have hle : k + 1 ≤ M := Finset.le_sup (f := fun j ↦ j + 1) hkt
    have heq : M = k := MultiInfinityNat.inr_inj.1 (mem_singleton_iff.1 hsing)
    omega

/-- The continuous image `multiInfinityInclusion '' Set.univ` of `Set.univ : Set (OnePoint ℕ)` is
not bounded in `Bornology.relativelyCompact MultiInfinityNat`. -/
theorem not_isBounded_relativelyCompact_image_multiInfinityInclusion :
    ¬ @IsBounded MultiInfinityNat (relativelyCompact MultiInfinityNat)
      (multiInfinityInclusion '' univ) := by
  rw [relativelyCompact.isBounded_iff, image_univ, closure_range_multiInfinityInclusion]
  exact not_isCompact_univ_multiInfinityNat

/-- Without the $R_1$ hypothesis on the codomain, the continuous map `multiInfinityInclusion`
between $T_1$ spaces fails to be locally bounded with respect to `Bornology.relativelyCompact`. -/
theorem not_comap_cobounded_relativelyCompact_le_multiInfinityInclusion :
    ¬ (@cobounded MultiInfinityNat
        (relativelyCompact MultiInfinityNat)).comap multiInfinityInclusion ≤
      @cobounded (OnePoint ℕ) (relativelyCompact (OnePoint ℕ)) := by
  intro hle
  have huniv : @IsBounded (OnePoint ℕ) (relativelyCompact (OnePoint ℕ)) univ :=
    relativelyCompact.isBounded_iff.2 isCompact_closure_univ_onePoint_nat
  exact not_isBounded_relativelyCompact_image_multiInfinityInclusion
    ((@comap_cobounded_le_iff (OnePoint ℕ) MultiInfinityNat
      (relativelyCompact (OnePoint ℕ)) (relativelyCompact MultiInfinityNat)
      multiInfinityInclusion).1 hle huniv)

/-- On the $T_1$ space `MultiInfinityNat`, `Bornology.relativelyCompact` is strictly finer than
`Bornology.inCompact`. -/
theorem relativelyCompact_lt_inCompact_multiInfinityNat :
    relativelyCompact MultiInfinityNat < inCompact MultiInfinityNat := by
  refine lt_of_le_not_ge (relativelyCompact_le_inCompact MultiInfinityNat) fun hle ↦ ?_
  have hbdd : @IsBounded MultiInfinityNat (inCompact MultiInfinityNat)
      (multiInfinityInclusion '' univ) :=
    inCompact.isBounded_iff.2
      ⟨range multiInfinityInclusion, isCompact_range continuous_multiInfinityInclusion,
        image_univ.subset⟩
  exact not_isBounded_relativelyCompact_image_multiInfinityInclusion
    (le_iff_isBounded.1 hle hbdd)

end MultiInfinityCounterexample

end Bornology
