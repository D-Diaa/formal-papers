module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Semibiorthogonal
public import PaperLib.Topology.Compactness.Metacompact
public import PaperLib.Topology.ContinuousMap.BoundedPointwise
public import Mathlib.SetTheory.Ordinal.Arithmetic

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Order.Fin.Tuple
import Mathlib.Topology.Baire.Lemmas

/-!
# Scattered-Like Properties, $\Delta$-Spaces, and Large Subspaces of Product Function Spaces

This module develops the hierarchy of scattered-like topological properties—scattered spaces
(`IsScatteredSpace`), strongly $\sigma$-scattered spaces (`IsStronglySigmaScattered`),
$\Delta$-spaces (`IsDeltaSpace`), $\Delta_1$-spaces (`IsDelta1Space`), and property $(\kappa)$
(`HasPropertyKappa`)—together with Cantor--Bendixson derivatives (`cbDeriv`), the countable
$\Delta$-system lemma (`exists_deltaSystem_nat_finset`), the Kąkol--Leiderman characterization of
$\Delta$-spaces via large subspaces of $\mathbb{R}^Y$ (`IsLargeSubspace`,
`isLargeSubspace_iff_isDeltaSpace`), and preservation theorems under support-expansion operators,
continuous linear surjections, and uniform equivalences of $C_p(X, \mathbb{R})$ and $C_p^*(X)$.

## Main declarations

- `TopologicalSpace.IsStronglySigmaScattered`, `TopologicalSpace.IsDeltaSpace`,
  `TopologicalSpace.IsDelta1Space`, `TopologicalSpace.HasPropertyKappa`: definitions, `_def`
  equations, and `@[simp, grind =]` `_iff` characterizations.
- `TopologicalSpace.cbDerivSet`, `TopologicalSpace.cbDeriv`, `TopologicalSpace.cbRank`,
  `TopologicalSpace.IsScatteredSpace.isStronglySigmaScattered`,
  `TopologicalSpace.IsDeltaSpace.isDelta1Space`, `TopologicalSpace.IsDelta1Space.hasPropertyKappa`,
  `TopologicalSpace.IsDeltaSpace.of_countable`,
  `TopologicalSpace.IsDeltaSpace.of_countable_isClosed_cover`,
  `TopologicalSpace.IsDelta1Space.of_countable_isClosed_cover`,
  `TopologicalSpace.IsScatteredSpace.isDelta1Space`,
  `TopologicalSpace.IsStronglySigmaScattered.isDelta1Space`: Cantor--Bendixson theory and
  implications between scattered-like properties.
- `TopologicalSpace.IsStronglySigmaScattered.rat`, `TopologicalSpace.not_isScatteredSpace_rat`,
  `TopologicalSpace.isDeltaSpace_rat`, `TopologicalSpace.isDeltaSpace_onePoint_nat`,
  `TopologicalSpace.not_hasPropertyKappa_real`: separation witnesses on $\mathbb{Q}$,
  $\mathrm{OnePoint}\,\mathbb{N}$, and $\mathbb{R}$.
- `TopologicalSpace.exists_deltaSystem_nat_finset`: countable $\Delta$-system lemma for
  cardinality-bounded sequences of finite sets.
- `TopologicalSpace.IsLargeSubspace`, `TopologicalSpace.isLargeSubspace_iff_isDeltaSpace`:
  characterization of Tychonoff $\Delta$-spaces via pointwise-bounded dense subsets of
  $C_p(Y, \mathbb{R})$ in $\mathbb{R}^Y$.
- `TopologicalSpace.isDelta1Space_of_supportExpansion`,
  `TopologicalSpace.hasPropertyKappa_of_supportExpansion`,
  `TopologicalSpace.isStronglySigmaScattered_of_supportExpansion`,
  `TopologicalSpace.isDeltaSpace_of_largeSubspace_image`,
  `TopologicalSpace.isDeltaSpace_iff_of_uniformEquiv`: preservation theorems under $C_p$-type
  operators and uniform equivalences.
-/

@[expose] public section

universe u

open Cardinal Filter Function PointwiseContinuousMap Set Topology
open scoped BigOperators Uniformity

namespace TopologicalSpace

/-! ### Part 1: Scattered-Like Properties and Subspace Characterizations -/

section Classes

/-- Subspace characterization of `IsScatteredSpace` for a subset `S : Set X`. -/
theorem isScatteredSpace_subtype_iff {X : Type*} [TopologicalSpace X] (S : Set X) :
    IsScatteredSpace S ↔
      ∀ T : Set X, T ⊆ S → T.Nonempty → ∃ x ∈ T, ∃ U : Set X, IsOpen U ∧ U ∩ T = {x} := by
  constructor
  · intro hS T hTS ⟨x₀, hx₀⟩
    obtain ⟨⟨x, hxS⟩, hxT', V, hV_open, hVT'⟩ := hS (Subtype.val ⁻¹' T) ⟨⟨x₀, hTS hx₀⟩, hx₀⟩
    obtain ⟨U, hU_open, rfl⟩ := isOpen_induced_iff.mp hV_open
    refine ⟨x, hxT', U, hU_open, Set.ext fun z ↦ ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hzU, hzT⟩ ↦ ?_, fun hzx ↦ ?_⟩
    · have hz' : (⟨z, hTS hzT⟩ : S) ∈ (Subtype.val ⁻¹' U) ∩ (Subtype.val ⁻¹' T) := ⟨hzU, hzT⟩
      rw [hVT', Set.mem_singleton_iff] at hz'; exact congrArg Subtype.val hz'
    · rw [hzx]; exact ⟨(hVT'.symm ▸ Set.mem_singleton (⟨x, hxS⟩ : S)).1, hxT'⟩
  · intro hS T' hT'ne
    obtain ⟨x, ⟨x', hx'T', rfl⟩, U, hU_open, hUT⟩ :=
      hS (Subtype.val '' T') (Subtype.coe_image_subset S T') (hT'ne.image Subtype.val)
    refine ⟨x', hx'T', Subtype.val ⁻¹' U, hU_open.preimage continuous_subtype_val,
      Set.ext fun z ↦ ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun ⟨hzU, hzT'⟩ ↦ ?_, fun hzx ↦ ?_⟩
    · have hzT : (z : X) ∈ U ∩ (Subtype.val '' T') := ⟨hzU, ⟨z, hzT', rfl⟩⟩
      rw [hUT, Set.mem_singleton_iff] at hzT; exact Subtype.ext hzT
    · rw [hzx]; exact ⟨(hUT.symm ▸ Set.mem_singleton (x' : X)).1, hx'T'⟩

/-- A topological space $X$ is **strongly $\sigma$-scattered** if $X$ is a countable union of
closed scattered subspaces. -/
def IsStronglySigmaScattered (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ F : ℕ → Set X, (∀ n, IsClosed (F n) ∧ IsScatteredSpace (F n)) ∧ (⋃ n, F n) = Set.univ

theorem isStronglySigmaScattered_def (X : Type*) [TopologicalSpace X] : IsStronglySigmaScattered X =
    ∃ F : ℕ → Set X, (∀ n, IsClosed (F n) ∧ IsScatteredSpace (F n)) ∧ (⋃ n, F n) = Set.univ := rfl

@[simp, grind =] theorem isStronglySigmaScattered_iff {X : Type*} [TopologicalSpace X] :
    IsStronglySigmaScattered X ↔
      ∃ F : ℕ → Set X, (∀ n, IsClosed (F n) ∧ IsScatteredSpace (F n)) ∧ (⋃ n, F n) = Set.univ :=
  Iff.rfl

/-- A topological space $X$ is a **$\Delta$-space** if every sequence of pairwise disjoint subsets
of $X$ admits a point-finite open expansion in $X$. -/
def IsDeltaSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A : ℕ → Set X, Pairwise (Disjoint on A) →
    ∃ U : ℕ → Set X, (∀ n, IsOpen (U n) ∧ A n ⊆ U n) ∧ PointFinite U

theorem isDeltaSpace_def (X : Type*) [TopologicalSpace X] : IsDeltaSpace X = ∀ A : ℕ → Set X,
    Pairwise (Disjoint on A) → ∃ U : ℕ → Set X, (∀ n, IsOpen (U n) ∧ A n ⊆ U n) ∧ PointFinite U :=
  rfl

@[simp, grind =] theorem isDeltaSpace_iff {X : Type*} [TopologicalSpace X] :
    IsDeltaSpace X ↔ ∀ A : ℕ → Set X, Pairwise (Disjoint on A) →
      ∃ U : ℕ → Set X, (∀ n, IsOpen (U n) ∧ A n ⊆ U n) ∧ PointFinite U := Iff.rfl

/-- A topological space $X$ is a **$\Delta_1$-space** if every sequence of pairwise disjoint
countable subsets of $X$ admits a point-finite open expansion in $X$. -/
def IsDelta1Space (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A : ℕ → Set X, (∀ n, (A n).Countable) → Pairwise (Disjoint on A) →
    ∃ U : ℕ → Set X, (∀ n, IsOpen (U n) ∧ A n ⊆ U n) ∧ PointFinite U

theorem isDelta1Space_def (X : Type*) [TopologicalSpace X] : IsDelta1Space X = ∀ A : ℕ → Set X,
    (∀ n, (A n).Countable) → Pairwise (Disjoint on A) →
      ∃ U : ℕ → Set X, (∀ n, IsOpen (U n) ∧ A n ⊆ U n) ∧ PointFinite U := rfl

@[simp, grind =] theorem isDelta1Space_iff {X : Type*} [TopologicalSpace X] :
    IsDelta1Space X ↔ ∀ A : ℕ → Set X, (∀ n, (A n).Countable) → Pairwise (Disjoint on A) →
      ∃ U : ℕ → Set X, (∀ n, IsOpen (U n) ∧ A n ⊆ U n) ∧ PointFinite U := Iff.rfl

/-- A topological space $X$ has **property $(\kappa)$** if every sequence of pairwise disjoint
finite subsets of $X$ admits a strictly increasing subsequence having a point-finite open expansion
in $X$. -/
def HasPropertyKappa (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ K : ℕ → Finset X, Pairwise (Disjoint on fun n ↦ (K n : Set X)) →
    ∃ (φ : ℕ → ℕ) (U : ℕ → Set X),
      StrictMono φ ∧ (∀ j, IsOpen (U j) ∧ (K (φ j) : Set X) ⊆ U j) ∧ PointFinite U

theorem hasPropertyKappa_def (X : Type*) [TopologicalSpace X] : HasPropertyKappa X =
    ∀ K : ℕ → Finset X, Pairwise (Disjoint on fun n ↦ (K n : Set X)) →
      ∃ (φ : ℕ → ℕ) (U : ℕ → Set X),
        StrictMono φ ∧ (∀ j, IsOpen (U j) ∧ (K (φ j) : Set X) ⊆ U j) ∧ PointFinite U := rfl

@[simp, grind =] theorem hasPropertyKappa_iff {X : Type*} [TopologicalSpace X] :
    HasPropertyKappa X ↔ ∀ K : ℕ → Finset X, Pairwise (Disjoint on fun n ↦ (K n : Set X)) →
      ∃ (φ : ℕ → ℕ) (U : ℕ → Set X),
        StrictMono φ ∧ (∀ j, IsOpen (U j) ∧ (K (φ j) : Set X) ⊆ U j) ∧ PointFinite U := Iff.rfl

end Classes

/-! ### Part 2: Cantor--Bendixson Derivatives, Implication Chain, and Witnesses -/

section CantorBendixsonAndImplications

/-- The Cantor--Bendixson derivative of a subset `S : Set X`. -/
def cbDerivSet (X : Type*) [TopologicalSpace X] (S : Set X) : Set X :=
  {x ∈ S | ∀ U : Set X, IsOpen U → U ∩ S ≠ {x}}

lemma cbDerivSet_subset {X : Type*} [TopologicalSpace X] (S : Set X) : cbDerivSet X S ⊆ S :=
  fun _ hx ↦ hx.1

lemma isClosed_cbDerivSet {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsClosed S) :
    IsClosed (cbDerivSet X S) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro y hy
  by_cases hyS : y ∈ S
  · obtain ⟨U, hU_open, hUS⟩ : ∃ U : Set X, IsOpen U ∧ U ∩ S = {y} := by
      by_contra hall; push Not at hall; exact hy ⟨hyS, hall⟩
    refine ⟨U, fun z hzU hzDer ↦ ?_, hU_open, (hUS.symm ▸ Set.mem_singleton y).1⟩
    have hzS : z ∈ U ∩ S := ⟨hzU, hzDer.1⟩
    rw [hUS, Set.mem_singleton_iff] at hzS; exact hy (hzS ▸ hzDer)
  · exact ⟨Sᶜ, fun z hz hzDer ↦ hz hzDer.1, hS.isOpen_compl, hyS⟩

/-- Transfinite Cantor--Bendixson derivative `cbDeriv X α : Set X`. -/
noncomputable def cbDeriv (X : Type u) [TopologicalSpace X] (α : Ordinal.{u}) : Set X :=
  Ordinal.limitRecOn (motive := fun _ ↦ Set X) α Set.univ
    (fun _ S ↦ cbDerivSet X S) (fun o _ f ↦ ⋂ β : {β : Ordinal // β < o}, f β.1 β.2)

@[simp] lemma cbDeriv_zero (X : Type u) [TopologicalSpace X] : cbDeriv X 0 = Set.univ :=
  Ordinal.limitRecOn_zero ..

lemma cbDeriv_succ (X : Type u) [TopologicalSpace X] (α : Ordinal.{u}) :
    cbDeriv X (α + 1) = cbDerivSet X (cbDeriv X α) := Ordinal.limitRecOn_add_one ..

lemma cbDeriv_limit (X : Type u) [TopologicalSpace X] {α : Ordinal.{u}}
    (hα : Order.IsSuccLimit α) : cbDeriv X α = ⋂ β : {β : Ordinal // β < α}, cbDeriv X β.1 :=
  Ordinal.limitRecOn_limit (motive := fun _ ↦ Set X) α Set.univ
    (fun _ S ↦ cbDerivSet X S) (fun o _ f ↦ ⋂ β : {β : Ordinal // β < o}, f β.1 β.2) hα

lemma isClosed_cbDeriv (X : Type u) [TopologicalSpace X] (α : Ordinal.{u}) :
    IsClosed (cbDeriv X α) := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [cbDeriv_zero]; exact isClosed_univ
  | add_one α ih => rw [cbDeriv_succ]; exact isClosed_cbDerivSet ih
  | limit α hα ih => rw [cbDeriv_limit X hα]; exact isClosed_iInter fun β ↦ ih β.1 β.2

lemma cbDeriv_antitone (X : Type u) [TopologicalSpace X] : Antitone (cbDeriv X) := by
  intro β α hβα; induction α using Ordinal.limitRecOn with
  | zero => obtain rfl : β = 0 := le_zero_iff.mp hβα; exact Subset.rfl
  | add_one α ih =>
    rcases eq_or_lt_of_le hβα with rfl | hlt
    exacts [Subset.rfl,
      by rw [cbDeriv_succ]; exact (cbDerivSet_subset _).trans (ih (Order.le_of_lt_succ hlt))]
  | limit α hα _ =>
    rcases eq_or_lt_of_le hβα with rfl | hlt
    · exact Subset.rfl
    · rw [cbDeriv_limit X hα]
      exact Set.iInter_subset (fun γ : {γ : Ordinal // γ < α} ↦ cbDeriv X γ.1) ⟨β, hlt⟩

lemma exists_cbDeriv_eq_empty {X : Type u} [TopologicalSpace X] (hX : IsScatteredSpace X) :
    ∃ α : Ordinal.{u}, cbDeriv X α = ∅ := by
  let θ : Ordinal.{u} := (Order.succ (Cardinal.mk X)).ord
  by_contra hall; push Not at hall
  have hne_lt : ∀ α < θ, (cbDeriv X α \ cbDeriv X (α + 1)).Nonempty := fun α _ ↦ by
    obtain ⟨y, hy⟩ := hall α; obtain ⟨x, hx, U, hU_open, hU_inter⟩ := hX (cbDeriv X α) ⟨y, hy⟩
    exact ⟨x, hx, fun hxDer ↦ by rw [cbDeriv_succ] at hxDer; exact hxDer.2 U hU_open hU_inter⟩
  let f : θ.ToType → X := fun i ↦ (hne_lt i.toOrd.1 i.toOrd.2).some
  have hf_inj : Function.Injective f := fun i j heq ↦ by
    rcases lt_trichotomy i.toOrd.1 j.toOrd.1 with hlt | heq' | hgt
    · have h1 : f j ∈ cbDeriv X j.toOrd.1 := (hne_lt j.toOrd.1 j.toOrd.2).some_mem.1
      rw [← heq] at h1; exact absurd (cbDeriv_antitone X (Order.succ_le_iff.mpr hlt) h1)
        (hne_lt i.toOrd.1 i.toOrd.2).some_mem.2
    · exact Ordinal.ToType.mk.symm.injective (Subtype.ext heq')
    · have h1 : f i ∈ cbDeriv X i.toOrd.1 := (hne_lt i.toOrd.1 i.toOrd.2).some_mem.1
      rw [heq] at h1; exact absurd (cbDeriv_antitone X (Order.succ_le_iff.mpr hgt) h1)
        (hne_lt j.toOrd.1 j.toOrd.2).some_mem.2
  have hcard_le := Cardinal.mk_le_of_injective hf_inj
  rw [Cardinal.mk_toType, Cardinal.card_ord] at hcard_le
  exact (Order.lt_succ (Cardinal.mk X)).not_ge hcard_le

/-- The Cantor--Bendixson rank of a point `x : X`. -/
noncomputable def cbRank (X : Type u) [TopologicalSpace X] (x : X) : Ordinal.{u} :=
  sInf {α : Ordinal.{u} | x ∉ cbDeriv X (α + 1)}

lemma mem_cbDeriv_cbRank {X : Type u} [TopologicalSpace X] (hX : IsScatteredSpace X) (x : X) :
    x ∈ cbDeriv X (cbRank X x) ∧ x ∉ cbDeriv X (cbRank X x + 1) := by
  obtain ⟨θ, hθ⟩ := exists_cbDeriv_eq_empty hX
  have hne : {α : Ordinal.{u} | x ∉ cbDeriv X (α + 1)}.Nonempty :=
    ⟨θ, fun hx ↦ by have h1 := cbDeriv_antitone X (Order.le_succ θ) hx; rw [hθ] at h1; exact h1⟩
  refine ⟨?_, csInf_mem hne⟩
  by_contra hxnot; induction hα : cbRank X x using Ordinal.limitRecOn with
  | zero => rw [hα, cbDeriv_zero] at hxnot; exact hxnot (Set.mem_univ x)
  | add_one β _ =>
    have hxβ : x ∉ cbDeriv X (β + 1) := by rw [← hα]; exact hxnot
    have hle : cbRank X x ≤ β := csInf_le' hxβ
    rw [hα] at hle; exact not_le_of_gt (Order.lt_succ β) hle
  | limit l hl _ =>
    rw [hα, cbDeriv_limit X hl, Set.mem_iInter] at hxnot; push Not at hxnot
    obtain ⟨⟨β, hβ⟩, hxβ⟩ := hxnot; dsimp only at hxβ
    have hle : cbRank X x ≤ β + 1 := csInf_le'
      (show β + 1 ∈ {α : Ordinal.{u} | x ∉ cbDeriv X (α + 1)} from fun h ↦
        hxβ (cbDeriv_antitone X ((Order.le_succ β).trans (Order.le_succ (β + 1))) h))
    rw [hα] at hle; exact not_le_of_gt (hl.succ_lt hβ) hle

lemma exists_isOpen_cbDeriv_cbRank {X : Type u} [TopologicalSpace X] (hX : IsScatteredSpace X)
    (x : X) : ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W, y ∈ cbDeriv X (cbRank X x) → y = x := by
  obtain ⟨hx_mem, hx_not⟩ := mem_cbDeriv_cbRank hX x; rw [cbDeriv_succ] at hx_not
  obtain ⟨W, hW_open, hW_eq⟩ : ∃ W : Set X, IsOpen W ∧ W ∩ cbDeriv X (cbRank X x) = {x} := by
    by_contra hall; push Not at hall; exact hx_not ⟨hx_mem, hall⟩
  refine ⟨W, hW_open, (hW_eq.symm ▸ Set.mem_singleton x).1, fun y hyW hyDer ↦ ?_⟩
  have hy : y ∈ W ∩ cbDeriv X (cbRank X x) := ⟨hyW, hyDer⟩
  rwa [hW_eq, Set.mem_singleton_iff] at hy

/-- Every scattered topological space is strongly $\sigma$-scattered. -/
theorem IsScatteredSpace.isStronglySigmaScattered {X : Type*} [TopologicalSpace X]
    (hX : IsScatteredSpace X) : IsStronglySigmaScattered X :=
  ⟨fun _ ↦ Set.univ, fun _ ↦ ⟨isClosed_univ, (Homeomorph.Set.univ X).isScatteredSpace_iff.mpr hX⟩,
    Set.iUnion_const Set.univ⟩

/-- Every $\Delta$-space is a $\Delta_1$-space. -/
theorem IsDeltaSpace.isDelta1Space {X : Type*} [TopologicalSpace X] (hX : IsDeltaSpace X) :
    IsDelta1Space X := fun A _ hdisj ↦ hX A hdisj

/-- Every $\Delta_1$-space has property $(\kappa)$. -/
theorem IsDelta1Space.hasPropertyKappa {X : Type*} [TopologicalSpace X] (hX : IsDelta1Space X) :
    HasPropertyKappa X := fun K hdisj ↦
  let ⟨U, hU⟩ := hX (fun n ↦ (K n : Set X)) (fun n ↦ (K n).finite_toSet.countable) hdisj
  ⟨id, U, strictMono_id, hU⟩

/-- Every countable $\Delta_1$-space is a $\Delta$-space. -/
theorem IsDeltaSpace.of_countable {X : Type*} [TopologicalSpace X] [Countable X]
    (hX : IsDelta1Space X) : IsDeltaSpace X := fun A hdisj ↦ hX A (fun n ↦ (A n).to_countable) hdisj

private lemma lift_subtype_open_expansion {X : Type*} [TopologicalSpace X] (F : Set X)
    (A : ℕ → Set X) (V : ℕ → Set F) (hV_open : ∀ n, IsOpen (V n))
    (hV_sub : ∀ n, Subtype.val ⁻¹' (A n) ⊆ V n) (hV_pf : PointFinite V) :
    ∃ W : ℕ → Set X, (∀ n, IsOpen (W n) ∧ A n ∩ F ⊆ W n) ∧ (∀ y ∈ F, {n : ℕ | y ∈ W n}.Finite) := by
  choose W hW_open hW_eq using fun n ↦ isOpen_induced_iff.mp (hV_open n)
  refine ⟨W, fun n ↦ ⟨hW_open n, fun x ⟨hxA, hxF⟩ ↦ ?_⟩, fun y hyF ↦
    (hV_pf ⟨y, hyF⟩).subset fun n (hn : y ∈ W n) ↦ ?_⟩
  · have hmem : (⟨x, hxF⟩ : F) ∈ V n := hV_sub n hxA; rwa [← hW_eq n] at hmem
  · change (⟨y, hyF⟩ : F) ∈ V n; rw [← hW_eq n]; exact hn

private lemma pointFinite_open_expansion_of_countable_isClosed_cover
    {X : Type*} [TopologicalSpace X] (F : ℕ → Set X) (hF_closed : ∀ m, IsClosed (F m))
    (hF_cov : (⋃ m, F m) = Set.univ) (A : ℕ → Set X)
    (hSub : ∀ m : ℕ, ∃ W : ℕ → Set X,
      (∀ n, IsOpen (W n) ∧ A n ∩ F m ⊆ W n) ∧ (∀ y ∈ F m, {n : ℕ | y ∈ W n}.Finite)) :
    ∃ U : ℕ → Set X, (∀ n, IsOpen (U n) ∧ A n ⊆ U n) ∧ PointFinite U := by
  classical
  choose W hW_exp hW_pf using hSub
  let O : ℕ → X → Set X := fun n x ↦
    ⋂ j ∈ Finset.range (n + 1), if x ∈ F j then W j n else (F j)ᶜ
  have hO_open : ∀ n x, IsOpen (O n x) := fun n x ↦ isOpen_biInter_finset fun j _ ↦ by
    split_ifs; exacts [(hW_exp j n).1, (hF_closed j).isOpen_compl]
  have hxO : ∀ n, ∀ x ∈ A n, x ∈ O n x := fun n x hxA ↦ Set.mem_iInter₂.mpr fun j _ ↦ by
    split_ifs with hxF; exacts [(hW_exp j n).2 ⟨hxA, hxF⟩, hxF]
  refine ⟨fun n ↦ ⋃ x ∈ A n, O n x, fun n ↦ ⟨isOpen_biUnion fun x _ ↦ hO_open n x,
    fun x hxA ↦ Set.mem_biUnion hxA (hxO n x hxA)⟩, fun y ↦ ?_⟩
  obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp (hF_cov ▸ Set.mem_univ y)
  refine ((Finset.finite_toSet (Finset.range m₀)).union (hW_pf m₀ y hm₀)).subset fun n hn ↦ ?_
  by_cases hlt : n < m₀
  · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt))
  · refine Or.inr ?_; obtain ⟨x, _, hyO⟩ := Set.mem_iUnion₂.mp hn
    have hyj := Set.mem_iInter₂.mp hyO m₀ (Finset.mem_range.mpr (by omega))
    split_ifs at hyj; exacts [hyj, absurd hm₀ hyj]

/-- If $X$ is covered by countably many closed $\Delta$-subspaces, then $X$ is a $\Delta$-space. -/
theorem IsDeltaSpace.of_countable_isClosed_cover {X : Type*} [TopologicalSpace X]
    (F : ℕ → Set X) (hF_closed : ∀ m, IsClosed (F m)) (hF_cov : (⋃ m, F m) = Set.univ)
    (hF_delta : ∀ m, IsDeltaSpace (F m)) : IsDeltaSpace X := by
  intro A hA_disj
  refine pointFinite_open_expansion_of_countable_isClosed_cover F hF_closed hF_cov A fun m ↦ ?_
  obtain ⟨V, hV_exp, hV_pf⟩ := hF_delta m (fun n ↦ Subtype.val ⁻¹' (A n))
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ Set.disjoint_left.mp (hA_disj hne) hx₁ hx₂
  exact lift_subtype_open_expansion (F m) A V (fun n ↦ (hV_exp n).1) (fun n ↦ (hV_exp n).2) hV_pf

/-- If $X$ is covered by countably many closed $\Delta_1$-subspaces, then $X$ is a
$\Delta_1$-space. -/
theorem IsDelta1Space.of_countable_isClosed_cover {X : Type*} [TopologicalSpace X]
    (F : ℕ → Set X) (hF_closed : ∀ m, IsClosed (F m)) (hF_cov : (⋃ m, F m) = Set.univ)
    (hF_delta1 : ∀ m, IsDelta1Space (F m)) : IsDelta1Space X := by
  intro A hA_cnt hA_disj
  refine pointFinite_open_expansion_of_countable_isClosed_cover F hF_closed hF_cov A fun m ↦ ?_
  obtain ⟨V, hV_exp, hV_pf⟩ := hF_delta1 m (fun n ↦ Subtype.val ⁻¹' (A n))
    (fun n ↦ (hA_cnt n).preimage Subtype.val_injective)
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ Set.disjoint_left.mp (hA_disj hne) hx₁ hx₂
  exact lift_subtype_open_expansion (F m) A V (fun n ↦ (hV_exp n).1) (fun n ↦ (hV_exp n).2) hV_pf

/-- Every regular scattered topological space is a $\Delta_1$-space. -/
theorem IsScatteredSpace.isDelta1Space {X : Type u} [TopologicalSpace X] [RegularSpace X]
    (hX : IsScatteredSpace X) : IsDelta1Space X := by
  classical
  intro A hA_cnt hA_disj; let C : Set X := ⋃ n, A n
  by_cases hC : C.Nonempty
  · obtain ⟨e, he⟩ := (Set.countable_iUnion hA_cnt).exists_surjective hC
    let z : ℕ → X := fun m ↦ (e m).1; let α : ℕ → Ordinal.{u} := fun m ↦ cbRank X (z m)
    have hW_ex : ∀ m : ℕ, ∃ V : Set X, IsOpen V ∧ z m ∈ V ∧
        ∀ y ∈ closure V, y ∈ cbDeriv X (α m) → y = z m := fun m ↦ by
      obtain ⟨W, hW_open, hzmW, hW_uniq⟩ := exists_isOpen_cbDeriv_cbRank hX (z m)
      obtain ⟨V, hV_open, hzmV, hVW⟩ :=
        (isCompact_singleton (x := z m)).exists_isOpen_closure_subset
          ((nhdsSet_singleton (x := z m)).symm ▸ hW_open.mem_nhds hzmW)
      exact ⟨V, hV_open, Set.singleton_subset_iff.mp hzmV,
        fun y hycl hyDer ↦ hW_uniq y (hVW hycl) hyDer⟩
    choose V hV_open hzmV hV_uniq using hW_ex
    let Vt : ℕ → Set X := fun m ↦
      V m \ ⋃ j ∈ (Finset.range m).filter (fun j ↦ α j ≤ α m ∧ z j ≠ z m), closure (V j)
    have hVt_open : ∀ m, IsOpen (Vt m) := fun m ↦
      (hV_open m).sdiff (isClosed_biUnion_finset fun _ _ ↦ isClosed_closure)
    have hzmVt : ∀ m, z m ∈ Vt m := fun m ↦ ⟨hzmV m, fun hmem ↦ by
      obtain ⟨j, hj, hcl⟩ := Set.mem_iUnion₂.mp hmem
      obtain ⟨_, hle, hne⟩ := Finset.mem_filter.mp hj
      exact hne.symm
        (hV_uniq j (z m) hcl (cbDeriv_antitone X hle (mem_cbDeriv_cbRank hX (z m)).1))⟩
    let k : ∀ x : X, x ∈ C → ℕ := fun x hx ↦ Nat.find (he ⟨x, hx⟩)
    have hzk : ∀ (x : X) (hx : x ∈ C), z (k x hx) = x := fun x hx ↦
      congrArg Subtype.val (Nat.find_spec (he ⟨x, hx⟩))
    refine ⟨fun n ↦ ⋃ (x : X) (hx : x ∈ A n), Vt (k x (Set.mem_iUnion.mpr ⟨n, hx⟩)),
      fun n ↦ ⟨isOpen_iUnion fun x ↦ isOpen_iUnion fun hx ↦ hVt_open _, fun x hx ↦
        Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, ?_⟩⟩⟩, fun y ↦ ?_⟩
    · have hmem := hzmVt (k x (Set.mem_iUnion.mpr ⟨n, hx⟩)); rwa [hzk] at hmem
    by_contra hinf
    let S_y : Set ℕ :=
      {n : ℕ | y ∈ ⋃ (x : X) (hx : x ∈ A n), Vt (k x (Set.mem_iUnion.mpr ⟨n, hx⟩))}
    choose x hxA hyVt using fun n (hn : n ∈ S_y) ↦ Set.mem_iUnion₂.mp hn
    let K : Set ℕ :=
      {m : ℕ | ∃ n, ∃ hn : n ∈ S_y, k (x n hn) (Set.mem_iUnion.mpr ⟨n, hxA n hn⟩) = m}
    have hinj : Set.InjOn
        (fun n : S_y ↦ k (x n.1 n.2) (Set.mem_iUnion.mpr ⟨n.1, hxA n.1 n.2⟩)) Set.univ := by
      intro ⟨n₁, hn₁⟩ _ ⟨n₂, hn₂⟩ _ heq; by_contra hne
      have hx12 : x n₁ hn₁ ≠ x n₂ hn₂ := fun h ↦
        Set.disjoint_left.mp (hA_disj (fun h ↦ hne (Subtype.ext h))) (hxA n₁ hn₁) (h ▸ hxA n₂ hn₂)
      exact hx12 ((hzk _ _).symm.trans ((congrArg z heq).trans (hzk _ _)))
    have : Infinite S_y := Set.infinite_coe_iff.mpr hinf
    have hK_inf : K.Infinite := by
      refine (Set.Infinite.image (s := Set.univ) hinj Set.infinite_univ).mono ?_
      rintro m ⟨⟨n, hn⟩, _, rfl⟩; exact ⟨n, hn, rfl⟩
    let φ : ℕ → ℕ := Nat.nth (· ∈ K); have hφ_strict : StrictMono φ := Nat.nth_strictMono hK_inf
    have hdesc : ∀ r : ℕ, α (φ (r + 1)) < α (φ r) := fun r ↦ by
      obtain ⟨n₁, hn₁, hm₁⟩ := Nat.nth_mem_of_infinite hK_inf r
      obtain ⟨n₂, hn₂, hm₂⟩ := Nat.nth_mem_of_infinite hK_inf (r + 1)
      have hm₁' : k (x n₁ hn₁) (Set.mem_iUnion.mpr ⟨n₁, hxA n₁ hn₁⟩) = φ r := hm₁
      have hm₂' : k (x n₂ hn₂) (Set.mem_iUnion.mpr ⟨n₂, hxA n₂ hn₂⟩) = φ (r + 1) := hm₂
      have hlt : φ r < φ (r + 1) := hφ_strict (Nat.lt_succ_self r)
      have hne_n : n₁ ≠ n₂ := fun h ↦ by subst h; exact hlt.ne (hm₁'.symm.trans hm₂')
      have hz_ne : z (φ r) ≠ z (φ (r + 1)) := by
        rw [← hm₁', ← hm₂', hzk, hzk]
        exact fun h ↦ Set.disjoint_left.mp (hA_disj hne_n) (hxA n₁ hn₁) (h ▸ hxA n₂ hn₂)
      by_contra hle
      have hy₁ : y ∈ Vt (φ r) := by rw [← hm₁']; exact hyVt n₁ hn₁
      have hy₂ : y ∈ Vt (φ (r + 1)) := by rw [← hm₂']; exact hyVt n₂ hn₂
      exact hy₂.2 (Set.mem_biUnion (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hlt, not_lt.mp hle, hz_ne⟩) (subset_closure hy₁.1))
    obtain ⟨r₀, hr₀⟩ :=
      WellFounded.min_mem Ordinal.lt_wf (Set.range (α ∘ φ)) (Set.range_nonempty _)
    exact WellFounded.not_lt_min Ordinal.lt_wf (Set.range (α ∘ φ)) ⟨r₀ + 1, rfl⟩ (hr₀ ▸ hdesc r₀)
  · rw [Set.not_nonempty_iff_eq_empty] at hC
    refine ⟨fun _ ↦ ∅, fun n ↦ ⟨isOpen_empty, fun x hx ↦ ?_⟩, fun _ ↦ by simp⟩
    have : x ∈ C := Set.mem_iUnion.mpr ⟨n, hx⟩; rw [hC] at this; exact this

/-- Every strongly $\sigma$-scattered regular space is a $\Delta_1$-space. -/
theorem IsStronglySigmaScattered.isDelta1Space {X : Type*} [TopologicalSpace X] [RegularSpace X]
    (hX : IsStronglySigmaScattered X) : IsDelta1Space X :=
  let ⟨F, hF, hcov⟩ := hX
  IsDelta1Space.of_countable_isClosed_cover F (fun m ↦ (hF m).1) hcov fun m ↦ (hF m).2.isDelta1Space

/-- The rational line $\mathbb{Q}$ is strongly $\sigma$-scattered. -/
theorem IsStronglySigmaScattered.rat : IsStronglySigmaScattered ℚ := by
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  refine ⟨fun n ↦ {e n}, fun n ↦ ⟨isClosed_singleton, ?_⟩, ?_⟩
  · rw [isScatteredSpace_subtype_iff]; intro T hT ⟨x, hxT⟩
    exact ⟨x, hxT, Set.univ, isOpen_univ, Set.ext fun z ↦ by
      simp only [Set.univ_inter, Set.mem_singleton_iff]
      exact ⟨fun hzT ↦ (Set.mem_singleton_iff.mp (hT hzT)).trans
        (Set.mem_singleton_iff.mp (hT hxT)).symm, fun hzx ↦ hzx ▸ hxT⟩⟩
  · ext q; simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := he q; exact ⟨n, hn.symm⟩

/-- The rational line $\mathbb{Q}$ is a $\Delta$-space (and $\Delta_1$-space). -/
theorem isDeltaSpace_rat : IsDeltaSpace ℚ :=
  IsDeltaSpace.of_countable IsStronglySigmaScattered.rat.isDelta1Space

/-- The one-point compactification $\mathrm{OnePoint}\,\mathbb{N}$ is a $\Delta$-space. -/
theorem isDeltaSpace_onePoint_nat : IsDeltaSpace (OnePoint ℕ) :=
  have : Countable (OnePoint ℕ) :=
    (⟨OnePoint.rec none some, Option.rec OnePoint.infty OnePoint.some,
      fun x ↦ by induction x using OnePoint.rec <;> rfl,
      fun o ↦ by cases o <;> rfl⟩ : OnePoint ℕ ≃ Option ℕ).countable_iff.mpr inferInstance
  IsDeltaSpace.of_countable isScatteredSpace_onePoint_discrete.isDelta1Space

/-- The rational line $\mathbb{Q}$ is not scattered. -/
theorem not_isScatteredSpace_rat : ¬ IsScatteredSpace ℚ := by
  refine not_isScatteredSpace_of_perfect_nonempty fun q hopen ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen q (Set.mem_singleton q)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hmem : q + 1 / ((n : ℚ) + 1) ∈ Metric.ball q ε := by
    rw [Metric.mem_ball, Rat.dist_eq]
    have hsub : ((q + 1 / ((n : ℚ) + 1) : ℚ) : ℝ) - (q : ℝ) = 1 / ((n : ℝ) + 1) := by simp
    rw [hsub, abs_of_pos (by positivity)]; exact hn
  have heq := Set.mem_singleton_iff.mp (hball hmem)
  have hpos : (0 : ℚ) < 1 / ((n : ℚ) + 1) := by positivity
  linarith

/-- The real line $\mathbb{R}$ does not satisfy property $(\kappa)$. -/
theorem not_hasPropertyKappa_real : ¬ HasPropertyKappa ℝ := by
  intro hK
  let pt : ℕ → ℕ → ℝ := fun n m ↦ ((2 * m + 1 : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)
  let K : ℕ → Finset ℝ := fun n ↦ (Finset.range (2 ^ n)).image (pt n)
  have hK_mono : ∀ {n₁ n₂ : ℕ}, n₁ < n₂ → Disjoint (K n₁ : Set ℝ) (K n₂ : Set ℝ) :=
    fun {n₁ n₂} hlt ↦ by
      rw [Set.disjoint_left]; rintro x hx₁ hx₂
      simp only [K, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx₁ hx₂
      obtain ⟨m₁, _, rfl⟩ := hx₁; obtain ⟨m₂, _, heq⟩ := hx₂
      have hp₁ : (0 : ℝ) < ((2 ^ (n₁ + 1) : ℕ) : ℝ) := by positivity
      have hp₂ : (0 : ℝ) < ((2 ^ (n₂ + 1) : ℕ) : ℝ) := by positivity
      have hnat : (2 * m₂ + 1) * 2 ^ (n₁ + 1) = (2 * m₁ + 1) * 2 ^ (n₂ + 1) := by
        exact_mod_cast (div_eq_div_iff hp₂.ne' hp₁.ne').mp heq
      obtain ⟨d, hd⟩ : ∃ d : ℕ, n₂ + 1 = (n₁ + 1) + (d + 1) := ⟨n₂ - n₁ - 1, by omega⟩
      have hnat' : (2 * m₂ + 1) * 2 ^ (n₁ + 1) = ((2 * m₁ + 1) * 2 ^ (d + 1)) * 2 ^ (n₁ + 1) := by
        rw [mul_assoc, ← pow_add, Nat.add_comm (d + 1) (n₁ + 1), ← hd, hnat]
      have heven : Even ((2 * m₁ + 1) * 2 ^ (d + 1)) :=
        (even_two.pow_of_ne_zero (Nat.succ_ne_zero d)).mul_left _
      rw [← Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ (n₁ + 1)) hnat'] at heven
      exact (Nat.not_even_iff_odd.mpr ⟨m₂, rfl⟩) heven
  have hK_disj : Pairwise (Disjoint on fun n ↦ (K n : Set ℝ)) := fun n₁ n₂ hne ↦ by
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    exacts [hK_mono hlt, absurd rfl hne, (hK_mono hgt).symm]
  obtain ⟨φ, U, hφ_strict, hU_exp, hU_pf⟩ := hK K hK_disj
  let W : ℕ → Set ℝ := fun m ↦ (⋃ j ≥ m, U j) ∪ (Set.Icc (0 : ℝ) 1)ᶜ
  have hW_open : ∀ m, IsOpen (W m) := fun m ↦
    (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ (hU_exp j).1).union isClosed_Icc.isOpen_compl
  have hW_dense : ∀ m, Dense (W m) := fun m ↦ Metric.dense_iff.mpr fun x r hr ↦ by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
      let j : ℕ := max m N; let N2 : ℕ := 2 ^ (φ j)
      have hN2_pos : 0 < N2 := by positivity
      have hN2_real : (0 : ℝ) < (N2 : ℝ) := by exact_mod_cast hN2_pos
      have hinv_lt : (1 : ℝ) / (N2 : ℝ) < r := lt_of_le_of_lt (one_div_le_one_div_of_le
        (by positivity) (by exact_mod_cast (by
          have : φ j + 1 ≤ 2 ^ φ j := Nat.lt_pow_self (by omega)
          have : j ≤ φ j := hφ_strict.id_le j; omega : N + 1 ≤ N2))) hN
      let m₀ : ℕ := min (Nat.floor (x * (N2 : ℝ))) (N2 - 1)
      have hm₀_lt : m₀ < N2 := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.pred_lt hN2_pos.ne')
      refine ⟨pt (φ j) m₀, ?_, Or.inl (Set.mem_iUnion₂.mpr ⟨j, le_max_left m N, (hU_exp j).2
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m₀, Finset.mem_range.mpr hm₀_lt, rfl⟩))⟩)⟩
      have hm₀_upper : (m₀ : ℝ) ≤ x * (N2 : ℝ) := le_trans (by exact_mod_cast Nat.min_le_left _ _)
        (Nat.floor_le (mul_nonneg hx.1 hN2_real.le))
      have hm₀_lower : x * (N2 : ℝ) - 1 ≤ (m₀ : ℝ) := by
        dsimp only [m₀]; rcases le_total (Nat.floor (x * (N2 : ℝ))) (N2 - 1) with hle | hge
        · rw [min_eq_left hle]; linarith [Nat.lt_floor_add_one (x * (N2 : ℝ))]
        · have hge' : (N2 : ℝ) - 1 ≤ (Nat.floor (x * (N2 : ℝ)) : ℝ) := by
            rw [← Nat.cast_one, ← Nat.cast_sub hN2_pos]; exact_mod_cast hge
          have hmul_le : x * (N2 : ℝ) ≤ (N2 : ℝ) := mul_le_of_le_one_left hN2_real.le hx.2
          rw [min_eq_right hge, Nat.cast_sub hN2_pos, Nat.cast_one]; linarith
      have hpt_eq : pt (φ j) m₀ = ((m₀ : ℝ) + 1 / 2) / (N2 : ℝ) := by
        simp only [pt, N2, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; ring
      rw [Metric.mem_ball, Real.dist_eq, hpt_eq, abs_lt]
      have h1 : (x * (N2 : ℝ) - 1) / (N2 : ℝ) < ((m₀ : ℝ) + 1 / 2) / (N2 : ℝ) :=
        div_lt_div_of_pos_right (by linarith) hN2_real
      have h2 : ((m₀ : ℝ) + 1 / 2) / (N2 : ℝ) ≤ (x * (N2 : ℝ) + 1 / 2) / (N2 : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hN2_real.le
      have h3 : (x * (N2 : ℝ) - 1) / (N2 : ℝ) = x - 1 / (N2 : ℝ) := by field_simp
      have h4 : (x * (N2 : ℝ) + 1 / 2) / (N2 : ℝ) = x + (1 / 2) / (N2 : ℝ) := by field_simp
      have h5 : (1 / 2 : ℝ) / (N2 : ℝ) < 1 / (N2 : ℝ) :=
        div_lt_div_of_pos_right (by norm_num) hN2_real
      exact ⟨by linarith, by linarith⟩
    · exact ⟨x, Metric.mem_ball_self hr, Or.inr hx⟩
  obtain ⟨y, hy_ball, hy_inter⟩ := Metric.dense_iff.mp
    (dense_iInter_of_isOpen_nat hW_open hW_dense) (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num)
  have hy_icc : y ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy_ball; exact ⟨by linarith, by linarith⟩
  refine (Set.infinite_iff_exists_gt.mpr fun m ↦ ?_) (hU_pf y)
  rcases Set.mem_iInter.mp hy_inter (m + 1) with hym | hnot
  · obtain ⟨j, hj_ge, hyU⟩ := Set.mem_iUnion₂.mp hym; exact ⟨j, hyU, by omega⟩
  · exact absurd hy_icc hnot

theorem not_isDelta1Space_real : ¬ IsDelta1Space ℝ :=
  fun h ↦ not_hasPropertyKappa_real h.hasPropertyKappa

theorem not_isDeltaSpace_real : ¬ IsDeltaSpace ℝ :=
  fun h ↦ not_isDelta1Space_real h.isDelta1Space

theorem not_isStronglySigmaScattered_real : ¬ IsStronglySigmaScattered ℝ :=
  fun h ↦ not_isDelta1Space_real h.isDelta1Space

end CantorBendixsonAndImplications

/-! ### Part 3: Countable $\Delta$-System Lemma -/

section DeltaSystem

private noncomputable def greedyPrefix {α : Type*} (step : List α → α) : ℕ → List α
  | 0 => []
  | n + 1 => greedyPrefix step n ++ [step (greedyPrefix step n)]

private lemma greedyPrefix_mono {α : Type*} (step : List α → α) :
    ∀ {m n : ℕ}, m ≤ n → greedyPrefix step m ⊆ greedyPrefix step n := by
  intro m n hmn; induction n with
  | zero => obtain rfl : m = 0 := le_zero_iff.mp hmn; exact List.Subset.refl _
  | succ n ih =>
    rcases Nat.le_succ_iff.mp hmn with hle | rfl
    · exact List.Subset.trans (ih hle)
        (List.subset_append_left (greedyPrefix step n) [step (greedyPrefix step n)])
    · exact List.Subset.refl _

private lemma greedyPrefix_spec {α : Type*} (step : List α → α)
    (P : α → α → Prop) (hstep : ∀ l : List α, ∀ x ∈ l, P (step l) x) :
    ∀ {i j : ℕ}, i < j → P (step (greedyPrefix step j)) (step (greedyPrefix step i)) :=
  fun hij ↦ hstep _ _ (greedyPrefix_mono step hij (by simp [greedyPrefix]))

private lemma exists_deltaSystem_of_card_eq {X : Type*} [DecidableEq X] (m : ℕ) (F : ℕ → Finset X)
    (hF : ∀ n, (F n).card = m) :
    ∃ (φ : ℕ → ℕ) (R : Finset X), StrictMono φ ∧ ∀ i j, i ≠ j → F (φ i) ∩ F (φ j) = R := by
  induction m generalizing F with
  | zero =>
    exact ⟨id, ∅, strictMono_id, fun i j _ ↦ by
      simp only [id_eq]; rw [Finset.card_eq_zero.mp (hF i), Finset.empty_inter]⟩
  | succ m ih =>
    by_cases hex : ∃ x : X, {n : ℕ | x ∈ F n}.Infinite
    · obtain ⟨x, hx_inf⟩ := hex
      let ψ : ℕ → ℕ := Nat.nth (· ∈ {n : ℕ | x ∈ F n})
      have hψ_mem : ∀ k, x ∈ F (ψ k) := Nat.nth_mem_of_infinite hx_inf
      obtain ⟨η, R', hη_strict, hη_inter⟩ := ih (fun k ↦ (F (ψ k)).erase x)
        (fun k ↦ by rw [Finset.card_erase_of_mem (hψ_mem k), hF (ψ k), Nat.succ_sub_one])
      refine ⟨ψ ∘ η, insert x R', (Nat.nth_strictMono hx_inf).comp hη_strict, fun i j hij ↦ ?_⟩
      simp only [Function.comp_apply]; apply Finset.coe_injective
      simp only [Finset.coe_inter, Finset.coe_insert]
      rw [← Finset.insert_erase (hψ_mem (η i)), ← Finset.insert_erase (hψ_mem (η j))]
      simp only [Finset.coe_insert]
      rw [← Set.insert_inter_distrib, ← Finset.coe_inter, hη_inter i j hij]
    · push Not at hex
      have hstep_ex : ∀ l : List ℕ, ∃ n : ℕ,
          (∀ k ∈ l, k < n) ∧ Disjoint (F n) (l.toFinset.biUnion F) := fun l ↦ by
        let bad : Set ℕ :=
          (⋃ k ∈ l, {n : ℕ | n ≤ k}) ∪ ⋃ x ∈ l.toFinset.biUnion F, {n : ℕ | x ∈ F n}
        have hbad_fin : bad.Finite := (l.finite_toSet.biUnion fun k _ ↦ Set.finite_le_nat k).union
          ((l.toFinset.biUnion F).finite_toSet.biUnion fun x _ ↦ hex x)
        obtain ⟨n, hn⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
        simp only [bad, Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_iUnion,
          Set.mem_ofPred_eq, not_or, not_exists, not_le, true_and] at hn
        exact ⟨n, hn.1, Finset.disjoint_left.mpr fun x hxF hxB ↦ hn.2 x hxB hxF⟩
      let step : List ℕ → ℕ := fun l ↦ (hstep_ex l).choose
      let build : ℕ → ℕ := fun i ↦ step (greedyPrefix step i)
      have hbuild_strict : StrictMono build := strictMono_nat_of_lt_succ fun i ↦
        greedyPrefix_spec step (fun b a ↦ a < b) (fun l ↦ (hstep_ex l).choose_spec.1)
          (Nat.lt_succ_self i)
      have hbuild_disj : ∀ {i j : ℕ}, i < j → Disjoint (F (build i)) (F (build j)) := fun hij ↦
        greedyPrefix_spec step (fun b a ↦ Disjoint (F a) (F b)) (fun l a ha ↦
          ((hstep_ex l).choose_spec.2.mono_right
            (Finset.subset_biUnion_of_mem F (List.mem_toFinset.mpr ha))).symm) hij
      refine ⟨build, ∅, hbuild_strict, fun i j hij ↦ ?_⟩
      rcases lt_trichotomy i j with hlt | rfl | hgt
      exacts [Finset.disjoint_iff_inter_eq_empty.mp (hbuild_disj hlt), absurd rfl hij,
        Finset.disjoint_iff_inter_eq_empty.mp (hbuild_disj hgt).symm]

/-- **Countable $\Delta$-system lemma**: every cardinality-bounded sequence `F : ℕ → Finset X`
admits a strictly increasing subsequence `φ : ℕ → ℕ` and a finite root `R : Finset X` such that
`(F (φ i) : Set X) ∩ (F (φ j) : Set X) = (R : Set X)` for all `i ≠ j`. -/
theorem exists_deltaSystem_nat_finset {X : Type*} (F : ℕ → Finset X)
    (hF : ∃ m : ℕ, ∀ n, (F n).card ≤ m) :
    ∃ (φ : ℕ → ℕ) (R : Finset X),
      StrictMono φ ∧ ∀ i j, i ≠ j → (F (φ i) : Set X) ∩ (F (φ j) : Set X) = (R : Set X) := by
  classical
  obtain ⟨m, hm⟩ := hF
  have huniv : (Set.univ : Set ℕ) = ⋃ k : Fin (m + 1), {n : ℕ | (F n).card = k.1} := by
    ext n; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨⟨(F n).card, Nat.lt_succ_of_le (hm n)⟩, rfl⟩
  have hex : ∃ k : Fin (m + 1), {n : ℕ | (F n).card = k.1}.Infinite := by
    by_contra hall; push Not at hall
    exact Set.infinite_univ (huniv ▸ Set.finite_iUnion fun k ↦ hall k)
  obtain ⟨k, hk_inf⟩ := hex
  let ψ : ℕ → ℕ := Nat.nth (· ∈ {n : ℕ | (F n).card = k.1})
  obtain ⟨η, R, hη_strict, hη_inter⟩ :=
    exists_deltaSystem_of_card_eq k.1 (F ∘ ψ) (Nat.nth_mem_of_infinite hk_inf)
  exact ⟨ψ ∘ η, R, (Nat.nth_strictMono hk_inf).comp hη_strict, fun i j hij ↦ by
    simpa only [← Finset.coe_inter, Function.comp_apply] using
      congrArg ((↑) : Finset X → Set X) (hη_inter i j hij)⟩

end DeltaSystem

/-! ### Part 4: Large Subspace Characterization of $\Delta$-Spaces -/

section LargeSubspace

/-- A subset `E : Set (Y → ℝ)` is a **large subspace** of $\mathbb{R}^Y$ if every function
`g : Y → ℝ` lies in the product-topology closure of some pointwise-bounded subset `A ⊆ E`. -/
def IsLargeSubspace (Y : Type*) (E : Set (Y → ℝ)) : Prop :=
  ∀ g : Y → ℝ, ∃ A ⊆ E,
    (∀ y : Y, Bornology.IsBounded ((fun h : Y → ℝ ↦ h y) '' A)) ∧ g ∈ closure A

theorem isLargeSubspace_def (Y : Type*) (E : Set (Y → ℝ)) :
    IsLargeSubspace Y E = ∀ g : Y → ℝ, ∃ A ⊆ E,
      (∀ y : Y, Bornology.IsBounded ((fun h : Y → ℝ ↦ h y) '' A)) ∧ g ∈ closure A := rfl

@[simp, grind =] theorem isLargeSubspace_iff {Y : Type*} {E : Set (Y → ℝ)} :
    IsLargeSubspace Y E ↔ ∀ g : Y → ℝ, ∃ A ⊆ E,
      (∀ y : Y, Bornology.IsBounded ((fun h : Y → ℝ ↦ h y) '' A)) ∧ g ∈ closure A := Iff.rfl

private lemma continuous_finset_prod' {Y ι : Type*} [TopologicalSpace Y]
    (s : Finset ι) (f : ι → Y → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y ↦ ∏ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_nonneg_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨ih0, ih1⟩ := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha]
    exact ⟨mul_nonneg (h0 a (Finset.mem_insert_self a s)) ih0,
      (mul_le_mul_of_nonneg_right (h1 a (Finset.mem_insert_self a s)) ih0).trans
        (by simpa using ih1)⟩

private lemma exists_partition_sum_eq_one {Y : Type*} [TopologicalSpace Y] (r : ℕ)
    (ψ : Fin r → C(Y, ℝ)) (hψ0 : ∀ i y, 0 ≤ ψ i y) (hψ1 : ∀ i y, ψ i y ≤ 1) :
    ∃ φ : Fin r → C(Y, ℝ),
      (∀ i y, 0 ≤ φ i y) ∧ (∀ i y, φ i y ≤ ψ i y) ∧ (∀ y, ∑ i : Fin r, φ i y ≤ 1) ∧
      (∀ (i k : Fin r) (yk : Y), (∀ j : Fin r, j ≠ k → ψ j yk = 0) →
        ψ k yk = 1 → φ i yk = if i = k then 1 else 0) := by
  classical
  let φ : Fin r → C(Y, ℝ) := fun i ↦
    ⟨fun y ↦ ψ i y * ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ j < i), (1 - ψ j y),
      (ψ i).continuous.mul (continuous_finset_prod' _ (fun j y ↦ 1 - ψ j y) fun j _ ↦
        continuous_const.sub (ψ j).continuous)⟩
  have hprod : ∀ (s : Finset (Fin r)) (y : Y),
      0 ≤ ∏ j ∈ s, (1 - ψ j y) ∧ ∏ j ∈ s, (1 - ψ j y) ≤ 1 := fun s y ↦
    finset_prod_nonneg_le_one s (fun j ↦ 1 - ψ j y)
      (fun j _ ↦ sub_nonneg.mpr (hψ1 j y)) (fun j _ ↦ sub_le_self (1 : ℝ) (hψ0 j y))
  refine ⟨φ, fun i y ↦ mul_nonneg (hψ0 i y) (hprod _ y).1, fun i y ↦
    mul_le_of_le_one_right (hψ0 i y) (hprod _ y).2, fun y ↦ ?_, fun i k yk hzero hone ↦ ?_⟩
  · have hid : ∀ m : ℕ, ∀ p : Fin m → ℝ, (∀ j, 0 ≤ p j) → (∀ j, p j ≤ 1) →
        ∑ i : Fin m, p i * ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j < i), (1 - p j) =
          1 - ∏ i : Fin m, (1 - p i) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        intro p hp0 hp1; rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
        have hlast : Finset.univ.filter (fun j : Fin (m + 1) ↦ j < Fin.last m) =
            Finset.univ.image Fin.castSucc := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.isLt⟩
        rw [hlast, Finset.prod_image (fun a _ b _ h ↦ Fin.castSucc_inj.mp h)]
        have hsum_eq : ∑ i : Fin m, p i.castSucc *
            ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j < i.castSucc), (1 - p j) =
            ∑ i : Fin m, p i.castSucc *
              ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j < i), (1 - p j.castSucc) :=
          Finset.sum_congr rfl fun i _ ↦ congrArg (p i.castSucc * ·) (by
            have hcast : Finset.univ.filter (fun j : Fin (m + 1) ↦ j < i.castSucc) =
                (Finset.univ.filter (fun j : Fin m ↦ j < i)).image Fin.castSucc := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun hj ↦ ⟨⟨j.1, lt_trans hj i.isLt⟩, ⟨hj, Fin.ext rfl⟩⟩,
                fun ⟨a, ha, hja⟩ ↦ hja ▸ ha⟩
            rw [hcast, Finset.prod_image (fun a _ b _ h ↦ Fin.castSucc_inj.mp h)])
        rw [hsum_eq, ih (fun i ↦ p i.castSucc) (fun i ↦ hp0 _) (fun i ↦ hp1 _)]
        simp only [Fin.last]; ring
    exact (hid r (fun i ↦ ψ i y) (fun i ↦ hψ0 i y) (fun i ↦ hψ1 i y)).symm ▸
      sub_le_self 1 (hprod Finset.univ y).1
  · simp only [φ, ContinuousMap.coe_mk]
    rcases lt_trichotomy i k with hik | rfl | hki
    · split_ifs with h
      exacts [absurd h hik.ne, by rw [hzero i hik.ne, zero_mul]]
    · simp only [↓reduceIte, hone, one_mul]
      exact Finset.prod_eq_one fun j hj ↦ by
        rw [hzero j (Finset.mem_filter.mp hj).2.ne, sub_zero]
    · split_ifs with h
      exacts [absurd h hki.ne', by
        rw [Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki⟩)
          (by rw [hone, sub_self]), mul_zero]]

private lemma isLargeSubspace_of_isDeltaSpace_bounded {Y : Type*} [TopologicalSpace Y] [T35Space Y]
    (hY : IsDeltaSpace Y) :
    IsLargeSubspace Y (Set.range (fun f : boundedSubmodule Y ↦ (f : Y → ℝ))) := by
  classical
  intro g
  let A : ℕ → Set Y := fun n ↦ {y : Y | (n : ℝ) ≤ |g y| ∧ |g y| < (n : ℝ) + 1}
  have hA_mono : ∀ {m n : ℕ}, m < n → Disjoint (A m) (A n) := fun {m n} hlt ↦
    Set.disjoint_left.mpr fun y hm hn ↦ by
      have hmn : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hm.2, hn.1]
  have hA_disj : Pairwise (Disjoint on A) := fun m n hne ↦ by
    rcases lt_trichotomy m n with hlt | rfl | hgt
    exacts [hA_mono hlt, absurd rfl hne, (hA_mono hgt).symm]
  have hA_cov : ∀ y : Y, ∃ n : ℕ, y ∈ A n := fun y ↦
    ⟨Nat.floor |g y|, Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
  obtain ⟨U, hU_exp, hU_pf⟩ := hY A hA_disj
  let idx : Y → ℕ := fun y ↦ (hA_cov y).choose
  have hidx_spec : ∀ y : Y, y ∈ A (idx y) := fun y ↦ (hA_cov y).choose_spec
  have hBump : ∀ (F : Finset Y) (y : Y), y ∈ F →
      ∃ ψ : C(Y, ℝ), ψ y = 1 ∧ (∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧
        (∀ z ∉ U (idx y), ψ z = 0) ∧ (∀ z ∈ F, z ≠ y → ψ z = 0) := fun F y hyF ↦ by
    let K : Set Y := (U (idx y))ᶜ ∪ ((F.erase y : Finset Y) : Set Y)
    have hK_closed : IsClosed K :=
      (hU_exp (idx y)).1.isClosed_compl.union (F.erase y).finite_toSet.isClosed
    have hyK : y ∉ K := by
      simp only [K, Set.mem_union, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_erase,
        not_or, not_not, not_and]
      exact ⟨(hU_exp (idx y)).2 (hidx_spec y), fun h ↦ absurd rfl h⟩
    obtain ⟨φ₀, hφ₀_cont, hφ₀y, hφ₀K⟩ :=
      CompletelyRegularSpace.completely_regular y K hK_closed hyK
    refine ⟨⟨fun z ↦ 1 - (φ₀ z : ℝ), continuous_const.sub (continuous_subtype_val.comp hφ₀_cont)⟩,
      by simp [hφ₀y], fun z ↦ ⟨sub_nonneg.mpr (φ₀ z).2.2, sub_le_self 1 (φ₀ z).2.1⟩,
      fun z hz ↦ by simp [hφ₀K (Or.inl hz)], fun z hzF hzy ↦
        by simp [hφ₀K (Or.inr (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzy, hzF⟩)))]⟩
  have hFinApprox : ∀ F : Finset Y, ∃ f : boundedSubmodule Y,
      (∀ y ∈ F, (f : Y → ℝ) y = g y) ∧
      (∀ z : Y, |(f : Y → ℝ) z| ≤ ∑ n ∈ (hU_pf z).toFinset, ((n : ℝ) + 1)) := fun F ↦ by
    let e : Fin F.card ≃ F := F.equivFin.symm
    have hψ_ex : ∀ i : Fin F.card, ∃ ψ : C(Y, ℝ), ψ (e i).1 = 1 ∧ (∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧
        (∀ z ∉ U (idx (e i).1), ψ z = 0) ∧
        (∀ j : Fin F.card, j ≠ i → ψ (e j).1 = 0) := fun i ↦ by
      obtain ⟨ψ, hψ_eq, hψ01, hψU, hψF⟩ := hBump F (e i).1 (e i).2
      exact ⟨ψ, hψ_eq, hψ01, hψU, fun j hji ↦
        hψF (e j).1 (e j).2 (fun h ↦ hji (e.injective (Subtype.ext h)))⟩
    choose ψ hψ_eq hψ01 hψU hψ_other using hψ_ex
    obtain ⟨φ, hφ0, hφ_le, hφ_sum, hφ_delta⟩ :=
      exists_partition_sum_eq_one F.card ψ (fun i z ↦ (hψ01 i z).1) (fun i z ↦ (hψ01 i z).2)
    let f₀ : PointwiseContinuousMap Y ℝ :=
      ofContinuousMap ⟨fun z ↦ ∑ i : Fin F.card, g (e i).1 * φ i z,
        continuous_finset_sum_eval Finset.univ (fun i z ↦ g (e i).1 * φ i z)
          fun i _ ↦ continuous_const.mul (φ i).continuous⟩
    have hf₀_bdd : f₀ ∈ boundedSubmodule Y := by
      rw [mem_boundedSubmodule_iff_exists_abs_le]
      refine ⟨∑ i : Fin F.card, |g (e i).1|, fun z ↦ ?_⟩
      calc |(f₀ : Y → ℝ) z| ≤ ∑ i : Fin F.card, |g (e i).1 * φ i z| :=
            Finset.abs_sum_le_sum_abs (fun i : Fin F.card ↦ g (e i).1 * φ i z) Finset.univ
        _ = ∑ i : Fin F.card, |g (e i).1| * φ i z :=
            Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hφ0 i z)]
        _ ≤ ∑ i : Fin F.card, |g (e i).1| * 1 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left ((hφ_le i z).trans (hψ01 i z).2) (abs_nonneg _)
        _ = ∑ i : Fin F.card, |g (e i).1| := by simp
    refine ⟨⟨f₀, hf₀_bdd⟩, fun y hyF ↦ ?_, fun z ↦ ?_⟩
    · let k : Fin F.card := e.symm ⟨y, hyF⟩
      have hek : (e k).1 = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hyF⟩)
      change ∑ i : Fin F.card, g (e i).1 * φ i y = g y; rw [← hek]
      simp only [fun i ↦ hφ_delta i k (e k).1 (fun j hjk ↦ hψ_other j k hjk.symm) (hψ_eq k),
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · let Bz : ℝ := ∑ n ∈ (hU_pf z).toFinset, ((n : ℝ) + 1)
      have hterm : ∀ i : Fin F.card, |g (e i).1| * φ i z ≤ Bz * φ i z := fun i ↦ by
        by_cases hzU : z ∈ U (idx (e i).1)
        · exact mul_le_mul_of_nonneg_right ((hidx_spec (e i).1).2.le.trans (Finset.single_le_sum
            (fun n _ ↦ add_nonneg (Nat.cast_nonneg n) zero_le_one)
            ((hU_pf z).mem_toFinset.mpr hzU))) (hφ0 i z)
        · have hφz0 : φ i z = 0 :=
            le_antisymm ((hφ_le i z).trans (le_of_eq (hψU i z hzU))) (hφ0 i z)
          rw [hφz0, mul_zero, mul_zero]
      calc |(f₀ : Y → ℝ) z| ≤ ∑ i : Fin F.card, |g (e i).1 * φ i z| :=
            Finset.abs_sum_le_sum_abs (fun i : Fin F.card ↦ g (e i).1 * φ i z) Finset.univ
        _ = ∑ i : Fin F.card, |g (e i).1| * φ i z :=
            Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hφ0 i z)]
        _ ≤ ∑ i : Fin F.card, Bz * φ i z := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = Bz * ∑ i : Fin F.card, φ i z := (Finset.mul_sum _ _ _).symm
        _ ≤ Bz * 1 := mul_le_mul_of_nonneg_left (hφ_sum z)
            (Finset.sum_nonneg fun n _ ↦ add_nonneg (Nat.cast_nonneg n) zero_le_one)
        _ = Bz := mul_one Bz
  choose f hf_eq hf_bound using hFinApprox
  refine ⟨Set.range fun F : Finset Y ↦ ((f F : boundedSubmodule Y) : Y → ℝ), ?_, fun z ↦ ?_, ?_⟩
  · rintro _ ⟨F, rfl⟩; exact ⟨f F, rfl⟩
  · rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    refine ⟨∑ n ∈ (hU_pf z).toFinset, ((n : ℝ) + 1), ?_⟩
    rintro _ ⟨_, ⟨F, rfl⟩, rfl⟩; simpa [Real.dist_eq] using hf_bound F z
  · rw [mem_closure_iff_nhds]; intro V hV; rw [nhds_pi, Filter.mem_pi'] at hV
    obtain ⟨F, t, ht, htV⟩ := hV
    exact ⟨((f F : boundedSubmodule Y) : Y → ℝ),
      htV fun y hyF ↦ by rw [hf_eq F y hyF]; exact mem_of_mem_nhds (ht y), Set.mem_range_self F⟩

private lemma isDeltaSpace_of_isLargeSubspace_continuous {Y : Type*} [TopologicalSpace Y]
    (hL : IsLargeSubspace Y (Set.range (fun f : PointwiseContinuousMap Y ℝ ↦ (f : Y → ℝ)))) :
    IsDeltaSpace Y := by
  classical
  intro A hA_disj
  let g : Y → ℝ := fun y ↦ if h : ∃ n : ℕ, y ∈ A n then (h.choose : ℝ) + 1 else 0
  have hg_mem : ∀ n, ∀ y ∈ A n, g y = (n : ℝ) + 1 := fun n y hyA ↦ by
    have hex : ∃ m : ℕ, y ∈ A m := ⟨n, hyA⟩
    dsimp only [g]; rw [dite_eq_left hex,
      by_contra fun hne ↦ Set.disjoint_left.mp (hA_disj hne) hex.choose_spec hyA]
  obtain ⟨ℱ, hℱ_sub, hℱ_bdd, hg_clos⟩ := hL g
  refine ⟨fun n ↦ ⋃ h ∈ ℱ, h ⁻¹' Set.Ioo ((n : ℝ) + 1 / 2) ((n : ℝ) + 3 / 2),
    fun n ↦ ⟨isOpen_biUnion fun h hh ↦
      let ⟨f, hf⟩ := hℱ_sub hh; hf ▸ isOpen_Ioo.preimage f.continuous, fun y hyA ↦ ?_⟩,
    fun y ↦ ?_⟩
  · have hgW : g ∈ {h : Y → ℝ | h y ∈ Set.Ioo ((n : ℝ) + 1 / 2) ((n : ℝ) + 3 / 2)} := by
      change g y ∈ Set.Ioo ((n : ℝ) + 1 / 2) ((n : ℝ) + 3 / 2)
      rw [hg_mem n y hyA]; exact ⟨by linarith, by linarith⟩
    obtain ⟨h, hhW, hhℱ⟩ :=
      mem_closure_iff.mp hg_clos _ (isOpen_Ioo.preimage (continuous_apply y)) hgW
    exact Set.mem_biUnion hhℱ hhW
  · obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp (hℱ_bdd y)
    obtain ⟨N, hN⟩ := exists_nat_gt M
    refine (Finset.finite_toSet (Finset.range N)).subset fun n hn ↦ ?_
    obtain ⟨h, hhℱ, hyh⟩ := Set.mem_iUnion₂.mp hn
    have hbound : |h y| ≤ M := by simpa [Real.dist_eq] using hM ⟨h, hhℱ, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr
      (by exact_mod_cast (by linarith [(abs_le.mp hbound).2, hyh.1] : (n : ℝ) < N)))

/-- For any choice `c : FunctionSpaceChoice` (i.e., $C_p(Y, \mathbb{R})$ or $C_p^*(Y)$) on a
Tychonoff space `Y`, the image of `functionSpaceSubmodule Y c` in $\mathbb{R}^Y$ is a large
subspace iff `Y` is a $\Delta$-space. -/
theorem isLargeSubspace_functionSpaceSubmodule_iff_isDeltaSpace
    (Y : Type*) [TopologicalSpace Y] [T35Space Y] (c : FunctionSpaceChoice) :
    IsLargeSubspace Y (Set.range (fun f : functionSpaceSubmodule Y c ↦ (f : Y → ℝ))) ↔
      IsDeltaSpace Y := by
  constructor
  · intro hL; refine isDeltaSpace_of_isLargeSubspace_continuous fun g ↦ ?_
    obtain ⟨A, hA_sub, hA_bdd, hg⟩ := hL g
    refine ⟨A, hA_sub.trans ?_, hA_bdd, hg⟩
    rintro _ ⟨f, rfl⟩; exact ⟨(f : PointwiseContinuousMap Y ℝ), rfl⟩
  · intro hY g; obtain ⟨A, hA_sub, hA_bdd, hg⟩ := isLargeSubspace_of_isDeltaSpace_bounded hY g
    refine ⟨A, hA_sub.trans ?_, hA_bdd, hg⟩; rintro _ ⟨f, rfl⟩; cases c
    exacts [⟨⟨(f : PointwiseContinuousMap Y ℝ), Submodule.mem_top⟩, rfl⟩,
      ⟨⟨(f : PointwiseContinuousMap Y ℝ), f.2⟩, rfl⟩]

/-- **Kąkol--Leiderman theorem**: for any Tychonoff space $Y$, $C_p(Y, \mathbb{R})$ is a large
subspace of $\mathbb{R}^Y$ if and only if $Y$ is a $\Delta$-space. -/
theorem isLargeSubspace_iff_isDeltaSpace (Y : Type*) [TopologicalSpace Y] [T35Space Y] :
    IsLargeSubspace Y (Set.range (fun f : PointwiseContinuousMap Y ℝ ↦ (f : Y → ℝ))) ↔
      IsDeltaSpace Y := by
  have h := isLargeSubspace_functionSpaceSubmodule_iff_isDeltaSpace Y .continuous
  rwa [show Set.range (fun f : functionSpaceSubmodule Y .continuous ↦ (f : Y → ℝ)) =
      Set.range (fun f : PointwiseContinuousMap Y ℝ ↦ (f : Y → ℝ)) by
    ext; simp [functionSpaceSubmodule_continuous]] at h

end LargeSubspace

/-! ### Part 5: Preservation Theorems for $C_p$-Type Operators -/

section Preservation

private def toTopCLM {X : Type*} [TopologicalSpace X]
    (ℓ : PointwiseContinuousMap X ℝ →L[ℝ] ℝ) : functionSpaceSubmodule X .continuous →L[ℝ] ℝ :=
  ⟨⟨⟨fun f ↦ ℓ f.1, fun f g ↦ ℓ.map_add f.1 g.1⟩, fun r f ↦ ℓ.map_smul r f.1⟩,
    ℓ.continuous.comp continuous_subtype_val⟩

private lemma exists_finset_representation_of_clm {X : Type*} [TopologicalSpace X] [T35Space X]
    (ℓ : PointwiseContinuousMap X ℝ →L[ℝ] ℝ) :
    ∃ S : Finset X, ∃ c : X → ℝ, (∀ x ∈ S, c x ≠ 0) ∧ (∀ x ∉ S, c x = 0) ∧
      (∀ f : PointwiseContinuousMap X ℝ, ℓ f = ∑ x ∈ S, c x * f x) ∧
      functionalSupport X (toTopCLM ℓ) = (S : Set X) :=
  let ⟨S, c, hne, hzero, hSum, hSupp⟩ :=
    exists_finset_linear_representation_functionSpaceSubmodule .continuous (toTopCLM ℓ)
  ⟨S, c, hne, hzero, fun f ↦ hSum ⟨f, Submodule.mem_top⟩, hSupp⟩

private lemma isOpen_support_inter_nonempty {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (l : Y → (PointwiseContinuousMap X ℝ →L[ℝ] ℝ))
    (hl_cont : ∀ f : PointwiseContinuousMap X ℝ, Continuous (fun y ↦ l y f))
    (S : Y → Finset X) (c : Y → X → ℝ) (hl_sum : ∀ y f, l y f = ∑ x ∈ S y, c y x * f x)
    (hl_supp : ∀ y, functionalSupport X (toTopCLM (l y)) = (S y : Set X))
    {W : Set X} (hW : IsOpen W) : IsOpen {y : Y | ((S y : Set X) ∩ W).Nonempty} := by
  rw [isOpen_iff_mem_nhds]; intro y₀ ⟨x₀, hx₀S, hx₀W⟩
  obtain ⟨⟨f, _⟩, hfW, hℓf⟩ :=
    (mem_functionalSupport_iff (toTopCLM (l y₀))).mp (hl_supp y₀ ▸ hx₀S) W hW hx₀W
  refine mem_of_superset ((isOpen_ne.preimage (hl_cont f)).mem_nhds hℓf) fun y (hy : l y f ≠ 0) ↦ ?_
  rw [hl_sum y f] at hy
  obtain ⟨x, hxS, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  exact ⟨x, hxS, by_contra fun hnot ↦ right_ne_zero_of_mul hterm (hfW x hnot)⟩

private lemma pointFinite_lift_support_expansion {X Y : Type*} (S : Y → Finset X) (W : ℕ → Set X)
    (hW_pf : PointFinite W) : PointFinite (fun j ↦ {y : Y | ((S y : Set X) ∩ W j).Nonempty}) :=
  fun y ↦ ((S y).finite_toSet.biUnion fun _ _ ↦ hW_pf _).subset
    fun _ ⟨_, hxS, hxW⟩ ↦ Set.mem_biUnion hxS hxW

private lemma finite_support_subset_finset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] (l : Y → (PointwiseContinuousMap X ℝ →L[ℝ] ℝ))
    (hl_bump : ∀ (y : Y) (V : Set Y), IsOpen V → y ∈ V →
      ∃ f : PointwiseContinuousMap X ℝ, l y f ≠ 0 ∧ ∀ z ∉ V, l z f = 0)
    (S : Y → Finset X) (c : Y → X → ℝ) (hc_zero : ∀ y, ∀ x ∉ S y, c y x = 0)
    (hl_sum : ∀ y f, l y f = ∑ x ∈ S y, c y x * f x) (R : Finset X) :
    {y : Y | S y ⊆ R}.Finite ∧ {y : Y | S y ⊆ R}.ncard ≤ R.card := by
  classical
  have hno_inj : ¬ ∃ y : Fin (R.card + 1) → Y, Function.Injective y ∧ ∀ r, S (y r) ⊆ R := by
    rintro ⟨y, hy_inj, hy_sub⟩
    obtain ⟨V, hV, hV_disj⟩ := (Set.finite_range y).t2_separation
    choose f hf_ne hf_zero using fun r : Fin (R.card + 1) ↦
      hl_bump (y r) (V (y r)) (hV (y r)).2 (hV (y r)).1
    have hdiag : ∀ r s : Fin (R.card + 1), r ≠ s → l (y s) (f r) = 0 := fun r s hrs ↦
      hf_zero r (y s) fun hmem ↦ Set.disjoint_left.mp
        (hV_disj (Set.mem_range_self r) (Set.mem_range_self s) (hy_inj.ne hrs)) hmem (hV (y s)).1
    let v : Fin (R.card + 1) → (R → ℝ) := fun r x ↦ c (y r) x.1
    have hv_indep : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]; intro a ha s
      have hzero : ∑ x : R, (∑ r : Fin (R.card + 1), a r * c (y r) x.1) * f s x.1 = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          have hax := congrFun ha x
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at hax
          rw [hax, zero_mul]
      have hswap : ∑ x : R, (∑ r : Fin (R.card + 1), a r * c (y r) x.1) * f s x.1 =
          ∑ r : Fin (R.card + 1), a r * l (y r) (f s) := by
        simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        change ∑ x ∈ R.attach, a r * (c (y r) x.1 * f s x.1) = a r * l (y r) (f s)
        rw [Finset.sum_attach R (fun x ↦ a r * (c (y r) x * f s x)), ← Finset.mul_sum,
          hl_sum (y r) (f s), ← Finset.sum_subset (hy_sub r)
            (fun x _ hxS ↦ by rw [hc_zero (y r) x hxS, zero_mul])]
      rw [hswap] at hzero
      have hsingle : ∑ r : Fin (R.card + 1), a r * l (y r) (f s) = a s * l (y s) (f s) :=
        Finset.sum_eq_single s (fun r _ hrs ↦ by rw [hdiag s r hrs.symm, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ s) h)
      rw [hsingle] at hzero; exact (mul_eq_zero.mp hzero).resolve_right (hf_ne s)
    have hcard := hv_indep.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hcard
    omega
  have hfin : {y : Y | S y ⊆ R}.Finite := by_contra fun hinf ↦
    let emb := (Set.infinite_coe_iff.mpr hinf).natEmbedding
    hno_inj ⟨fun r ↦ (emb r.1).1, fun r₁ r₂ h ↦ Fin.ext (emb.injective (Subtype.ext h)),
      fun r ↦ (emb r.1).2⟩
  refine ⟨hfin, by_contra fun hgt ↦ ?_⟩; rw [not_le] at hgt
  obtain ⟨e⟩ := Fintype.truncEquivFin hfin.toFinset
  have hle : R.card + 1 ≤ Fintype.card hfin.toFinset := by
    simpa [Set.ncard_eq_toFinset_card _ hfin] using hgt
  exact hno_inj ⟨fun r ↦ (e.symm ⟨r.1, lt_of_lt_of_le r.isLt hle⟩).1,
    fun r₁ r₂ h ↦ Fin.ext (Fin.mk.inj (e.symm.injective (Subtype.ext h))),
    fun r ↦ (hfin.mem_toFinset.mp (e.symm ⟨r.1, lt_of_lt_of_le r.isLt hle⟩).2)⟩

/-- **Preservation of $\Delta_1$-spaces under support-expanding maps**. -/
theorem isDelta1Space_of_supportExpansion {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T35Space X] [T35Space Y]
    (l : Y → (PointwiseContinuousMap X ℝ →L[ℝ] ℝ))
    (hl_cont : ∀ f : PointwiseContinuousMap X ℝ, Continuous (fun y ↦ l y f))
    (hl_bump : ∀ (y : Y) (V : Set Y), IsOpen V → y ∈ V →
      ∃ f : PointwiseContinuousMap X ℝ, l y f ≠ 0 ∧ ∀ z ∉ V, l z f = 0)
    (hX : IsDelta1Space X) : IsDelta1Space Y := by
  classical
  choose S c hc_ne hc_zero hl_sum hl_supp using fun y : Y ↦
    exists_finset_representation_of_clm (l y)
  have hHall : ∀ F : Finset Y, F.card ≤ (F.biUnion S).card := fun F ↦ by
    obtain ⟨hfin, hncard⟩ := finite_support_subset_finset l hl_bump S c hc_zero hl_sum (F.biUnion S)
    have hle := Set.ncard_le_ncard
      (fun y (hy : y ∈ (F : Set Y)) ↦ Finset.subset_biUnion_of_mem S hy) hfin
    rw [Set.ncard_coe_finset] at hle; exact hle.trans hncard
  obtain ⟨g, hg_inj, hg_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective S).mp hHall
  intro A hA_cnt hA_disj
  have hB_disj : Pairwise (Disjoint on fun n ↦ g '' A n) := fun _ _ hne ↦ by
    change Disjoint (g '' A _) (g '' A _); rw [Set.disjoint_left]
    rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
    exact Set.disjoint_left.mp (hA_disj hne) hy₁ (hg_inj heq ▸ hy₂)
  obtain ⟨W, hW_exp, hW_pf⟩ := hX (fun n ↦ g '' A n) (fun n ↦ (hA_cnt n).image g) hB_disj
  exact ⟨fun n ↦ {y : Y | ((S y : Set X) ∩ W n).Nonempty}, fun n ↦
    ⟨isOpen_support_inter_nonempty l hl_cont S c hl_sum hl_supp (hW_exp n).1,
      fun y hyA ↦ ⟨g y, hg_mem y, (hW_exp n).2 ⟨y, hyA, rfl⟩⟩⟩,
    pointFinite_lift_support_expansion S W hW_pf⟩

private lemma exists_pairwise_disjoint_witness_of_finite_support
    {X Y : Type*} (K : ℕ → Finset Y) (hK_disj : Pairwise (Disjoint on fun n ↦ (K n : Set Y)))
    (S : Y → Finset X) (hFin : ∀ R : Finset X, {y : Y | S y ⊆ R}.Finite) :
    ∃ (φ : ℕ → ℕ) (G : ℕ → Finset X),
      StrictMono φ ∧ Pairwise (Disjoint on fun j ↦ (G j : Set X)) ∧
        ∀ j, ∀ y ∈ K (φ j), ((S y : Set X) ∩ (G j : Set X)).Nonempty := by
  classical
  have hstep_ex : ∀ l : List (Σ _ : ℕ, Finset X), ∃ p : Σ _ : ℕ, Finset X,
      (∀ q ∈ l, q.1 < p.1) ∧ (∀ q ∈ l, Disjoint (p.2 : Set X) (q.2 : Set X)) ∧
      (∀ y ∈ K p.1, ((S y : Set X) ∩ (p.2 : Set X)).Nonempty) := fun l ↦ by
    let R : Finset X := l.toFinset.biUnion Sigma.snd
    let badY : Set Y := {y : Y | S y ⊆ R}
    let S_bad : Set Y := {y ∈ badY | ∃ n : ℕ, y ∈ (K n : Set Y)}
    have hbadN_fin : {n : ℕ | ((K n : Set Y) ∩ badY).Nonempty}.Finite := by
      have : Finite S_bad := Set.finite_coe_iff.mpr ((hFin R).subset fun _ h ↦ h.1)
      let f : S_bad → ℕ := fun y ↦ y.2.2.choose
      refine (Set.finite_range f).subset ?_; rintro n ⟨y, hyK, hybad⟩
      have hex : ∃ m : ℕ, y ∈ (K m : Set Y) := ⟨n, hyK⟩
      exact ⟨⟨y, hybad, hex⟩,
        by_contra fun hne ↦ Set.disjoint_left.mp (hK_disj hne) hex.choose_spec hyK⟩
    obtain ⟨n, hn⟩ := (Set.infinite_univ.sdiff
      ((l.finite_toSet.biUnion fun q _ ↦ Set.finite_le_nat q.1).union hbadN_fin)).nonempty
    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_iUnion,
      Set.mem_ofPred_eq, not_or, not_exists, not_le, Set.not_nonempty_iff_eq_empty, true_and] at hn
    refine ⟨⟨n, (K n).biUnion S \ R⟩, hn.1, fun q hq ↦ ?_, fun y hyK ↦ ?_⟩
    · change Disjoint (((K n).biUnion S \ R : Finset X) : Set X) (q.2 : Set X)
      rw [Set.disjoint_left]; intro x hxp hxq
      exact (Finset.mem_sdiff.mp hxp).2 (Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq, hxq⟩)
    · have hyR : ¬ (S y ⊆ R) := fun hsub ↦ by
        have hmem : y ∈ (K n : Set Y) ∩ badY := ⟨hyK, hsub⟩; rw [hn.2] at hmem; exact hmem
      obtain ⟨x, hxS, hxR⟩ := Finset.not_subset.mp hyR
      exact ⟨x, hxS, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨y, hyK, hxS⟩, hxR⟩⟩
  let step : List (Σ _ : ℕ, Finset X) → Σ _ : ℕ, Finset X := fun l ↦ (hstep_ex l).choose
  let build : ℕ → Σ _ : ℕ, Finset X := fun j ↦ step (greedyPrefix step j)
  have hmono : ∀ {i j : ℕ}, i < j → Disjoint ((build i).2 : Set X) ((build j).2 : Set X) :=
    fun hij ↦ (greedyPrefix_spec step (fun b a ↦ Disjoint (b.2 : Set X) (a.2 : Set X))
      (fun l ↦ (hstep_ex l).choose_spec.2.1) hij).symm
  refine ⟨fun j ↦ (build j).1, fun j ↦ (build j).2,
    strictMono_nat_of_lt_succ fun j ↦
      greedyPrefix_spec step (fun b a ↦ a.1 < b.1) (fun l ↦ (hstep_ex l).choose_spec.1)
        (Nat.lt_succ_self j),
    fun i j hij ↦ ?_, fun j ↦ (hstep_ex _).choose_spec.2.2⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  exacts [hmono hlt, absurd rfl hij, (hmono hgt).symm]

/-- **Preservation of property $(\kappa)$ under support-expanding maps**. -/
theorem hasPropertyKappa_of_supportExpansion {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T35Space X] [T35Space Y]
    (l : Y → (PointwiseContinuousMap X ℝ →L[ℝ] ℝ))
    (hl_cont : ∀ f : PointwiseContinuousMap X ℝ, Continuous (fun y ↦ l y f))
    (hl_bump : ∀ (y : Y) (V : Set Y), IsOpen V → y ∈ V →
      ∃ f : PointwiseContinuousMap X ℝ, l y f ≠ 0 ∧ ∀ z ∉ V, l z f = 0)
    (hX : HasPropertyKappa X) : HasPropertyKappa Y := by
  classical
  choose S c hc_ne hc_zero hl_sum hl_supp using fun y : Y ↦
    exists_finset_representation_of_clm (l y)
  have hFin : ∀ R : Finset X, {y : Y | S y ⊆ R}.Finite := fun R ↦
    (finite_support_subset_finset l hl_bump S c hc_zero hl_sum R).1
  intro K hK_disj; let F : ℕ → Finset X := fun n ↦ (K n).biUnion S
  have hReduce : ∃ (ψ : ℕ → ℕ) (G : ℕ → Finset X),
      StrictMono ψ ∧ Pairwise (Disjoint on fun r ↦ (G r : Set X)) ∧
        ∀ r, ∀ y ∈ K (ψ r), ((S y : Set X) ∩ (G r : Set X)).Nonempty := by
    by_cases hBdd : ∃ m : ℕ, ∀ n, (F n).card ≤ m
    · obtain ⟨φ₁, R, hφ₁_strict, hφ₁_inter⟩ := exists_deltaSystem_nat_finset F hBdd
      have hSmall_idx : {i : ℕ | ((K (φ₁ i) : Set Y) ∩ {y : Y | S y ⊆ R}).Nonempty}.Finite := by
        let S_small : Set Y := ⋃ i : ℕ, (K (φ₁ i) : Set Y) ∩ {y : Y | S y ⊆ R}
        have : Finite S_small := Set.finite_coe_iff.mpr
          ((hFin R).subset (Set.iUnion_subset fun _ ↦ Set.inter_subset_right))
        have hmem_ex : ∀ y : S_small, ∃ i : ℕ, y.1 ∈ (K (φ₁ i) : Set Y) := fun y ↦
          let ⟨i, hi, _⟩ := Set.mem_iUnion.mp y.2; ⟨i, hi⟩
        refine (Set.finite_range fun y : S_small ↦ (hmem_ex y).choose).subset ?_
        rintro i ⟨y, hyK, hyR⟩; have hyS : y ∈ S_small := Set.mem_iUnion.mpr ⟨i, hyK, hyR⟩
        exact ⟨⟨y, hyS⟩, by_contra fun hne ↦ Set.disjoint_left.mp
          (hK_disj (hφ₁_strict.injective.ne hne)) (hmem_ex ⟨y, hyS⟩).choose_spec hyK⟩
      obtain ⟨I₀, hI₀⟩ : ∃ I₀ : ℕ, ∀ i ≥ I₀, ∀ y ∈ K (φ₁ i), ¬ (S y ⊆ R) := by
        by_cases hne : {i : ℕ | ((K (φ₁ i) : Set Y) ∩ {y : Y | S y ⊆ R}).Nonempty}.Nonempty
        · obtain ⟨M, hM⟩ := hSmall_idx.bddAbove
          exact ⟨M + 1, fun i hi y hyK hyR ↦ by have := hM ⟨y, hyK, hyR⟩; omega⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          refine ⟨0, fun i _ y hyK hyR ↦ ?_⟩
          have hmem : i ∈ {j : ℕ | ((K (φ₁ j) : Set Y) ∩ {z : Y | S z ⊆ R}).Nonempty} :=
            ⟨y, hyK, hyR⟩
          rw [hne] at hmem; exact hmem
      refine ⟨fun r ↦ φ₁ (r + I₀), fun r ↦ F (φ₁ (r + I₀)) \ R,
        fun a b hab ↦ hφ₁_strict (Nat.add_lt_add_right hab I₀), fun r₁ r₂ hr ↦ ?_,
        fun r y hyK ↦ ?_⟩
      · change Disjoint ((F (φ₁ (r₁ + I₀)) \ R : Finset X) : Set X)
          ((F (φ₁ (r₂ + I₀)) \ R : Finset X) : Set X)
        rw [Set.disjoint_left]; intro x hx₁ hx₂
        simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe] at hx₁ hx₂
        have hinter : x ∈ (F (φ₁ (r₁ + I₀)) : Set X) ∩ (F (φ₁ (r₂ + I₀)) : Set X) :=
          ⟨hx₁.1, hx₂.1⟩
        rw [hφ₁_inter (r₁ + I₀) (r₂ + I₀) (by omega)] at hinter; exact hx₁.2 hinter
      · obtain ⟨x, hxS, hxR⟩ :=
          Finset.not_subset.mp (hI₀ (r + I₀) (Nat.le_add_left I₀ r) y hyK)
        exact ⟨x, hxS, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨y, hyK, hxS⟩, hxR⟩⟩
    · exact exists_pairwise_disjoint_witness_of_finite_support K hK_disj S hFin
  obtain ⟨ψ, G, hψ_strict, hG_disj, hG_mem⟩ := hReduce
  obtain ⟨φ₂, W, hφ₂_strict, hW_exp, hW_pf⟩ := hX G hG_disj
  exact ⟨ψ ∘ φ₂, fun j ↦ {y : Y | ((S y : Set X) ∩ W j).Nonempty},
    hψ_strict.comp hφ₂_strict, fun j ↦
      ⟨isOpen_support_inter_nonempty l hl_cont S c hl_sum hl_supp (hW_exp j).1,
        fun y hyK ↦ let ⟨x, hxS, hxG⟩ := hG_mem (φ₂ j) y hyK; ⟨x, hxS, (hW_exp j).2 hxG⟩⟩,
    pointFinite_lift_support_expansion S W hW_pf⟩

private lemma isScatteredSpace_union_of_isClosed {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hB_closed : IsClosed B)
    (hA : IsScatteredSpace A) (hB : IsScatteredSpace B) :
    IsScatteredSpace (A ∪ B : Set X) := by
  rw [isScatteredSpace_subtype_iff] at hA hB ⊢; intro T hTAB hTne
  by_cases hTB : T ⊆ B
  · exact hB T hTB hTne
  · obtain ⟨x₀, hx₀T, hx₀B⟩ := Set.not_subset.mp hTB
    obtain ⟨x, ⟨hxT, hxB⟩, U, hU_open, hU_eq⟩ :=
      hA (T \ B) (fun z ⟨hzT, hzB⟩ ↦ (hTAB hzT).resolve_right hzB) ⟨x₀, hx₀T, hx₀B⟩
    refine ⟨x, hxT, U ∩ Bᶜ, hU_open.inter hB_closed.isOpen_compl, Set.ext fun z ↦ ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨hzU, hzB⟩, hzT⟩ ↦ ?_, fun hzx ↦ ?_⟩
    · have hz : z ∈ U ∩ (T \ B) := ⟨hzU, hzT, hzB⟩; rwa [hU_eq, Set.mem_singleton_iff] at hz
    · rw [hzx]; have hx : x ∈ U ∩ (T \ B) := hU_eq.symm ▸ Set.mem_singleton _
      exact ⟨⟨hx.1, hx.2.2⟩, hx.2.1⟩

private lemma isClosed_and_isScatteredSpace_biUnion_range {X : Type*} [TopologicalSpace X]
    (F : ℕ → Set X) (hF : ∀ n, IsClosed (F n) ∧ IsScatteredSpace (F n)) (N : ℕ) :
    IsClosed (⋃ n ∈ Finset.range (N + 1), F n) ∧
      IsScatteredSpace (⋃ n ∈ Finset.range (N + 1), F n) := by
  induction N with
  | zero =>
    have h0 : (⋃ n ∈ Finset.range 1, F n) = F 0 := by simp
    rw [h0]; exact hF 0
  | succ N ih =>
    have heq : (⋃ n ∈ Finset.range (N + 2), F n) =
        (⋃ n ∈ Finset.range (N + 1), F n) ∪ F (N + 1) := by
      simp only [Finset.range_add_one, Finset.mem_insert, Set.iUnion_iUnion_eq_or_left,
        Set.union_comm]
    rw [heq]; exact ⟨ih.1.union (hF (N + 1)).1,
      isScatteredSpace_union_of_isClosed (hF (N + 1)).1 ih.2 (hF (N + 1)).2⟩

private lemma wellFounded_piLex_fin (m : ℕ) :
    WellFounded (Pi.Lex (· < ·) (fun {_ : Fin m} (a b : Ordinal.{u}) ↦ a < b)) := by
  induction m with
  | zero => exact ⟨fun x ↦ Acc.intro x fun y ⟨i, _⟩ ↦ Fin.elim0 i⟩
  | succ m ih =>
    let split : (Fin (m + 1) → Ordinal.{u}) → Ordinal.{u} × (Fin m → Ordinal.{u}) :=
      fun x ↦ (x 0, fun i ↦ x i.succ)
    refine (InvImage.wf split (WellFounded.prod_lex Ordinal.lt_wf ih)).mono fun x y hxy ↦ ?_
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, Fin.pi_lex_lt_cons_cons] at hxy
    change Prod.Lex (· < ·) (Pi.Lex (· < ·) (fun {_ : Fin m} (a b : Ordinal.{u}) ↦ a < b))
      (x 0, fun i ↦ x i.succ) (y 0, fun i ↦ y i.succ)
    rcases hxy with h0 | ⟨h0, htail⟩
    exacts [Prod.Lex.left _ _ h0, by rw [h0]; exact Prod.Lex.right _ htail]

/-- **Preservation of strong $\sigma$-scatteredness under support-expanding maps**. -/
theorem isStronglySigmaScattered_of_supportExpansion
    {X : Type u} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T35Space X] [T35Space Y]
    (l : Y → (PointwiseContinuousMap X ℝ →L[ℝ] ℝ))
    (hl_cont : ∀ f : PointwiseContinuousMap X ℝ, Continuous (fun y ↦ l y f))
    (hl_bump : ∀ (y : Y) (V : Set Y), IsOpen V → y ∈ V →
      ∃ f : PointwiseContinuousMap X ℝ, l y f ≠ 0 ∧ ∀ z ∉ V, l z f = 0)
    (hX : IsStronglySigmaScattered X) : IsStronglySigmaScattered Y := by
  classical
  obtain ⟨F, hF, hF_cov⟩ := hX
  choose S c hc_ne hc_zero hl_sum hl_supp using fun y : Y ↦
    exists_finset_representation_of_clm (l y)
  have hFin : ∀ R : Finset X, {y : Y | S y ⊆ R}.Finite := fun R ↦
    (finite_support_subset_finset l hl_bump S c hc_zero hl_sum R).1
  have hS_ne : ∀ y : Y, (S y).Nonempty := fun y ↦ by
    obtain ⟨f, hyne, _⟩ := hl_bump y Set.univ isOpen_univ (Set.mem_univ y)
    rw [hl_sum y f] at hyne; exact (Finset.exists_ne_zero_of_sum_ne_zero hyne).imp fun _ h ↦ h.1
  let FN : ℕ → Set X := fun N ↦ ⋃ n ∈ Finset.range (N + 1), F n
  have hFN_prop : ∀ N, IsClosed (FN N) ∧ IsScatteredSpace (FN N) :=
    isClosed_and_isScatteredSpace_biUnion_range F hF
  let Z : ℕ → ℕ → Set Y := fun N k ↦ {y : Y | (S y : Set X) ⊆ FN N ∧ (S y).card ≤ k}
  have hZ_closed : ∀ N k, IsClosed (Z N k) := fun N k ↦ by
    rw [← isOpen_compl_iff, show (Z N k)ᶜ =
        {y : Y | ((S y : Set X) ∩ (FN N)ᶜ).Nonempty} ∪ {y : Y | k + 1 ≤ (S y).card} from
      Set.ext fun y ↦ by
        simp only [Z, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, not_and, not_le]
        refine ⟨fun h ↦ if hsub : (S y : Set X) ⊆ FN N then Or.inr (h hsub) else
          let ⟨x, hxS, hxFN⟩ := Set.not_subset.mp hsub; Or.inl ⟨x, hxS, hxFN⟩, ?_⟩
        rintro (⟨x, hxS, hxFN⟩ | hlt) hsub; exacts [False.elim (hxFN (hsub hxS)), by omega]]
    refine (isOpen_support_inter_nonempty l hl_cont S c hl_sum hl_supp
      (hFN_prop N).1.isOpen_compl).union
      (isOpen_iff_mem_nhds.mpr fun y₀ (hcard : k + 1 ≤ (S y₀).card) ↦ ?_)
    let x : Fin (k + 1) → X := fun r ↦ ((S y₀).equivFin.symm ⟨r.1, lt_of_lt_of_le r.isLt hcard⟩).1
    have hx_inj : Function.Injective x := fun r₁ r₂ heq ↦
      Fin.ext (Fin.mk.inj ((S y₀).equivFin.symm.injective (Subtype.ext heq)))
    obtain ⟨V, hV, hV_disj⟩ := (Set.finite_range x).t2_separation
    have h𝒪_open : IsOpen (⋂ r : Fin (k + 1), {y : Y | ((S y : Set X) ∩ V (x r)).Nonempty}) :=
      isOpen_iInter_of_finite fun r ↦
        isOpen_support_inter_nonempty l hl_cont S c hl_sum hl_supp (hV (x r)).2
    refine mem_of_superset (h𝒪_open.mem_nhds (Set.mem_iInter.mpr fun r ↦
      ⟨x r, ((S y₀).equivFin.symm ⟨r.1, lt_of_lt_of_le r.isLt hcard⟩).2, (hV (x r)).1⟩))
      fun y hy ↦ ?_
    choose w hwS hwV using fun r : Fin (k + 1) ↦ Set.mem_iInter.mp hy r
    have hw_inj : Function.Injective w := fun r₁ r₂ heq ↦ by_contra fun hne ↦
      Set.disjoint_left.mp (hV_disj (Set.mem_range_self r₁) (Set.mem_range_self r₂)
        (hx_inj.ne hne)) (hwV r₁) (heq ▸ hwV r₂)
    simpa using (Fintype.card_le_of_injective (fun r ↦ (⟨w r, hwS r⟩ : S y))
      fun r₁ r₂ h ↦ hw_inj (Subtype.ext_iff.mp h)).trans_eq (Fintype.card_coe (S y))
  have hZ_scat : ∀ N k, IsScatteredSpace (Z N k) := fun N k ↦ by
    rw [isScatteredSpace_subtype_iff]; induction k with
    | zero =>
      intro T hT ⟨y₀, hy₀⟩; obtain ⟨x, hx⟩ := hS_ne y₀
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hT hy₀).2)] at hx
      exact absurd hx (Finset.notMem_empty x)
    | succ m ih =>
      intro T hT hTne; let T_exact : Set Y := {y ∈ T | (S y).card = m + 1}
      by_cases hTe : T_exact.Nonempty
      · have hTe_open : (Z N m)ᶜ ∩ T = T_exact := Set.ext fun y ↦ by
          simp only [Set.mem_inter_iff, Set.mem_compl_iff, Z, Set.mem_ofPred_eq, not_and,
            not_le, T_exact]
          exact ⟨fun ⟨hyZ, hyT⟩ ↦ ⟨hyT, by have := (hT hyT).2; have := hyZ (hT hyT).1; omega⟩,
            fun ⟨hyT, hcard⟩ ↦ ⟨fun _ ↦ by omega, hyT⟩⟩
        let ρ : FN N → Ordinal.{u} := cbRank (FN N)
        let rel := Pi.Lex (· < ·) (fun {_ : Fin (m + 1)} (a b : Ordinal.{u}) ↦ a < b)
        have hwf : WellFounded rel := wellFounded_piLex_fin (m + 1)
        let ℳ : Set (Fin (m + 1) → Ordinal.{u}) := {τ | ∃ y : Y, ∃ hy : y ∈ T_exact,
          ∃ e : Fin (m + 1) ≃ S y, ∀ r, τ r = ρ ⟨(e r).1, (hT hy.1).1 (e r).2⟩}
        obtain ⟨y₀_init, hy₀_init⟩ := hTe
        have hℳ_ne : ℳ.Nonempty := ⟨_, y₀_init, hy₀_init,
          (Equiv.cast (congrArg Fin hy₀_init.2.symm)).trans (S y₀_init).equivFin.symm, fun _ ↦ rfl⟩
        let τ₀ := hwf.min ℳ hℳ_ne; have hτ₀ : τ₀ = hwf.min ℳ hℳ_ne := rfl
        obtain ⟨y₀, hy₀Te, e₀, hτ₀_eq⟩ := hwf.min_mem ℳ hℳ_ne
        let x : Fin (m + 1) → X := fun r ↦ (e₀ r).1
        have hx_inj : Function.Injective x := fun r₁ r₂ h ↦ e₀.injective (Subtype.ext h)
        obtain ⟨V, hV, hV_disj⟩ := (Set.finite_range x).t2_separation
        have hW_ex : ∀ r : Fin (m + 1), ∃ W : Set X, IsOpen W ∧ x r ∈ W ∧ W ⊆ V (x r) ∧
            ∀ (x' : X) (hx'FN : x' ∈ FN N), x' ∈ W →
              x' = x r ∨ ρ ⟨x', hx'FN⟩ < ρ ⟨x r, (hT hy₀Te.1).1 (e₀ r).2⟩ := fun r ↦ by
          obtain ⟨W₀, hW₀_open, hxrW₀, hW₀_uniq⟩ :=
            exists_isOpen_cbDeriv_cbRank (hFN_prop N).2 ⟨x r, (hT hy₀Te.1).1 (e₀ r).2⟩
          obtain ⟨W₁, hW₁_open, rfl⟩ := isOpen_induced_iff.mp hW₀_open
          exact ⟨W₁ ∩ V (x r), hW₁_open.inter (hV (x r)).2, ⟨hxrW₀, (hV (x r)).1⟩,
            Set.inter_subset_right, fun x' hx'FN ⟨hx'W₁, _⟩ ↦ by_cases (fun heq ↦ Or.inl heq)
              fun heq ↦ Or.inr (by_contra fun hle ↦ heq (congrArg Subtype.val
                (hW₀_uniq ⟨x', hx'FN⟩ hx'W₁ (cbDeriv_antitone (FN N) (not_lt.mp hle)
                  (mem_cbDeriv_cbRank (hFN_prop N).2 ⟨x', hx'FN⟩).1))))⟩
        choose W hW_open hxW hWV hW_rank using hW_ex
        let 𝒪₁ : Set Y := ⋂ r : Fin (m + 1), {y : Y | ((S y : Set X) ∩ W r).Nonempty}
        have h𝒪₁_open : IsOpen 𝒪₁ := isOpen_iInter_of_finite fun r ↦
          isOpen_support_inter_nonempty l hl_cont S c hl_sum hl_supp (hW_open r)
        have hy₀𝒪₁ : y₀ ∈ 𝒪₁ := Set.mem_iInter.mpr fun r ↦ ⟨x r, (e₀ r).2, hxW r⟩
        have hSameSupp : ∀ z ∈ 𝒪₁ ∩ T_exact, S z = S y₀ := fun z ⟨hz𝒪₁, hzTe⟩ ↦ by
          choose w hwS hwW using fun r : Fin (m + 1) ↦ Set.mem_iInter.mp hz𝒪₁ r
          have hw_inj : Function.Injective w := fun r₁ r₂ heq ↦ by_contra fun hne ↦
            Set.disjoint_left.mp (hV_disj (Set.mem_range_self r₁) (Set.mem_range_self r₂)
              (hx_inj.ne hne)) (hWV r₁ (hwW r₁)) (heq ▸ hWV r₂ (hwW r₂))
          let ez : Fin (m + 1) ≃ S z := Equiv.ofBijective (fun r ↦ ⟨w r, hwS r⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun r₁ r₂ h ↦ hw_inj (Subtype.ext_iff.mp h), by simp [Fintype.card_coe, hzTe.2]⟩)
          let τz : Fin (m + 1) → Ordinal.{u} := fun r ↦ ρ ⟨(ez r).1, (hT hzTe.1).1 (ez r).2⟩
          have hle_all : ∀ r : Fin (m + 1), τz r ≤ τ₀ r := fun r ↦ by
            rw [hτ₀, hτ₀_eq r]
            rcases hW_rank r (w r) ((hT hzTe.1).1 (hwS r)) (hwW r) with heq | hlt
            exacts [by simp only [τz, ez, Equiv.ofBijective_apply, heq, x, le_rfl], hlt.le]
          have hτ_eq : τz = τ₀ := by
            by_contra hne
            have hex_ne : {r : Fin (m + 1) | τz r ≠ τ₀ r}.Nonempty := Function.ne_iff.mp hne
            let r₀ := WellFounded.min wellFounded_lt _ hex_ne
            exact hwf.not_lt_min ℳ ⟨z, hzTe, ez, fun _ ↦ rfl⟩ ⟨r₀, fun j hj ↦ by_contra fun hj_ne ↦
              WellFounded.not_lt_min wellFounded_lt {r | τz r ≠ τ₀ r} hj_ne hj,
              (hle_all r₀).lt_of_ne (WellFounded.min_mem wellFounded_lt _ hex_ne)⟩
          have hw_eq_x : ∀ r : Fin (m + 1), w r = x r := fun r ↦ by
            rcases hW_rank r (w r) ((hT hzTe.1).1 (hwS r)) (hwW r) with heq | hlt
            exacts [heq,
              by have h1 := congrFun hτ_eq r; rw [hτ₀, hτ₀_eq r] at h1; exact absurd h1 hlt.ne]
          ext u; refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
          · obtain ⟨r, hr⟩ := ez.surjective ⟨u, hu⟩
            have hu_eq : u = w r := Subtype.ext_iff.mp hr.symm
            rw [hu_eq, hw_eq_x r]; exact (e₀ r).2
          · obtain ⟨r, hr⟩ := e₀.surjective ⟨u, hu⟩
            have hu_eq : u = x r := Subtype.ext_iff.mp hr.symm
            rw [hu_eq, ← hw_eq_x r]; exact hwS r
        let B : Set Y := {z ∈ 𝒪₁ ∩ T_exact | S z = S y₀} \ {y₀}
        have hB_closed : IsClosed B :=
          ((hFin (S y₀)).subset fun z (hz : z ∈ B) ↦ hz.1.2.subset).isClosed
        refine ⟨y₀, hy₀Te.1, (𝒪₁ ∩ (Z N m)ᶜ) ∩ Bᶜ,
          (h𝒪₁_open.inter (hZ_closed N m).isOpen_compl).inter hB_closed.isOpen_compl,
          Set.ext fun z ↦ ?_⟩
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨⟨⟨hz𝒪₁, hzZm⟩, hzB⟩, hzT⟩ ↦ ?_, fun hzx ↦ ?_⟩
        · exact by_contra fun hne ↦ hzB ⟨⟨⟨hz𝒪₁, hTe_open ▸ ⟨hzZm, hzT⟩⟩,
            hSameSupp z ⟨hz𝒪₁, hTe_open ▸ ⟨hzZm, hzT⟩⟩⟩, hne⟩
        · rw [hzx]; exact ⟨⟨⟨hy₀𝒪₁, (hTe_open.symm ▸ hy₀Te).1⟩, fun h ↦ h.2 rfl⟩, hy₀Te.1⟩
      · exact ih T (fun y hyT ↦ ⟨(hT hyT).1, by_contra fun hgt ↦
          hTe ⟨y, hyT, Nat.le_antisymm (hT hyT).2 (not_le.mp hgt)⟩⟩) hTne
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  refine ⟨fun n ↦ Z (e n).1 (e n).2, fun n ↦ ⟨hZ_closed _ _, hZ_scat _ _⟩, Set.ext fun y ↦ ?_⟩
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  choose n hn using fun x (_ : x ∈ S y) ↦ Set.mem_iUnion.mp (hF_cov ▸ Set.mem_univ x)
  let N : ℕ := (S y).sup fun x ↦ if hx : x ∈ S y then n x hx else 0
  have hpair : e (Nat.pair N (S y).card) = (N, (S y).card) := Nat.unpair_pair N (S y).card
  refine ⟨Nat.pair N (S y).card, ?_⟩
  rw [hpair]
  refine ⟨fun x hxS ↦ Set.mem_iUnion₂.mpr ⟨n x hxS, Finset.mem_range.mpr ?_, hn x hxS⟩, le_rfl⟩
  have hle : (if hx : x ∈ S y then n x hx else 0) ≤ N :=
    Finset.le_sup (f := fun z ↦ if hz : z ∈ S y then n z hz else 0) hxS
  split_ifs at hle with h
  · exact Nat.lt_succ_of_le ((congrArg (n x) (Subsingleton.elim h hxS)).symm ▸ hle)
  · exact absurd hxS h

private def evalCLMComp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (T : PointwiseContinuousMap X ℝ →L[ℝ] PointwiseContinuousMap Y ℝ) (y : Y) :
    PointwiseContinuousMap X ℝ →L[ℝ] ℝ :=
  ⟨⟨⟨fun f ↦ (T f) y, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩,
    (PointwiseContinuousMap.continuous_eval_const y).comp T.continuous⟩

private lemma bump_of_surjective_clm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T35Space Y] (T : PointwiseContinuousMap X ℝ →L[ℝ] PointwiseContinuousMap Y ℝ)
    (hT : Function.Surjective T) : ∀ (y : Y) (V : Set Y), IsOpen V → y ∈ V →
      ∃ f : PointwiseContinuousMap X ℝ, evalCLMComp T y f ≠ 0 ∧ ∀ z ∉ V, evalCLMComp T z f = 0 := by
  intro y V hV hyV
  obtain ⟨φ, hφ_cont, hφy, hφV⟩ :=
    CompletelyRegularSpace.completely_regular y Vᶜ hV.isClosed_compl (not_not.mpr hyV)
  obtain ⟨f, hf⟩ := hT (ofContinuousMap ⟨fun z ↦ 1 - (φ z : ℝ),
    continuous_const.sub (continuous_subtype_val.comp hφ_cont)⟩)
  exact ⟨f, by change (T f) y ≠ 0; rw [hf]; simp [hφy],
    fun z hzV ↦ by change (T f) z = 0; rw [hf]; simp [hφV hzV]⟩

/-- Continuous linear surjections $C_p(X, \mathbb{R}) \twoheadrightarrow C_p(Y, \mathbb{R})$ between
Tychonoff spaces preserve `IsDelta1Space`. -/
theorem isDelta1Space_of_surjective_continuousLinearMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T35Space X] [T35Space Y]
    (T : PointwiseContinuousMap X ℝ →L[ℝ] PointwiseContinuousMap Y ℝ)
    (hT : Function.Surjective T) (hX : IsDelta1Space X) : IsDelta1Space Y :=
  isDelta1Space_of_supportExpansion (evalCLMComp T) (fun f ↦ (T f).continuous)
    (bump_of_surjective_clm T hT) hX

/-- Continuous linear surjections $C_p(X, \mathbb{R}) \twoheadrightarrow C_p(Y, \mathbb{R})$ between
Tychonoff spaces preserve `HasPropertyKappa`. -/
theorem hasPropertyKappa_of_surjective_continuousLinearMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T35Space X] [T35Space Y]
    (T : PointwiseContinuousMap X ℝ →L[ℝ] PointwiseContinuousMap Y ℝ)
    (hT : Function.Surjective T) (hX : HasPropertyKappa X) : HasPropertyKappa Y :=
  hasPropertyKappa_of_supportExpansion (evalCLMComp T) (fun f ↦ (T f).continuous)
    (bump_of_surjective_clm T hT) hX

/-- Continuous linear surjections $C_p(X, \mathbb{R}) \twoheadrightarrow C_p(Y, \mathbb{R})$ between
Tychonoff spaces preserve `IsStronglySigmaScattered`. -/
theorem isStronglySigmaScattered_of_surjective_continuousLinearMap
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T35Space X] [T35Space Y]
    (T : PointwiseContinuousMap X ℝ →L[ℝ] PointwiseContinuousMap Y ℝ) (hT : Function.Surjective T)
    (hX : IsStronglySigmaScattered X) : IsStronglySigmaScattered Y :=
  isStronglySigmaScattered_of_supportExpansion (evalCLMComp T) (fun f ↦ (T f).continuous)
    (bump_of_surjective_clm T hT) hX

private lemma totallyBounded_pi_iff_forall_isBounded {X : Type*} (A : Set (X → ℝ)) :
    TotallyBounded A ↔ ∀ x : X, Bornology.IsBounded ((fun f : X → ℝ ↦ f x) '' A) := by
  refine ⟨fun hA x ↦ (hA.image (Pi.uniformContinuous_proj (fun _ : X ↦ ℝ) x)).isBounded,
    fun hBdd ↦ ?_⟩
  rw [totallyBounded_iff_ultrafilter]; intro U hU; rw [cauchy_pi_iff']; intro x
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp (hBdd x)
  rw [← Ultrafilter.coe_map]
  refine (totallyBounded_iff_ultrafilter.mp
    ((isCompact_closedBall (0 : ℝ) R).totallyBounded.subset hR)) (U.map (fun f : X → ℝ ↦ f x)) ?_
  rw [Ultrafilter.coe_map, Filter.map_le_iff_le_comap, Filter.comap_principal]
  exact hU.trans (Filter.principal_mono.mpr (Set.subset_preimage_image (fun f : X → ℝ ↦ f x) A))

/-- Surjective continuous linear maps `Th : (X → ℝ) →L[ℝ] (Y → ℝ)` preserve `IsLargeSubspace`. -/
theorem IsLargeSubspace.image_of_continuousLinearMap {X Y : Type*}
    (Th : (X → ℝ) →L[ℝ] (Y → ℝ))
    (hTh : Function.Surjective Th) {EX : Set (X → ℝ)} {EY : Set (Y → ℝ)} (hMap : Th '' EX ⊆ EY)
    (hLarge : IsLargeSubspace X EX) : IsLargeSubspace Y EY := by
  intro g; obtain ⟨φ, rfl⟩ := hTh g; obtain ⟨A, hA_sub, hA_bdd, hφ_clos⟩ := hLarge φ
  exact ⟨Th '' A, (Set.image_mono hA_sub).trans hMap, fun y ↦
    (totallyBounded_pi_iff_forall_isBounded (Th '' A)).mp
      (((totallyBounded_pi_iff_forall_isBounded A).mpr hA_bdd).image Th.uniformContinuous) y,
    image_closure_subset_closure_image Th.continuous ⟨φ, hφ_clos, rfl⟩⟩

/-- **Preservation of $\Delta$-spaces under large-subspace continuous linear surjections**. -/
theorem isDeltaSpace_of_largeSubspace_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T35Space Y] {EX : Submodule ℝ (PointwiseContinuousMap X ℝ)}
    (hEX : DenseRange (fun f : EX ↦ (f : X → ℝ)))
    (hLargeEX : IsLargeSubspace X (Set.range (fun f : EX ↦ (f : X → ℝ))))
    (T : EX →L[ℝ] PointwiseContinuousMap Y ℝ) (hT : Function.Surjective T) : IsDeltaSpace Y := by
  let EY : Submodule ℝ (PointwiseContinuousMap Y ℝ) := ⊤
  let T' : EX →L[ℝ] EY :=
    ⟨⟨⟨fun f ↦ ⟨T f, Submodule.mem_top⟩, fun f g ↦ Subtype.ext (T.map_add f g)⟩,
      fun r f ↦ Subtype.ext (T.map_smul r f)⟩, T.continuous.subtype_mk _⟩
  have hEY : DenseRange (fun g : EY ↦ (g : Y → ℝ)) := denseRange_coeFn_of_dense (c := .continuous)
    le_rfl (Function.Surjective.denseRange fun g ↦ ⟨⟨g, g.2⟩, rfl⟩)
  obtain ⟨Th, hTh_surj, hTh_ext⟩ := exists_continuousLinear_surjective_extension hEX hEY T'
    (fun ⟨g, _⟩ ↦ let ⟨f, hf⟩ := hT g; ⟨f, Subtype.ext hf⟩)
  exact (isLargeSubspace_iff_isDeltaSpace Y).mp (hLargeEX.image_of_continuousLinearMap Th hTh_surj
    (by rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩; exact ⟨T f, (hTh_ext f).symm⟩))

/-- Continuous linear surjections $C_p(X, \mathbb{R}) \twoheadrightarrow C_p(Y, \mathbb{R})$ between
Tychonoff spaces preserve `IsDeltaSpace`. -/
theorem isDeltaSpace_of_surjective_continuousLinearMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T35Space X] [T35Space Y]
    (T : PointwiseContinuousMap X ℝ →L[ℝ] PointwiseContinuousMap Y ℝ)
    (hT : Function.Surjective T) (hX : IsDeltaSpace X) : IsDeltaSpace Y := by
  let EX : Submodule ℝ (PointwiseContinuousMap X ℝ) := ⊤
  have hEX : DenseRange (fun f : EX ↦ (f : X → ℝ)) := denseRange_coeFn_of_dense (c := .continuous)
    le_rfl (Function.Surjective.denseRange fun f ↦ ⟨⟨f, f.2⟩, rfl⟩)
  have hLargeEX : IsLargeSubspace X (Set.range (fun f : EX ↦ (f : X → ℝ))) := by
    rw [show Set.range (fun f : EX ↦ (f : X → ℝ)) =
        Set.range (fun f : PointwiseContinuousMap X ℝ ↦ (f : X → ℝ)) by
      ext g; exact ⟨fun ⟨⟨f, _⟩, hf⟩ ↦ ⟨f, hf⟩, fun ⟨f, hf⟩ ↦ ⟨⟨f, Submodule.mem_top⟩, hf⟩⟩]
    exact (isLargeSubspace_iff_isDeltaSpace X).mpr hX
  exact isDeltaSpace_of_largeSubspace_image hEX hLargeEX
    ⟨⟨⟨fun f ↦ T f.1, fun f g ↦ T.map_add f.1 g.1⟩, fun r f ↦ T.map_smul r f.1⟩,
      T.continuous.comp continuous_subtype_val⟩
    (fun g ↦ let ⟨f, hf⟩ := hT g; ⟨⟨f, Submodule.mem_top⟩, hf⟩)

private lemma isLargeSubspace_image_of_uniformEquiv {X Y : Type*}
    (Th : (X → ℝ) ≃ᵤ (Y → ℝ)) {EX : Set (X → ℝ)}
    (hLX : IsLargeSubspace X EX) : IsLargeSubspace Y (Th '' EX) := by
  intro g; obtain ⟨S, hS_sub, hS_bdd, hg_clos⟩ := hLX (Th.symm g)
  exact ⟨Th '' S, Set.image_mono hS_sub, fun b ↦ (totallyBounded_pi_iff_forall_isBounded _).mp
    (((totallyBounded_pi_iff_forall_isBounded S).mpr hS_bdd).image Th.uniformContinuous) b,
    image_closure_subset_closure_image Th.continuous ⟨Th.symm g, hg_clos, Th.apply_symm_apply g⟩⟩

/-- Uniform equivalences `Th : (X → ℝ) ≃ᵤ (Y → ℝ)` preserve `IsLargeSubspace`. -/
theorem IsLargeSubspace.iff_of_uniformEquiv {X Y : Type*}
    (Th : (X → ℝ) ≃ᵤ (Y → ℝ)) (EX : Set (X → ℝ)) :
    IsLargeSubspace X EX ↔ IsLargeSubspace Y (Th '' EX) :=
  ⟨isLargeSubspace_image_of_uniformEquiv Th, fun hLY ↦ by
    have h := isLargeSubspace_image_of_uniformEquiv Th.symm hLY
    rwa [show Th.symm '' (Th '' EX) = EX by ext; simp] at h⟩

/-- Uniform equivalences between $C_p(X, \mathbb{R})$ (or $C_p^*(X)$) and $C_p(Y, \mathbb{R})$
(or $C_p^*(Y)$) preserve `IsDeltaSpace`. -/
theorem isDeltaSpace_iff_of_uniformEquiv_functionSpaceSubmodule
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T35Space X] [T35Space Y]
    (cX cY : FunctionSpaceChoice)
    {uX : UniformSpace (functionSpaceSubmodule X cX)}
    {uY : UniformSpace (functionSpaceSubmodule Y cY)}
    (huX : @IsUniformInducing (functionSpaceSubmodule X cX) (X → ℝ)
      uX inferInstance (fun f ↦ (f : X → ℝ)))
    (huY : @IsUniformInducing (functionSpaceSubmodule Y cY) (Y → ℝ)
      uY inferInstance (fun g ↦ (g : Y → ℝ)))
    (T : @UniformEquiv (functionSpaceSubmodule X cX) (functionSpaceSubmodule Y cY) uX uY) :
    IsDeltaSpace X ↔ IsDeltaSpace Y := by
  have hEX : DenseRange (fun f : functionSpaceSubmodule X cX ↦ (f : X → ℝ)) :=
    denseRange_coeFn_of_dense le_rfl (Function.Surjective.denseRange fun f ↦ ⟨⟨f, f.2⟩, rfl⟩)
  have hEY : DenseRange (fun g : functionSpaceSubmodule Y cY ↦ (g : Y → ℝ)) :=
    denseRange_coeFn_of_dense le_rfl (Function.Surjective.denseRange fun g ↦ ⟨⟨g, g.2⟩, rfl⟩)
  obtain ⟨Th, hTh⟩ := exists_uniformEquiv_extension huX huY hEX hEY T
  have himg : Th '' Set.range (fun f : functionSpaceSubmodule X cX ↦ (f : X → ℝ)) =
      Set.range (fun g : functionSpaceSubmodule Y cY ↦ (g : Y → ℝ)) := by
    ext ψ; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨f, rfl⟩, rfl⟩; exact ⟨T f, (hTh f).symm⟩
    · rintro ⟨g, rfl⟩; exact ⟨(T.symm g : X → ℝ), ⟨T.symm g, rfl⟩, (hTh (T.symm g)).trans (by simp)⟩
  rw [← isLargeSubspace_functionSpaceSubmodule_iff_isDeltaSpace X cX,
    ← isLargeSubspace_functionSpaceSubmodule_iff_isDeltaSpace Y cY,
    IsLargeSubspace.iff_of_uniformEquiv Th, himg]

/-- **Uniform invariance of $\Delta$-spaces**: if $X$ and $Y$ are Tychonoff spaces and
$C_p(X, \mathbb{R}) \simeq_u C_p(Y, \mathbb{R})$ (equipped with the uniformities induced from
$\mathbb{R}^X$ and $\mathbb{R}^Y$), then `IsDeltaSpace X ↔ IsDeltaSpace Y`. -/
theorem isDeltaSpace_iff_of_uniformEquiv
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T35Space X] [T35Space Y]
    {uX : UniformSpace (PointwiseContinuousMap X ℝ)}
    {uY : UniformSpace (PointwiseContinuousMap Y ℝ)}
    (huX : @IsUniformInducing (PointwiseContinuousMap X ℝ) (X → ℝ) uX inferInstance DFunLike.coe)
    (huY : @IsUniformInducing (PointwiseContinuousMap Y ℝ) (Y → ℝ) uY inferInstance DFunLike.coe)
    (T : @UniformEquiv (PointwiseContinuousMap X ℝ) (PointwiseContinuousMap Y ℝ) uX uY) :
    IsDeltaSpace X ↔ IsDeltaSpace Y := by
  let eX : PointwiseContinuousMap X ℝ ≃ functionSpaceSubmodule X .continuous :=
    ⟨fun f ↦ ⟨f, Submodule.mem_top⟩, fun f ↦ f.1, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let eY : PointwiseContinuousMap Y ℝ ≃ functionSpaceSubmodule Y .continuous :=
    ⟨fun g ↦ ⟨g, Submodule.mem_top⟩, fun g ↦ g.1, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  exact isDeltaSpace_iff_of_uniformEquiv_functionSpaceSubmodule .continuous .continuous
    (huX.comp ⟨rfl⟩ : @IsUniformInducing _ _ (uX.comap Subtype.val) _ _)
    (huY.comp ⟨rfl⟩ : @IsUniformInducing _ _ (uY.comap Subtype.val) _ _)
    { toEquiv := eX.symm.trans (T.toEquiv.trans eY)
      uniformContinuous_toFun :=
        (⟨rfl⟩ : @IsUniformInducing _ _ (uY.comap Subtype.val) uY
          Subtype.val).uniformContinuous_iff.mpr (T.uniformContinuous.comp uniformContinuous_comap)
      uniformContinuous_invFun :=
        (⟨rfl⟩ : @IsUniformInducing _ _ (uX.comap Subtype.val) uX
          Subtype.val).uniformContinuous_iff.mpr
          (T.symm.uniformContinuous.comp uniformContinuous_comap) }

end Preservation

end TopologicalSpace
