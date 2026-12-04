/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.Instances.ZMod

import PaperLib.Topology.Compactness.LimitPointCompact

/-!
# Cardinality Lower Bound for Countably Compact $T_3$ Spaces and Topological Groups

This module proves, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
that every nonempty countably compact $T_3$ topological space without isolated points has
cardinality at least the continuum $\mathfrak{c} = 2^{\aleph_0}$, and deduces that every infinite
countably compact Hausdorff topological group (multiplicative or additive) has cardinality at least
$\mathfrak{c}$.

The general topological theorem constructs a Cantor binary tree of nonempty open subsets
$U_\sigma$ ($\sigma \in \{0, 1\}^{<\omega}$) satisfying
$\overline{U_{\sigma^\frown b}} \subseteq U_\sigma$ and
$\overline{U_{\sigma^\frown 0}} \cap \overline{U_{\sigma^\frown 1}} = \emptyset$ by regular
Hausdorff separation, extracts a point in each branch intersection $\bigcap_n \overline{U_{f|_n}}$
via Fréchet's countable nested closed intersection duality
(`countablyCompactSpace_iff_nested_closed_iInter_nonempty`), and shows the resulting branch map
$(\mathbb{N} \to \mathrm{Bool}) \to X$ is injective.

For any Hausdorff topological group $G$, regularity (`IsTopologicalGroup.regularSpace`) yields
`T3Space G`, and homogeneity (`Homeomorph.mulLeft`) shows that an isolated point would force
`DiscreteTopology G`, contradicting countable compactness of an infinite space.

## Main results

- `PaperLib.TopologicalSpace.exists_split_open_closure_subset`: in a $T_3$ space without isolated
  points, every nonempty open set contains the closures of two nonempty open sets with disjoint
  closures.
- `PaperLib.TopologicalSpace.continuum_le_mk_of_countablyCompactSpace`,
  `PaperLib.TopologicalSpace.continuum_le_lift_mk_of_countablyCompactSpace`: every nonempty
  countably compact $T_3$ space with no isolated points satisfies $\mathfrak{c} \le \#X$
  (universe-polymorphic and universe-lifted).
- `PaperLib.TopologicalGroup.not_isOpen_singleton`,
  `PaperLib.TopologicalAddGroup.not_isOpen_singleton`: an infinite countably compact topological
  group has no isolated points.
- `PaperLib.TopologicalGroup.continuum_le_mk_of_countablyCompactSpace`,
  `PaperLib.TopologicalAddGroup.continuum_le_mk_of_countablyCompactSpace`,
  `PaperLib.TopologicalGroup.continuum_le_lift_mk_of_countablyCompactSpace`,
  `PaperLib.TopologicalAddGroup.continuum_le_lift_mk_of_countablyCompactSpace`: every infinite
  countably compact Hausdorff topological group (multiplicative or additive) satisfies
  $\mathfrak{c} \le \#G$.
- Attainment and sharpness examples on `ℕ → Bool`, `ℝ → Bool`, `OnePoint ℕ`, `ℕ`,
  `CofiniteTopology ℕ`, `ℕ → ZMod 2`, `ZMod 2`, and `ℤ`.

## References

- E. K. van Douwen, *The Integers and Topology*, in *Handbook of Set-Theoretic Topology* (K. Kunen
  and J. E. Vaughan, eds.), North-Holland, Amsterdam, 1984, pp. 111–167,
  doi:10.1016/b978-0-444-86580-9.50006-9.
- J. Ginsburg and V. Saks, *Some applications of ultrafilters in topology*, Pacific J. Math. 57
  (1975), no. 2, 403–418, doi:10.2140/pjm.1975.57.403.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  ISBN 978-3-88538-006-1.
- K. Kunen and J. E. Vaughan (eds.), *Handbook of Set-Theoretic Topology*, North-Holland,
  Amsterdam, 1984, ISBN 978-0-444-86580-9.

## Tags

countable compactness, T3 space, topological group, continuum cardinality, isolated points
-/

public section

open Filter Function Set Topology
open scoped Cardinal

namespace PaperLib

universe u v

private lemma not_countablyCompactSpace_of_discrete_infinite {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] [Infinite α] : ¬ CountablyCompactSpace α := by
  intro hcc
  rcases CountablyCompactSpace.isCountablyCompact_univ.exists_accPt_of_infinite
      (subset_univ (univ : Set α)) Set.infinite_univ with ⟨a, -, ha⟩
  rcases accPt_iff_nhds.mp ha {a} ((isOpen_discrete {a}).mem_nhds rfl) with ⟨y, ⟨hy, -⟩, hne⟩
  exact hne (mem_singleton_iff.mp hy)

namespace TopologicalSpace

section BinaryTreeCard

/-- In a $T_3$ topological space with no isolated points, every nonempty open set $U$ contains
the closures of two nonempty open sets $V_0$ and $V_1$ whose closures are disjoint. -/
theorem exists_split_open_closure_subset {X : Type*} [TopologicalSpace X] [T3Space X]
    (hnoiso : ∀ x : X, ¬ IsOpen ({x} : Set X)) {U : Set X} (hUo : IsOpen U) (hUne : U.Nonempty) :
    ∃ V₀ V₁ : Set X, IsOpen V₀ ∧ V₀.Nonempty ∧ closure V₀ ⊆ U ∧
      IsOpen V₁ ∧ V₁.Nonempty ∧ closure V₁ ⊆ U ∧ Disjoint (closure V₀) (closure V₁) := by
  rcases hUne with ⟨x, hxU⟩
  have hne : ∃ y ∈ U, y ≠ x := by
    by_contra h
    push Not at h
    have hUx : U = {x} := Subset.antisymm (fun z hz ↦ h z hz) (singleton_subset_iff.mpr hxU)
    exact hnoiso x (hUx ▸ hUo)
  rcases hne with ⟨y, hyU, hyx⟩
  rcases t2_separation hyx.symm with ⟨A, B, hAo, hBo, hxA, hyB, hAB⟩
  rcases (hasBasis_opens_closure x).mem_iff.mp
      (inter_mem (hUo.mem_nhds hxU) (hAo.mem_nhds hxA)) with ⟨V₀, ⟨hxV₀, hV₀o⟩, hV₀sub⟩
  rcases (hasBasis_opens_closure y).mem_iff.mp
      (inter_mem (hUo.mem_nhds hyU) (hBo.mem_nhds hyB)) with ⟨V₁, ⟨hyV₁, hV₁o⟩, hV₁sub⟩
  refine ⟨V₀, V₁, hV₀o, ⟨x, hxV₀⟩, hV₀sub.trans inter_subset_left,
    hV₁o, ⟨y, hyV₁⟩, hV₁sub.trans inter_subset_left, ?_⟩
  exact hAB.mono (hV₀sub.trans inter_subset_right) (hV₁sub.trans inter_subset_right)

private noncomputable def splitOpenPair {X : Type*} [TopologicalSpace X] [T3Space X]
    (hnoiso : ∀ x : X, ¬ IsOpen ({x} : Set X)) (U : { s : Set X // IsOpen s ∧ s.Nonempty }) :
    { s : Set X // IsOpen s ∧ s.Nonempty } × { s : Set X // IsOpen s ∧ s.Nonempty } :=
  let h := exists_split_open_closure_subset hnoiso U.2.1 U.2.2
  let V₀ := Classical.choose h
  let h₀ := Classical.choose_spec h
  let V₁ := Classical.choose h₀
  let h₁ := Classical.choose_spec h₀
  (⟨V₀, h₁.1, h₁.2.1⟩, ⟨V₁, h₁.2.2.2.1, h₁.2.2.2.2.1⟩)

private lemma splitOpenPair_spec {X : Type*} [TopologicalSpace X] [T3Space X]
    (hnoiso : ∀ x : X, ¬ IsOpen ({x} : Set X)) (U : { s : Set X // IsOpen s ∧ s.Nonempty }) :
    closure (splitOpenPair hnoiso U).1.1 ⊆ U.1 ∧
      closure (splitOpenPair hnoiso U).2.1 ⊆ U.1 ∧
      Disjoint (closure (splitOpenPair hnoiso U).1.1) (closure (splitOpenPair hnoiso U).2.1) := by
  dsimp only [splitOpenPair]
  set h := exists_split_open_closure_subset hnoiso U.2.1 U.2.2
  set h₀ := Classical.choose_spec h
  set h₁ := Classical.choose_spec h₀
  exact ⟨h₁.2.2.1, h₁.2.2.2.2.2.1, h₁.2.2.2.2.2.2⟩

private noncomputable def binaryOpenTree {X : Type*} [TopologicalSpace X] [Nonempty X] [T3Space X]
    (hnoiso : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    ∀ n : ℕ, (Fin n → Bool) → { s : Set X // IsOpen s ∧ s.Nonempty }
  | 0, _ => ⟨univ, isOpen_univ, univ_nonempty⟩
  | n + 1, s =>
    let p := splitOpenPair hnoiso (binaryOpenTree hnoiso n (s ∘ Fin.castSucc))
    if s (Fin.last n) then p.2 else p.1

private lemma binaryOpenTree_closure_subset {X : Type*} [TopologicalSpace X] [Nonempty X]
    [T3Space X] (hnoiso : ∀ x : X, ¬ IsOpen ({x} : Set X)) (n : ℕ) (s : Fin (n + 1) → Bool) :
    closure (binaryOpenTree hnoiso (n + 1) s).1 ⊆
      (binaryOpenTree hnoiso n (s ∘ Fin.castSucc)).1 := by
  dsimp only [binaryOpenTree]
  split_ifs
  · exact (splitOpenPair_spec hnoiso _).2.1
  · exact (splitOpenPair_spec hnoiso _).1

private lemma binaryOpenTree_disjoint {X : Type*} [TopologicalSpace X] [Nonempty X] [T3Space X]
    (hnoiso : ∀ x : X, ¬ IsOpen ({x} : Set X)) {n : ℕ} {s₁ s₂ : Fin (n + 1) → Bool}
    (hpre : s₁ ∘ Fin.castSucc = s₂ ∘ Fin.castSucc) (hne : s₁ (Fin.last n) ≠ s₂ (Fin.last n)) :
    Disjoint (closure (binaryOpenTree hnoiso (n + 1) s₁).1)
      (closure (binaryOpenTree hnoiso (n + 1) s₂).1) := by
  dsimp only [binaryOpenTree]
  rw [← hpre]
  have hdisj := (splitOpenPair_spec hnoiso (binaryOpenTree hnoiso n (s₁ ∘ Fin.castSucc))).2.2
  cases hb₁ : s₁ (Fin.last n) <;> cases hb₂ : s₂ (Fin.last n)
  · exact False.elim (hne (hb₁.trans hb₂.symm))
  · simpa using hdisj
  · simpa using hdisj.symm
  · exact False.elim (hne (hb₁.trans hb₂.symm))

/-- Every nonempty countably compact $T_3$ topological space with no isolated points has
cardinality at least the continuum $\mathfrak{c} = 2^{\aleph_0}$. -/
theorem continuum_le_mk_of_countablyCompactSpace {X : Type u} [TopologicalSpace X] [Nonempty X]
    [CountablyCompactSpace X] [T3Space X] (hnoiso : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    Cardinal.continuum ≤ #X := by
  classical
  -- Step 1: Build the Cantor tree of nested closed neighborhoods `E f n`.
  let E : (ℕ → Bool) → ℕ → Set X := fun f n ↦
    closure (binaryOpenTree hnoiso n (fun i : Fin n ↦ f i)).1
  have hE_ne : ∀ f n, (E f n).Nonempty := fun f n ↦
    (binaryOpenTree hnoiso n (fun i : Fin n ↦ f i)).2.2.closure
  have hE_closed : ∀ f n, IsClosed (E f n) := fun _ _ ↦ isClosed_closure
  have hE_step : ∀ f n, E f (n + 1) ⊆ E f n := fun f n ↦
    (binaryOpenTree_closure_subset hnoiso n (fun i : Fin (n + 1) ↦ f i)).trans subset_closure
  -- Step 2: Extract a branch point `Φ f ∈ ⋂ n, E f n` via Fréchet's intersection duality.
  have hne_inter : ∀ f : ℕ → Bool, (⋂ n, E f n).Nonempty := fun f ↦
    countablyCompactSpace_iff_nested_closed_iInter_nonempty.mp inferInstance
      (E f) (hE_ne f) (hE_closed f) (hE_step f)
  let Φ : (ℕ → Bool) → X := fun f ↦ Classical.choose (hne_inter f)
  have hΦ_mem : ∀ f n, Φ f ∈ E f n := fun f n ↦
    mem_iInter.mp (Classical.choose_spec (hne_inter f)) n
  -- Step 3: Prove `Φ` is injective by separating distinct branches at their first disagreement.
  have hΦ_inj : Injective Φ := by
    intro f g hfg
    by_contra hne
    have hex : ∃ n : ℕ, f n ≠ g n := Function.ne_iff.mp hne
    let k : ℕ := Nat.find hex
    have hk_ne : f k ≠ g k := Nat.find_spec hex
    have hk_min : ∀ i < k, f i = g i := fun i hi ↦ not_not.mp (Nat.find_min hex hi)
    have hpre : (fun i : Fin (k + 1) ↦ f i) ∘ Fin.castSucc =
        (fun i : Fin (k + 1) ↦ g i) ∘ Fin.castSucc := by
      ext i
      exact hk_min i.1 i.2
    have hdisj := binaryOpenTree_disjoint hnoiso hpre hk_ne
    exact disjoint_left.mp hdisj (hΦ_mem f (k + 1)) (hfg ▸ hΦ_mem g (k + 1))
  have hle := Cardinal.lift_mk_le_lift_mk_of_injective hΦ_inj
  have hmk : #(ℕ → Bool) = Cardinal.continuum.{0} := by
    simp [Cardinal.two_power_aleph0]
  simpa [hmk] using hle

/-- Universe-lifted cardinality lower bound for nonempty countably compact $T_3$ spaces without
isolated points: $\mathfrak{c} \le \mathrm{lift}(\#X)$. -/
theorem continuum_le_lift_mk_of_countablyCompactSpace {X : Type v} [TopologicalSpace X] [Nonempty X]
    [CountablyCompactSpace X] [T3Space X] (hnoiso : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    Cardinal.continuum ≤ Cardinal.lift.{u} #X :=
  Cardinal.continuum_le_lift.mpr (continuum_le_mk_of_countablyCompactSpace hnoiso)

end BinaryTreeCard

end TopologicalSpace

/-! ### Topological Groups -/

section CardBound

/-- An infinite countably compact topological group has no isolated points. -/
@[to_additive TopologicalAddGroup.not_isOpen_singleton
  /-- An infinite countably compact additive topological group has no isolated points. -/]
theorem TopologicalGroup.not_isOpen_singleton {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [Infinite G] [CountablyCompactSpace G] (x : G) :
    ¬ IsOpen ({x} : Set G) := by
  intro hx
  have h1 : IsOpen ({(1 : G)} : Set G) := by
    have himg : IsOpen ((Homeomorph.mulLeft x⁻¹) '' {x}) :=
      (Homeomorph.mulLeft x⁻¹).isOpen_image.mpr hx
    simpa using himg
  have : DiscreteTopology G := discreteTopology_of_isOpen_singleton_one h1
  exact not_countablyCompactSpace_of_discrete_infinite (α := G) inferInstance

/-- Every infinite countably compact Hausdorff topological group has cardinality at least the
continuum $\mathfrak{c} = 2^{\aleph_0}$. -/
@[to_additive TopologicalAddGroup.continuum_le_mk_of_countablyCompactSpace
  /-- Every infinite countably compact Hausdorff additive topological group has cardinality at
  least the continuum $\mathfrak{c} = 2^{\aleph_0}$. -/]
theorem TopologicalGroup.continuum_le_mk_of_countablyCompactSpace {G : Type u} [TopologicalSpace G]
    [Group G] [IsTopologicalGroup G] [T2Space G] [Infinite G] [CountablyCompactSpace G] :
    Cardinal.continuum ≤ #G :=
  have : RegularSpace G := IsTopologicalGroup.regularSpace G
  have : T3Space G := inferInstance
  TopologicalSpace.continuum_le_mk_of_countablyCompactSpace TopologicalGroup.not_isOpen_singleton

/-- Universe-lifted cardinality lower bound for infinite countably compact Hausdorff topological
groups: $\mathfrak{c} \le \mathrm{lift}(\#G)$. -/
@[to_additive TopologicalAddGroup.continuum_le_lift_mk_of_countablyCompactSpace
  /-- Universe-lifted cardinality lower bound for infinite countably compact Hausdorff additive
  topological groups: $\mathfrak{c} \le \mathrm{lift}(\#G)$. -/]
theorem TopologicalGroup.continuum_le_lift_mk_of_countablyCompactSpace {G : Type v}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [T2Space G] [Infinite G]
    [CountablyCompactSpace G] :
    Cardinal.continuum ≤ Cardinal.lift.{u} #G :=
  Cardinal.continuum_le_lift.mpr TopologicalGroup.continuum_le_mk_of_countablyCompactSpace

end CardBound

/-! ### Positive and Sharpness Witnesses -/

section Witnesses

private lemma not_isOpen_singleton_pi {ι : Type*} {π : ι → Type*}
    [∀ i, TopologicalSpace (π i)] [Infinite ι] [∀ i, Nontrivial (π i)] (x : ∀ i, π i) :
    ¬ IsOpen ({x} : Set (∀ i, π i)) := by
  classical
  intro hx
  have hxnhds : ({x} : Set (∀ i, π i)) ∈ 𝓝 x := hx.mem_nhds rfl
  rw [nhds_pi, Filter.mem_pi] at hxnhds
  rcases hxnhds with ⟨I, hI, V, hV, hVU⟩
  rcases infinite_univ.exists_notMem_finite hI with ⟨n, -, hn⟩
  rcases exists_ne (x n) with ⟨z, hz⟩
  have hmem : Function.update x n z ∈ I.pi V := fun i hi ↦ by
    have hine : i ≠ n := fun heq ↦ hn (heq ▸ hi)
    rw [Function.update_of_ne hine]
    exact mem_of_mem_nhds (hV i)
  have heq : Function.update x n z = x := mem_singleton_iff.mp (hVU hmem)
  exact hz (by simpa using congrFun heq n)

private lemma not_continuum_le_mk_of_countable {α : Type*} [Countable α] :
    ¬ Cardinal.continuum ≤ #α := fun h ↦
  (Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_continuum).not_ge h

namespace TopologicalSpace

/-- The Cantor space `ℕ → Bool` is a nonempty countably compact $T_3$ space with no isolated
points, and therefore has cardinality at least $\mathfrak{c}$. -/
theorem continuum_le_mk_nat_bool : Cardinal.continuum ≤ #(ℕ → Bool) :=
  continuum_le_mk_of_countablyCompactSpace not_isOpen_singleton_pi

/-- The Cantor space `ℕ → Bool` attains equality $\#(\mathbb{N} \to \mathrm{Bool}) = \mathfrak{c}$,
showing that the continuum lower bound is sharp. -/
theorem mk_nat_bool_eq_continuum : #(ℕ → Bool) = Cardinal.continuum := by
  simp [Cardinal.two_power_aleph0]

/-- The uncountable Cantor cube `ℝ → Bool` is a nonempty countably compact $T_3$ space with no
isolated points, and therefore has cardinality at least $\mathfrak{c}$. -/
theorem continuum_le_mk_real_bool : Cardinal.continuum ≤ #(ℝ → Bool) :=
  continuum_le_mk_of_countablyCompactSpace not_isOpen_singleton_pi

/-- The one-point compactification `OnePoint ℕ` is an infinite compact (hence countably compact)
$T_3$ space, yet has an isolated point at `0` (`OnePoint.some 0`). -/
theorem isOpen_singleton_onePoint_nat :
    IsOpen ({((0 : ℕ) : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
  rw [← Set.image_singleton]
  exact OnePoint.isOpenMap_coe _ (isOpen_discrete {0})

/-- The one-point compactification `OnePoint ℕ` has cardinality strictly below $\mathfrak{c}$,
witnessing sharpness of the no-isolated-points hypothesis for countably compact $T_3$ spaces. -/
theorem not_continuum_le_mk_onePoint_nat : ¬ Cardinal.continuum ≤ #(OnePoint ℕ) := by
  let g : OnePoint ℕ → Option ℕ := OnePoint.rec (C := fun _ ↦ Option ℕ) none some
  have hg_infty : g OnePoint.infty = none := rfl
  have hg_coe : ∀ n : ℕ, g n = some n := fun _ ↦ rfl
  have : Countable (OnePoint ℕ) := Function.Injective.countable (f := g) fun a b h ↦ by
    induction a using OnePoint.rec <;> induction b using OnePoint.rec
    · rfl
    · simp [hg_infty, hg_coe] at h
    · simp [hg_coe, hg_infty] at h
    · simp only [hg_coe, Option.some.injEq] at h
      exact congrArg ((↑) : ℕ → OnePoint ℕ) h
  exact not_continuum_le_mk_of_countable

/-- Discrete `ℕ` is an infinite $T_3$ space that fails countable compactness. -/
theorem not_countablyCompactSpace_nat : ¬ CountablyCompactSpace ℕ :=
  not_countablyCompactSpace_of_discrete_infinite

/-- Discrete `ℕ` has cardinality strictly below $\mathfrak{c}$, witnessing sharpness of countable
compactness. -/
theorem not_continuum_le_mk_nat : ¬ Cardinal.continuum ≤ #ℕ :=
  not_continuum_le_mk_of_countable

/-- `CofiniteTopology ℕ` is compact and hence countably compact. -/
theorem countablyCompactSpace_cofiniteNat : CountablyCompactSpace (CofiniteTopology ℕ) := by
  have hcpt : CompactSpace (CofiniteTopology ℕ) := by
    refine isCompact_univ_iff.mp (isCompact_iff_finite_subcover.mpr fun U hUo hcov ↦ ?_)
    classical
    rcases mem_iUnion.mp (hcov (mem_univ (CofiniteTopology.of 0))) with ⟨i₀, hi₀⟩
    have hfin : (U i₀)ᶜ.Finite := CofiniteTopology.isOpen_iff.mp (hUo i₀) ⟨_, hi₀⟩
    have hchoice : ∀ x ∈ (U i₀)ᶜ, ∃ i, x ∈ U i := fun x _ ↦ mem_iUnion.mp (hcov (mem_univ x))
    choose f hf using hchoice
    refine ⟨insert i₀ (hfin.toFinset.attach.image fun x ↦ f x.1 (hfin.mem_toFinset.mp x.2)), ?_⟩
    intro x _
    by_cases hx : x ∈ U i₀
    · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hx⟩
    · have hmem : x ∈ hfin.toFinset := hfin.mem_toFinset.mpr hx
      refine mem_iUnion₂.mpr ⟨f x hx, Finset.mem_insert_of_mem ?_, hf x hx⟩
      exact Finset.mem_image.mpr ⟨⟨x, hmem⟩, Finset.mem_attach _ _, rfl⟩
  infer_instance

/-- `CofiniteTopology ℕ` has no isolated points. -/
theorem not_isOpen_singleton_cofiniteNat (x : CofiniteTopology ℕ) :
    ¬ IsOpen ({x} : Set (CofiniteTopology ℕ)) := by
  intro hx
  have hfin : ({x}ᶜ : Set (CofiniteTopology ℕ)).Finite :=
    CofiniteTopology.isOpen_iff.mp hx ⟨x, rfl⟩
  have huniv : (univ : Set (CofiniteTopology ℕ)).Finite := by
    rw [← union_compl_self ({x} : Set (CofiniteTopology ℕ))]
    exact (finite_singleton x).union hfin
  exact Set.infinite_univ (huniv.preimage CofiniteTopology.of.injective.injOn)

/-- `CofiniteTopology ℕ` is $T_1$ yet fails to be $T_3$. -/
theorem not_t3Space_cofiniteNat : ¬ T3Space (CofiniteTopology ℕ) := by
  intro hT3
  let x := CofiniteTopology.of (0 : ℕ)
  let y := CofiniteTopology.of (1 : ℕ)
  have hxy : x ≠ y := fun h ↦ Nat.zero_ne_one (CofiniteTopology.of.injective h)
  rcases t2_separation hxy with ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩
  have hUc : Uᶜ.Finite := CofiniteTopology.isOpen_iff.mp hUo ⟨x, hxU⟩
  have hVc : Vᶜ.Finite := CofiniteTopology.isOpen_iff.mp hVo ⟨y, hyV⟩
  have hdisj : (U ∩ V) = ∅ := hUV.inter_eq
  have huniv : (univ : Set (CofiniteTopology ℕ)).Finite := by
    have heq : (univ : Set (CofiniteTopology ℕ)) = Uᶜ ∪ Vᶜ := by
      rw [← compl_inter, hdisj, compl_empty]
    exact heq ▸ hUc.union hVc
  exact Set.infinite_univ (huniv.preimage CofiniteTopology.of.injective.injOn)

/-- `CofiniteTopology ℕ` has cardinality strictly below $\mathfrak{c}$, witnessing sharpness of the
$T_3$ separation hypothesis even in the presence of $T_1$, countable compactness, and no isolated
points. -/
theorem not_continuum_le_mk_cofiniteNat : ¬ Cardinal.continuum ≤ #(CofiniteTopology ℕ) := by
  have : Countable (CofiniteTopology ℕ) := CofiniteTopology.of.symm.injective.countable
  exact not_continuum_le_mk_of_countable

end TopologicalSpace

namespace TopologicalAddGroup

/-- The infinite compact Hausdorff additive topological group `ℕ → ZMod 2` has cardinality at
least $\mathfrak{c}$. -/
theorem continuum_le_mk_nat_zmod_two : Cardinal.continuum ≤ #(ℕ → ZMod 2) := by
  classical
  have : Infinite (ℕ → ZMod 2) :=
    Infinite.of_injective (fun n k ↦ if k = n then (1 : ZMod 2) else 0) fun m n h ↦ by
      by_contra hne
      have h1 : (1 : ZMod 2) = 0 := by simpa [hne] using congrFun h m
      exact absurd h1 (by decide)
  exact continuum_le_mk_of_countablyCompactSpace

/-- The group `ℕ → ZMod 2` attains equality $\#(\mathbb{N} \to \mathrm{ZMod}\,2) = \mathfrak{c}$,
showing that the continuum lower bound for topological groups is sharp. -/
theorem mk_nat_zmod_two_eq_continuum : #(ℕ → ZMod 2) = Cardinal.continuum := by
  simp [ZMod.card 2, Cardinal.two_power_aleph0]

/-- The finite topological group `ZMod 2` is compact Hausdorff and nontrivial yet fails
`Infinite`. -/
theorem not_infinite_zmod_two : ¬ Infinite (ZMod 2) := not_infinite_iff_finite.mpr inferInstance

/-- The finite topological group `ZMod 2` has cardinality strictly below $\mathfrak{c}$, witnessing
sharpness of the `Infinite` hypothesis for topological groups. -/
theorem not_continuum_le_mk_zmod_two : ¬ Cardinal.continuum ≤ #(ZMod 2) :=
  not_continuum_le_mk_of_countable

/-- The discrete infinite topological group `ℤ` fails `CountablyCompactSpace`. -/
theorem not_countablyCompactSpace_int : ¬ CountablyCompactSpace ℤ :=
  not_countablyCompactSpace_of_discrete_infinite

/-- Discrete `ℤ` has cardinality strictly below $\mathfrak{c}$, witnessing sharpness of the
`CountablyCompactSpace` hypothesis for topological groups. -/
theorem not_continuum_le_mk_int : ¬ Cardinal.continuum ≤ #ℤ :=
  not_continuum_le_mk_of_countable

/-- Indiscrete `ℤ` witnesses that dropping `T2Space` breaks the continuum lower bound for infinite
countably compact additive topological groups without isolated points. -/
theorem exists_infinite_countablyCompact_not_t2Space :
    ∃ (G : Type) (t : TopologicalSpace G) (_ : AddGroup G),
      @IsTopologicalAddGroup G t _ ∧ Infinite G ∧ @CountablyCompactSpace G t ∧
        (∀ x : G, ¬ @IsOpen G t {x}) ∧ ¬ @T2Space G t ∧ ¬ Cardinal.continuum ≤ #G := by
  let t : TopologicalSpace ℤ := ⊤
  have ht : @IndiscreteTopology ℤ t := ⟨rfl⟩
  have hgrp : @IsTopologicalAddGroup ℤ t _ :=
    { toContinuousAdd := @continuousAdd_of_indiscreteTopology ℤ t _ ht
      toContinuousNeg := @continuousNeg_of_indiscreteTopology ℤ t _ ht }
  have hcpt : @CompactSpace ℤ t := @instCompactSpace ℤ t ht
  have hcc : @CountablyCompactSpace ℤ t := @instCompactSpaceCountablyCompactSpace ℤ t hcpt
  have hnoiso : ∀ x : ℤ, ¬ @IsOpen ℤ t {x} := fun x hx ↦ by
    rcases (@IndiscreteTopology.isOpen_iff ℤ t ht {x}).mp hx with h | h
    · exact Set.singleton_ne_empty x h
    · have h01 : (0 : ℤ) = 1 := by
        have h0 : (0 : ℤ) ∈ ({x} : Set ℤ) := h ▸ mem_univ 0
        have h1 : (1 : ℤ) ∈ ({x} : Set ℤ) := h ▸ mem_univ 1
        exact (mem_singleton_iff.mp h0).trans (mem_singleton_iff.mp h1).symm
      exact Int.zero_ne_one h01
  have hnt2 : ¬ @T2Space ℤ t := fun hT2 ↦ by
    rcases @t2_separation ℤ t hT2 (0 : ℤ) (1 : ℤ) Int.zero_ne_one with
      ⟨U, V, hUo, hVo, h0U, h1V, hUV⟩
    have hU : U = univ := by
      rcases (@IndiscreteTopology.isOpen_iff ℤ t ht U).mp hUo with h | h
      · rw [h] at h0U; exact False.elim h0U
      · exact h
    have hV : V = univ := by
      rcases (@IndiscreteTopology.isOpen_iff ℤ t ht V).mp hVo with h | h
      · rw [h] at h1V; exact False.elim h1V
      · exact h
    have h0 : (0 : ℤ) ∈ U ∩ V := ⟨hU ▸ mem_univ 0, hV ▸ mem_univ 0⟩
    exact hUV.le_bot h0
  exact ⟨ℤ, t, inferInstance, hgrp, inferInstance, hcc, hnoiso, hnt2, not_continuum_le_mk_int⟩

end TopologicalAddGroup

end Witnesses

end PaperLib

end
