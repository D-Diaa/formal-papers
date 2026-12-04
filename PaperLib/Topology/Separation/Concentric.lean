module

public import PaperLib.Topology.Separation.Semiregular
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Real.Cardinality

/-!
# Concentric Topological Spaces

This module introduces concentric topological spaces (`TopologicalSpace.IsConcentricSpace`)—$T_1$
spaces in which every point admits a neighborhood basis of regular open sets linearly ordered by
closure inclusion—establishes their separation hierarchy (`RegularSpace`, `T3Space`,
`IsSemiregularSpace`, `IsSemiregularT1Space`), open-basis characterization, and permanence under
open embeddings, topological embeddings, homeomorphisms, and disjoint unions, proves that every
metric space (in particular $\mathbb{R}$ and `EuclideanSpace ℝ (Fin n)`) is concentric and that
nonempty open balls in real normed spaces are regular open, and shows via the Cantor cube
$\mathbb{R} \to \mathrm{Bool}$ that even compact Hausdorff ($T_3$) spaces need not be concentric.

## Main declarations

- `TopologicalSpace.IsConcentricSpace`, `TopologicalSpace.IsConcentricSpace.t1Space`,
  `TopologicalSpace.isConcentricSpace_iff`, `TopologicalSpace.isConcentricSpace_def`:
  mixin class for concentric topological spaces and its unfolding characterizations.
- `TopologicalSpace.isConcentricSpace_iff_open_basis`,
  `TopologicalSpace.IsConcentricSpace.exists_isRegularOpen_closure_subset`:
  open concentric neighborhood basis characterization and regular open closure refinement.
- `TopologicalSpace.IsConcentricSpace.regularSpace`,
  `TopologicalSpace.IsConcentricSpace.t3Space`,
  `TopologicalSpace.IsConcentricSpace.isSemiregularT1Space`,
  `TopologicalSpace.IsConcentricSpace.isSemiregularSpace`:
  implications from concentricity to regularity, $T_3$, $T_{\frac{1}{2} 3}$, and semiregularity.
- `Topology.IsOpenEmbedding.isConcentricSpace`,
  `Topology.IsEmbedding.isConcentricSpace`,
  `Homeomorph.isConcentricSpace_iff`,
  `TopologicalSpace.isConcentricSpace_sigma`:
  permanence under open embeddings, arbitrary topological embeddings, homeomorphisms, and
  indexed disjoint unions.
- `TopologicalSpace.isConcentricSpace_of_metricSpace`,
  `TopologicalSpace.isRegularOpen_ball`,
  `TopologicalSpace.isConcentricSpace_real`,
  `TopologicalSpace.isConcentricSpace_euclideanSpace`,
  `TopologicalSpace.isConcentricSpace_of_discreteTopology`:
  concentricity of metric, Euclidean, and discrete spaces and regular openness of norm balls.
- `TopologicalSpace.not_isConcentricSpace_fun_real_bool`,
  `TopologicalSpace.exists_t3Space_not_isConcentricSpace`,
  `TopologicalSpace.not_isConcentricSpace_cofiniteTopology_nat`,
  `TopologicalSpace.not_isConcentricSpace_withTopology_top_nat`,
  `TopologicalSpace.not_isConcentricSpace_prop`:
  Cantor-cube ($T_3$), cofinite ($T_1$), indiscrete (regular), and Sierpiński ($T_0$)
  obstructions.
-/

@[expose] public section

namespace TopologicalSpace

open Filter Set Topology

section ConcentricDefinition

/-- A topological space $X$ is *concentric* if $X$ is $T_1$ and every point $p \in X$ admits a
neighborhood basis $\mathcal{B}$ of regular open subsets linearly ordered by closure inclusion: for
all $U, V \in \mathcal{B}$, either $U = V$, $\overline{U} \subseteq V$, or
$\overline{V} \subseteq U$. -/
class IsConcentricSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every concentric space is a $T_1$-space. -/
  t1Space : T1Space X
  /-- Every point admits a neighborhood basis of regular open sets linearly ordered by
  closure inclusion. -/
  exists_basis :
    ∀ p : X, ∃ B : Set (Set X),
      (𝓝 p).HasBasis (· ∈ B) id ∧
      (∀ U ∈ B, IsRegularOpen U) ∧
      (∀ U ∈ B, ∀ V ∈ B, U = V ∨ closure U ⊆ V ∨ closure V ⊆ U)

attribute [instance 100] IsConcentricSpace.t1Space

/-- Unfolding characterization of `TopologicalSpace.IsConcentricSpace`. -/
@[grind =]
theorem isConcentricSpace_iff {X : Type*} [TopologicalSpace X] :
    IsConcentricSpace X ↔
      T1Space X ∧ ∀ p : X, ∃ B : Set (Set X),
        (𝓝 p).HasBasis (· ∈ B) id ∧
        (∀ U ∈ B, IsRegularOpen U) ∧
        (∀ U ∈ B, ∀ V ∈ B, U = V ∨ closure U ⊆ V ∨ closure V ⊆ U) :=
  ⟨fun h ↦ ⟨h.t1Space, h.exists_basis⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Explicit equational unfolding of `TopologicalSpace.IsConcentricSpace`. -/
theorem isConcentricSpace_def (X : Type*) [TopologicalSpace X] :
    IsConcentricSpace X =
      (T1Space X ∧ ∀ p : X, ∃ B : Set (Set X),
        (𝓝 p).HasBasis (· ∈ B) id ∧
        (∀ U ∈ B, IsRegularOpen U) ∧
        (∀ U ∈ B, ∀ V ∈ B, U = V ∨ closure U ⊆ V ∨ closure V ⊆ U)) :=
  propext isConcentricSpace_iff

private lemma closure_interior_closure_eq_of_isOpen {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsOpen U) : closure (interior (closure U)) = closure U :=
  Subset.antisymm isClosed_closure.closure_interior_subset
    (closure_mono hU.subset_interior_closure)

private lemma singleton_eq_of_subset_all_basis {X : Type*} [TopologicalSpace X] [T1Space X]
    {p : X} {B : Set (Set X)} (hBasis : (𝓝 p).HasBasis (· ∈ B) id) {V : Set X} (hV : V ∈ B)
    (hmin : ∀ U ∈ B, V ⊆ U) : V = {p} := by
  ext y
  refine ⟨fun hy ↦ by_contra fun hne ↦ ?_, ?_⟩
  · have hne' : p ≠ y := fun h ↦ hne (h ▸ rfl)
    have hcompl : ({y}ᶜ : Set X) ∈ 𝓝 p := isOpen_compl_singleton.mem_nhds hne'
    rcases hBasis.mem_iff.mp hcompl with ⟨U, hU, hUsub⟩
    exact hUsub (hmin U hU hy) rfl
  · rintro rfl
    exact mem_of_mem_nhds (hBasis.mem_of_mem hV)

/-- A $T_1$ topological space is concentric if and only if every point admits a neighborhood basis
of open subsets linearly ordered by closure inclusion. -/
theorem isConcentricSpace_iff_open_basis {X : Type*} [TopologicalSpace X] :
    IsConcentricSpace X ↔
      T1Space X ∧ ∀ p : X, ∃ B : Set (Set X),
        (𝓝 p).HasBasis (· ∈ B) id ∧
        (∀ U ∈ B, IsOpen U) ∧
        (∀ U ∈ B, ∀ V ∈ B, U = V ∨ closure U ⊆ V ∨ closure V ⊆ U) := by
  rw [isConcentricSpace_iff]
  refine ⟨fun ⟨hT1, h⟩ ↦ ⟨hT1, fun p ↦ ?_⟩, fun ⟨hT1, h⟩ ↦ ⟨hT1, fun p ↦ ?_⟩⟩
  · rcases h p with ⟨B, hBasis, hReg, hConc⟩
    exact ⟨B, hBasis, fun U hU ↦ (hReg U hU).isOpen, hConc⟩
  · rcases h p with ⟨B, hBasis, hOpen, hConc⟩
    refine ⟨(fun U ↦ interior (closure U)) '' B, ?_, ?_, ?_⟩
    · rw [Filter.hasBasis_iff]
      intro O
      refine ⟨fun hO ↦ ?_, ?_⟩
      · rcases hBasis.mem_iff.mp hO with ⟨V, hV, hVO⟩
        by_cases hsub : ∃ U ∈ B, closure U ⊆ V
        · rcases hsub with ⟨U, hU, hUV⟩
          exact ⟨interior (closure U), ⟨U, hU, rfl⟩,
            interior_subset.trans (hUV.trans hVO)⟩
        · push Not at hsub
          have hmin : ∀ U ∈ B, V ⊆ U := fun U hU ↦ by
            rcases hConc U hU V hV with rfl | hUV | hVU
            · exact Subset.rfl
            · exact False.elim (hsub U hU hUV)
            · exact subset_closure.trans hVU
          have hVp : V = {p} := singleton_eq_of_subset_all_basis hBasis hV hmin
          have hVclopen : IsClopen V := ⟨hVp ▸ isClosed_singleton, hOpen V hV⟩
          exact ⟨interior (closure V), ⟨V, hV, rfl⟩,
            (hVclopen.isRegularOpen.interior_closure).subset.trans hVO⟩
      · rintro ⟨_, ⟨U, hU, rfl⟩, hUO⟩
        exact mem_of_superset (hBasis.mem_of_mem hU)
          ((hOpen U hU).subset_interior_closure.trans hUO)
    · rintro _ ⟨U, hU, rfl⟩
      exact isRegularOpen_interior_closure U
    · rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩
      rcases hConc U hU V hV with rfl | hUV | hVU
      · exact Or.inl rfl
      · refine Or.inr (Or.inl ?_)
        rw [closure_interior_closure_eq_of_isOpen (hOpen U hU)]
        exact hUV.trans (hOpen V hV).subset_interior_closure
      · refine Or.inr (Or.inr ?_)
        rw [closure_interior_closure_eq_of_isOpen (hOpen V hV)]
        exact hVU.trans (hOpen U hU).subset_interior_closure

/-- In a concentric space, every neighborhood of any point $p$ contains the closure of a regular
open neighborhood of $p$. -/
theorem IsConcentricSpace.exists_isRegularOpen_closure_subset {X : Type*} [TopologicalSpace X]
    [hX : IsConcentricSpace X] {p : X} {O : Set X} (hO : O ∈ 𝓝 p) :
    ∃ U : Set X, IsRegularOpen U ∧ p ∈ U ∧ closure U ⊆ O := by
  rcases hX.exists_basis p with ⟨B, hBasis, hReg, hConc⟩
  rcases hBasis.mem_iff.mp hO with ⟨V, hV, hVO⟩
  by_cases hsub : ∃ U ∈ B, closure U ⊆ V
  · rcases hsub with ⟨U, hU, hUV⟩
    exact ⟨U, hReg U hU, mem_of_mem_nhds (hBasis.mem_of_mem hU), hUV.trans hVO⟩
  · push Not at hsub
    have hmin : ∀ U ∈ B, V ⊆ U := fun U hU ↦ by
      rcases hConc U hU V hV with rfl | hUV | hVU
      · exact Subset.rfl
      · exact False.elim (hsub U hU hUV)
      · exact subset_closure.trans hVU
    have hVp : V = {p} := singleton_eq_of_subset_all_basis hBasis hV hmin
    have hVcl : closure V = V := by
      rw [hVp]
      exact isClosed_singleton.closure_eq
    exact ⟨V, hReg V hV, mem_of_mem_nhds (hBasis.mem_of_mem hV), hVcl.symm ▸ hVO⟩

end ConcentricDefinition

section Hierarchy

/-- Every concentric space is regular (`RegularSpace`). -/
theorem IsConcentricSpace.regularSpace {X : Type*} [TopologicalSpace X]
    [IsConcentricSpace X] : RegularSpace X := by
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun p O hO ↦ ?_
  rcases IsConcentricSpace.exists_isRegularOpen_closure_subset hO with ⟨U, hU, hpU, hcl⟩
  exact ⟨closure U, mem_of_superset (hU.isOpen.mem_nhds hpU) subset_closure,
    isClosed_closure, hcl⟩

/-- Every concentric space is a $T_3$-space (`T3Space`). -/
theorem IsConcentricSpace.t3Space {X : Type*} [TopologicalSpace X]
    [hX : IsConcentricSpace X] : T3Space X :=
  have : RegularSpace X := hX.regularSpace
  have : T0Space X := hX.t1Space.t0Space
  ⟨⟩

/-- Every concentric space is a $T_{\frac{1}{2} 3}$-space (`IsSemiregularT1Space`). -/
theorem IsConcentricSpace.isSemiregularT1Space {X : Type*} [TopologicalSpace X]
    [hX : IsConcentricSpace X] : IsSemiregularT1Space X :=
  have : T3Space X := hX.t3Space
  isSemiregularT1Space_of_t3Space X

/-- Every concentric space is semiregular (`IsSemiregularSpace`). -/
theorem IsConcentricSpace.isSemiregularSpace {X : Type*} [TopologicalSpace X]
    [hX : IsConcentricSpace X] : IsSemiregularSpace X :=
  hX.isSemiregularT1Space.toIsSemiregularSpace

end Hierarchy

end TopologicalSpace

section Permanence

open Filter Set Topology

/-- Concentricity is inherited along any open embedding $f : X \hookrightarrow Y$. -/
theorem Topology.IsOpenEmbedding.isConcentricSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsOpenEmbedding f)
    [hY : TopologicalSpace.IsConcentricSpace Y] :
    TopologicalSpace.IsConcentricSpace X where
  t1Space := hf.isEmbedding.t1Space
  exists_basis p := by
    rcases hY.exists_basis (f p) with ⟨B, hBasis, hReg, hConc⟩
    refine ⟨Set.preimage f '' B, ?_, ?_, ?_⟩
    · rw [Filter.hasBasis_iff]
      intro O
      rw [(hf.isInducing.basis_nhds hBasis).mem_iff]
      simp only [Function.comp_apply, id_eq, Set.mem_image, exists_exists_and_eq_and]
    · rintro _ ⟨U, hU, rfl⟩
      exact (hReg U hU).preimage hf.isOpenMap hf.continuous
    · rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩
      rcases hConc U hU V hV with rfl | hUV | hVU
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ((hf.continuous.closure_preimage_subset U).trans
          (Set.preimage_mono hUV)))
      · exact Or.inr (Or.inr ((hf.continuous.closure_preimage_subset V).trans
          (Set.preimage_mono hVU)))

/-- Concentricity is inherited along any topological embedding $f : X \hookrightarrow Y$. -/
theorem Topology.IsEmbedding.isConcentricSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f)
    [hY : TopologicalSpace.IsConcentricSpace Y] :
    TopologicalSpace.IsConcentricSpace X := by
  rw [TopologicalSpace.isConcentricSpace_iff_open_basis]
  refine ⟨hf.t1Space, fun p ↦ ?_⟩
  rcases hY.exists_basis (f p) with ⟨B, hBasis, hReg, hConc⟩
  refine ⟨Set.preimage f '' B, ?_, ?_, ?_⟩
  · rw [Filter.hasBasis_iff]
    intro O
    rw [(hf.isInducing.basis_nhds hBasis).mem_iff]
    simp only [Function.comp_apply, id_eq, Set.mem_image, exists_exists_and_eq_and]
  · rintro _ ⟨U, hU, rfl⟩
    exact (hReg U hU).isOpen.preimage hf.continuous
  · rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩
    rcases hConc U hU V hV with rfl | hUV | hVU
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ((hf.continuous.closure_preimage_subset U).trans
        (Set.preimage_mono hUV)))
    · exact Or.inr (Or.inr ((hf.continuous.closure_preimage_subset V).trans
        (Set.preimage_mono hVU)))

/-- Concentricity is invariant under homeomorphisms $X \simeq_t Y$. -/
theorem Homeomorph.isConcentricSpace_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopologicalSpace.IsConcentricSpace X ↔ TopologicalSpace.IsConcentricSpace Y :=
  ⟨fun hX ↦ @Topology.IsOpenEmbedding.isConcentricSpace Y X _ _ _ e.symm.isOpenEmbedding hX,
    fun hY ↦ @Topology.IsOpenEmbedding.isConcentricSpace X Y _ _ _ e.isOpenEmbedding hY⟩

end Permanence

namespace TopologicalSpace

open Filter Set Topology

section MetricAndDisjointUnion

private lemma t1Space_sigma {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    [∀ i, T1Space (Z i)] : T1Space (Σ i, Z i) := by
  rw [t1Space_iff_exists_open]
  rintro ⟨i, x⟩ ⟨j, y⟩ hne
  by_cases hij : i = j
  · subst hij
    obtain ⟨U, hUo, hxU, hyU⟩ :=
      (t1Space_iff_exists_open.mp (inferInstance : T1Space (Z i)))
        fun h ↦ hne (congrArg (Sigma.mk i) h)
    exact ⟨Sigma.mk i '' U, IsOpenEmbedding.sigmaMk.isOpenMap U hUo,
      ⟨x, hxU, rfl⟩, fun ⟨w, hwU, hwy⟩ ↦ hyU (sigma_mk_injective hwy ▸ hwU)⟩
  · exact ⟨Set.range (Sigma.mk i), isOpen_range_sigmaMk, ⟨x, rfl⟩,
      fun ⟨w, hw⟩ ↦ hij (congrArg Sigma.fst hw)⟩

/-- An arbitrary disjoint union $\bigsqcup_i Z_i$ of concentric spaces is concentric. -/
theorem isConcentricSpace_sigma {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    [hZ : ∀ i, IsConcentricSpace (Z i)] : IsConcentricSpace (Σ i, Z i) := by
  have : T1Space (Σ i, Z i) := t1Space_sigma
  rw [isConcentricSpace_iff_open_basis]
  refine ⟨this, ?_⟩
  rintro ⟨i, p⟩
  rcases (hZ i).exists_basis p with ⟨B, hBasis, hReg, hConc⟩
  refine ⟨(fun U ↦ Sigma.mk i '' U) '' B, ?_, ?_, ?_⟩
  · rw [Filter.hasBasis_iff]
    intro O
    refine ⟨fun hO ↦ ?_, ?_⟩
    · have hO' : Sigma.mk i ⁻¹' O ∈ 𝓝 p := continuous_sigmaMk.continuousAt.preimage_mem_nhds hO
      rcases hBasis.mem_iff.mp hO' with ⟨U, hU, hUO⟩
      refine ⟨Sigma.mk i '' U, ⟨U, hU, rfl⟩, ?_⟩
      rintro _ ⟨x, hxU, rfl⟩
      exact hUO hxU
    · rintro ⟨_, ⟨U, hU, rfl⟩, hUO⟩
      exact mem_of_superset
        ((IsOpenEmbedding.sigmaMk.isOpenMap U (hReg U hU).isOpen).mem_nhds
          (Set.mem_image_of_mem _ (mem_of_mem_nhds (hBasis.mem_of_mem hU))))
        hUO
  · rintro _ ⟨U, hU, rfl⟩
    exact IsOpenEmbedding.sigmaMk.isOpenMap U (hReg U hU).isOpen
  · rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩
    rcases hConc U hU V hV with rfl | hUV | hVU
    · exact Or.inl rfl
    · refine Or.inr (Or.inl ?_)
      rw [IsClosedEmbedding.sigmaMk.closure_image_eq]
      exact Set.image_mono hUV
    · refine Or.inr (Or.inr ?_)
      rw [IsClosedEmbedding.sigmaMk.closure_image_eq]
      exact Set.image_mono hVU

/-- Every metric space is concentric, witnessed at each point $p$ by the countable family
$\{\mathrm{int}(\overline{B(p, (n + 1)^{-1})}) \mid n \in \mathbb{N}\}$. -/
theorem isConcentricSpace_of_metricSpace {X : Type*} [MetricSpace X] : IsConcentricSpace X where
  t1Space := inferInstance
  exists_basis p := by
    let U : ℕ → Set X := fun n ↦ interior (closure (Metric.ball p (1 / ((n : ℝ) + 1))))
    refine ⟨Set.range U, ?_, ?_, ?_⟩
    · rw [Filter.hasBasis_iff]
      intro O
      rw [Metric.mem_nhds_iff]
      refine ⟨fun ⟨ε, hε, hεO⟩ ↦ ?_, ?_⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        exact ⟨U n, ⟨n, rfl⟩,
          interior_subset.trans
            (Metric.closure_ball_subset_closedBall.trans
              ((Metric.closedBall_subset_ball hn).trans hεO))⟩
      · rintro ⟨_, ⟨n, rfl⟩, hUO⟩
        have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact ⟨1 / ((n : ℝ) + 1), hr,
          (Metric.isOpen_ball.subset_interior_closure).trans hUO⟩
    · rintro _ ⟨n, rfl⟩
      exact isRegularOpen_interior_closure _
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      rcases lt_trichotomy m n with hmn | rfl | hnm
      · have hlt : (1 : ℝ) / ((n : ℝ) + 1) < 1 / ((m : ℝ) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hmn 1)
        have hcl : closure (U n) ⊆ Metric.closedBall p (1 / ((n : ℝ) + 1)) :=
          closure_minimal (interior_subset.trans Metric.closure_ball_subset_closedBall)
            Metric.isClosed_closedBall
        exact Or.inr (Or.inr (hcl.trans
          ((Metric.closedBall_subset_ball hlt).trans Metric.isOpen_ball.subset_interior_closure)))
      · exact Or.inl rfl
      · have hlt : (1 : ℝ) / ((m : ℝ) + 1) < 1 / ((n : ℝ) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hnm 1)
        have hcl : closure (U m) ⊆ Metric.closedBall p (1 / ((m : ℝ) + 1)) :=
          closure_minimal (interior_subset.trans Metric.closure_ball_subset_closedBall)
            Metric.isClosed_closedBall
        exact Or.inr (Or.inl (hcl.trans
          ((Metric.closedBall_subset_ball hlt).trans Metric.isOpen_ball.subset_interior_closure)))

/-- Every nonempty open ball $B(x, r)$ ($r > 0$) in a real normed space is regular open. -/
theorem isRegularOpen_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) {r : ℝ} (hr : 0 < r) : IsRegularOpen (Metric.ball x r) := by
  rw [isRegularOpen_iff, closure_ball x hr.ne', interior_closedBall x hr.ne']

/-- The Euclidean line $\mathbb{R}$ is concentric. -/
theorem isConcentricSpace_real : IsConcentricSpace ℝ :=
  isConcentricSpace_of_metricSpace

/-- Every finite-dimensional Euclidean space $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) is
concentric. -/
theorem isConcentricSpace_euclideanSpace (n : ℕ) :
    IsConcentricSpace (EuclideanSpace ℝ (Fin n)) :=
  isConcentricSpace_of_metricSpace

/-- Every discrete topological space is concentric. -/
theorem isConcentricSpace_of_discreteTopology {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] : IsConcentricSpace X where
  t1Space := inferInstance
  exists_basis p := by
    refine ⟨{{p}}, ?_, ?_, ?_⟩
    · rw [nhds_discrete, Filter.hasBasis_iff]
      intro O
      simp
    · rintro U rfl
      exact IsClopen.isRegularOpen ⟨isClosed_singleton, isOpen_discrete {p}⟩
    · rintro U rfl V rfl
      exact Or.inl rfl

end MetricAndDisjointUnion

section Witnesses

private lemma eq_of_subset_of_toFinset_card_le {α : Type*} {A B : Set α}
    (hA : A.Finite) (hB : B.Finite) (hAB : A ⊆ B) (hcard : hB.toFinset.card ≤ hA.toFinset.card) :
    A = B := by
  classical
  have hs : hA.toFinset ⊆ hB.toFinset := Set.Finite.toFinset_subset_toFinset.mpr hAB
  have heq : hA.toFinset = hB.toFinset := Finset.eq_of_subset_of_card_le hs hcard
  ext x
  simpa using Finset.ext_iff.mp heq x

private lemma countable_sUnion_of_isChain_finite {α : Type*} {F : Set (Set α)}
    (hchain : IsChain (· ⊆ ·) F) (hfin : ∀ A ∈ F, A.Finite) : (⋃₀ F).Countable := by
  classical
  let φ : F → ℕ := fun A ↦ (hfin A.1 A.2).toFinset.card
  have hinj : Function.Injective φ := by
    intro A₁ A₂ hcard
    rcases hchain.total A₁.2 A₂.2 with h12 | h21
    · exact Subtype.ext (eq_of_subset_of_toFinset_card_le (hfin A₁.1 A₁.2) (hfin A₂.1 A₂.2)
        h12 hcard.symm.le)
    · exact Subtype.ext (eq_of_subset_of_toFinset_card_le (hfin A₂.1 A₂.2) (hfin A₁.1 A₁.2)
        h21 hcard.le).symm
  have : Countable F := hinj.countable
  rw [Set.sUnion_eq_iUnion]
  exact Set.countable_iUnion fun A : F ↦ (hfin A.1 A.2).countable

/-- The uncountable Cantor cube $\mathbb{R} \to \mathrm{Bool}$ is compact Hausdorff (and hence
$T_3$), yet fails to be concentric because any linearly ordered neighborhood basis at the constant
`false` function fixes only finitely many coordinates per basic set and therefore covers at most
countably many coordinates of $\mathbb{R}$. -/
theorem not_isConcentricSpace_fun_real_bool : ¬ IsConcentricSpace (ℝ → Bool) := by
  classical
  intro h
  let f₀ : ℝ → Bool := fun _ ↦ false
  rcases h.exists_basis f₀ with ⟨B, hBasis, _, hConc⟩
  let fix : Set (ℝ → Bool) → Set ℝ := fun U ↦ {r : ℝ | ∀ f ∈ U, f r = false}
  let F : Set (Set ℝ) := fix '' B
  have hchain : IsChain (· ⊆ ·) F := by
    rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩ _
    rcases hConc U hU V hV with rfl | hUV | hVU
    · exact Or.inl Subset.rfl
    · exact Or.inr fun r hr f hf ↦ hr f (hUV (subset_closure hf))
    · exact Or.inl fun r hr f hf ↦ hr f (hVU (subset_closure hf))
  have hfin : ∀ A ∈ F, A.Finite := by
    rintro _ ⟨U, hU, rfl⟩
    have hU_nhds : U ∈ 𝓝 f₀ := hBasis.mem_of_mem hU
    rw [nhds_pi, Filter.mem_pi'] at hU_nhds
    rcases hU_nhds with ⟨I, t, ht, hsub⟩
    refine I.finite_toSet.subset fun r hr ↦ by_contra fun hrI ↦ ?_
    let g : ℝ → Bool := Function.update f₀ r true
    have hg_pi : g ∈ Set.pi (↑I) t := fun i hi ↦ by
      have hir : i ≠ r := fun h ↦ hrI (h ▸ hi)
      simpa [g, hir] using mem_of_mem_nhds (ht i)
    have hgr : g r = false := hr g (hsub hg_pi)
    simp [g] at hgr
  have huniv : ⋃₀ F = Set.univ := by
    ext r
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    have hOr : (fun f : ℝ → Bool ↦ f r) ⁻¹' {false} ∈ 𝓝 f₀ :=
      (isOpen_discrete {false}).preimage (continuous_apply r) |>.mem_nhds rfl
    rcases hBasis.mem_iff.mp hOr with ⟨U, hU, hsub⟩
    exact ⟨fix U, ⟨U, hU, rfl⟩, fun f hf ↦ hsub hf⟩
  have hcount : (Set.univ : Set ℝ).Countable :=
    huniv ▸ countable_sUnion_of_isChain_finite hchain hfin
  exact Cardinal.not_countable_real hcount

/-- Every $T_3$ space need not be concentric, witnessed by the Cantor cube
$\mathbb{R} \to \mathrm{Bool}$. -/
theorem exists_t3Space_not_isConcentricSpace :
    ∃ (X : Type) (_ : TopologicalSpace X), T3Space X ∧ ¬ IsConcentricSpace X :=
  ⟨ℝ → Bool, inferInstance, inferInstance, not_isConcentricSpace_fun_real_bool⟩

/-- The cofinite topology on $\mathbb{N}$ is $T_1$ yet not concentric. -/
theorem not_isConcentricSpace_cofiniteTopology_nat :
    ¬ IsConcentricSpace (CofiniteTopology ℕ) :=
  fun h ↦ not_isSemiregularT1Space_cofiniteTopology_nat h.isSemiregularT1Space

/-- Endowing $\mathbb{N}$ with the indiscrete topology `⊤` yields a regular space that is not
concentric. -/
theorem not_isConcentricSpace_withTopology_top_nat :
    ¬ IsConcentricSpace (WithTopology ℕ ⊤) :=
  fun h ↦ not_isSemiregularT1Space_withTopology_top_nat h.isSemiregularT1Space

/-- Sierpiński space (`Prop`) is $T_0$ yet not concentric. -/
theorem not_isConcentricSpace_prop : ¬ IsConcentricSpace Prop :=
  fun h ↦ not_isSemiregularT1Space_prop h.isSemiregularT1Space

end Witnesses

end TopologicalSpace
