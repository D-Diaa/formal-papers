/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Compactness.MooreSmithNet
public import PaperLib.Topology.UniformSpace.Filterbase
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.UnitInterval

/-!
# Separated Uniform Spaces, Cauchy Prefilters and Nets, Completeness, and Metrization

Under standard Lean axioms, this module develops separated uniform spaces and open-ball
characterizations, the finite small-set covering characterization of total boundedness, Cauchy
prefilters (`PaperLib.UniformSpace.IsCauchyPrefilter`) together with `PaperLib.Filterbase.limit`,
`PaperLib.Filterbase.agglomeration`, and Lemma $\mathrm{Cc}$, Cauchy Moore--Smith nets
(`PaperLib.UniformSpace.IsCauchyNet`), net tail prefilters
(`PaperLib.UniformSpace.netTailPrefilter`), completeness equivalences via Cauchy prefilters and
Cauchy nets ($\mathrm{Caus3}$), uniform
compactness and metrization characterizations, the Cauchy Kelley subnet theorem for totally
bounded uniform spaces, and concrete witnesses on $\mathbb{R}$, $[0, 1]$, $\mathbb{Q}$, and
$\emptyset$.

## Main definitions

Inside `namespace PaperLib`:

- `Filterbase.limit`, `Filterbase.agglomeration`: limit and agglomeration (cluster-point) sets of
  a set family in a topological space.
- `UniformSpace.IsCauchyPrefilter`: Cauchy prefilters in a uniform space.
- `UniformSpace.IsCauchyNet`, `UniformSpace.netTailPrefilter`: Moore--Smith Cauchy nets and their
  associated tail prefilters.
- `UniformSpace.sqrtTwoApproxRat`: rational approximation sequence $\lfloor \sqrt{2(n+1)^2} \rfloor
  / (n + 1)$ to $\sqrt{2}$.

## Main results

Inside `namespace PaperLib`:

- `UniformSpace.t2Space_iff_uniformity`, `UniformSpace.t2Space_iff_ker_uniformity`,
  `UniformSpace.isOpen_iff_symm_ball_subset`: separated ($T_2$) uniform space characterizations via
  the uniformity kernel and symmetric open-ball characterization via `SetRel.ball`.
- `UniformSpace.totallyBounded_iff_exists_finite_cover_prod_subset`,
  `UniformSpace.totallyBounded_iff_exists_finite_sUnion_eq_prod_subset`: finite small-set
  covering characterizations of total boundedness.
- `UniformSpace.isCauchyPrefilter_iff_cauchy_generate`,
  `UniformSpace.isCauchyPrefilter_iff_uniformity_le_generate_prod`,
  `UniformSpace.IsCauchyPrefilter.mono_subset`, `Filterbase.agglomeration_eq_setOf_clusterPt`,
  `Filterbase.limit_eq_agglomeration_of_isCauchyPrefilter`,
  `UniformSpace.isCauchyPrefilter_and_agglomeration_nonempty_iff_limit_nonempty`: Cauchy prefilter
  equivalences and Lemma $\mathrm{Cc}$.
- `UniformSpace.isFilterbase_netTailPrefilter`,
  `UniformSpace.generate_netTailPrefilter_eq_netFilter`,
  `UniformSpace.isCauchyNet_iff_isCauchyPrefilter_netTailPrefilter`,
  `UniformSpace.isCauchyNet_iff_cauchy_netFilter`,
  `UniformSpace.exists_isNetTendsto_iff_isCauchyNet_and_exists_isNetClusterPt`,
  `UniformSpace.setOf_isNetTendsto_eq_setOf_isNetClusterPt`,
  `UniformSpace.completeSpace_iff_forall_isCauchyPrefilter_limit_nonempty`,
  `CompleteSpace.isNetTendsto_of_isCauchyNet`,
  `UniformSpace.completeSpace_iff_forall_isCauchyNet_tendsto`: Cauchy nets, tail prefilters,
  limit/cluster-point coincidence, and completeness ($\mathrm{Caus3}$).
- `UniformSpace.compactSpace_iff_totallyBounded_and_completeSpace`,
  `UniformSpace.exists_pseudoMetricSpace_uniformity_eq_iff_isCountablyGenerated`,
  `UniformSpace.exists_metricSpace_uniformity_eq_iff_t2_isCountablyGenerated`,
  `UniformSpace.isCountablyGenerated_uniformity_iff_exists_countable_basis`: uniform compactness,
  pseudometrization, metrization, and countable filterbase characterization of countably generated
  uniformities.
- `TotallyBounded.exists_kelleySubnet_isCauchyNet`,
  `TotallyBounded.exists_kelleySubnet_isCauchyNet_nat`: every Moore--Smith net (and sequence) in a
  totally bounded uniform space admits a Cauchy Kelley subnet.
- `UniformSpace.t2Space_and_ker_uniformity_real`, `UniformSpace.not_totallyBounded_univ_real`,
  `UniformSpace.not_compactSpace_real_of_uniform`,
  `UniformSpace.completeSpace_and_exists_countable_uniformity_basis_real`,
  `UniformSpace.unitInterval_separated_totallyBounded_complete_compact`,
  `UniformSpace.isCauchyNet_sqrtTwoApproxRat`, `UniformSpace.not_isNetTendsto_sqrtTwoApproxRat`,
  `UniformSpace.not_completeSpace_and_not_compactSpace_rat`,
  `UniformSpace.isCountablyGenerated_uniformity_empty_and_no_filterbase`: concrete witnesses on
  $\mathbb{R}$, $[0, 1]$, $\mathbb{Q}$, and $\emptyset$.

## Implementation notes

All public declarations live under `namespace PaperLib` inside a plain `public section`, with
targeted `@[expose]` applied only to definitions whose unfolding is part of the public API. All
proofs rely exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

- N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Hermann / Addison-Wesley, 1966.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, 1989, ISBN 3-88538-006-4.
- J. R. Isbell, *Uniform Spaces*, Mathematical Surveys 12, American Mathematical Society, 1964,
  doi:10.1090/surv/012.

## Tags

uniform space, Cauchy net, Cauchy prefilter, Kelley subnet, completeness, metrization
-/

public section

open Filter Set Topology

open scoped Uniformity

universe u v

namespace PaperLib

section SeparatedUniformSpaces

namespace UniformSpace

variable {X : Type*} [UniformSpace X]

/-- A uniform space is Hausdorff ($T_2$) if and only if any two points related by every entourage
are equal. -/
theorem t2Space_iff_uniformity :
    T2Space X ↔ ∀ x y : X, (∀ U ∈ 𝓤 X, (x, y) ∈ U) → x = y :=
  R1Space.t2Space_iff_t0Space.trans t0Space_iff_uniformity

/-- A uniform space is Hausdorff ($T_2$) if and only if the kernel of its uniformity filter
coincides with the diagonal $\Delta_X$. -/
theorem t2Space_iff_ker_uniformity : T2Space X ↔ (𝓤 X).ker = Set.diagonal X :=
  R1Space.t2Space_iff_t0Space.trans t0Space_iff_ker_uniformity

/-- A subset $s$ of a uniform space $X$ is open if and only if every point $x \in s$ has a
symmetric $U$-ball `SetRel.ball U x` contained in $s$ for some symmetric entourage
$U \in \mathcal{U}_X$. -/
theorem isOpen_iff_symm_ball_subset {s : Set X} :
    IsOpen s ↔ ∀ x ∈ s, ∃ U ∈ 𝓤 X, SetRel.IsSymm U ∧ SetRel.ball U x ⊆ s := by
  rw [_root_.isOpen_iff_ball_subset]
  refine forall₂_congr fun x _ ↦ ⟨?_, fun ⟨U, hU, _, hUx⟩ ↦ ⟨U, hU, hUx⟩⟩
  rintro ⟨U, hU, hUx⟩
  refine ⟨SetRel.symmetrize U, symmetrize_mem_uniformity hU, inferInstance, ?_⟩
  exact (SetRel.ball_mono SetRel.symmetrize_subset_self x).trans hUx

end UniformSpace

end SeparatedUniformSpaces

section TotalBoundednessCovers

namespace UniformSpace

private lemma exists_finite_choice_mem {X : Type*} {C : Set (Set X)} (hC : C.Finite) :
    ∃ t : Set X, t.Finite ∧ ∀ T ∈ C, T.Nonempty → ∃ y ∈ t, y ∈ T := by
  induction C, hC using Set.Finite.induction_on with
  | empty => exact ⟨∅, Set.finite_empty, fun _ h ↦ False.elim h⟩
  | @insert T C₀ _ _ ih =>
    obtain ⟨t, ht_fin, ht⟩ := ih
    by_cases hne : T.Nonempty
    · obtain ⟨y, hy⟩ := hne
      refine ⟨insert y t, ht_fin.insert y, fun A hA hAne ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hA with rfl | hAC
      · exact ⟨y, Set.mem_insert y t, hy⟩
      · obtain ⟨z, hzt, hzA⟩ := ht A hAC hAne
        exact ⟨z, Set.mem_insert_of_mem y hzt, hzA⟩
    · refine ⟨t, ht_fin, fun A hA hAne ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hA with rfl | hAC
      · exact False.elim (hne hAne)
      · exact ht A hAC hAne

variable {X : Type*} [UniformSpace X]

/-- A subset $S \subseteq X$ of a uniform space is totally bounded if and only if for every
entourage $U \in \mathcal{U}_X$ there is a finite family $C$ of subsets covering $S$ such that
$T \times T \subseteq U$ for every $T \in C$. -/
theorem totallyBounded_iff_exists_finite_cover_prod_subset {S : Set X} :
    TotallyBounded S ↔
      ∀ U ∈ 𝓤 X, ∃ C : Set (Set X), C.Finite ∧ S ⊆ ⋃₀ C ∧ ∀ T ∈ C, T ×ˢ T ⊆ U := by
  constructor
  · intro hS U hU
    obtain ⟨V, hV, hV_symm, hVV⟩ := comp_symm_of_uniformity hU
    obtain ⟨t, ht_fin, ht_cov⟩ := hS V hV
    refine ⟨(fun y : X ↦ {x : X | (x, y) ∈ V}) '' t, ht_fin.image _, fun x hx ↦ ?_, ?_⟩
    · obtain ⟨y, hy_t, hxy⟩ := Set.mem_iUnion₂.mp (ht_cov hx)
      exact Set.mem_sUnion.mpr ⟨{x : X | (x, y) ∈ V}, Set.mem_image_of_mem _ hy_t, hxy⟩
    · rintro T ⟨y, _, rfl⟩ ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩; exact hVV ⟨y, hx₁, hV_symm hx₂⟩
  · intro hC U hU
    obtain ⟨C, hC_fin, hSC, hTU⟩ := hC U hU
    obtain ⟨t, ht_fin, ht⟩ := exists_finite_choice_mem hC_fin
    refine ⟨t, ht_fin, fun x hx ↦ ?_⟩
    obtain ⟨T, hTC, hxT⟩ := Set.mem_sUnion.mp (hSC hx)
    obtain ⟨y, hyt, hyT⟩ := ht T hTC ⟨x, hxT⟩
    exact Set.mem_iUnion₂.mpr ⟨y, hyt, hTU T hTC ⟨hxT, hyT⟩⟩

/-- Exact-union variant of
`PaperLib.UniformSpace.totallyBounded_iff_exists_finite_cover_prod_subset`, requiring
$S = \bigcup_{T \in C} T$. -/
theorem totallyBounded_iff_exists_finite_sUnion_eq_prod_subset {S : Set X} :
    TotallyBounded S ↔
      ∀ U ∈ 𝓤 X, ∃ C : Set (Set X), C.Finite ∧ S = ⋃₀ C ∧ ∀ T ∈ C, T ×ˢ T ⊆ U := by
  rw [totallyBounded_iff_exists_finite_cover_prod_subset]
  constructor
  · intro hC U hU
    obtain ⟨C, hC_fin, hSC, hTU⟩ := hC U hU
    refine ⟨(fun T : Set X ↦ S ∩ T) '' C, hC_fin.image _, ?_, ?_⟩
    · refine Set.Subset.antisymm (fun x hx ↦ ?_) (fun x ⟨_, ⟨T, _, rfl⟩, hxS, _⟩ ↦ hxS)
      obtain ⟨T, hTC, hxT⟩ := Set.mem_sUnion.mp (hSC hx)
      exact Set.mem_sUnion.mpr ⟨S ∩ T, Set.mem_image_of_mem _ hTC, hx, hxT⟩
    · rintro _ ⟨T, hTC, rfl⟩ ⟨x₁, x₂⟩ ⟨⟨_, hx₁⟩, ⟨_, hx₂⟩⟩; exact hTU T hTC ⟨hx₁, hx₂⟩
  · intro hC U hU; obtain ⟨C, hC_fin, hSeq, hTU⟩ := hC U hU; exact ⟨C, hC_fin, hSeq.subset, hTU⟩

end UniformSpace

end TotalBoundednessCovers

section CauchyPrefiltersAndAgglomeration

namespace Filterbase

variable {X : Type*} [TopologicalSpace X]

/-- The *limit set* of a family $\mathcal{B} \subseteq \mathcal{P}(X)$ in a topological space
$X$, consisting of all $x \in X$ such that `Filter.generate B ≤ 𝓝 x`. -/
@[expose] def limit (B : Set (Set X)) : Set X := {x : X | Filter.generate B ≤ 𝓝 x}

/-- Definitional unfolding of `PaperLib.Filterbase.limit`. -/
lemma limit_def (B : Set (Set X)) : limit B = {x : X | Filter.generate B ≤ 𝓝 x} := rfl

/-- Membership characterization for `PaperLib.Filterbase.limit`. -/
@[simp, grind =]
lemma mem_limit_iff {B : Set (Set X)} {x : X} : x ∈ limit B ↔ Filter.generate B ≤ 𝓝 x := Iff.rfl

/-- The *agglomeration set* (cluster-point set) of a family $\mathcal{B} \subseteq \mathcal{P}(X)$
in a topological space $X$, defined as $\bigcap_{A \in \mathcal{B}} \overline{A}$. -/
@[expose] def agglomeration (B : Set (Set X)) : Set X := ⋂ A ∈ B, closure A

/-- Definitional unfolding of `PaperLib.Filterbase.agglomeration`. -/
lemma agglomeration_def (B : Set (Set X)) : agglomeration B = ⋂ A ∈ B, closure A := rfl

/-- Membership characterization for `PaperLib.Filterbase.agglomeration`:
$x \in \mathrm{agglomeration}(\mathcal{B}) \iff \forall A \in \mathcal{B},\ x \in \overline{A}$. -/
@[grind =]
lemma mem_agglomeration_iff {B : Set (Set X)} {x : X} :
    x ∈ agglomeration B ↔ ∀ A ∈ B, x ∈ closure A := by simp only [agglomeration, Set.mem_iInter]

/-- For a filterbase $\mathcal{B}$ on a topological space $X$, a point $x \in X$ belongs to
`PaperLib.Filterbase.agglomeration B` if and only if `ClusterPt x (Filter.generate B)`. -/
theorem mem_agglomeration_iff_clusterPt {B : Set (Set X)} (hB : IsFilterbase B) {x : X} :
    x ∈ agglomeration B ↔ ClusterPt x (Filter.generate B) := by
  rw [mem_agglomeration_iff, clusterPt_iff_nonempty]
  have hdir := isFilterbase_iff.mp hB
  constructor
  · intro hAgg U hU S hS
    obtain ⟨A, hAB, hAS⟩ := (_root_.Filterbase.mem_generate_iff_of_directed hdir.1 hdir.2.2).mp hS
    obtain ⟨y, hyU, hyA⟩ := mem_closure_iff_nhds.mp (hAgg A hAB) U hU
    exact ⟨y, hyU, hAS hyA⟩
  · intro hClus A hAB
    rw [mem_closure_iff_nhds]; exact fun _ hU ↦ hClus hU (Filter.mem_generate_of_mem hAB)

/-- For a filterbase $\mathcal{B}$ on a topological space $X$, `PaperLib.Filterbase.agglomeration B`
equals `{x : X | ClusterPt x (Filter.generate B)}`. -/
theorem agglomeration_eq_setOf_clusterPt {B : Set (Set X)} (hB : IsFilterbase B) :
    agglomeration B = {x : X | ClusterPt x (Filter.generate B)} :=
  Set.ext fun _ ↦ mem_agglomeration_iff_clusterPt hB

/-- Every limit point of a filterbase $\mathcal{B}$ belongs to its agglomeration set. -/
theorem limit_subset_agglomeration {B : Set (Set X)} (hB : IsFilterbase B) :
    limit B ⊆ agglomeration B := fun _ hx ↦
  have := hB.neBot_generate
  (mem_agglomeration_iff_clusterPt hB).mpr (ClusterPt.of_le_nhds (mem_limit_iff.mp hx))

end Filterbase

namespace UniformSpace

variable {X : Type*} [UniformSpace X]

/-- A family $\mathcal{B} \subseteq \mathcal{P}(X)$ in a uniform space $X$ is a *Cauchy
prefilter* (`PaperLib.UniformSpace.IsCauchyPrefilter`) if $\mathcal{B}$ is a filterbase and
every entourage $U \in \mathcal{U}_X$ contains $A \times A$ for some $A \in \mathcal{B}$. -/
@[expose] def IsCauchyPrefilter (B : Set (Set X)) : Prop :=
  IsFilterbase B ∧ ∀ U ∈ 𝓤 X, ∃ A ∈ B, A ×ˢ A ⊆ U

/-- Definitional unfolding of `PaperLib.UniformSpace.IsCauchyPrefilter`. -/
lemma isCauchyPrefilter_def (B : Set (Set X)) :
    IsCauchyPrefilter B = (IsFilterbase B ∧ ∀ U ∈ 𝓤 X, ∃ A ∈ B, A ×ˢ A ⊆ U) := rfl

/-- Characterization of `PaperLib.UniformSpace.IsCauchyPrefilter`. -/
@[grind =]
lemma isCauchyPrefilter_iff {B : Set (Set X)} :
    IsCauchyPrefilter B ↔ IsFilterbase B ∧ ∀ U ∈ 𝓤 X, ∃ A ∈ B, A ×ˢ A ⊆ U := Iff.rfl

/-- Every Cauchy prefilter is a filterbase. -/
lemma IsCauchyPrefilter.isFilterbase {B : Set (Set X)} (hB : IsCauchyPrefilter B) :
    IsFilterbase B := hB.1

/-- Every Cauchy prefilter contains sets of arbitrarily small product square. -/
lemma IsCauchyPrefilter.exists_prod_subset {B : Set (Set X)} (hB : IsCauchyPrefilter B)
    {U : Set (X × X)} (hU : U ∈ 𝓤 X) : ∃ A ∈ B, A ×ˢ A ⊆ U := hB.2 U hU

/-- A family $\mathcal{B} \subseteq \mathcal{P}(X)$ is a Cauchy prefilter if and only if it is
a filterbase whose generated product filter $\mathrm{Filter.generate}\,\mathcal{B} \times^s
\mathrm{Filter.generate}\,\mathcal{B}$ refines $\mathcal{U}_X$ (equivalently, every entourage
$U \in \mathcal{U}_X$ lies in $\mathrm{Filter.generate}\,\mathcal{B} \times^s
\mathrm{Filter.generate}\,\mathcal{B}$). -/
theorem isCauchyPrefilter_iff_uniformity_le_generate_prod {B : Set (Set X)} :
    IsCauchyPrefilter B ↔ IsFilterbase B ∧ Filter.generate B ×ˢ Filter.generate B ≤ 𝓤 X := by
  rw [isCauchyPrefilter_iff]
  refine and_congr_right fun hB ↦ ?_
  have hdir := isFilterbase_iff.mp hB
  constructor
  · intro h U hU
    obtain ⟨A, hAB, hAU⟩ := h U hU
    exact Filter.mem_of_superset
      (Filter.prod_mem_prod (Filter.mem_generate_of_mem hAB) (Filter.mem_generate_of_mem hAB)) hAU
  · intro hle U hU
    obtain ⟨S₁, hS₁, S₂, hS₂, hSU⟩ := Filter.mem_prod_iff.mp (hle hU)
    obtain ⟨A₁, hA₁B, hA₁S⟩ :=
      (_root_.Filterbase.mem_generate_iff_of_directed hdir.1 hdir.2.2).mp hS₁
    obtain ⟨A₂, hA₂B, hA₂S⟩ :=
      (_root_.Filterbase.mem_generate_iff_of_directed hdir.1 hdir.2.2).mp hS₂
    obtain ⟨A₃, hA₃B, hA₃₁₂⟩ := hdir.2.2 hA₁B hA₂B
    exact ⟨A₃, hA₃B, (Set.prod_mono (hA₃₁₂.trans (Set.inter_subset_left.trans hA₁S))
      (hA₃₁₂.trans (Set.inter_subset_right.trans hA₂S))).trans hSU⟩

/-- A family $\mathcal{B} \subseteq \mathcal{P}(X)$ is a Cauchy prefilter if and only if it is
a filterbase and `Filter.generate B` is a `Cauchy` filter. -/
theorem isCauchyPrefilter_iff_cauchy_generate {B : Set (Set X)} :
    IsCauchyPrefilter B ↔ IsFilterbase B ∧ Cauchy (Filter.generate B) := by
  rw [isCauchyPrefilter_iff_uniformity_le_generate_prod]
  refine and_congr_right fun hB ↦ ?_
  have hne : (Filter.generate B).NeBot := hB.neBot_generate
  exact ⟨fun hle ↦ ⟨hne, hle⟩, fun hc ↦ hc.2⟩

/-- Any filterbase $\mathcal{C}$ containing a Cauchy prefilter $\mathcal{B}$ is itself a Cauchy
prefilter. -/
theorem IsCauchyPrefilter.mono_subset {B C : Set (Set X)} (hB : IsCauchyPrefilter B)
    (hC : IsFilterbase C) (hBC : B ⊆ C) : IsCauchyPrefilter C :=
  ⟨hC, fun _ hU ↦ let ⟨A, hAB, hAU⟩ := hB.exists_prod_subset hU; ⟨A, hBC hAB, hAU⟩⟩

end UniformSpace

namespace Filterbase

variable {X : Type*} [UniformSpace X]

/-- In a uniform space, the limit set and agglomeration set of any Cauchy prefilter coincide. -/
theorem limit_eq_agglomeration_of_isCauchyPrefilter {B : Set (Set X)}
    (hB : UniformSpace.IsCauchyPrefilter B) : limit B = agglomeration B := by
  have hc := (UniformSpace.isCauchyPrefilter_iff_cauchy_generate.mp hB).2
  ext x
  rw [mem_limit_iff, mem_agglomeration_iff_clusterPt hB.isFilterbase, le_nhds_iff_adhp_of_cauchy hc]

end Filterbase

namespace UniformSpace

variable {X : Type*} [UniformSpace X]

/-- Lemma $\mathrm{Cc}$: for any filterbase $\mathcal{B}$ on a uniform space $X$,
`PaperLib.Filterbase.limit B` is nonempty if and only if $\mathcal{B}$ is a Cauchy prefilter and
`PaperLib.Filterbase.agglomeration B` is nonempty. -/
theorem isCauchyPrefilter_and_agglomeration_nonempty_iff_limit_nonempty {B : Set (Set X)}
    (hB : IsFilterbase B) :
    (Filterbase.limit B).Nonempty ↔
      IsCauchyPrefilter B ∧ (Filterbase.agglomeration B).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    have hle : Filter.generate B ≤ 𝓝 x := Filterbase.mem_limit_iff.mp hx
    have hne : (Filter.generate B).NeBot := hB.neBot_generate
    exact ⟨isCauchyPrefilter_iff_cauchy_generate.mpr ⟨hB, cauchy_nhds.mono hle⟩, x,
      Filterbase.limit_subset_agglomeration hB hx⟩
  · rintro ⟨hBc, hAgg⟩; rwa [Filterbase.limit_eq_agglomeration_of_isCauchyPrefilter hBc]

end UniformSpace

end CauchyPrefiltersAndAgglomeration

section CauchyNetsAndCompleteness

namespace UniformSpace

variable {X : Type*} [UniformSpace X]

/-- A net $x : D \to X$ indexed by $(D, r)$ in a uniform space $X$ is a *Cauchy net*
(`PaperLib.UniformSpace.IsCauchyNet`) if $r$ is a Moore--Smith directed relation and for every
entourage $U \in \mathcal{U}_X$ there exists $d_0 \in D$ such that $(x(d_1), x(d_2)) \in U$
whenever $r\, d_1\, d_0$ and $r\, d_2\, d_0$. -/
@[expose] def IsCauchyNet {D : Type*} (r : D → D → Prop) (x : D → X) : Prop :=
  IsDirectedRel r ∧ ∀ U ∈ 𝓤 X, ∃ d₀ : D, ∀ d₁ d₂ : D, r d₁ d₀ → r d₂ d₀ → (x d₁, x d₂) ∈ U

/-- Definitional unfolding of `PaperLib.UniformSpace.IsCauchyNet`. -/
lemma isCauchyNet_def {D : Type*} (r : D → D → Prop) (x : D → X) :
    IsCauchyNet r x = (IsDirectedRel r ∧
      ∀ U ∈ 𝓤 X, ∃ d₀ : D, ∀ d₁ d₂ : D, r d₁ d₀ → r d₂ d₀ → (x d₁, x d₂) ∈ U) := rfl

/-- Characterization of `PaperLib.UniformSpace.IsCauchyNet`. -/
@[grind =]
lemma isCauchyNet_iff {D : Type*} {r : D → D → Prop} {x : D → X} :
    IsCauchyNet r x ↔ IsDirectedRel r ∧
      ∀ U ∈ 𝓤 X, ∃ d₀ : D, ∀ d₁ d₂ : D, r d₁ d₀ → r d₂ d₀ → (x d₁, x d₂) ∈ U := Iff.rfl

/-- The indexing relation of any Cauchy net is Moore--Smith directed. -/
lemma IsCauchyNet.isDirectedRel {D : Type*} {r : D → D → Prop} {x : D → X}
    (hx : IsCauchyNet r x) : IsDirectedRel r := hx.1

/-- Extracting a tail index witnessing entourage smallness for a Cauchy net. -/
lemma IsCauchyNet.exists_mem_uniformity {D : Type*} {r : D → D → Prop} {x : D → X}
    (hx : IsCauchyNet r x) {U : Set (X × X)} (hU : U ∈ 𝓤 X) :
    ∃ d₀ : D, ∀ d₁ d₂ : D, r d₁ d₀ → r d₂ d₀ → (x d₁, x d₂) ∈ U := hx.2 U hU

/-- The *tail prefilter* of a map $x : D \to X$ along a binary relation $r$ on $D$, consisting of
all tail images $\{x(d) \mid r\, d\, d_0\}$ as $d_0$ ranges over $D$. -/
@[expose] def netTailPrefilter {D X : Type*} (r : D → D → Prop) (x : D → X) : Set (Set X) :=
  Set.range fun d₀ : D ↦ {y : X | ∃ d : D, r d d₀ ∧ x d = y}

/-- Definitional unfolding of `PaperLib.UniformSpace.netTailPrefilter`. -/
lemma netTailPrefilter_def {D X : Type*} (r : D → D → Prop) (x : D → X) :
    netTailPrefilter r x = Set.range fun d₀ : D ↦ {y : X | ∃ d : D, r d d₀ ∧ x d = y} := rfl

/-- Membership characterization for `PaperLib.UniformSpace.netTailPrefilter`. -/
@[grind =]
lemma mem_netTailPrefilter_iff {D X : Type*} {r : D → D → Prop} {x : D → X} {S : Set X} :
    S ∈ netTailPrefilter r x ↔ ∃ d₀ : D, {y : X | ∃ d : D, r d d₀ ∧ x d = y} = S := Iff.rfl

/-- When $r$ is a Moore--Smith directed relation on $D$, `netTailPrefilter r x` is a filterbase on
$X$. -/
theorem isFilterbase_netTailPrefilter {D X : Type*} {r : D → D → Prop}
    (hr : IsDirectedRel r) (x : D → X) : IsFilterbase (netTailPrefilter r x) := by
  refine isFilterbase_iff.mpr ⟨?_, ?_, ?_⟩
  · obtain ⟨d₀⟩ := hr.nonempty; exact ⟨_, ⟨d₀, rfl⟩⟩
  · rintro ⟨d₀, hd₀⟩; dsimp only at hd₀
    obtain ⟨d₁, hd₁, _⟩ := hr.directed d₀ d₀; exact hd₀.subset ⟨d₁, hd₁, rfl⟩
  · rintro S₁ ⟨d₁, rfl⟩ S₂ ⟨d₂, rfl⟩
    obtain ⟨d₃, hd₃₁, hd₃₂⟩ := hr.directed d₁ d₂
    refine ⟨{y : X | ∃ d : D, r d d₃ ∧ x d = y}, ⟨d₃, rfl⟩, ?_⟩
    rintro y ⟨d, hd, rfl⟩; exact ⟨⟨d, hr.trans hd hd₃₁, rfl⟩, ⟨d, hr.trans hd hd₃₂, rfl⟩⟩

/-- For a Moore--Smith directed relation $r$, the filter generated by `netTailPrefilter r x`
coincides with `netFilter r x`. -/
theorem generate_netTailPrefilter_eq_netFilter {D X : Type*} {r : D → D → Prop}
    (hr : IsDirectedRel r) (x : D → X) :
    Filter.generate (netTailPrefilter r x) = netFilter r x := by
  have hB := isFilterbase_iff.mp (isFilterbase_netTailPrefilter hr x)
  ext A
  rw [_root_.Filterbase.mem_generate_iff_of_directed hB.1 hB.2.2, mem_netFilter_iff hr]
  constructor
  · rintro ⟨_, ⟨d₀, rfl⟩, hSub⟩; exact ⟨d₀, fun d hd ↦ hSub ⟨d, hd, rfl⟩⟩
  · rintro ⟨d₀, hd₀⟩; refine ⟨{y : X | ∃ d : D, r d d₀ ∧ x d = y}, ⟨d₀, rfl⟩, ?_⟩
    rintro y ⟨d, hd, rfl⟩; exact hd₀ d hd

/-- For a Moore--Smith directed relation $r$, the limit set of `netTailPrefilter r x` coincides
with the set of net limits of $(r, x)$. -/
theorem limit_netTailPrefilter_eq_setOf_isNetTendsto {D X : Type*} [TopologicalSpace X]
    {r : D → D → Prop} (hr : IsDirectedRel r) (x : D → X) :
    Filterbase.limit (netTailPrefilter r x) = {a : X | IsNetTendsto r x a} := by
  ext a; rw [Filterbase.mem_limit_iff, generate_netTailPrefilter_eq_netFilter hr x,
    Set.mem_ofPred_eq, isNetTendsto_iff_netFilter_le hr]

/-- For a Moore--Smith directed relation $r$, the agglomeration set of `netTailPrefilter r x`
coincides with the set of cluster points of $(r, x)$. -/
theorem agglomeration_netTailPrefilter_eq_setOf_isNetClusterPt {D X : Type*} [TopologicalSpace X]
    {r : D → D → Prop} (hr : IsDirectedRel r) (x : D → X) :
    Filterbase.agglomeration (netTailPrefilter r x) = {a : X | IsNetClusterPt r x a} := by
  ext a; rw [Filterbase.mem_agglomeration_iff_clusterPt (isFilterbase_netTailPrefilter hr x),
    generate_netTailPrefilter_eq_netFilter hr x, Set.mem_ofPred_eq, isNetClusterPt_iff_clusterPt hr]

/-- For a Moore--Smith directed relation $r$, $(r, x)$ is a Cauchy net if and only if its tail
prefilter `netTailPrefilter r x` is a Cauchy prefilter. -/
theorem isCauchyNet_iff_isCauchyPrefilter_netTailPrefilter {D : Type*} {r : D → D → Prop}
    (hr : IsDirectedRel r) {x : D → X} :
    IsCauchyNet r x ↔ IsCauchyPrefilter (netTailPrefilter r x) := by
  rw [isCauchyNet_iff, isCauchyPrefilter_iff]
  refine ⟨fun ⟨_, hU⟩ ↦ ⟨isFilterbase_netTailPrefilter hr x, fun U hU_mem ↦ ?_⟩,
    fun ⟨_, hU⟩ ↦ ⟨hr, fun U hU_mem ↦ ?_⟩⟩
  · obtain ⟨d₀, hd₀⟩ := hU U hU_mem
    refine ⟨{y : X | ∃ d : D, r d d₀ ∧ x d = y}, ⟨d₀, rfl⟩, ?_⟩
    rintro ⟨_, _⟩ ⟨⟨d₁, hd₁, rfl⟩, ⟨d₂, hd₂, rfl⟩⟩; exact hd₀ d₁ d₂ hd₁ hd₂
  · obtain ⟨_, ⟨d₀, rfl⟩, hSub⟩ := hU U hU_mem
    exact ⟨d₀, fun d₁ d₂ hd₁ hd₂ ↦ hSub ⟨⟨d₁, hd₁, rfl⟩, ⟨d₂, hd₂, rfl⟩⟩⟩

/-- For a Moore--Smith directed relation $r$, $(r, x)$ is a Cauchy net if and only if its net
filter `netFilter r x` is a `Cauchy` filter. -/
theorem isCauchyNet_iff_cauchy_netFilter {D : Type*} {r : D → D → Prop}
    (hr : IsDirectedRel r) {x : D → X} : IsCauchyNet r x ↔ Cauchy (netFilter r x) := by
  rw [isCauchyNet_iff_isCauchyPrefilter_netTailPrefilter hr, isCauchyPrefilter_iff_cauchy_generate,
    generate_netTailPrefilter_eq_netFilter hr x]
  exact and_iff_right (isFilterbase_netTailPrefilter hr x)

/-- The tail prefilter of any Cauchy net is a Cauchy prefilter. -/
theorem IsCauchyNet.isCauchyPrefilter_netTailPrefilter {D : Type*} {r : D → D → Prop}
    {x : D → X} (hx : IsCauchyNet r x) : IsCauchyPrefilter (netTailPrefilter r x) :=
  (isCauchyNet_iff_isCauchyPrefilter_netTailPrefilter hx.isDirectedRel).mp hx

/-- The net filter of any Cauchy net is a `Cauchy` filter. -/
theorem IsCauchyNet.cauchy_netFilter {D : Type*} {r : D → D → Prop}
    {x : D → X} (hx : IsCauchyNet r x) : Cauchy (netFilter r x) :=
  (isCauchyNet_iff_cauchy_netFilter hx.isDirectedRel).mp hx

/-- For sequences $\mathbb{N} \to X$ ordered by `(· ≥ ·)`, being a Cauchy net coincides with
`CauchySeq`. -/
theorem isCauchyNet_nat_ge_iff_cauchySeq {x : ℕ → X} : IsCauchyNet (· ≥ ·) x ↔ CauchySeq x := by
  rw [isCauchyNet_iff_cauchy_netFilter isDirectedRel_nat_ge, CauchySeq, netFilter_def,
    directedTailFilter_nat_ge_eq_atTop]

/-- For a Cauchy net $(r, x)$, convergence to $a$ is equivalent to $a$ being a cluster point of
$(r, x)$. -/
theorem isNetTendsto_iff_isNetClusterPt_of_isCauchyNet {D : Type*} {r : D → D → Prop}
    {x : D → X} (hx : IsCauchyNet r x) {a : X} : IsNetTendsto r x a ↔ IsNetClusterPt r x a := by
  have hr := hx.isDirectedRel
  rw [isNetTendsto_iff_netFilter_le hr, isNetClusterPt_iff_clusterPt hr,
    le_nhds_iff_adhp_of_cauchy hx.cauchy_netFilter]

/-- For a Cauchy net $(r, x)$, the set of net limits coincides with the set of net cluster
points. -/
theorem setOf_isNetTendsto_eq_setOf_isNetClusterPt {D : Type*} {r : D → D → Prop}
    {x : D → X} (hx : IsCauchyNet r x) :
    {a : X | IsNetTendsto r x a} = {a : X | IsNetClusterPt r x a} :=
  Set.ext fun _ ↦ isNetTendsto_iff_isNetClusterPt_of_isCauchyNet hx

/-- A Moore--Smith net $(r, x)$ converges to some point in $X$ if and only if $(r, x)$ is a Cauchy
net and admits a cluster point in $X$. -/
theorem exists_isNetTendsto_iff_isCauchyNet_and_exists_isNetClusterPt {D : Type*}
    {r : D → D → Prop} (hr : IsDirectedRel r) {x : D → X} :
    (∃ a : X, IsNetTendsto r x a) ↔ IsCauchyNet r x ∧ ∃ a : X, IsNetClusterPt r x a := by
  have hL : (Filterbase.limit (netTailPrefilter r x)).Nonempty ↔
      ∃ a : X, IsNetTendsto r x a := by
    rw [limit_netTailPrefilter_eq_setOf_isNetTendsto hr x]; rfl
  have hA : (Filterbase.agglomeration (netTailPrefilter r x)).Nonempty ↔
      ∃ a : X, IsNetClusterPt r x a := by
    rw [agglomeration_netTailPrefilter_eq_setOf_isNetClusterPt hr x]; rfl
  rw [← hL, ← hA, isCauchyPrefilter_and_agglomeration_nonempty_iff_limit_nonempty
    (isFilterbase_netTailPrefilter hr x), isCauchyNet_iff_isCauchyPrefilter_netTailPrefilter hr]

/-- Theorem $\mathrm{Caus3}$ (prefilter form): a uniform space $X$ is complete if and only if
every Cauchy prefilter on $X$ has a nonempty limit set. -/
theorem completeSpace_iff_forall_isCauchyPrefilter_limit_nonempty :
    CompleteSpace X ↔ ∀ B : Set (Set X), IsCauchyPrefilter B → (Filterbase.limit B).Nonempty := by
  constructor
  · intro _ B hB; exact CompleteSpace.complete (isCauchyPrefilter_iff_cauchy_generate.mp hB).2
  · intro h; refine ⟨fun {f} hf ↦ ?_⟩
    have hfb : IsFilterbase f.sets := isFilterbase_iff.mpr ⟨⟨Set.univ, Filter.univ_mem⟩,
      hf.1.ne ∘ Filter.empty_mem_iff_bot.mp, fun _ h₁ _ h₂ ↦ ⟨_, Filter.inter_mem h₁ h₂, .rfl⟩⟩
    obtain ⟨x, hx⟩ :=
      h f.sets (isCauchyPrefilter_iff.mpr ⟨hfb, fun U hU ↦ (cauchy_iff.mp hf).2 U hU⟩)
    have hgen : Filter.generate f.sets = f :=
      le_antisymm (fun _ hA ↦ Filter.mem_generate_of_mem hA) (Filter.le_generate_iff.mpr Subset.rfl)
    exact ⟨x, hgen ▸ Filterbase.mem_limit_iff.mp hx⟩

end UniformSpace

/-- In a complete uniform space $X$, every Cauchy net $(r, x)$ indexed by an arbitrary type
$D : \mathrm{Type}\, v$ converges in $X$. -/
theorem CompleteSpace.isNetTendsto_of_isCauchyNet {X : Type u} [UniformSpace X]
    [CompleteSpace X] {D : Type v} {r : D → D → Prop} {x : D → X}
    (hx : UniformSpace.IsCauchyNet r x) : ∃ a : X, IsNetTendsto r x a := by
  obtain ⟨a, ha⟩ := CompleteSpace.complete hx.cauchy_netFilter
  exact ⟨a, (isNetTendsto_iff_netFilter_le hx.isDirectedRel).mpr ha⟩

namespace UniformSpace

/-- A uniform space $X : \mathrm{Type}\, u$ is complete if and only if every Cauchy net in $X$
indexed in $\mathrm{Type}\, u$ converges in $X$. -/
theorem completeSpace_iff_forall_isCauchyNet_tendsto {X : Type u} [UniformSpace X] :
    CompleteSpace X ↔
      ∀ {D : Type u} (r : D → D → Prop) (x : D → X),
        IsCauchyNet r x → ∃ a : X, IsNetTendsto r x a := by
  refine ⟨fun _ _ _ _ hx ↦ CompleteSpace.isNetTendsto_of_isCauchyNet hx, fun h ↦ ⟨fun {f} hf ↦ ?_⟩⟩
  have := hf.1
  have hnet : IsCauchyNet (filterNetRel f) (filterNet f) :=
    (isCauchyNet_iff_cauchy_netFilter (isDirectedRel_filterNetRel f)).mpr
      (by simpa [netFilter_filterNet] using hf)
  obtain ⟨a, ha⟩ := h (filterNetRel f) (filterNet f) hnet
  exact ⟨a, (isNetTendsto_filterNet_iff f a).mp ha⟩

end UniformSpace

end CauchyNetsAndCompleteness

section CompactnessAndMetrization

namespace UniformSpace

variable {X : Type*} [UniformSpace X]

/-- A uniform space $X$ is compact if and only if `Set.univ` is totally bounded and $X$ is
complete. -/
theorem compactSpace_iff_totallyBounded_and_completeSpace :
    CompactSpace X ↔ TotallyBounded (Set.univ : Set X) ∧ CompleteSpace X := by
  have hcomp : CompactSpace X ↔ IsCompact (Set.univ : Set X) := ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩
  rw [hcomp, isCompact_iff_totallyBounded_isComplete, completeSpace_iff_isComplete_univ]

/-- A uniform space admits a compatible `PseudoMetricSpace` structure inducing its uniformity if
and only if its uniformity filter `𝓤 X` is countably generated. -/
theorem exists_pseudoMetricSpace_uniformity_eq_iff_isCountablyGenerated :
    (∃ I : PseudoMetricSpace X, 𝓤[I.toUniformSpace] = 𝓤 X) ↔ (𝓤 X).IsCountablyGenerated := by
  constructor
  · rintro ⟨I, hI⟩; rw [← hI]; let _ : PseudoMetricSpace X := I; infer_instance
  · intro _; obtain ⟨I, hI⟩ := _root_.UniformSpace.metrizable_uniformity X
    exact ⟨I, congrArg (@uniformity X) hI⟩

/-- A uniform space admits a compatible `MetricSpace` structure inducing its uniformity if and
only if it is Hausdorff (`T2Space`) and its uniformity filter `𝓤 X` is countably generated. -/
theorem exists_metricSpace_uniformity_eq_iff_t2_isCountablyGenerated :
    (∃ I : MetricSpace X, 𝓤[I.toUniformSpace] = 𝓤 X) ↔
      T2Space X ∧ (𝓤 X).IsCountablyGenerated := by
  constructor
  · rintro ⟨I, hI⟩
    have hu : I.toUniformSpace = ‹UniformSpace X› := _root_.UniformSpace.ext hI
    have ht : I.toUniformSpace.toTopologicalSpace = ‹UniformSpace X›.toTopologicalSpace :=
      congrArg (@_root_.UniformSpace.toTopologicalSpace X) hu
    refine ⟨?_, ?_⟩
    · rw [← ht]; let _ : MetricSpace X := I; infer_instance
    · rw [← hI]; let _ : MetricSpace X := I; infer_instance
  · rintro ⟨_, _⟩; exact ⟨_root_.UniformSpace.metricSpace X, rfl⟩

/-- On a nonempty uniform space $X$, `𝓤 X` is countably generated if and only if there exists a
countable filterbase $\mathcal{B} \subseteq \mathcal{P}(X \times X)$ generating `𝓤 X`. -/
theorem isCountablyGenerated_uniformity_iff_exists_countable_basis [Nonempty X] :
    (𝓤 X).IsCountablyGenerated ↔
      ∃ B : Set (Set (X × X)), B.Countable ∧ IsFilterbase B ∧ Filter.generate B = 𝓤 X := by
  constructor
  · intro _
    obtain ⟨V, hV_basis, _⟩ := _root_.UniformSpace.has_seq_basis X
    refine ⟨Set.range V, Set.countable_range V, isFilterbase_iff.mpr ⟨⟨V 0, 0, rfl⟩, ?_, ?_⟩, ?_⟩
    · rintro ⟨n, hn⟩; obtain ⟨x⟩ := ‹Nonempty X›
      have hdiag : (x, x) ∈ V n := refl_mem_uniformity (hV_basis.mem n)
      rw [hn] at hdiag; exact hdiag
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      exact ⟨V (max m n), ⟨max m n, rfl⟩, Set.subset_inter
        (hV_basis.antitone (le_max_left m n)) (hV_basis.antitone (le_max_right m n))⟩
    · have hgen : 𝓤 X = Filter.generate {U : Set (X × X) | ∃ n : ℕ, True ∧ V n = U} :=
        hV_basis.toHasBasis.eq_generate
      have hset : {U : Set (X × X) | ∃ n : ℕ, True ∧ V n = U} = Set.range V := by
        ext U; simp only [Set.mem_ofPred_eq, true_and, Set.mem_range]
      rw [← hset, ← hgen]
  · rintro ⟨B, hB_cnt, _, hB_gen⟩; exact ⟨⟨B, hB_cnt, hB_gen.symm⟩⟩

end UniformSpace

end CompactnessAndMetrization

section CauchySubnetTheorem

/-- Every Moore--Smith net in a totally bounded uniform space $X : \mathrm{Type}\, u$ indexed by
$D : \mathrm{Type}\, v$ admits a Cauchy Kelley subnet indexed in $\mathrm{Type}\, (\max u\, v)$. -/
theorem TotallyBounded.exists_kelleySubnet_isCauchyNet {X : Type u} [UniformSpace X]
    (hX : TotallyBounded (Set.univ : Set X)) {D : Type v} {r : D → D → Prop}
    (hr : IsDirectedRel r) (x : D → X) :
    ∃ (B : Type (max u v)) (rB : B → B → Prop) (y : B → X),
      IsKelleySubnet rB y r x ∧ UniformSpace.IsCauchyNet rB y := by
  have hne_nf : (netFilter r x).NeBot := hr.neBot_netFilter x
  let U : Ultrafilter X := Ultrafilter.of (netFilter r x)
  have hU_le : (U : Filter X) ≤ netFilter r x := Ultrafilter.of_le (netFilter r x)
  have hU_cauchy : Cauchy (U : Filter X) :=
    totallyBounded_iff_ultrafilter.mp hX U (by rw [Filter.principal_univ]; exact le_top)
  have hex_mem : ∀ d₀ : D, ∀ A ∈ (U : Filter X), ∃ d : D, r d d₀ ∧ x d ∈ A := by
    intro d₀ A hA
    by_contra hnot
    push Not at hnot
    have hAcU : Aᶜ ∈ (U : Filter X) := hU_le ((mem_netFilter_iff hr).mpr ⟨d₀, hnot⟩)
    exact U.neBot'.ne
      (Filter.empty_mem_iff_bot.mp (Set.inter_compl_self A ▸ Filter.inter_mem hA hAcU))
  let B : Type (max u v) := {p : D × Set X // p.2 ∈ (U : Filter X) ∧ x p.1 ∈ p.2}
  let rB : B → B → Prop := fun p q ↦ r p.1.1 q.1.1 ∧ p.1.2 ⊆ q.1.2
  let φ : B → D := fun p ↦ p.1.1
  let y : B → X := fun p ↦ x p.1.1
  have hrB : IsDirectedRel rB := by
    refine isDirectedRel_iff.mpr ⟨?_, fun _ _ _ h₁ h₂ ↦ ⟨hr.trans h₁.1 h₂.1, h₁.2.trans h₂.2⟩, ?_⟩
    · obtain ⟨d₀⟩ := hr.nonempty
      exact ⟨⟨(d₀, Set.univ), Filter.univ_mem, trivial⟩⟩
    · intro p q
      obtain ⟨d₀, hd₀p, hd₀q⟩ := hr.directed p.1.1 q.1.1
      have hW : p.1.2 ∩ q.1.2 ∈ (U : Filter X) := Filter.inter_mem p.2.1 q.2.1
      obtain ⟨d, hd, hxd⟩ := hex_mem d₀ (p.1.2 ∩ q.1.2) hW
      exact ⟨⟨(d, p.1.2 ∩ q.1.2), hW, hxd⟩,
        ⟨hr.trans hd hd₀p, Set.inter_subset_left⟩, ⟨hr.trans hd hd₀q, Set.inter_subset_right⟩⟩
  have hφ : IsKelleySubnetMap rB r φ := by
    intro d
    obtain ⟨d₁, hd₁, _⟩ := hr.directed d d
    exact ⟨⟨(d₁, Set.univ), Filter.univ_mem, trivial⟩, fun b hb ↦ hr.trans hb.1 hd₁⟩
  have hcauchy : UniformSpace.IsCauchyNet rB y := by
    refine UniformSpace.isCauchyNet_iff.mpr ⟨hrB, fun V hV ↦ ?_⟩
    obtain ⟨A, hA, hAV⟩ := (cauchy_iff.mp hU_cauchy).2 V hV
    obtain ⟨d_any⟩ := hr.nonempty
    obtain ⟨d₀, _, hxd₀⟩ := hex_mem d_any A hA
    refine ⟨⟨(d₀, A), hA, hxd₀⟩, fun b₁ b₂ hb₁ hb₂ ↦ hAV ⟨hb₁.2 b₁.2.2, hb₂.2 b₂.2.2⟩⟩
  exact ⟨B, rB, y, isKelleySubnet_iff.mpr ⟨hrB, φ, fun _ ↦ rfl, hφ⟩, hcauchy⟩

/-- Specialization of `PaperLib.TotallyBounded.exists_kelleySubnet_isCauchyNet` to sequences
$x : \mathbb{N} \to X$ under `(· ≥ ·)`. -/
theorem TotallyBounded.exists_kelleySubnet_isCauchyNet_nat {X : Type u} [UniformSpace X]
    (hX : TotallyBounded (Set.univ : Set X)) (x : ℕ → X) :
    ∃ (B : Type u) (rB : B → B → Prop) (y : B → X),
      IsKelleySubnet rB y (· ≥ ·) x ∧ UniformSpace.IsCauchyNet rB y :=
  TotallyBounded.exists_kelleySubnet_isCauchyNet hX isDirectedRel_nat_ge x

end CauchySubnetTheorem

section Witnesses

namespace UniformSpace

/-- Euclidean $\mathbb{R}$ is Hausdorff and has uniformity kernel equal to the diagonal
$\Delta_{\mathbb{R}}$. -/
theorem t2Space_and_ker_uniformity_real : T2Space ℝ ∧ (𝓤 ℝ).ker = Set.diagonal ℝ :=
  ⟨inferInstance, t2Space_iff_ker_uniformity.mp inferInstance⟩

/-- $\mathbb{R}$ is not totally bounded, verified via
`PaperLib.UniformSpace.totallyBounded_iff_exists_finite_cover_prod_subset`. -/
theorem not_totallyBounded_univ_real : ¬ TotallyBounded (Set.univ : Set ℝ) := by
  rw [totallyBounded_iff_exists_finite_cover_prod_subset]
  intro hcov
  have hU : {p : ℝ × ℝ | |p.1 - p.2| < 1} ∈ 𝓤 ℝ :=
    Metric.mem_uniformity_dist.mpr ⟨1, zero_lt_one, fun {_ _} h ↦ h⟩
  obtain ⟨C, hC_fin, hC_cov, hC_sub⟩ := hcov _ hU
  obtain ⟨t, ht_fin, ht⟩ := exists_finite_choice_mem hC_fin
  obtain ⟨M, hM⟩ := ht_fin.bddAbove
  obtain ⟨T, hTC, hMT⟩ := Set.mem_sUnion.mp (hC_cov (Set.mem_univ (M + 1)))
  obtain ⟨y, hyt, hyT⟩ := ht T hTC ⟨M + 1, hMT⟩
  have hxy : (M + 1, y) ∈ {p : ℝ × ℝ | |p.1 - p.2| < 1} :=
    hC_sub T hTC (Set.mk_mem_prod hMT hyT)
  have hxy' : |M + 1 - y| < 1 := Set.mem_ofPred_eq.mp hxy
  linarith [abs_lt.mp hxy', hM hyt]

/-- $\mathbb{R}$ is not compact (`compactSpace_iff_totallyBounded_and_completeSpace`). -/
theorem not_compactSpace_real_of_uniform : ¬ CompactSpace ℝ := by
  rw [compactSpace_iff_totallyBounded_and_completeSpace]
  exact fun h ↦ not_totallyBounded_univ_real h.1

/-- Euclidean $\mathbb{R}$ is complete (every Cauchy prefilter converges) and admits an explicit
countable filterbase generating `𝓤 ℝ`. -/
theorem completeSpace_and_exists_countable_uniformity_basis_real :
    CompleteSpace ℝ ∧
      (∀ B : Set (Set ℝ), IsCauchyPrefilter B → (Filterbase.limit B).Nonempty) ∧
      ∃ B : Set (Set (ℝ × ℝ)), B.Countable ∧ IsFilterbase B ∧ Filter.generate B = 𝓤 ℝ :=
  ⟨inferInstance, completeSpace_iff_forall_isCauchyPrefilter_limit_nonempty.mp inferInstance,
    isCountablyGenerated_uniformity_iff_exists_countable_basis.mp inferInstance⟩

/-- Euclidean $\mathbb{R}$ admits a compatible `MetricSpace` inducing `𝓤 ℝ`. -/
theorem exists_metricSpace_real_uniformity :
    ∃ I : MetricSpace ℝ, 𝓤[I.toUniformSpace] = 𝓤 ℝ :=
  exists_metricSpace_uniformity_eq_iff_t2_isCountablyGenerated.mpr ⟨inferInstance, inferInstance⟩

/-- The unit interval $[0, 1]$ (`unitInterval`) is separated, totally bounded, complete, and
compact. -/
theorem unitInterval_separated_totallyBounded_complete_compact :
    T2Space unitInterval ∧
      (𝓤 unitInterval).ker = Set.diagonal unitInterval ∧
      TotallyBounded (Set.univ : Set unitInterval) ∧
      CompleteSpace unitInterval ∧
      CompactSpace unitInterval := by
  have hcomp : CompactSpace unitInterval := inferInstance
  have htb_comp := compactSpace_iff_totallyBounded_and_completeSpace.mp hcomp
  exact ⟨inferInstance, t2Space_iff_ker_uniformity.mp inferInstance, htb_comp.1, htb_comp.2, hcomp⟩

/-- Every Moore--Smith net in `unitInterval` admits a Cauchy Kelley subnet. -/
theorem forall_net_exists_kelleySubnet_isCauchyNet_unitInterval
    {D : Type v} {r : D → D → Prop} (hr : IsDirectedRel r) (x : D → unitInterval) :
    ∃ (B : Type v) (rB : B → B → Prop) (y : B → unitInterval),
      IsKelleySubnet rB y r x ∧ IsCauchyNet rB y :=
  TotallyBounded.exists_kelleySubnet_isCauchyNet
    unitInterval_separated_totallyBounded_complete_compact.2.2.1 hr x

/-- Rational approximations $q_n = \lfloor \sqrt{2(n+1)^2} \rfloor / (n + 1)$ to $\sqrt{2}$. -/
@[expose] def sqrtTwoApproxRat (n : ℕ) : ℚ :=
  (Nat.sqrt (2 * (n + 1) ^ 2) : ℚ) / (n + 1)

private lemma sqrtTwoApproxRat_nonneg (n : ℕ) : 0 ≤ sqrtTwoApproxRat n := by
  unfold sqrtTwoApproxRat; positivity

private lemma sqrtTwoApproxRat_sq_le (n : ℕ) : sqrtTwoApproxRat n ^ 2 ≤ 2 := by
  have hle : Nat.sqrt (2 * (n + 1) ^ 2) ^ 2 ≤ 2 * (n + 1) ^ 2 := by
    rw [sq]; exact Nat.sqrt_le _
  have hle_q : ((Nat.sqrt (2 * (n + 1) ^ 2) : ℚ)) ^ 2 ≤ 2 * ((n : ℚ) + 1) ^ 2 := by
    exact_mod_cast hle
  rw [sqrtTwoApproxRat, div_pow]
  exact (div_le_iff₀ (by positivity : (0 : ℚ) < ((n : ℚ) + 1) ^ 2)).mpr (by linarith)

private lemma two_lt_sqrtTwoApproxRat_add_inv_sq (n : ℕ) :
    2 < (sqrtTwoApproxRat n + 1 / ((n : ℚ) + 1)) ^ 2 := by
  have hlt : 2 * (n + 1) ^ 2 < (Nat.sqrt (2 * (n + 1) ^ 2) + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt (2 * (n + 1) ^ 2)
    nlinarith
  have hlt_q : (2 : ℚ) * ((n : ℚ) + 1) ^ 2 < ((Nat.sqrt (2 * (n + 1) ^ 2) : ℚ) + 1) ^ 2 := by
    exact_mod_cast hlt
  have hsum : sqrtTwoApproxRat n + 1 / ((n : ℚ) + 1) =
      ((Nat.sqrt (2 * (n + 1) ^ 2) : ℚ) + 1) / ((n : ℚ) + 1) := by
    unfold sqrtTwoApproxRat; ring
  rw [hsum, div_pow]
  exact (lt_div_iff₀ (by positivity : (0 : ℚ) < ((n : ℚ) + 1) ^ 2)).mpr hlt_q

private lemma two_dvd_of_sq_eq_two_mul {m k : ℕ} (h : m ^ 2 = 2 * k) : 2 ∣ m := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · exact Nat.dvd_of_mod_eq_zero hm
  · exfalso
    have hm1 : m = 2 * (m / 2) + 1 := by omega
    rw [hm1] at h
    have hmod : (2 * (m / 2) + 1) ^ 2 = 2 * (2 * (m / 2) ^ 2 + 2 * (m / 2)) + 1 := by ring
    omega

private lemma not_exists_rat_sq_eq_two : ¬ ∃ a : ℚ, a ^ 2 = 2 := by
  rintro ⟨a, ha⟩
  have hnum : (a.num : ℚ) ^ 2 = 2 * (a.den : ℚ) ^ 2 := by
    have hden0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    rw [← Rat.num_div_den a, div_pow] at ha
    field_simp [hden0] at ha
    linarith
  have hint : a.num ^ 2 = 2 * (a.den : ℤ) ^ 2 := by exact_mod_cast hnum
  have hnat : a.num.natAbs ^ 2 = 2 * a.den ^ 2 := by
    zify; rw [sq_abs, hint]
  obtain ⟨k, hk⟩ := two_dvd_of_sq_eq_two_mul hnat
  have h2_den_sq : a.den ^ 2 = 2 * k ^ 2 := by rw [hk] at hnat; linarith
  have hgcd : 2 ∣ Nat.gcd a.num.natAbs a.den :=
    Nat.dvd_gcd ⟨k, hk⟩ (two_dvd_of_sq_eq_two_mul h2_den_sq)
  rw [a.reduced] at hgcd
  exact Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one (by decide) hgcd

private lemma sqrtTwoApproxRat_sub_lt {m n N : ℕ} (hn : N ≤ n) :
    sqrtTwoApproxRat m < sqrtTwoApproxRat n + 1 / ((N : ℚ) + 1) := by
  have hsq : sqrtTwoApproxRat m ^ 2 < (sqrtTwoApproxRat n + 1 / ((n : ℚ) + 1)) ^ 2 :=
    lt_of_le_of_lt (sqrtTwoApproxRat_sq_le m) (two_lt_sqrtTwoApproxRat_add_inv_sq n)
  have h1 : sqrtTwoApproxRat m < sqrtTwoApproxRat n + 1 / ((n : ℚ) + 1) := by
    nlinarith [sqrtTwoApproxRat_nonneg m, sqrtTwoApproxRat_nonneg n,
      show (0 : ℚ) < 1 / ((n : ℚ) + 1) by positivity]
  have hinv : (1 : ℚ) / ((n : ℚ) + 1) ≤ 1 / ((N : ℚ) + 1) := by gcongr
  linarith

/-- The rational approximation sequence `sqrtTwoApproxRat` is a Cauchy net in $\mathbb{Q}$. -/
theorem isCauchyNet_sqrtTwoApproxRat : IsCauchyNet (· ≥ ·) sqrtTwoApproxRat := by
  rw [isCauchyNet_nat_ge_iff_cauchySeq, Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have habs_q : |sqrtTwoApproxRat m - sqrtTwoApproxRat n| < 1 / ((N : ℚ) + 1) :=
    abs_lt.mpr ⟨by linarith [sqrtTwoApproxRat_sub_lt (m := n) (n := m) hm],
      by linarith [sqrtTwoApproxRat_sub_lt (m := m) (n := n) hn]⟩
  have habs_r : |(sqrtTwoApproxRat m : ℝ) - sqrtTwoApproxRat n| < 1 / ((N : ℝ) + 1) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr habs_q
  rw [Rat.dist_eq]
  exact lt_trans habs_r hN

/-- The Cauchy sequence `sqrtTwoApproxRat` fails to converge to any $a \in \mathbb{Q}$. -/
theorem not_isNetTendsto_sqrtTwoApproxRat (a : ℚ) :
    ¬ IsNetTendsto (· ≥ ·) sqrtTwoApproxRat a := by
  intro ha
  have htend_sq_a : Filter.Tendsto (fun n ↦ sqrtTwoApproxRat n ^ 2) Filter.atTop (𝓝 (a ^ 2)) :=
    (continuous_pow 2).continuousAt.tendsto.comp (isNetTendsto_nat_ge_iff.mp ha)
  have htend_sq_2 : Filter.Tendsto (fun n ↦ sqrtTwoApproxRat n ^ 2) Filter.atTop (𝓝 (2 : ℚ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε (by norm_num : (0 : ℝ) < 5))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdiff : |sqrtTwoApproxRat n ^ 2 - 2| < 5 / ((n : ℚ) + 1) := by
      have h1 := sqrtTwoApproxRat_sq_le n
      have h2 := two_lt_sqrtTwoApproxRat_add_inv_sq n
      have h3 : sqrtTwoApproxRat n < 2 := by
        nlinarith [sqrtTwoApproxRat_nonneg n, h1]
      have hpos_sq : 1 / ((n : ℚ) + 1) ^ 2 ≤ 1 / ((n : ℚ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity : (0 : ℚ) < (n : ℚ) + 1)]; nlinarith
      have hexp : (sqrtTwoApproxRat n + 1 / ((n : ℚ) + 1)) ^ 2 =
          sqrtTwoApproxRat n ^ 2 + 2 * sqrtTwoApproxRat n / ((n : ℚ) + 1) +
            1 / ((n : ℚ) + 1) ^ 2 := by field_simp; ring
      have hmul : 2 * sqrtTwoApproxRat n / ((n : ℚ) + 1) < 4 / ((n : ℚ) + 1) := by gcongr; linarith
      have hadd5 : (4 : ℚ) / ((n : ℚ) + 1) + 1 / ((n : ℚ) + 1) = 5 / ((n : ℚ) + 1) := by ring
      rw [abs_of_nonpos (by linarith)]; linarith
    have hbound_n : (5 : ℝ) / ((n : ℝ) + 1) ≤ 5 / ((N : ℝ) + 1) := by gcongr
    have hbound_N : (5 : ℝ) / ((N : ℝ) + 1) < ε := by
      have h5 : (5 : ℝ) * (1 / ((N : ℝ) + 1)) = 5 / ((N : ℝ) + 1) := by ring
      linarith [hN]
    have hr : |(sqrtTwoApproxRat n : ℝ) ^ 2 - 2| < 5 / ((n : ℝ) + 1) := by
      simpa using (Rat.cast_lt (K := ℝ)).mpr hdiff
    rw [Rat.dist_eq]; push_cast
    exact lt_trans hr (lt_of_le_of_lt hbound_n hbound_N)
  exact not_exists_rat_sq_eq_two ⟨a, tendsto_nhds_unique htend_sq_a htend_sq_2⟩

/-- The tail prefilter of `sqrtTwoApproxRat` is a Cauchy prefilter on $\mathbb{Q}$. -/
theorem isCauchyPrefilter_netTailPrefilter_sqrtTwoApproxRat :
    IsCauchyPrefilter (netTailPrefilter (· ≥ ·) sqrtTwoApproxRat) :=
  isCauchyNet_sqrtTwoApproxRat.isCauchyPrefilter_netTailPrefilter

/-- The limit set of the tail prefilter of `sqrtTwoApproxRat` in $\mathbb{Q}$ is empty. -/
theorem limit_netTailPrefilter_sqrtTwoApproxRat_eq_empty :
    Filterbase.limit (netTailPrefilter (· ≥ ·) sqrtTwoApproxRat) = ∅ := by
  rw [limit_netTailPrefilter_eq_setOf_isNetTendsto isDirectedRel_nat_ge sqrtTwoApproxRat]
  ext a; simp [not_isNetTendsto_sqrtTwoApproxRat a]

/-- The agglomeration set of the tail prefilter of `sqrtTwoApproxRat` in $\mathbb{Q}$ is empty. -/
theorem agglomeration_netTailPrefilter_sqrtTwoApproxRat_eq_empty :
    Filterbase.agglomeration (netTailPrefilter (· ≥ ·) sqrtTwoApproxRat) = ∅ := by
  rw [← Filterbase.limit_eq_agglomeration_of_isCauchyPrefilter
    isCauchyPrefilter_netTailPrefilter_sqrtTwoApproxRat]
  exact limit_netTailPrefilter_sqrtTwoApproxRat_eq_empty

/-- $\mathbb{Q}$ is separated (`T2Space`) with uniformity kernel equal to $\Delta_{\mathbb{Q}}$. -/
theorem t2Space_and_ker_uniformity_rat : T2Space ℚ ∧ (𝓤 ℚ).ker = Set.diagonal ℚ :=
  ⟨inferInstance, t2Space_iff_ker_uniformity.mp inferInstance⟩

/-- $\mathbb{Q}$ is neither complete nor compact, deduced from `sqrtTwoApproxRat` via
`completeSpace_iff_forall_isCauchyNet_tendsto` and
`compactSpace_iff_totallyBounded_and_completeSpace`. -/
theorem not_completeSpace_and_not_compactSpace_rat : ¬ CompleteSpace ℚ ∧ ¬ CompactSpace ℚ := by
  have hnc : ¬ CompleteSpace ℚ := by
    rw [completeSpace_iff_forall_isCauchyNet_tendsto]
    intro h
    obtain ⟨a, ha⟩ := h (· ≥ ·) sqrtTwoApproxRat isCauchyNet_sqrtTwoApproxRat
    exact not_isNetTendsto_sqrtTwoApproxRat a ha
  refine ⟨hnc, ?_⟩
  rw [compactSpace_iff_totallyBounded_and_completeSpace]
  exact fun h ↦ hnc h.2

/-- Sharpness of `[Nonempty X]` in `isCountablyGenerated_uniformity_iff_exists_countable_basis`:
on `Empty`, `𝓤 Empty` is countably generated yet no filterbase generates `𝓤 Empty`. -/
theorem isCountablyGenerated_uniformity_empty_and_no_filterbase :
    (𝓤 Empty).IsCountablyGenerated ∧
      ¬ ∃ B : Set (Set (Empty × Empty)),
        B.Countable ∧ IsFilterbase B ∧ Filter.generate B = 𝓤 Empty := by
  refine ⟨inferInstance, ?_⟩
  rintro ⟨B, _, hB, hgen⟩
  have hbot : (Filter.generate B).NeBot := hB.neBot_generate
  have hemp : (∅ : Set (Empty × Empty)) ∈ 𝓤 Empty :=
    refl_le_uniformity fun p _ ↦ Empty.elim p.1
  rw [← hgen] at hemp
  exact hbot.ne (Filter.empty_mem_iff_bot.mp hemp)

/-- Non-vacuity separation witness: on $\mathbb{R}$, the upper-ray family $\{(n, \infty) \mid
n \in \mathbb{N}\}$ is a filterbase that is not a Cauchy prefilter. -/
theorem exists_nontrivial_filterbase_not_isCauchyPrefilter_real :
    ∃ B : Set (Set ℝ), IsFilterbase B ∧ ¬ IsCauchyPrefilter B := by
  let B : Set (Set ℝ) := Set.range fun n : ℕ ↦ Set.Ioi (n : ℝ)
  refine ⟨B, isFilterbase_iff.mpr ⟨⟨Set.Ioi ((0 : ℕ) : ℝ), 0, rfl⟩, ?_, ?_⟩, fun hBc ↦ ?_⟩
  · rintro ⟨n, hn⟩; dsimp only at hn
    have hmem : ((n : ℝ) + 1) ∈ Set.Ioi (n : ℝ) := Set.mem_Ioi.mpr (lt_add_one _)
    rw [hn] at hmem; exact hmem
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    refine ⟨Set.Ioi ((max m n : ℕ) : ℝ), ⟨max m n, rfl⟩, Set.subset_inter ?_ ?_⟩
    · exact fun x hx ↦ lt_of_le_of_lt (Nat.cast_le.mpr (le_max_left m n)) hx
    · exact fun x hx ↦ lt_of_le_of_lt (Nat.cast_le.mpr (le_max_right m n)) hx
  · have hU : {p : ℝ × ℝ | |p.1 - p.2| < 1} ∈ 𝓤 ℝ :=
      Metric.mem_uniformity_dist.mpr ⟨1, zero_lt_one, fun {_ _} h ↦ h⟩
    obtain ⟨_, ⟨n, rfl⟩, hsub⟩ := hBc.exists_prod_subset hU
    have hmem1 : ((n : ℝ) + 1) ∈ Set.Ioi (n : ℝ) := Set.mem_Ioi.mpr (by linarith)
    have hmem3 : ((n : ℝ) + 3) ∈ Set.Ioi (n : ℝ) := Set.mem_Ioi.mpr (by linarith)
    have hpair : (((n : ℝ) + 1), ((n : ℝ) + 3)) ∈ {p : ℝ × ℝ | |p.1 - p.2| < 1} :=
      hsub (Set.mk_mem_prod hmem1 hmem3)
    have hlt : |((n : ℝ) + 1) - ((n : ℝ) + 3)| < 1 := Set.mem_ofPred_eq.mp hpair
    norm_num at hlt

/-- Non-vacuity separation witness: on $\mathbb{R}$, the alternating sequence $n \mapsto (-1)^n$
admits cluster points without being a Cauchy net. -/
theorem exists_nontrivial_isNetClusterPt_not_isCauchyNet_real :
    ∃ x : ℕ → ℝ, (∃ a : ℝ, IsNetClusterPt (· ≥ ·) x a) ∧ ¬ IsCauchyNet (· ≥ ·) x := by
  let x : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n
  refine ⟨x, ⟨1, fun U hU n₀ ↦ ⟨2 * n₀, by omega, ?_⟩⟩, fun hc ↦ ?_⟩
  · have hx : x (2 * n₀) = 1 := by simp [x, pow_mul]
    rw [hx]; exact mem_of_mem_nhds hU
  · have hU : {p : ℝ × ℝ | |p.1 - p.2| < 1} ∈ 𝓤 ℝ :=
      Metric.mem_uniformity_dist.mpr ⟨1, zero_lt_one, fun {_ _} h ↦ h⟩
    obtain ⟨n₀, hn₀⟩ := hc.exists_mem_uniformity hU
    have hpair : |x (2 * n₀) - x (2 * n₀ + 1)| < 1 := Set.mem_ofPred_eq.mp
      (hn₀ (2 * n₀) (2 * n₀ + 1) (by omega) (by omega))
    have h0 : x (2 * n₀) = 1 := by simp [x, pow_mul]
    have h1 : x (2 * n₀ + 1) = -1 := by simp [x, pow_succ, pow_mul]
    rw [h0, h1] at hpair; norm_num at hpair

end UniformSpace

end Witnesses

end PaperLib
