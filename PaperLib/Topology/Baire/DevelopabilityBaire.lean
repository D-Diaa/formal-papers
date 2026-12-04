module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.Topology.Cardinal.Defs
public import PaperLib.Topology.Cardinal.Tightness
public import PaperLib.Topology.Compactification.Basic
public import PaperLib.Topology.Separation.Semiregular
public import PaperLib.Topology.Baire.BanachCategory

import PaperLib.Topology.Cardinal.Pondiczery
import PaperLib.Topology.Cardinal.ProductWeightCellularity
import PaperLib.Topology.Order.DedekindCompletion
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Separation.Regular

/-!
# Developability Number, Novák Number, and CDP-Baire Spaces

This module defines star collections and point stars, open partitions, the developability number
$\mathrm{dev}(X)$, the Novák number $\mathrm{Nov}(Y, X)$, the classes of $\mathrm{CDP}$-spaces,
$\mathrm{CDP}_0$-spaces, $\mathrm{CDP}$-nonmeager spaces, and $\mathrm{CDP}$-Baire spaces,
absolute $G_\tau$ spaces, and Tall's Baire category theorem under Martin's Axiom.

## Main declarations

- `TopologicalSpace.coverStarPoint`, `TopologicalSpace.coverStarUnion`,
  `TopologicalSpace.IsOpenPartition`, `TopologicalSpace.devBaseLocus`,
  `TopologicalSpace.developabilityNumber`, `TopologicalSpace.novakNumberOn`,
  `TopologicalSpace.novakNumber`: star neighborhoods, developability number, and Novák number.
- `TopologicalSpace.IsCDPSpace`, `TopologicalSpace.IsCDPZeroSpace`,
  `TopologicalSpace.IsCDPNonmeager`, `TopologicalSpace.IsCDPBaire`: countable developability
  properties and their Baire/nonmeager variants.
- `TopologicalSpace.IsGCardinalSet`, `TopologicalSpace.IsAbsoluteGCardinal`,
  `TopologicalSpace.continuum_le_novakNumber_of_isAbsoluteGCardinal`,
  `TopologicalSpace.isCDPSpace_of_isAbsoluteGCardinal`,
  `TopologicalSpace.isCDPSpace_pi_real_of_card_lt_continuum`: absolute $G_\tau$ spaces and
  Tall's theorem under `Cardinal.MartinsAxiomFull`.

## Axioms

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/
public section

open Filter Function Order Set Topology
open scoped Cardinal

universe u v

namespace TopologicalSpace

/-! ### 1. Stars, open partitions, developability number, Novák number, and CDP classes -/

section StarsAndCDPDefs

variable {X : Type u}

/-- The *star collection* $\mathrm{St}(x, \gamma) = \{U \in \gamma \mid x \in U\}$ of a point
$x \in X$ with respect to a family $\gamma$ of subsets of $X$. -/
def coverStarPoint (x : X) (γ : Set (Set X)) : Set (Set X) :=
  {U ∈ γ | x ∈ U}

theorem coverStarPoint_def (x : X) (γ : Set (Set X)) :
    coverStarPoint x γ = {U ∈ γ | x ∈ U} := by rfl

@[simp, grind =]
theorem mem_coverStarPoint_iff {x : X} {γ : Set (Set X)} {U : Set X} :
    U ∈ coverStarPoint x γ ↔ U ∈ γ ∧ x ∈ U := by rfl

/-- The *point star* $\mathrm{st}(x, \gamma) = \bigcup \mathrm{St}(x, \gamma)$ of a point $x \in X$
with respect to a family $\gamma$ of subsets of $X$. -/
def coverStarUnion (x : X) (γ : Set (Set X)) : Set X :=
  ⋃₀ coverStarPoint x γ

theorem coverStarUnion_def (x : X) (γ : Set (Set X)) :
    coverStarUnion x γ = ⋃₀ coverStarPoint x γ := by rfl

@[simp, grind =]
theorem mem_coverStarUnion_iff {x y : X} {γ : Set (Set X)} :
    y ∈ coverStarUnion x γ ↔ ∃ U ∈ γ, x ∈ U ∧ y ∈ U := by
  simp only [coverStarUnion_def, mem_sUnion, mem_coverStarPoint_iff]
  tauto

theorem mem_coverStarUnion_self {x : X} {γ : Set (Set X)} (hx : x ∈ ⋃₀ γ) :
    x ∈ coverStarUnion x γ := by
  rcases mem_sUnion.mp hx with ⟨U, hU, hxU⟩
  exact mem_coverStarUnion_iff.mpr ⟨U, hU, hxU, hxU⟩

theorem subset_coverStarUnion_of_mem {x : X} {γ : Set (Set X)} {U : Set X}
    (hU : U ∈ γ) (hx : x ∈ U) : U ⊆ coverStarUnion x γ :=
  fun _ hy ↦ mem_coverStarUnion_iff.mpr ⟨U, hU, hx, hy⟩

theorem coverStarUnion_eq_of_pairwiseDisjoint {x : X} {γ : Set (Set X)}
    (hpd : γ.Pairwise Disjoint) {U : Set X} (hU : U ∈ γ) (hx : x ∈ U) :
    coverStarUnion x γ = U := by
  refine Subset.antisymm (fun y hy ↦ ?_) (subset_coverStarUnion_of_mem hU hx)
  rcases mem_coverStarUnion_iff.mp hy with ⟨V, hV, hxV, hyV⟩
  by_cases hVU : V = U
  · exact hVU ▸ hyV
  · exact False.elim (Set.disjoint_left.mp (hpd hV hU hVU) hxV hx)

variable [TopologicalSpace X]

theorem isOpen_coverStarUnion {γ : Set (Set X)} (hγ : ∀ U ∈ γ, IsOpen U) (x : X) :
    IsOpen (coverStarUnion x γ) :=
  isOpen_sUnion fun U hU ↦ hγ U (mem_coverStarPoint_iff.mp hU).1

/-- A family $\gamma$ of subsets of a topological space $X$ is an *open partition* of $X$ if it is
an open cover of $X$ whose members are pairwise disjoint. -/
def IsOpenPartition (γ : Set (Set X)) : Prop :=
  γ.IsOpenCover ∧ γ.Pairwise Disjoint

theorem isOpenPartition_def (γ : Set (Set X)) :
    IsOpenPartition γ = (γ.IsOpenCover ∧ γ.Pairwise Disjoint) := by rfl

@[simp, grind =]
theorem isOpenPartition_iff {γ : Set (Set X)} :
    IsOpenPartition γ ↔ γ.IsOpenCover ∧ γ.Pairwise Disjoint := by rfl

theorem IsOpenPartition.isOpenCover {γ : Set (Set X)} (hγ : IsOpenPartition γ) :
    γ.IsOpenCover :=
  (isOpenPartition_iff.mp hγ).1

theorem IsOpenPartition.pairwiseDisjoint {γ : Set (Set X)} (hγ : IsOpenPartition γ) :
    γ.Pairwise Disjoint :=
  (isOpenPartition_iff.mp hγ).2

variable (X) in
/-- A topological space $X$ is *developable* if there exists a countable sequence
$(\gamma_n)_{n \in \mathbb{N}}$ of open covers of $X$ such that at every point $x \in X$, the point
stars $\{\mathrm{st}(x, \gamma_n) \mid n \in \mathbb{N}\}$ form a neighborhood basis at $x$. -/
def IsDevelopableSpace : Prop :=
  ∃ γ : ℕ → Set (Set X), (∀ n, (γ n).IsOpenCover) ∧
    ∀ x : X, (𝓝 x).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ coverStarUnion x (γ n))

variable (X) in
theorem isDevelopableSpace_def :
    IsDevelopableSpace X =
      (∃ γ : ℕ → Set (Set X), (∀ n, (γ n).IsOpenCover) ∧
        ∀ x : X, (𝓝 x).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ coverStarUnion x (γ n))) := by rfl

@[simp, grind =]
theorem isDevelopableSpace_iff :
    IsDevelopableSpace X ↔
      ∃ γ : ℕ → Set (Set X), (∀ n, (γ n).IsOpenCover) ∧
        ∀ x : X, (𝓝 x).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ coverStarUnion x (γ n)) := by rfl

variable (X) in
/-- Given a collection $\mathcal{G}$ of families of subsets of $X$, the *star-base locus*
$B(X, \mathcal{G})$ is the set of points $x \in X$ at which the family
$\{\mathrm{st}(x, \gamma) \mid \gamma \in \mathcal{G} \text{ and } x \in \bigcup \gamma\}$ forms a
neighborhood basis of $\mathcal{N}(x)$. -/
def devBaseLocus (𝒢 : Set (Set (Set X))) : Set X :=
  {x : X | (𝓝 x).HasBasis (fun γ : Set (Set X) ↦ γ ∈ 𝒢 ∧ x ∈ ⋃₀ γ) (coverStarUnion x)}

variable (X) in
theorem devBaseLocus_def (𝒢 : Set (Set (Set X))) :
    devBaseLocus X 𝒢 =
      {x : X | (𝓝 x).HasBasis (fun γ : Set (Set X) ↦ γ ∈ 𝒢 ∧ x ∈ ⋃₀ γ) (coverStarUnion x)} := by
  rfl

@[simp, grind =]
theorem mem_devBaseLocus_iff {𝒢 : Set (Set (Set X))} {x : X} :
    x ∈ devBaseLocus X 𝒢 ↔
      (𝓝 x).HasBasis (fun γ : Set (Set X) ↦ γ ∈ 𝒢 ∧ x ∈ ⋃₀ γ) (coverStarUnion x) := by rfl

/-- Explicit open-family characterization of membership in `devBaseLocus X 𝒢`: when every
$\gamma \in \mathcal{G}$ consists of open subsets of $X$, a point $x \in X$ belongs to
$B(X, \mathcal{G})$ if and only if every neighborhood $O \in \mathcal{N}(x)$ contains
$\mathrm{st}(x, \gamma)$ for some $\gamma \in \mathcal{G}$ with $x \in \bigcup \gamma$. -/
theorem mem_devBaseLocus_iff_forall_nhds {𝒢 : Set (Set (Set X))}
    (hopen : ∀ γ ∈ 𝒢, ∀ U ∈ γ, IsOpen U) {x : X} :
    x ∈ devBaseLocus X 𝒢 ↔
      ∀ O ∈ 𝓝 x, ∃ γ ∈ 𝒢, x ∈ ⋃₀ γ ∧ coverStarUnion x γ ⊆ O := by
  rw [mem_devBaseLocus_iff, Filter.hasBasis_iff]
  refine ⟨fun h O hO ↦ ?_, fun h O ↦ ⟨fun hO ↦ ?_, ?_⟩⟩
  · rcases (h O).mp hO with ⟨γ, ⟨hγ, hxγ⟩, hsub⟩
    exact ⟨γ, hγ, hxγ, hsub⟩
  · rcases h O hO with ⟨γ, hγ, hxγ, hsub⟩
    exact ⟨γ, ⟨hγ, hxγ⟩, hsub⟩
  · rintro ⟨γ, ⟨hγ, hxγ⟩, hsub⟩
    exact mem_of_superset
      ((isOpen_coverStarUnion (hopen γ hγ) x).mem_nhds (mem_coverStarUnion_self hxγ)) hsub

/-- `devBaseLocus` is monotone with respect to inclusion of open-family collections. -/
theorem devBaseLocus_mono {𝒢₁ 𝒢₂ : Set (Set (Set X))} (hsub : 𝒢₁ ⊆ 𝒢₂)
    (hopen : ∀ γ ∈ 𝒢₂, ∀ U ∈ γ, IsOpen U) :
    devBaseLocus X 𝒢₁ ⊆ devBaseLocus X 𝒢₂ := by
  intro x hx
  rw [mem_devBaseLocus_iff_forall_nhds hopen]
  rw [mem_devBaseLocus_iff_forall_nhds (fun γ hγ ↦ hopen γ (hsub hγ))] at hx
  intro O hO
  rcases hx O hO with ⟨γ, hγ, hxγ, hsubO⟩
  exact ⟨γ, hsub hγ, hxγ, hsubO⟩

variable (X) in
/-- The *developability number* $\mathrm{dev}(X)$ of a topological space $X$ is the minimum
cardinality $|\mathcal{G}|$ of a collection $\mathcal{G}$ of open covers of $X$ satisfying
$B(X, \mathcal{G}) = X$, valued in `WithTop Cardinal.{u}` (`⊤` if no such collection exists). -/
noncomputable def developabilityNumber : WithTop Cardinal.{u} :=
  ⨅ 𝒢 ∈ {𝒢 : Set (Set (Set X)) | (∀ γ ∈ 𝒢, γ.IsOpenCover) ∧ devBaseLocus X 𝒢 = Set.univ},
    (#𝒢 : WithTop Cardinal.{u})

variable (X) in
theorem developabilityNumber_def :
    developabilityNumber X =
      ⨅ 𝒢 ∈ {𝒢 : Set (Set (Set X)) | (∀ γ ∈ 𝒢, γ.IsOpenCover) ∧ devBaseLocus X 𝒢 = Set.univ},
        (#𝒢 : WithTop Cardinal.{u}) := by rfl

/-- Sharp cardinal upper-bound characterization of `developabilityNumber`:
$\mathrm{dev}(X) \le \kappa$ if and only if there exists a collection $\mathcal{G}$ of open covers
of $X$ with $|\mathcal{G}| \le \kappa$ and $B(X, \mathcal{G}) = X$. -/
@[simp]
theorem developabilityNumber_le_coe_iff {κ : Cardinal.{u}} :
    developabilityNumber X ≤ (κ : WithTop Cardinal.{u}) ↔
      ∃ 𝒢 : Set (Set (Set X)), (∀ γ ∈ 𝒢, γ.IsOpenCover) ∧ #𝒢 ≤ κ ∧
        devBaseLocus X 𝒢 = Set.univ := by
  refine ⟨fun hle ↦ ?_, fun ⟨𝒢, hcov, hcard, hloc⟩ ↦ ?_⟩
  · let S : Set Cardinal.{u} :=
      {#𝒢 | (𝒢 : Set (Set (Set X))) (_ : (∀ γ ∈ 𝒢, γ.IsOpenCover) ∧ devBaseLocus X 𝒢 = Set.univ)}
    rcases S.eq_empty_or_nonempty with hempty | hne
    · have htop : developabilityNumber X = ⊤ := by
        rw [developabilityNumber_def, iInf_eq_top]
        intro 𝒢
        rw [iInf_eq_top]
        intro h𝒢
        exact False.elim (Set.eq_empty_iff_forall_notMem.mp hempty #𝒢 ⟨𝒢, h𝒢, rfl⟩)
      rw [htop, top_le_iff] at hle
      exact absurd hle (WithTop.coe_ne_top (a := κ))
    · obtain ⟨𝒢₀, h𝒢₀, hcard₀⟩ := csInf_mem hne
      have hmin : ((sInf S : Cardinal.{u}) : WithTop Cardinal.{u}) ≤ developabilityNumber X := by
        rw [developabilityNumber_def]
        exact le_iInf₂ fun 𝒢 h𝒢 ↦
          WithTop.coe_le_coe.mpr (csInf_le (OrderBot.bddBelow S) ⟨𝒢, h𝒢, rfl⟩)
      exact ⟨𝒢₀, h𝒢₀.1, hcard₀.trans_le (WithTop.coe_le_coe.mp (hmin.trans hle)), h𝒢₀.2⟩
  · rw [developabilityNumber_def]
    exact (biInf_le (f := fun 𝒢 : Set (Set (Set X)) ↦ (#𝒢 : WithTop Cardinal.{u}))
      (show 𝒢 ∈ {𝒢 : Set (Set (Set X)) | (∀ γ ∈ 𝒢, γ.IsOpenCover) ∧ devBaseLocus X 𝒢 = Set.univ}
        from ⟨hcov, hloc⟩)).trans (WithTop.coe_le_coe.mpr hcard)

/-- Every developable space satisfies $\mathrm{dev}(X) \le \aleph_0$. -/
theorem IsDevelopableSpace.developabilityNumber_le_aleph0 (hX : IsDevelopableSpace X) :
    developabilityNumber X ≤ (Cardinal.aleph0 : WithTop Cardinal.{u}) := by
  rcases isDevelopableSpace_iff.mp hX with ⟨γ, hcov, hbas⟩
  rw [developabilityNumber_le_coe_iff]
  have hcard : #(Set.range γ) ≤ (Cardinal.aleph0 : Cardinal.{u}) :=
    Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_range γ)
  refine ⟨Set.range γ, ?_, hcard, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hcov n
  · ext x
    simp only [mem_univ, iff_true]
    rw [mem_devBaseLocus_iff_forall_nhds]
    · intro O hO
      rcases (Filter.hasBasis_iff.mp (hbas x) O).mp hO with ⟨n, -, hsub⟩
      exact ⟨γ n, mem_range_self n, (hcov n).sUnion_eq_univ ▸ mem_univ x, hsub⟩
    · rintro _ ⟨n, rfl⟩ U hU
      exact (hcov n).isOpen hU

/-- Every topological space $X$ with $\mathrm{dev}(X) \le \aleph_0$ is developable. -/
theorem isDevelopableSpace_of_developabilityNumber_le_aleph0
    (hX : developabilityNumber X ≤ (Cardinal.aleph0 : WithTop Cardinal.{u})) :
    IsDevelopableSpace X := by
  rcases developabilityNumber_le_coe_iff.mp hX with ⟨𝒢, hcov, hcard, hloc⟩
  have hcnt : 𝒢.Countable := Cardinal.le_aleph0_iff_set_countable.mp hcard
  rcases 𝒢.eq_empty_or_nonempty with rfl | hne
  · refine isDevelopableSpace_iff.mpr ⟨fun _ ↦ {Set.univ},
      fun _ ↦ Set.isOpenCover_singleton_univ X, fun x ↦ ?_⟩
    have hx : x ∈ devBaseLocus X ∅ := hloc.symm ▸ mem_univ x
    rw [mem_devBaseLocus_iff_forall_nhds (by simp)] at hx
    rcases hx Set.univ univ_mem with ⟨_, hmem, -⟩
    exact False.elim hmem
  · obtain ⟨γ, rfl⟩ := hcnt.exists_eq_range hne
    refine isDevelopableSpace_iff.mpr ⟨γ, fun n ↦ hcov (γ n) (mem_range_self n), fun x ↦ ?_⟩
    rw [Filter.hasBasis_iff]
    intro O
    have hx : x ∈ devBaseLocus X (Set.range γ) := hloc.symm ▸ mem_univ x
    rw [mem_devBaseLocus_iff_forall_nhds (fun _ hγ U hU ↦ (hcov _ hγ).isOpen hU)] at hx
    refine ⟨fun hO ↦ ?_, ?_⟩
    · rcases hx O hO with ⟨_, ⟨n, rfl⟩, -, hsub⟩
      exact ⟨n, trivial, hsub⟩
    · rintro ⟨n, -, hsub⟩
      have hopen_n := isOpen_coverStarUnion (fun U hU ↦ (hcov _ (mem_range_self n)).isOpen hU) x
      have hx_n := mem_coverStarUnion_self ((hcov _ (mem_range_self n)).sUnion_eq_univ ▸ mem_univ x)
      exact mem_of_superset (hopen_n.mem_nhds hx_n) hsub

/-- Characterization of developability via $\mathrm{dev}(X) \le \aleph_0$. -/
theorem isDevelopableSpace_iff_developabilityNumber_le_aleph0 :
    IsDevelopableSpace X ↔ developabilityNumber X ≤ (Cardinal.aleph0 : WithTop Cardinal.{u}) :=
  ⟨IsDevelopableSpace.developabilityNumber_le_aleph0,
    isDevelopableSpace_of_developabilityNumber_le_aleph0⟩

/-- Every pseudometrizable space is developable (witnessed by the covers of open balls of radius
$\frac{1}{n + 1}$). -/
theorem isDevelopableSpace_of_pseudoMetrizableSpace [PseudoMetrizableSpace X] :
    IsDevelopableSpace X := by
  let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  refine isDevelopableSpace_iff.mpr
    ⟨fun n ↦ Set.range (fun z : X ↦ Metric.ball z (1 / (n + 1 : ℝ))),
      fun n ↦ ⟨?_, ?_⟩, fun x ↦ ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact Metric.isOpen_ball
  · ext y
    simp only [mem_sUnion, mem_range, exists_exists_eq_and, mem_univ, iff_true]
    exact ⟨y, Metric.mem_ball_self (by positivity)⟩
  · rw [Filter.hasBasis_iff]
    intro O
    refine ⟨fun hO ↦ ?_, ?_⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hO
      obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
      refine ⟨n, trivial, fun y hy ↦ hball ?_⟩
      rcases mem_coverStarUnion_iff.mp hy with ⟨_, ⟨z, rfl⟩, hxz, hyz⟩
      rw [Metric.mem_ball] at hxz hyz ⊢
      have hpos : (0 : ℝ) < n + 1 := by positivity
      have hlt : 2 / (n + 1 : ℝ) < ε := by
        rw [div_lt_iff₀ hpos, ← div_lt_iff₀' hε]
        linarith
      calc dist y x ≤ dist y z + dist x z := dist_triangle_right y x z
        _ < 1 / (n + 1 : ℝ) + 1 / (n + 1 : ℝ) := add_lt_add hyz hxz
        _ = 2 / (n + 1 : ℝ) := by ring
        _ < ε := hlt
    · rintro ⟨n, -, hsub⟩
      have hopen_n : IsOpen (coverStarUnion x
          (Set.range fun z : X ↦ Metric.ball z (1 / (n + 1 : ℝ)))) :=
        isOpen_coverStarUnion (by rintro _ ⟨_, rfl⟩; exact Metric.isOpen_ball) x
      have hx_n : x ∈ coverStarUnion x (Set.range fun z : X ↦ Metric.ball z (1 / (n + 1 : ℝ))) :=
        mem_coverStarUnion_iff.mpr ⟨_, ⟨x, rfl⟩,
          Metric.mem_ball_self (by positivity), Metric.mem_ball_self (by positivity)⟩
      exact mem_of_superset (hopen_n.mem_nhds hx_n) hsub

/-- Every pseudometrizable space satisfies $\mathrm{dev}(X) \le \aleph_0$. -/
theorem developabilityNumber_le_aleph0_of_pseudoMetrizableSpace [PseudoMetrizableSpace X] :
    developabilityNumber X ≤ (Cardinal.aleph0 : WithTop Cardinal.{u}) :=
  isDevelopableSpace_of_pseudoMetrizableSpace.developabilityNumber_le_aleph0

/-- Every regular topological space $X$ satisfies $\mathrm{dev}(X) \le \max(\aleph_0, w(X))$. -/
theorem developabilityNumber_le_max_aleph0_topologicalWeight [RegularSpace X] :
    developabilityNumber X ≤
      ((max Cardinal.aleph0 (topologicalWeight X) : Cardinal.{u}) : WithTop Cardinal.{u}) := by
  obtain ⟨ℬ, hℬ_bas, hℬ_card⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight (X := X)
  rw [developabilityNumber_le_coe_iff]
  let P : Set (ℬ × ℬ) := {p : ℬ × ℬ | closure p.2.1 ⊆ p.1.1}
  let f : P → Set (Set X) := fun p ↦ {p.1.1.1, (closure p.1.2.1)ᶜ}
  have hf_cov : ∀ γ ∈ Set.range f, γ.IsOpenCover := by
    rintro _ ⟨⟨⟨B, V⟩, hBV⟩, rfl⟩
    change closure V.1 ⊆ B.1 at hBV
    refine ⟨?_, ?_⟩
    · intro U hU
      rcases mem_insert_iff.mp hU with rfl | hU'
      · exact hℬ_bas.isOpen B.2
      · rw [mem_singleton_iff.mp hU']
        exact isClosed_closure.isOpen_compl
    · ext x
      simp only [f, sUnion_insert, sUnion_singleton, mem_union, mem_compl_iff, mem_univ, iff_true]
      by_cases hx : x ∈ closure V.1
      · exact Or.inl (hBV hx)
      · exact Or.inr hx
  have hcard : #(Set.range f) ≤ max Cardinal.aleph0 (topologicalWeight X) := by
    calc #(Set.range f) ≤ #P := Cardinal.mk_range_le
      _ ≤ #(ℬ × ℬ) := Cardinal.mk_subtype_le _
      _ = #ℬ * #ℬ := by simp [Cardinal.mk_prod]
      _ ≤ max Cardinal.aleph0 #ℬ * max Cardinal.aleph0 #ℬ :=
          mul_le_mul' (le_max_right _ _) (le_max_right _ _)
      _ = max Cardinal.aleph0 #ℬ := Cardinal.mul_eq_self (le_max_left _ _)
      _ = max Cardinal.aleph0 (topologicalWeight X) := by rw [hℬ_card]
  refine ⟨Set.range f, hf_cov, hcard, ?_⟩
  ext x
  simp only [mem_univ, iff_true]
  rw [mem_devBaseLocus_iff_forall_nhds (fun γ hγ U hU ↦ (hf_cov γ hγ).isOpen hU)]
  intro O hO
  obtain ⟨B, hBℬ, hxB, hBO⟩ := hℬ_bas.exists_subset_of_mem_open
    (mem_of_mem_nhds (interior_mem_nhds.mpr hO)) isOpen_interior
  obtain ⟨W, hW_nhds, hW_cl, hWB⟩ :=
    exists_mem_nhds_isClosed_subset ((hℬ_bas.isOpen hBℬ).mem_nhds hxB)
  obtain ⟨V, hVℬ, hxV, hVW⟩ := hℬ_bas.exists_subset_of_mem_open
    (mem_of_mem_nhds (interior_mem_nhds.mpr hW_nhds)) isOpen_interior
  have hclVB : closure V ⊆ B :=
    (hW_cl.closure_subset_iff.mpr (hVW.trans interior_subset)).trans hWB
  let p : P := ⟨(⟨B, hBℬ⟩, ⟨V, hVℬ⟩), hclVB⟩
  refine ⟨f p, mem_range_self p, (hf_cov (f p) (mem_range_self p)).sUnion_eq_univ ▸ mem_univ x, ?_⟩
  intro y hy
  rcases mem_coverStarUnion_iff.mp hy with ⟨U, hUf, hxU, hyU⟩
  rcases mem_insert_iff.mp hUf with rfl | hU'
  · exact interior_subset (hBO hyU)
  · rw [mem_singleton_iff.mp hU'] at hxU
    exact False.elim (hxU (subset_closure hxV))

/-- For an infinite index type $I$, the real power $I \to \mathbb{R}$ satisfies
$\mathrm{dev}(I \to \mathbb{R}) \le \#I$. -/
theorem developabilityNumber_pi_real_le_of_infinite (I : Type u) [Infinite I] :
    developabilityNumber (I → ℝ) ≤ (#I : WithTop Cardinal.{u}) := by
  have hinf : Cardinal.aleph0 ≤ #I := Cardinal.aleph0_le_mk I
  have hwt : topologicalWeight (I → ℝ) ≤ #I :=
    (topologicalWeight_pi_real_le_max_aleph0 (S := I)).trans (max_le hinf le_rfl)
  exact developabilityNumber_le_max_aleph0_topologicalWeight.trans
    (WithTop.coe_le_coe.mpr (max_le hinf hwt))

end StarsAndCDPDefs

/-! ### 2. The Novák number and CDP classes -/

section NovakAndCDP

/-- The *relative Novák number* $\mathrm{Nov}(Y, X)$ of a subset $Y \subseteq X$ in a topological
space $X$: the minimum cardinality $|\mathcal{L}|$ of a family $\mathcal{L}$ of nowhere dense
subsets of $X$ covering $Y$, or `⊤` if $Y$ cannot be covered by nowhere dense subsets of $X$. -/
noncomputable def novakNumberOn {X : Type u} [TopologicalSpace X] (Y : Set X) :
    WithTop Cardinal.{u} :=
  ⨅ ℒ ∈ {ℒ : Set (Set X) | (∀ L ∈ ℒ, IsNowhereDense L) ∧ Y ⊆ ⋃₀ ℒ},
    (#ℒ : WithTop Cardinal.{u})

theorem novakNumberOn_def {X : Type u} [TopologicalSpace X] (Y : Set X) :
    novakNumberOn Y =
      ⨅ ℒ ∈ {ℒ : Set (Set X) | (∀ L ∈ ℒ, IsNowhereDense L) ∧ Y ⊆ ⋃₀ ℒ},
        (#ℒ : WithTop Cardinal.{u}) := by rfl

/-- The *Novák number* $\mathrm{Nov}(X) = \mathrm{Nov}(X, X)$ of a topological space $X$: the
minimum cardinality of a cover of $X$ by nowhere dense subsets, or `⊤` if no such cover exists. -/
noncomputable def novakNumber (X : Type u) [TopologicalSpace X] : WithTop Cardinal.{u} :=
  novakNumberOn (Set.univ : Set X)

theorem novakNumber_def (X : Type u) [TopologicalSpace X] :
    novakNumber X = novakNumberOn (Set.univ : Set X) := by rfl

variable {X : Type u} [TopologicalSpace X]

/-- Sharp cardinal upper-bound characterization of `novakNumberOn`: $\mathrm{Nov}(Y, X) \le \kappa$
if and only if there exists a family $\mathcal{L}$ of nowhere dense subsets of $X$ with
$|\mathcal{L}| \le \kappa$ and $Y \subseteq \bigcup \mathcal{L}$. -/
@[simp]
theorem novakNumberOn_le_coe_iff {Y : Set X} {κ : Cardinal.{u}} :
    novakNumberOn Y ≤ (κ : WithTop Cardinal.{u}) ↔
      ∃ ℒ : Set (Set X), (∀ L ∈ ℒ, IsNowhereDense L) ∧ #ℒ ≤ κ ∧ Y ⊆ ⋃₀ ℒ := by
  refine ⟨fun hle ↦ ?_, fun ⟨ℒ, hnd, hcard, hcov⟩ ↦ ?_⟩
  · let S : Set Cardinal.{u} :=
      {#ℒ | (ℒ : Set (Set X)) (_ : (∀ L ∈ ℒ, IsNowhereDense L) ∧ Y ⊆ ⋃₀ ℒ)}
    rcases S.eq_empty_or_nonempty with hempty | hne
    · have htop : novakNumberOn Y = ⊤ := by
        rw [novakNumberOn_def, iInf_eq_top]
        intro ℒ
        rw [iInf_eq_top]
        intro hℒ
        exact False.elim (Set.eq_empty_iff_forall_notMem.mp hempty #ℒ ⟨ℒ, hℒ, rfl⟩)
      rw [htop, top_le_iff] at hle
      exact absurd hle (WithTop.coe_ne_top (a := κ))
    · obtain ⟨ℒ₀, hℒ₀, hcard₀⟩ := csInf_mem hne
      have hmin : ((sInf S : Cardinal.{u}) : WithTop Cardinal.{u}) ≤ novakNumberOn Y := by
        rw [novakNumberOn_def]
        exact le_iInf₂ fun ℒ hℒ ↦
          WithTop.coe_le_coe.mpr (csInf_le (OrderBot.bddBelow S) ⟨ℒ, hℒ, rfl⟩)
      exact ⟨ℒ₀, hℒ₀.1, hcard₀.trans_le (WithTop.coe_le_coe.mp (hmin.trans hle)), hℒ₀.2⟩
  · rw [novakNumberOn_def]
    exact (biInf_le (f := fun ℒ : Set (Set X) ↦ (#ℒ : WithTop Cardinal.{u}))
      (show ℒ ∈ {ℒ : Set (Set X) | (∀ L ∈ ℒ, IsNowhereDense L) ∧ Y ⊆ ⋃₀ ℒ}
        from ⟨hnd, hcov⟩)).trans (WithTop.coe_le_coe.mpr hcard)

/-- Sharp cardinal lower-bound characterization of `novakNumberOn`: $(\kappa : \mathrm{WithTop}) <
\mathrm{Nov}(Y, X)$ if and only if no family of at most $\kappa$ nowhere dense subsets of $X$ covers
$Y$. -/
theorem coe_lt_novakNumberOn_iff {Y : Set X} {κ : Cardinal.{u}} :
    (κ : WithTop Cardinal.{u}) < novakNumberOn Y ↔
      ∀ ℒ : Set (Set X), (∀ L ∈ ℒ, IsNowhereDense L) → #ℒ ≤ κ → ¬ Y ⊆ ⋃₀ ℒ := by
  rw [← not_le, novakNumberOn_le_coe_iff]
  push Not
  rfl

/-- `novakNumberOn Y = ⊤` if and only if $Y$ is not contained in the union of all nowhere dense
subsets of $X$. -/
theorem novakNumberOn_eq_top_iff {Y : Set X} :
    novakNumberOn Y = ⊤ ↔ ¬ Y ⊆ ⋃₀ {L : Set X | IsNowhereDense L} := by
  rw [novakNumberOn_def, iInf_eq_top]
  simp only [iInf_eq_top, WithTop.coe_ne_top, imp_false, mem_ofPred_eq, not_and]
  refine ⟨fun h hsub ↦ h {L : Set X | IsNowhereDense L} (fun _ hL ↦ hL) hsub,
    fun h ℒ hnd hcov ↦ h (hcov.trans (sUnion_mono hnd))⟩

/-- Monotonicity of `novakNumberOn` in the subset argument. -/
theorem novakNumberOn_mono {Y₁ Y₂ : Set X} (h : Y₁ ⊆ Y₂) :
    novakNumberOn Y₁ ≤ novakNumberOn Y₂ := by
  rw [novakNumberOn_def, novakNumberOn_def]
  refine le_iInf₂ fun ℒ hℒ ↦ ?_
  exact biInf_le (f := fun ℒ : Set (Set X) ↦ (#ℒ : WithTop Cardinal.{u}))
    (show ℒ ∈ {ℒ : Set (Set X) | (∀ L ∈ ℒ, IsNowhereDense L) ∧ Y₁ ⊆ ⋃₀ ℒ}
      from ⟨hℒ.1, h.trans hℒ.2⟩)

/-- Subadditivity of `novakNumberOn` under set difference when $\kappa \ge \aleph_0$: if $F$ is
covered by at most $\kappa$ nowhere dense subsets of $X$ and $\kappa < \mathrm{Nov}(S, X)$, then
$\kappa < \mathrm{Nov}(S \setminus F, X)$. -/
theorem coe_lt_novakNumberOn_sdiff_of_infinite {S F : Set X} {κ : Cardinal.{u}}
    (hκ_inf : Cardinal.aleph0 ≤ κ)
    (hF : ∃ ℒ_F : Set (Set X), (∀ L ∈ ℒ_F, IsNowhereDense L) ∧ #ℒ_F ≤ κ ∧ F ⊆ ⋃₀ ℒ_F)
    (hS : (κ : WithTop Cardinal.{u}) < novakNumberOn S) :
    (κ : WithTop Cardinal.{u}) < novakNumberOn (S \ F) := by
  rcases hF with ⟨ℒ_F, hnd_F, hcard_F, hcov_F⟩
  rw [coe_lt_novakNumberOn_iff] at hS ⊢
  intro ℒ hnd hcard hcov
  refine hS (ℒ ∪ ℒ_F) (fun L hL ↦ hL.elim (hnd L) (hnd_F L)) ?_ ?_
  · calc #(ℒ ∪ ℒ_F : Set (Set X)) ≤ #ℒ + #ℒ_F := Cardinal.mk_union_le ℒ ℒ_F
      _ ≤ κ + κ := add_le_add hcard hcard_F
      _ = κ := Cardinal.add_eq_self hκ_inf
  · intro x hxS
    rw [sUnion_union]
    by_cases hxF : x ∈ F
    · exact Or.inr (hcov_F hxF)
    · exact Or.inl (hcov ⟨hxS, hxF⟩)

private lemma isNowhereDense_sUnion_of_finite {ℒ : Set (Set X)} (hfin : ℒ.Finite)
    (hnd : ∀ L ∈ ℒ, IsNowhereDense L) : IsNowhereDense (⋃₀ ℒ) := by
  have _ : Finite ℒ := hfin.to_subtype
  rw [sUnion_eq_iUnion]
  exact IsNowhereDense.iUnion fun L ↦ hnd L.1 L.2

/-- Preservation of strict lower bounds on `novakNumberOn` when removing an indexed union of
nowhere dense sets of cardinality strictly below $\mathrm{Nov}(S, X)$. -/
theorem novakNumberOn_sdiff_of_lt {S : Set X} {I : Type u} {F : I → Set X}
    (hnd : ∀ i, IsNowhereDense (F i))
    (hS : (#I : WithTop Cardinal.{u}) < novakNumberOn S) :
    (#I : WithTop Cardinal.{u}) < novakNumberOn (S \ ⋃ i, F i) := by
  by_cases hinf : Cardinal.aleph0 ≤ #I
  · refine coe_lt_novakNumberOn_sdiff_of_infinite hinf
      ⟨Set.range F, ?_, Cardinal.mk_range_le, ?_⟩ hS
    · rintro _ ⟨i, rfl⟩
      exact hnd i
    · intro x hx
      rcases mem_iUnion.mp hx with ⟨i, hxi⟩
      exact mem_sUnion.mpr ⟨F i, mem_range_self i, hxi⟩
  · have _ : Finite I := Cardinal.lt_aleph0_iff_finite.mp (lt_of_not_ge hinf)
    have hF_nd : IsNowhereDense (⋃ i, F i) := IsNowhereDense.iUnion hnd
    rw [coe_lt_novakNumberOn_iff] at hS ⊢
    intro ℒ hℒ_nd hℒ_card hcov
    by_cases hI_emp : IsEmpty I
    · have hcard0 : #I = 0 := Cardinal.mk_eq_zero I
      rw [hcard0] at hℒ_card
      have _ : IsEmpty ℒ := Cardinal.mk_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hℒ_card)
      have hℒ_emp : ℒ = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun L hL ↦ IsEmpty.false (⟨L, hL⟩ : ℒ)
      have hU_emp : (⋃ i, F i) = ∅ := iUnion_of_empty F
      rw [hU_emp, sdiff_empty, hℒ_emp] at hcov
      exact hS ∅ (by simp) (by simp) hcov
    · have h1_le : (1 : Cardinal.{u}) ≤ #I :=
        Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr (not_isEmpty_iff.mp hI_emp))
      have hℒ_fin : ℒ.Finite :=
        Cardinal.lt_aleph0_iff_set_finite.mp (hℒ_card.trans_lt (lt_of_not_ge hinf))
      have hsU_nd : IsNowhereDense (⋃₀ ℒ ∪ ⋃ i, F i) :=
        (isNowhereDense_sUnion_of_finite hℒ_fin hℒ_nd).union hF_nd
      refine hS {⋃₀ ℒ ∪ ⋃ i, F i} (fun L hL ↦ (mem_singleton_iff.mp hL) ▸ hsU_nd)
        (by simp [h1_le]) fun x hxS ↦ ?_
      rw [sUnion_singleton]
      by_cases hxF : x ∈ ⋃ i, F i
      · exact Or.inr hxF
      · exact Or.inl (hcov ⟨hxS, hxF⟩)

/-- A subset $Y \subseteq X$ satisfies $\aleph_0 < \mathrm{Nov}(Y, X)$ if and only if $Y$ is not
meagre in $X$. -/
theorem aleph0_lt_novakNumberOn_iff_not_isMeagre {Y : Set X} :
    (Cardinal.aleph0 : WithTop Cardinal.{u}) < novakNumberOn Y ↔ ¬ IsMeagre Y := by
  rw [coe_lt_novakNumberOn_iff, isMeagre_iff_countable_union_isNowhereDense]
  push Not
  refine ⟨fun h t ht_nd ht_cnt ↦ h t ht_nd (Cardinal.le_aleph0_iff_set_countable.mpr ht_cnt),
    fun h ℒ hℒ_nd hℒ_card ↦ h ℒ hℒ_nd (Cardinal.le_aleph0_iff_set_countable.mp hℒ_card)⟩

/-- A topological space $X$ is nonmeagre ($\neg \mathrm{IsMeagre}(\mathrm{univ})$) if and only if
$\aleph_0 < \mathrm{Nov}(X)$. -/
theorem aleph0_lt_novakNumber_iff_not_isMeagre_univ :
    (Cardinal.aleph0 : WithTop Cardinal.{u}) < novakNumber X ↔ ¬ IsMeagre (Set.univ : Set X) := by
  rw [novakNumber_def, aleph0_lt_novakNumberOn_iff_not_isMeagre]

/-- If $1 < \mathrm{Nov}(Y, X)$, then in fact $\aleph_0 \le \mathrm{Nov}(Y, X)$, because any finite
union of nowhere dense sets is nowhere dense. -/
theorem aleph0_le_novakNumberOn_of_one_lt {Y : Set X}
    (h : (1 : WithTop Cardinal.{u}) < novakNumberOn Y) :
    (Cardinal.aleph0 : WithTop Cardinal.{u}) ≤ novakNumberOn Y := by
  by_contra! hlt
  have hne_top : novakNumberOn Y ≠ ⊤ := ne_top_of_lt hlt
  obtain ⟨κ, hκ_eq⟩ := WithTop.ne_top_iff_exists.mp hne_top
  have hκ_lt : κ < Cardinal.aleph0 := WithTop.coe_lt_coe.mp (hκ_eq ▸ hlt)
  have hle : novakNumberOn Y ≤ (κ : WithTop Cardinal.{u}) := hκ_eq.symm.le
  rcases novakNumberOn_le_coe_iff.mp hle with ⟨ℒ, hnd, hcard, hcov⟩
  have hℒ_fin : ℒ.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hcard.trans_lt hκ_lt)
  have hsU_nd : IsNowhereDense (⋃₀ ℒ) := isNowhereDense_sUnion_of_finite hℒ_fin hnd
  have hle1 : novakNumberOn Y ≤ (1 : WithTop Cardinal.{u}) := by
    change novakNumberOn Y ≤ ((1 : Cardinal.{u}) : WithTop Cardinal.{u})
    rw [novakNumberOn_le_coe_iff]
    exact ⟨{⋃₀ ℒ}, fun L hL ↦ (mem_singleton_iff.mp hL) ▸ hsU_nd, by simp,
      by rwa [sUnion_singleton]⟩
  exact not_lt_of_ge hle1 h

variable (X) in
/-- A topological space $X$ is a *$\mathrm{CDP}$-space* if $\mathrm{dev}(X) < \mathrm{Nov}(X)$,
equivalently if there exists a collection $\mathcal{P}$ of open covers of $X$ such that
$|\mathcal{P}| < \mathrm{Nov}(X)$ and $B(X, \mathcal{P}) = X$. -/
def IsCDPSpace : Prop :=
  developabilityNumber X < novakNumber X

variable (X) in
theorem isCDPSpace_def :
    IsCDPSpace X = (developabilityNumber X < novakNumber X) := by rfl

@[simp, grind =]
theorem isCDPSpace_iff :
    IsCDPSpace X ↔ developabilityNumber X < novakNumber X := by rfl

/-- Explicit witness characterization of `IsCDPSpace`: $X$ is a $\mathrm{CDP}$-space if and only if
there exists a collection $\mathcal{P}$ of open covers of $X$ such that
$(|\mathcal{P}| : \mathrm{WithTop}) < \mathrm{Nov}(X)$ and $B(X, \mathcal{P}) = X$. -/
theorem isCDPSpace_iff_exists_openCover :
    IsCDPSpace X ↔
      ∃ 𝒢 : Set (Set (Set X)), (∀ γ ∈ 𝒢, γ.IsOpenCover) ∧
        (#𝒢 : WithTop Cardinal.{u}) < novakNumber X ∧ devBaseLocus X 𝒢 = Set.univ := by
  rw [isCDPSpace_iff]
  constructor
  · intro hlt
    have hne_top : developabilityNumber X ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨κ, hκ⟩ := WithTop.ne_top_iff_exists.mp hne_top
    have hle : developabilityNumber X ≤ (κ : WithTop Cardinal.{u}) := hκ.symm.le
    rcases developabilityNumber_le_coe_iff.mp hle with ⟨𝒢, hcov, hcard, hloc⟩
    exact ⟨𝒢, hcov, (WithTop.coe_le_coe.mpr hcard).trans_lt (hκ ▸ hlt), hloc⟩
  · rintro ⟨𝒢, hcov, hlt, hloc⟩
    have hle : developabilityNumber X ≤ (#𝒢 : WithTop Cardinal.{u}) :=
      developabilityNumber_le_coe_iff.mpr ⟨𝒢, hcov, le_rfl, hloc⟩
    exact hle.trans_lt hlt

variable (X) in
/-- A topological space $X$ is a *$\mathrm{CDP}_0$-space* if there exists a collection $\mathcal{P}$
of open partitions of $X$ such that $(|\mathcal{P}| : \mathrm{WithTop}) < \mathrm{Nov}(X)$ and
$B(X, \mathcal{P}) = X$. -/
def IsCDPZeroSpace : Prop :=
  ∃ 𝒢 : Set (Set (Set X)), (∀ γ ∈ 𝒢, IsOpenPartition γ) ∧
    (#𝒢 : WithTop Cardinal.{u}) < novakNumber X ∧ devBaseLocus X 𝒢 = Set.univ

variable (X) in
theorem isCDPZeroSpace_def :
    IsCDPZeroSpace X =
      (∃ 𝒢 : Set (Set (Set X)), (∀ γ ∈ 𝒢, IsOpenPartition γ) ∧
        (#𝒢 : WithTop Cardinal.{u}) < novakNumber X ∧ devBaseLocus X 𝒢 = Set.univ) := by rfl

@[simp, grind =]
theorem isCDPZeroSpace_iff :
    IsCDPZeroSpace X ↔
      ∃ 𝒢 : Set (Set (Set X)), (∀ γ ∈ 𝒢, IsOpenPartition γ) ∧
        (#𝒢 : WithTop Cardinal.{u}) < novakNumber X ∧ devBaseLocus X 𝒢 = Set.univ := by rfl

/-- Every $\mathrm{CDP}_0$-space is a $\mathrm{CDP}$-space, since every open partition of $X$ is
an open cover of $X$. -/
theorem IsCDPZeroSpace.isCDPSpace (hX : IsCDPZeroSpace X) : IsCDPSpace X := by
  rcases isCDPZeroSpace_iff.mp hX with ⟨𝒢, hpart, hlt, hloc⟩
  exact isCDPSpace_iff_exists_openCover.mpr ⟨𝒢, fun γ hγ ↦ (hpart γ hγ).isOpenCover, hlt, hloc⟩

variable (X) in
/-- A topological space $X$ is *$\mathrm{CDP}$-nonmeager* if there exists a collection $\mathcal{P}$
of families of open subsets of $X$ such that
$(|\mathcal{P}| : \mathrm{WithTop}) < \mathrm{Nov}(B(X, \mathcal{P}), X)$. -/
def IsCDPNonmeager : Prop :=
  ∃ 𝒢 : Set (Set (Set X)), (∀ γ ∈ 𝒢, ∀ U ∈ γ, IsOpen U) ∧
    (#𝒢 : WithTop Cardinal.{u}) < novakNumberOn (devBaseLocus X 𝒢)

variable (X) in
theorem isCDPNonmeager_def :
    IsCDPNonmeager X =
      (∃ 𝒢 : Set (Set (Set X)), (∀ γ ∈ 𝒢, ∀ U ∈ γ, IsOpen U) ∧
        (#𝒢 : WithTop Cardinal.{u}) < novakNumberOn (devBaseLocus X 𝒢)) := by rfl

@[simp, grind =]
theorem isCDPNonmeager_iff :
    IsCDPNonmeager X ↔
      ∃ 𝒢 : Set (Set (Set X)), (∀ γ ∈ 𝒢, ∀ U ∈ γ, IsOpen U) ∧
        (#𝒢 : WithTop Cardinal.{u}) < novakNumberOn (devBaseLocus X 𝒢) := by rfl

/-- Every $\mathrm{CDP}$-space is $\mathrm{CDP}$-nonmeager. -/
theorem IsCDPSpace.isCDPNonmeager (hX : IsCDPSpace X) : IsCDPNonmeager X := by
  rcases isCDPSpace_iff_exists_openCover.mp hX with ⟨𝒢, hcov, hlt, hloc⟩
  refine isCDPNonmeager_iff.mpr ⟨𝒢, fun γ hγ U hU ↦ (hcov γ hγ).isOpen hU, ?_⟩
  rwa [hloc, ← novakNumber_def]

variable (X) in
/-- A topological space $X$ is *$\mathrm{CDP}$-Baire* if every nonempty open subset $U \subseteq X$
is a $\mathrm{CDP}$-nonmeager space in the subspace topology. -/
def IsCDPBaire : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → IsCDPNonmeager U

variable (X) in
theorem isCDPBaire_def :
    IsCDPBaire X = (∀ U : Set X, IsOpen U → U.Nonempty → IsCDPNonmeager U) := by rfl

@[simp, grind =]
theorem isCDPBaire_iff :
    IsCDPBaire X ↔ ∀ U : Set X, IsOpen U → U.Nonempty → IsCDPNonmeager U := by rfl

/-- Every nonempty $\mathrm{CDP}$-Baire space is $\mathrm{CDP}$-nonmeager. -/
theorem IsCDPBaire.isCDPNonmeager [Nonempty X] (hX : IsCDPBaire X) : IsCDPNonmeager X := by
  obtain ⟨𝒢, hopen, hlt⟩ := isCDPNonmeager_iff.mp (hX Set.univ isOpen_univ Set.univ_nonempty)
  let j : ↥(Set.univ : Set X) → X := Subtype.val
  have hj_open : IsOpenMap j := isOpen_univ.isOpenEmbedding_subtypeVal.isOpenMap
  let tr : Set (Set (Set.univ : Set X)) → Set (Set X) := fun γ ↦ (fun M ↦ j '' M) '' γ
  let 𝒢' : Set (Set (Set X)) := tr '' 𝒢
  have hopen' : ∀ μ ∈ 𝒢', ∀ V ∈ μ, IsOpen V := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨M, hM, rfl⟩
    exact hj_open M (hopen γ hγ M hM)
  have hsub_loc : j '' devBaseLocus (Set.univ : Set X) 𝒢 ⊆ devBaseLocus X 𝒢' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_devBaseLocus_iff_forall_nhds hopen']
    rw [mem_devBaseLocus_iff_forall_nhds hopen] at hx
    intro O hO
    obtain ⟨γ, hγ, hxγ, hst⟩ :=
      hx (j ⁻¹' O) (continuous_subtype_val.continuousAt.preimage_mem_nhds hO)
    refine ⟨tr γ, ⟨γ, hγ, rfl⟩, ?_, ?_⟩
    · rcases mem_sUnion.mp hxγ with ⟨M, hM, hxM⟩
      exact mem_sUnion.mpr ⟨_, ⟨M, hM, rfl⟩, ⟨x, hxM, rfl⟩⟩
    · intro w hw
      rcases mem_coverStarUnion_iff.mp hw with ⟨_, ⟨M, hM, rfl⟩, ⟨u₁, hu₁, hu₁_eq⟩,
        ⟨u₂, hu₂, rfl⟩⟩
      have hu₁_eq' : u₁ = x := Subtype.val_injective hu₁_eq
      subst hu₁_eq'
      exact hst (mem_coverStarUnion_iff.mpr ⟨M, hM, hu₁, hu₂⟩)
  have hnov_le : novakNumberOn (devBaseLocus (Set.univ : Set X) 𝒢) ≤
      novakNumberOn (devBaseLocus X 𝒢') := by
    rw [novakNumberOn_def, novakNumberOn_def]
    refine le_iInf₂ fun ℒ hℒ ↦ ?_
    let ℒ₀ : Set (Set (Set.univ : Set X)) := (fun L : Set X ↦ j ⁻¹' L) '' ℒ
    have hnd₀ : ∀ M ∈ ℒ₀, IsNowhereDense M := by
      rintro _ ⟨L, hL, rfl⟩
      change IsNowhereDense (⇑(Homeomorph.Set.univ X) ⁻¹' L)
      rw [IsNowhereDense, ← (Homeomorph.Set.univ X).preimage_closure,
        ← (Homeomorph.Set.univ X).preimage_interior, hℒ.1 L hL, preimage_empty]
    have hcov₀ : devBaseLocus (Set.univ : Set X) 𝒢 ⊆ ⋃₀ ℒ₀ := by
      intro x hx
      rcases mem_sUnion.mp (hℒ.2 (hsub_loc (mem_image_of_mem j hx))) with ⟨L, hL, hxL⟩
      exact mem_sUnion.mpr ⟨_, ⟨L, hL, rfl⟩, hxL⟩
    exact (biInf_le (f := fun ℳ : Set (Set (Set.univ : Set X)) ↦ (#ℳ : WithTop Cardinal.{u}))
      (show ℒ₀ ∈ {ℳ | (∀ M ∈ ℳ, IsNowhereDense M) ∧ devBaseLocus (Set.univ : Set X) 𝒢 ⊆ ⋃₀ ℳ}
        from ⟨hnd₀, hcov₀⟩)).trans (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)
  exact isCDPNonmeager_iff.mpr ⟨𝒢', hopen',
    (WithTop.coe_le_coe.mpr Cardinal.mk_image_le).trans_lt (hlt.trans_le hnov_le)⟩

/-- Every developable nonmeager space (and in particular every metrizable nonmeager space) is a
$\mathrm{CDP}$-space. -/
theorem IsDevelopableSpace.isCDPSpace_of_not_isMeagre (hdev : IsDevelopableSpace X)
    (hnm : ¬ IsMeagre (Set.univ : Set X)) : IsCDPSpace X := by
  rw [isCDPSpace_iff]
  exact hdev.developabilityNumber_le_aleph0.trans_lt
    (aleph0_lt_novakNumber_iff_not_isMeagre_univ.mpr hnm)

/-- Every pseudometrizable nonmeager space is a $\mathrm{CDP}$-space. -/
theorem isCDPSpace_of_pseudoMetrizableSpace_of_not_isMeagre [PseudoMetrizableSpace X]
    (hnm : ¬ IsMeagre (Set.univ : Set X)) : IsCDPSpace X :=
  isDevelopableSpace_of_pseudoMetrizableSpace.isCDPSpace_of_not_isMeagre hnm

/-- Every metrizable nonmeager space is a $\mathrm{CDP}$-space. -/
theorem isCDPSpace_of_metrizableSpace_of_not_isMeagre [MetrizableSpace X]
    (hnm : ¬ IsMeagre (Set.univ : Set X)) : IsCDPSpace X :=
  isCDPSpace_of_pseudoMetrizableSpace_of_not_isMeagre hnm

end NovakAndCDP

/-! ### 3. Absolute $G_\tau$ spaces and Tall's theorem under Martin's Axiom -/

section TallMartinsAxiom

/-- A subset $S \subseteq X$ is a *set of type $G_\tau$* if $S = \bigcap \mathcal{U}$ for some
family $\mathcal{U}$ of open subsets of $X$ with $|\mathcal{U}| \le \tau$. -/
def IsGCardinalSet {X : Type u} [TopologicalSpace X] (τ : Cardinal.{u}) (S : Set X) : Prop :=
  ∃ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) ∧ #𝒰 ≤ τ ∧ ⋂₀ 𝒰 = S

theorem isGCardinalSet_def {X : Type u} [TopologicalSpace X] (τ : Cardinal.{u}) (S : Set X) :
    IsGCardinalSet τ S =
      (∃ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) ∧ #𝒰 ≤ τ ∧ ⋂₀ 𝒰 = S) := by rfl

@[simp, grind =]
theorem isGCardinalSet_iff {X : Type u} [TopologicalSpace X] {τ : Cardinal.{u}} {S : Set X} :
    IsGCardinalSet τ S ↔ ∃ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) ∧ #𝒰 ≤ τ ∧ ⋂₀ 𝒰 = S := by rfl

/-- Monotonicity of `IsGCardinalSet` in the cardinal bound $\tau$. -/
theorem IsGCardinalSet.mono {X : Type u} [TopologicalSpace X] {τ₁ τ₂ : Cardinal.{u}} {S : Set X}
    (hτ : τ₁ ≤ τ₂) (hS : IsGCardinalSet τ₁ S) : IsGCardinalSet τ₂ S := by
  rcases isGCardinalSet_iff.mp hS with ⟨𝒰, hopen, hcard, hInter⟩
  exact isGCardinalSet_iff.mpr ⟨𝒰, hopen, hcard.trans hτ, hInter⟩

/-- A topological space $X : \mathrm{Type}\ u$ is an *absolute $G_\tau$ space* if $\iota(X)$ is a
set of type $G_\tau$ in some Hausdorff compactification $\iota : X \to Y$ in $\mathrm{Type}\ u$. -/
def IsAbsoluteGCardinal (τ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type u) (tY : TopologicalSpace Y) (ι : X → Y),
    @IsHausdorffCompactification X Y _ tY ι ∧ @IsGCardinalSet Y tY τ (Set.range ι)

theorem isAbsoluteGCardinal_def (τ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] :
    IsAbsoluteGCardinal τ X =
      (∃ (Y : Type u) (tY : TopologicalSpace Y) (ι : X → Y),
        @IsHausdorffCompactification X Y _ tY ι ∧ @IsGCardinalSet Y tY τ (Set.range ι)) := by rfl

@[simp, grind =]
theorem isAbsoluteGCardinal_iff {τ : Cardinal.{u}} {X : Type u} [TopologicalSpace X] :
    IsAbsoluteGCardinal τ X ↔
      ∃ (Y : Type u) (tY : TopologicalSpace Y) (ι : X → Y),
        @IsHausdorffCompactification X Y _ tY ι ∧ @IsGCardinalSet Y tY τ (Set.range ι) := by rfl

/-- Monotonicity of `IsAbsoluteGCardinal` in the cardinal bound $\tau$. -/
theorem IsAbsoluteGCardinal.mono {τ₁ τ₂ : Cardinal.{u}} {X : Type u} [TopologicalSpace X]
    (hτ : τ₁ ≤ τ₂) (hX : IsAbsoluteGCardinal τ₁ X) : IsAbsoluteGCardinal τ₂ X := by
  rcases isAbsoluteGCardinal_iff.mp hX with ⟨Y, tY, ι, hcomp, hG⟩
  exact isAbsoluteGCardinal_iff.mpr ⟨Y, tY, ι, hcomp, @IsGCardinalSet.mono Y tY τ₁ τ₂ _ hτ hG⟩

end TallMartinsAxiom

end TopologicalSpace

/-- Transport `TopologicalSpace.IsAbsoluteGCardinal` along a homeomorphism in the same universe. -/
theorem Homeomorph.isAbsoluteGCardinal_iff {X₁ X₂ : Type u} [TopologicalSpace X₁]
    [TopologicalSpace X₂] (e : X₁ ≃ₜ X₂) {τ : Cardinal.{u}} :
    TopologicalSpace.IsAbsoluteGCardinal τ X₁ ↔ TopologicalSpace.IsAbsoluteGCardinal τ X₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases TopologicalSpace.isAbsoluteGCardinal_iff.mp h with ⟨Y, tY, ι, hcomp, hG⟩
    let _ : TopologicalSpace Y := tY
    have hcomp' : TopologicalSpace.IsHausdorffCompactification (ι ∘ e.symm) := by
      have := hcomp.compactSpace; have := hcomp.t2Space
      refine ⟨inferInstance, inferInstance,
        { toIsInducing := hcomp.isEmbedding.isInducing.comp e.symm.isEmbedding.isInducing
          dense := ?_
          injective := hcomp.injective.comp e.symm.injective }⟩
      rw [DenseRange, Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
      exact hcomp.denseRange
    have hrange : Set.range (ι ∘ e.symm) = Set.range ι := by
      rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
    exact TopologicalSpace.isAbsoluteGCardinal_iff.mpr ⟨Y, tY, ι ∘ e.symm, hcomp', hrange ▸ hG⟩
  · rcases TopologicalSpace.isAbsoluteGCardinal_iff.mp h with ⟨Y, tY, ι, hcomp, hG⟩
    let _ : TopologicalSpace Y := tY
    have hcomp' : TopologicalSpace.IsHausdorffCompactification (ι ∘ e) := by
      have := hcomp.compactSpace; have := hcomp.t2Space
      refine ⟨inferInstance, inferInstance,
        { toIsInducing := hcomp.isEmbedding.isInducing.comp e.isEmbedding.isInducing
          dense := ?_
          injective := hcomp.injective.comp e.injective }⟩
      rw [DenseRange, Set.range_comp, e.surjective.range_eq, Set.image_univ]
      exact hcomp.denseRange
    have hrange : Set.range (ι ∘ e) = Set.range ι := by
      rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
    exact TopologicalSpace.isAbsoluteGCardinal_iff.mpr ⟨Y, tY, ι ∘ e, hcomp', hrange ▸ hG⟩

namespace TopologicalSpace

open Set Filter Topology
open scoped Cardinal

section TallMartinsAxiom

/-- For any index type $I : \mathrm{Type}\ u$ with $\#I \le \tau$, the real power $I \to \mathbb{R}$
is an absolute $G_\tau$ space (compactified inside $I \to \mathrm{OnePoint}\,\mathbb{R}$). -/
theorem isAbsoluteGCardinal_pi_real_of_card_le {I : Type u} {τ : Cardinal.{u}} (hI : #I ≤ τ) :
    IsAbsoluteGCardinal τ (I → ℝ) := by
  let Y := I → OnePoint ℝ
  let ι : (I → ℝ) → Y := Pi.map fun _ ↦ (OnePoint.some : ℝ → OnePoint ℝ)
  have hcomp : IsHausdorffCompactification ι :=
    ⟨inferInstance, inferInstance,
      { toIsInducing := Topology.IsInducing.piMap fun _ ↦
          OnePoint.isDenseEmbedding_coe.isEmbedding.isInducing
        dense := DenseRange.piMap fun _ ↦ OnePoint.isDenseEmbedding_coe.dense
        injective := Function.Injective.piMap fun _ ↦ OnePoint.isDenseEmbedding_coe.injective }⟩
  let g : I → Set Y := fun i ↦ Function.eval i ⁻¹' Set.range (OnePoint.some : ℝ → OnePoint ℝ)
  have hg_open : ∀ U ∈ Set.range g, IsOpen U := by
    rintro _ ⟨i, rfl⟩
    exact OnePoint.isOpenEmbedding_coe.isOpen_range.preimage (continuous_apply i)
  have hg_inter : ⋂₀ Set.range g = Set.range ι := by
    ext y
    simp only [sInter_range, mem_iInter, g, mem_preimage, mem_range]
    constructor
    · intro h
      choose f hf using h
      refine ⟨f, funext fun i ↦ hf i⟩
    · rintro ⟨f, rfl⟩ i
      exact ⟨f i, rfl⟩
  exact isAbsoluteGCardinal_iff.mpr
    ⟨Y, inferInstance, ι, hcomp, isGCardinalSet_iff.mpr
      ⟨Set.range g, hg_open, Cardinal.mk_range_le.trans hI, hg_inter⟩⟩

private structure NonemptyOpenPoset (Y : Type u) [TopologicalSpace Y] : Type u where
  carrier : Set Y
  isOpen' : IsOpen carrier
  nonempty' : carrier.Nonempty

private instance instPreorderNonemptyOpenPoset {Y : Type u} [TopologicalSpace Y] :
    Preorder (NonemptyOpenPoset Y) where
  le U V := U.carrier ⊆ V.carrier
  le_refl U := Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂

private lemma nonemptyOpenPoset_hasCCC {Y : Type u} [TopologicalSpace Y]
    (hY : HasSuslinProperty Y) : Order.HasCountableChainCondition (NonemptyOpenPoset Y) := by
  rw [Order.hasCountableChainCondition_iff]
  intro A hA
  let C : Set (Set Y) := NonemptyOpenPoset.carrier '' A
  have hcell : IsCellularFamily C := by
    refine isCellularFamily_iff.mpr ⟨?_, ?_⟩
    · rintro _ ⟨p, -, rfl⟩
      exact ⟨p.isOpen', p.nonempty'⟩
    · rintro _ ⟨p, hpA, rfl⟩ _ ⟨q, hqA, rfl⟩ hne
      have hpq : p ≠ q := fun h ↦ hne (congrArg NonemptyOpenPoset.carrier h)
      have hinc : Order.Incompatible p q :=
        (Order.isForcingAntichain_iff.mp hA) hpA hqA hpq
      rw [Set.disjoint_iff_inter_eq_empty]
      by_contra hne_emp
      have hne' : (p.carrier ∩ q.carrier).Nonempty := Set.nonempty_iff_ne_empty.mpr hne_emp
      let r : NonemptyOpenPoset Y := ⟨p.carrier ∩ q.carrier, p.isOpen'.inter q.isOpen', hne'⟩
      exact (Order.incompatible_iff.mp hinc)
        (Order.compatible_iff.mpr ⟨r, inter_subset_left, inter_subset_right⟩)
  have hinj : Function.Injective (fun p : A ↦ (⟨p.1.carrier, p.1, p.2, rfl⟩ : C)) := by
    intro p₁ p₂ h
    have hc : p₁.1.carrier = p₂.1.carrier := congrArg Subtype.val h
    apply Subtype.ext
    rcases p₁ with ⟨⟨c₁, o₁, n₁⟩, hp₁⟩
    rcases p₂ with ⟨⟨c₂, o₂, n₂⟩, hp₂⟩
    dsimp only at hc
    subst hc
    rfl
  have hcard : #A ≤ Cardinal.aleph0 :=
    (Cardinal.mk_le_of_injective hinj).trans
      ((card_le_cellularity_of_isCellularFamily hcell).trans (hasSuslinProperty_iff.mp hY))
  exact Cardinal.le_aleph0_iff_set_countable.mp hcard

/-- **Tall's Baire Category Theorem under Martin's Axiom** (Tall 1974, Theorem 2.3): assuming
`Cardinal.MartinsAxiomFull.{u}`, if $\tau < 2^{\aleph_0}$ is an infinite cardinal and $X$ is a
nonempty absolute $G_\tau$ space satisfying the Suslin property $c(X) \le \aleph_0$, then
$\mathrm{Nov}(X) \ge 2^{\aleph_0}$ (no family of strictly fewer than $2^{\aleph_0}$ nowhere dense
subsets of $X$ covers $X$). -/
theorem continuum_le_novakNumber_of_isAbsoluteGCardinal
    (hma : Cardinal.MartinsAxiomFull.{u}) {τ : Cardinal.{u}}
    (hτ_inf : Cardinal.aleph0 ≤ τ) (hτ_lt : τ < Cardinal.continuum.{u})
    {X : Type u} [TopologicalSpace X] [Nonempty X]
    (habs : IsAbsoluteGCardinal τ X) (hsus : HasSuslinProperty X) :
    (Cardinal.continuum.{u} : WithTop Cardinal.{u}) ≤ novakNumber X := by
  by_contra! hlt
  rw [novakNumber_def] at hlt
  have hne_top : novakNumberOn (Set.univ : Set X) ≠ ⊤ := ne_top_of_lt hlt
  obtain ⟨κ, hκ_eq⟩ := WithTop.ne_top_iff_exists.mp hne_top
  have hκ_lt : κ < Cardinal.continuum.{u} := WithTop.coe_lt_coe.mp (hκ_eq ▸ hlt)
  have hle_κ : novakNumberOn (Set.univ : Set X) ≤ (κ : WithTop Cardinal.{u}) := hκ_eq.symm.le
  rcases novakNumberOn_le_coe_iff.mp hle_κ with ⟨ℒ, hℒ_nd, hℒ_card, hℒ_cov⟩
  rcases isAbsoluteGCardinal_iff.mp habs with ⟨Y, tY, ι, hcomp, hG⟩
  let _ : TopologicalSpace Y := tY
  have _ : CompactSpace Y := hcomp.compactSpace
  have _ : T2Space Y := hcomp.t2Space
  have _ : RegularSpace Y := inferInstance
  rcases isGCardinalSet_iff.mp hG with ⟨𝒰, h𝒰_open, h𝒰_card, h𝒰_inter⟩
  have hsusY : HasSuslinProperty Y := by
    have hd : Dense (Set.range ι) := hcomp.denseRange
    have he : X ≃ₜ Set.range ι := hcomp.isEmbedding.toHomeomorph
    exact (Dense.hasSuslinProperty_subtype_iff hd).mp (he.hasSuslinProperty_iff.mp hsus)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have _ : Nonempty (NonemptyOpenPoset Y) := ⟨⟨Set.univ, isOpen_univ, ⟨ι x₀, mem_univ _⟩⟩⟩
  have hccc : Order.HasCountableChainCondition (NonemptyOpenPoset Y) :=
    nonemptyOpenPoset_hasCCC hsusY
  let D_open : 𝒰 → Set (NonemptyOpenPoset Y) := fun U ↦
    {W : NonemptyOpenPoset Y | closure W.carrier ⊆ U.1}
  let D_nd : ℒ → Set (NonemptyOpenPoset Y) := fun L ↦
    {W : NonemptyOpenPoset Y | closure W.carrier ⊆ (closure (ι '' L.1))ᶜ}
  let 𝒟 : Set (Set (NonemptyOpenPoset Y)) := Set.range D_open ∪ Set.range D_nd
  have hdense : ∀ D ∈ 𝒟, Order.IsDenseSet D := by
    intro D hD
    rw [Order.isDenseSet_iff]
    intro p
    rcases hD with ⟨U, rfl⟩ | ⟨L, rfl⟩
    · have hdense_U : Dense U.1 := by
        refine hcomp.denseRange.mono ?_
        rw [← h𝒰_inter]
        exact sInter_subset_of_mem U.2
      obtain ⟨y, hy_p, hy_U⟩ := hdense_U.inter_open_nonempty p.carrier p.isOpen' p.nonempty'
      have hmem : p.carrier ∩ U.1 ∈ 𝓝 y :=
        (p.isOpen'.inter (h𝒰_open U.1 U.2)).mem_nhds ⟨hy_p, hy_U⟩
      obtain ⟨F, hF_nhds, hF_cl, hF_sub⟩ := exists_mem_nhds_isClosed_subset hmem
      have hy_int : y ∈ interior F := mem_interior_iff_mem_nhds.mpr hF_nhds
      let q : NonemptyOpenPoset Y := ⟨interior F, isOpen_interior, ⟨y, hy_int⟩⟩
      have hcl_q : closure q.carrier ⊆ F := hF_cl.closure_subset_iff.mpr interior_subset
      exact ⟨q, hcl_q.trans (hF_sub.trans inter_subset_right),
        interior_subset.trans (hF_sub.trans inter_subset_left)⟩
    · have hnd_L : IsNowhereDense L.1 := hℒ_nd L.1 L.2
      have hopen_compl : IsOpen (closure (ι '' L.1))ᶜ := isClosed_closure.isOpen_compl
      have hne_inter : (p.carrier ∩ (closure (ι '' L.1))ᶜ).Nonempty := by
        by_contra h_emp
        have hp_sub : p.carrier ⊆ closure (ι '' L.1) := by
          intro z hz
          by_contra hz_not
          exact h_emp ⟨z, hz, hz_not⟩
        obtain ⟨_, hy_p, x₁, rfl⟩ :=
          hcomp.denseRange.inter_open_nonempty p.carrier p.isOpen' p.nonempty'
        have hx₁_pre : x₁ ∈ ι ⁻¹' p.carrier := hy_p
        have hpre_open : IsOpen (ι ⁻¹' p.carrier) := p.isOpen'.preimage hcomp.continuous
        have hpre_sub : ι ⁻¹' p.carrier ⊆ closure L.1 := by
          intro x hx
          rw [hcomp.isEmbedding.isInducing.closure_eq_preimage_closure_image]
          exact hp_sub hx
        have hx₁_int : x₁ ∈ interior (closure L.1) :=
          interior_maximal hpre_sub hpre_open hx₁_pre
        rw [hnd_L] at hx₁_int
        exact hx₁_int
      obtain ⟨y, hy_p, hy_c⟩ := hne_inter
      have hmem : p.carrier ∩ (closure (ι '' L.1))ᶜ ∈ 𝓝 y :=
        (p.isOpen'.inter hopen_compl).mem_nhds ⟨hy_p, hy_c⟩
      obtain ⟨F, hF_nhds, hF_cl, hF_sub⟩ := exists_mem_nhds_isClosed_subset hmem
      have hy_int : y ∈ interior F := mem_interior_iff_mem_nhds.mpr hF_nhds
      let q : NonemptyOpenPoset Y := ⟨interior F, isOpen_interior, ⟨y, hy_int⟩⟩
      have hcl_q : closure q.carrier ⊆ F := hF_cl.closure_subset_iff.mpr interior_subset
      exact ⟨q, hcl_q.trans (hF_sub.trans inter_subset_right),
        interior_subset.trans (hF_sub.trans inter_subset_left)⟩
  let μ : Cardinal.{u} := max τ κ
  have hμ_lt : μ < Cardinal.continuum.{u} := max_lt hτ_lt hκ_lt
  have hμ_inf : Cardinal.aleph0 ≤ μ := hτ_inf.trans (le_max_left τ κ)
  have h𝒟_card : #𝒟 ≤ μ := by
    calc #𝒟 ≤ #(Set.range D_open) + #(Set.range D_nd) := Cardinal.mk_union_le _ _
      _ ≤ #𝒰 + #ℒ := add_le_add Cardinal.mk_range_le Cardinal.mk_range_le
      _ ≤ τ + κ := add_le_add h𝒰_card hℒ_card
      _ ≤ μ + μ := add_le_add (le_max_left τ κ) (le_max_right τ κ)
      _ = μ := Cardinal.add_eq_self hμ_inf
  obtain ⟨G, hG_gen⟩ :=
    Cardinal.martinsAxiom_iff.mp (Cardinal.martinsAxiomFull_iff.mp hma μ hμ_lt)
      (NonemptyOpenPoset Y) hccc 𝒟 hdense h𝒟_card
  have _ : Nonempty {p : NonemptyOpenPoset Y // p ∈ G} := G.nonempty.to_subtype
  have hFIP : (⋂ p : {p : NonemptyOpenPoset Y // p ∈ G}, closure p.1.carrier).Nonempty := by
    refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun p : {p : NonemptyOpenPoset Y // p ∈ G} ↦ closure p.1.carrier) ?_ ?_ ?_ ?_
    · rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
      obtain ⟨r, hrG, hr₁, hr₂⟩ := G.directed p₁ hp₁ p₂ hp₂
      exact ⟨⟨r, hrG⟩, closure_mono hr₁, closure_mono hr₂⟩
    · rintro ⟨p, -⟩
      exact p.nonempty'.mono subset_closure
    · rintro ⟨p, -⟩
      exact isClosed_closure.isCompact
    · rintro ⟨p, -⟩
      exact isClosed_closure
  rcases hFIP with ⟨y, hy_all⟩
  have hy_range : y ∈ Set.range ι := by
    rw [← h𝒰_inter, mem_sInter]
    intro U hU
    have hD : D_open (⟨U, hU⟩ : 𝒰) ∈ 𝒟 := Or.inl (mem_range_self (⟨U, hU⟩ : 𝒰))
    obtain ⟨p, hpD, hpG⟩ := Order.PFilter.isGeneric_iff.mp hG_gen _ hD
    exact hpD (mem_iInter.mp hy_all ⟨p, hpG⟩)
  rcases hy_range with ⟨x, rfl⟩
  rcases mem_sUnion.mp (hℒ_cov (mem_univ x)) with ⟨L, hL, hxL⟩
  have hD_L : D_nd (⟨L, hL⟩ : ℒ) ∈ 𝒟 := Or.inr (mem_range_self (⟨L, hL⟩ : ℒ))
  obtain ⟨p, hpD, hpG⟩ := Order.PFilter.isGeneric_iff.mp hG_gen _ hD_L
  have hιx_cl : ι x ∈ closure p.carrier := mem_iInter.mp hy_all ⟨p, hpG⟩
  exact hpD hιx_cl (subset_closure (mem_image_of_mem ι hxL))

/-- **Tall's CDP Criterion under Martin's Axiom**: assuming `Cardinal.MartinsAxiomFull.{u}`, if
$\tau < 2^{\aleph_0}$ is an infinite cardinal and $X$ is a nonempty absolute $G_\tau$ space with the
Suslin property and $\mathrm{dev}(X) \le \tau$, then $X$ is a $\mathrm{CDP}$-space. -/
theorem isCDPSpace_of_isAbsoluteGCardinal
    (hma : Cardinal.MartinsAxiomFull.{u}) {τ : Cardinal.{u}}
    (hτ_inf : Cardinal.aleph0 ≤ τ) (hτ_lt : τ < Cardinal.continuum.{u})
    {X : Type u} [TopologicalSpace X] [Nonempty X]
    (habs : IsAbsoluteGCardinal τ X) (hsus : HasSuslinProperty X)
    (hdev : developabilityNumber X ≤ (τ : WithTop Cardinal.{u})) :
    IsCDPSpace X := by
  rw [isCDPSpace_iff]
  calc developabilityNumber X ≤ (τ : WithTop Cardinal.{u}) := hdev
    _ < (Cardinal.continuum.{u} : WithTop Cardinal.{u}) := WithTop.coe_lt_coe.mpr hτ_lt
    _ ≤ novakNumber X := continuum_le_novakNumber_of_isAbsoluteGCardinal hma hτ_inf hτ_lt habs hsus

/-- Concrete instance of Tall's CDP theorem on real powers: assuming
`Cardinal.MartinsAxiomFull.{u}`, for any infinite index type $I : \mathrm{Type}\ u$ with
$\#I < 2^{\aleph_0}$, the product space $I \to \mathbb{R}$ is a $\mathrm{CDP}$-space (in
particular, under $\mathrm{MA} + \neg\mathrm{CH}$, $\mathbb{R}^{\omega_1}$ is a
$\mathrm{CDP}$-space). -/
theorem isCDPSpace_pi_real_of_card_lt_continuum
    (hma : Cardinal.MartinsAxiomFull.{u}) {I : Type u} [Infinite I]
    (hI_lt : #I < Cardinal.continuum.{u}) :
    IsCDPSpace (I → ℝ) := by
  have hI_inf : Cardinal.aleph0 ≤ #I := Cardinal.aleph0_le_mk I
  have hsep : SeparableSpace (I → ℝ) := separableSpace_fun_of_card_le_continuum hI_lt.le
  obtain ⟨D, hD_cnt, hD_dense⟩ := hsep.exists_countable_dense
  have hsus : HasSuslinProperty (I → ℝ) := by
    have _ : Countable D := hD_cnt.to_subtype
    have hcell_D : cellularity D ≤ Cardinal.aleph0 := by
      rw [cellularity_def]
      refine csSup_le (nonempty_cellularity_set D) ?_
      rintro κ ⟨C, hC, rfl⟩
      have hinj : ∀ U : C, ∃ x : D, x ∈ U.1 := fun U ↦ hC.nonempty U.2
      choose g hg using hinj
      have hg_inj : Function.Injective g := by
        intro U₁ U₂ h
        by_contra hne
        have hdisj := hC.pairwiseDisjoint U₁.2 U₂.2 (Subtype.coe_ne_coe.mpr hne)
        exact Set.disjoint_left.mp hdisj (hg U₁) (h ▸ hg U₂)
      exact (Cardinal.mk_le_of_injective hg_inj).trans Cardinal.mk_le_aleph0
    exact (Dense.hasSuslinProperty_subtype_iff hD_dense).mp (hasSuslinProperty_iff.mpr hcell_D)
  exact isCDPSpace_of_isAbsoluteGCardinal hma hI_inf hI_lt
    (isAbsoluteGCardinal_pi_real_of_card_le le_rfl) hsus
    (developabilityNumber_pi_real_le_of_infinite I)

end TallMartinsAxiom


end TopologicalSpace

end
