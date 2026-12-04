module

public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue

/-!
# Voronoi Interface Preservation and Boundary-Violation Filtering

This module develops separating Voronoi interfaces between two generator sets, interface-safety
conditions for candidate interior generators, exact Voronoi surface preservation, topological cell
separation in real normed spaces, and finite iterative boundary-violation filtering on top of the
metric Voronoi cell and bisector half-space infrastructure in
`PaperLib.Probability.StochasticGeometry.VoronoiTessellation`.

## Main definitions

- `PaperLib.Metric.voronoiInterface`: the separating Voronoi interface between two generator sets
  $G_1, G_2 \subseteq X$ in a pseudometric space.
- `PaperLib.Metric.IsInterfaceSafe`: predicate asserting that every point on the separating Voronoi
  interface of $(G_1, G_2)$ is strictly closer to some generator in $G_1 \cup G_2$ than to every
  candidate in $G_{\mathrm{in}}$.
- `PaperLib.Metric.voronoiBoundaryCandidates`: the finite subset of candidates in $C$ whose
  closed Voronoi cell relative to $C \cup G_1 \cup G_2$ meets the closed Voronoi cell of some
  generator in $G_2$.
- `PaperLib.Metric.voronoiFilterStep`: one filtering step removing all boundary-violating
  candidates from $C$ relative to $(G_1, G_2)$.

## Main results

- `PaperLib.Metric.mem_voronoiInterface_iff`, `PaperLib.Metric.voronoiInterface_comm`,
  `PaperLib.Metric.voronoiInterface_empty_left`, `PaperLib.Metric.voronoiInterface_empty_right`:
  basic interface characterizations and symmetries.
- `PaperLib.Metric.isInterfaceSafe_iff`, `PaperLib.Metric.isInterfaceSafe_empty`,
  `PaperLib.Metric.isInterfaceSafe_union`, `PaperLib.Metric.isInterfaceSafe_mono`,
  `PaperLib.Metric.isInterfaceSafe_comm`: elementary properties of interface safety.
- `PaperLib.Metric.inter_voronoiCell_union_eq_of_isInterfaceSafe`,
  `PaperLib.Metric.voronoiInterface_subset_union_of_isInterfaceSafe`,
  `PaperLib.Metric.voronoiInterface_insert_eq_of_isInterfaceSafe`: exact pairwise cell and
  interface preservation under disjointness of candidate and opposing cells.
- `PaperLib.Metric.disjoint_voronoiCell_of_isInterfaceSafe`,
  `PaperLib.Metric.voronoiInterface_union_eq_of_isInterfaceSafe`,
  `PaperLib.Metric.disjoint_voronoiCell_of_isInterfaceSafe_inf'`,
  `PaperLib.Metric.voronoiInterface_union_eq_of_isInterfaceSafe_inf'`: topological cell separation
  via the Intermediate Value Theorem and full interface preservation in real normed spaces.
- `PaperLib.Metric.mem_voronoiBoundaryCandidates_iff`,
  `PaperLib.Metric.voronoiBoundaryCandidates_subset`,
  `PaperLib.Metric.mem_voronoiFilterStep_iff`, `PaperLib.Metric.voronoiFilterStep_subset`,
  `PaperLib.Metric.iterate_voronoiFilterStep_subset`, `PaperLib.Metric.card_voronoiFilterStep_lt`,
  `PaperLib.Metric.voronoiFilterStep_eq_self_of_voronoiBoundaryCandidates_eq_empty`,
  `PaperLib.Metric.exists_fixed_voronoiFilterStep`,
  `PaperLib.Metric.disjoint_voronoiCell_of_voronoiBoundaryCandidates_eq_empty`,
  `PaperLib.Metric.voronoiInterface_union_eq_of_voronoiBoundaryCandidates_eq_empty`,
  `PaperLib.Metric.voronoiInterface_union_fixed_voronoiFilterStep_eq`: termination in at most
  `|C|` steps and interface preservation under finite iterative boundary-violation filtering.

## References

- Franz Aurenhammer, *Voronoi diagrams—a survey of a fundamental geometric data structure*,
  ACM Computing Surveys 23 (1991), no. 3, 345–405, DOI `10.1145/116873.116880`.
- Franz Aurenhammer, Rolf Klein, and Der-Tsai Lee,
  *Voronoi Diagrams and Delaunay Triangulations*, World Scientific, 2012, DOI `10.1142/8685`.
- Jiří Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics, vol. 212,
  Springer, 2002, DOI `10.1007/978-1-4613-0039-7`.
-/

public section

open Metric (voronoiCell mem_voronoiCell_iff voronoiCell_antitone
  dist_le_dist_iff_mem_bisectorHalfSpace mem_bisectorHalfSpace_iff
  dist_lt_dist_iff_two_mul_inner_lt)

namespace PaperLib.Metric

/-! ### Separating Voronoi Interface and Interface-Safe Candidate Sets -/

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- The separating Voronoi interface between two generator sets $G_1, G_2 \subseteq X$ in a
pseudometric space, defined as the union of all pairwise intersections
$\mathrm{voronoiCell}(G_1 \cup G_2, g_1) \cap \mathrm{voronoiCell}(G_1 \cup G_2, g_2)$ over
$g_1 \in G_1$ and $g_2 \in G_2$. -/
def voronoiInterface (G₁ G₂ : Set X) : Set X :=
  ⋃ g₁ ∈ G₁, ⋃ g₂ ∈ G₂, voronoiCell (G₁ ∪ G₂) g₁ ∩ voronoiCell (G₁ ∪ G₂) g₂

/-- Membership characterization for `PaperLib.Metric.voronoiInterface`. -/
@[grind =]
lemma mem_voronoiInterface_iff {G₁ G₂ : Set X} {x : X} :
    x ∈ voronoiInterface G₁ G₂ ↔
      ∃ g₁ ∈ G₁, ∃ g₂ ∈ G₂, x ∈ voronoiCell (G₁ ∪ G₂) g₁ ∧ x ∈ voronoiCell (G₁ ∪ G₂) g₂ := by
  simp only [voronoiInterface, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]

/-- Symmetry of the separating Voronoi interface in its two generator sets. -/
lemma voronoiInterface_comm (G₁ G₂ : Set X) :
    voronoiInterface G₁ G₂ = voronoiInterface G₂ G₁ := by
  ext x
  simp only [mem_voronoiInterface_iff, Set.union_comm G₁ G₂]
  exact ⟨fun ⟨g₁, hg₁, g₂, hg₂, h1, h2⟩ ↦ ⟨g₂, hg₂, g₁, hg₁, h2, h1⟩,
    fun ⟨g₂, hg₂, g₁, hg₁, h2, h1⟩ ↦ ⟨g₁, hg₁, g₂, hg₂, h1, h2⟩⟩

/-- The separating Voronoi interface with an empty left generator set is empty. -/
@[simp]
lemma voronoiInterface_empty_left (G₂ : Set X) : voronoiInterface (∅ : Set X) G₂ = ∅ := by
  ext x
  simp only [mem_voronoiInterface_iff, Set.mem_empty_iff_false, false_and, exists_false]

/-- The separating Voronoi interface with an empty right generator set is empty. -/
@[simp]
lemma voronoiInterface_empty_right (G₁ : Set X) : voronoiInterface G₁ (∅ : Set X) = ∅ := by
  ext x
  simp only [mem_voronoiInterface_iff, Set.mem_empty_iff_false, false_and, exists_false,
    and_false]

/-- A candidate site set $G_{\mathrm{in}} \subseteq X$ is interface-safe relative to
$(G_1, G_2)$ if every point $x$ on the separating Voronoi interface of $(G_1, G_2)$ is strictly
closer to some generator $g \in G_1 \cup G_2$ than to every candidate $c \in G_{\mathrm{in}}$. -/
def IsInterfaceSafe (G₁ G₂ G_in : Set X) : Prop :=
  ∀ x ∈ voronoiInterface G₁ G₂, ∀ c ∈ G_in, ∃ g ∈ G₁ ∪ G₂, dist x g < dist x c

/-- Unfolding equivalence for `PaperLib.Metric.IsInterfaceSafe`. -/
@[grind =]
lemma isInterfaceSafe_iff {G₁ G₂ G_in : Set X} :
    IsInterfaceSafe G₁ G₂ G_in ↔
      ∀ x ∈ voronoiInterface G₁ G₂, ∀ c ∈ G_in, ∃ g ∈ G₁ ∪ G₂, dist x g < dist x c := by
  rfl

/-- The empty candidate site set is always interface-safe. -/
lemma isInterfaceSafe_empty (G₁ G₂ : Set X) : IsInterfaceSafe G₁ G₂ (∅ : Set X) := by
  simp only [isInterfaceSafe_iff, Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true]

/-- A binary union of candidate site sets is interface-safe if and only if both components are
interface-safe. -/
lemma isInterfaceSafe_union {G₁ G₂ S T : Set X} :
    IsInterfaceSafe G₁ G₂ (S ∪ T) ↔ IsInterfaceSafe G₁ G₂ S ∧ IsInterfaceSafe G₁ G₂ T := by
  simp only [isInterfaceSafe_iff, Set.mem_union]
  exact ⟨fun h ↦ ⟨fun x hx c hc ↦ h x hx c (Or.inl hc), fun x hx c hc ↦ h x hx c (Or.inr hc)⟩,
    fun ⟨hS, hT⟩ x hx c hc ↦ hc.elim (hS x hx c) (hT x hx c)⟩

/-- Monotonicity (antitonicity in the candidate set) of `PaperLib.Metric.IsInterfaceSafe`: any
subset of an interface-safe candidate set is interface-safe. -/
lemma isInterfaceSafe_mono {G₁ G₂ S T : Set X} (hST : S ⊆ T)
    (hT : IsInterfaceSafe G₁ G₂ T) : IsInterfaceSafe G₁ G₂ S :=
  fun x hx c hc ↦ hT x hx c (hST hc)

/-- Symmetry of `PaperLib.Metric.IsInterfaceSafe` in its first two generator sets. -/
lemma isInterfaceSafe_comm (G₁ G₂ G_in : Set X) :
    IsInterfaceSafe G₁ G₂ G_in ↔ IsInterfaceSafe G₂ G₁ G_in := by
  simp only [isInterfaceSafe_iff, voronoiInterface_comm G₁ G₂, Set.union_comm G₁ G₂]

/-- Inserting an interface-safe candidate set $G_{\mathrm{in}}$ preserves every pairwise
intersection $\mathrm{voronoiCell}(G_1 \cup G_2, g_1) \cap \mathrm{voronoiCell}(G_1 \cup G_2, g_2)$
for $g_1 \in G_1$ and $g_2 \in G_2$. -/
theorem inter_voronoiCell_union_eq_of_isInterfaceSafe {G₁ G₂ G_in : Set X}
    (hsafe : IsInterfaceSafe G₁ G₂ G_in) {g₁ g₂ : X} (hg₁ : g₁ ∈ G₁) (hg₂ : g₂ ∈ G₂) :
    voronoiCell (G₁ ∪ G₂ ∪ G_in) g₁ ∩ voronoiCell (G₁ ∪ G₂ ∪ G_in) g₂ =
      voronoiCell (G₁ ∪ G₂) g₁ ∩ voronoiCell (G₁ ∪ G₂) g₂ := by
  refine Set.Subset.antisymm
    (Set.inter_subset_inter (voronoiCell_antitone g₁ Set.subset_union_left)
      (voronoiCell_antitone g₂ Set.subset_union_left)) ?_
  rintro x ⟨hx₁, hx₂⟩
  have hx_if : x ∈ voronoiInterface G₁ G₂ :=
    mem_voronoiInterface_iff.2 ⟨g₁, hg₁, g₂, hg₂, hx₁, hx₂⟩
  rw [mem_voronoiCell_iff] at hx₁ hx₂
  simp only [Set.mem_inter_iff, mem_voronoiCell_iff, Set.mem_union]
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rcases hz with (hz | hz) | hc
    · exact hx₁ z (Or.inl hz)
    · exact hx₁ z (Or.inr hz)
    · obtain ⟨g, hg, hlt⟩ := hsafe x hx_if z hc
      exact (hx₁ g hg).trans hlt.le
  · rcases hz with (hz | hz) | hc
    · exact hx₂ z (Or.inl hz)
    · exact hx₂ z (Or.inr hz)
    · obtain ⟨g, hg, hlt⟩ := hsafe x hx_if z hc
      exact (hx₂ g hg).trans hlt.le

/-- Inserting an interface-safe candidate set $G_{\mathrm{in}}$ into $G_1$ preserves all points
of the original separating Voronoi interface $\mathrm{voronoiInterface}(G_1, G_2)$. -/
theorem voronoiInterface_subset_union_of_isInterfaceSafe {G₁ G₂ G_in : Set X}
    (hsafe : IsInterfaceSafe G₁ G₂ G_in) :
    voronoiInterface G₁ G₂ ⊆ voronoiInterface (G₁ ∪ G_in) G₂ := by
  intro x hx
  obtain ⟨g₁, hg₁, g₂, hg₂, hx₁, hx₂⟩ := mem_voronoiInterface_iff.1 hx
  have hunion : (G₁ ∪ G_in) ∪ G₂ = G₁ ∪ G₂ ∪ G_in := by
    ext y
    simp only [Set.mem_union]
    tauto
  have hx_inter : x ∈ voronoiCell (G₁ ∪ G₂ ∪ G_in) g₁ ∩
      voronoiCell (G₁ ∪ G₂ ∪ G_in) g₂ := by
    rw [inter_voronoiCell_union_eq_of_isInterfaceSafe hsafe hg₁ hg₂]
    exact ⟨hx₁, hx₂⟩
  rw [mem_voronoiInterface_iff, hunion]
  exact ⟨g₁, Or.inl hg₁, g₂, hg₂, hx_inter.1, hx_inter.2⟩

/-- Exact Voronoi interface preservation under inserting an interface-safe candidate set
$G_{\mathrm{in}}$ whose closed Voronoi cells in $G_1 \cup G_2 \cup G_{\mathrm{in}}$ remain
disjoint from the closed Voronoi cells of all sites in $G_2$. -/
theorem voronoiInterface_insert_eq_of_isInterfaceSafe {G₁ G₂ G_in : Set X}
    (hsafe : IsInterfaceSafe G₁ G₂ G_in)
    (hdisj : ∀ c ∈ G_in, ∀ g₂ ∈ G₂,
      Disjoint (voronoiCell (G₁ ∪ G₂ ∪ G_in) c) (voronoiCell (G₁ ∪ G₂ ∪ G_in) g₂)) :
    voronoiInterface (G₁ ∪ G_in) G₂ = voronoiInterface G₁ G₂ := by
  refine Set.Subset.antisymm ?_ (voronoiInterface_subset_union_of_isInterfaceSafe hsafe)
  intro x hx
  have hunion : (G₁ ∪ G_in) ∪ G₂ = G₁ ∪ G₂ ∪ G_in := by
    ext y
    simp only [Set.mem_union]
    tauto
  rw [mem_voronoiInterface_iff, hunion] at hx
  obtain ⟨g₁, hg₁ | hg₁, g₂, hg₂, hx₁, hx₂⟩ := hx
  · have hx_inter : x ∈ voronoiCell (G₁ ∪ G₂) g₁ ∩ voronoiCell (G₁ ∪ G₂) g₂ := by
      rw [← inter_voronoiCell_union_eq_of_isInterfaceSafe hsafe hg₁ hg₂]
      exact ⟨hx₁, hx₂⟩
    exact mem_voronoiInterface_iff.2 ⟨g₁, hg₁, g₂, hg₂, hx_inter.1, hx_inter.2⟩
  · exact False.elim ((Set.disjoint_left.1 (hdisj g₁ hg₁ g₂ hg₂)) hx₁ hx₂)

private lemma continuous_finset_inf'_dist (s : Finset X) (hs : s.Nonempty) :
    Continuous (fun z : X ↦ s.inf' hs (fun g ↦ dist z g)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.inf'_singleton]
    fun_prop
  | cons a s ha hs ih =>
    have heq : (fun z : X ↦ (Finset.cons a s ha).inf' (Finset.cons_nonempty ha)
        (fun g ↦ dist z g)) = fun z : X ↦ min (dist z a) (s.inf' hs (fun g ↦ dist z g)) := by
      ext z
      exact Finset.inf'_cons hs (f := fun g ↦ dist z g)
    rw [heq]
    exact (by fun_prop : Continuous fun z : X ↦ dist z a).min ih

end PseudoMetricSpace

/-! ### Topological Separation and Interface Preservation in Real Normed Spaces -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma dist_add_dist_of_mem_Icc (c y : E) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist c ((1 - t) • c + t • y) + dist ((1 - t) • c + t • y) y = dist c y := by
  have hxc : (1 - t) • c + t • y - c = t • (y - c) := by module
  have hyx : y - ((1 - t) • c + t • y) = (1 - t) • (y - c) := by module
  rw [dist_eq_norm', dist_eq_norm', dist_eq_norm', hxc, hyx, norm_smul, norm_smul,
    Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.2 ht.2), ← add_mul]
  ring

/-- In a real normed space, if $G_1, G_2$ are nonempty finite generator sets, $G_{\mathrm{in}}$ is
interface-safe relative to $(G_1, G_2)$, and every $c \in G_{\mathrm{in}}$ lies strictly on the
$G_1$-side ($\exists g_1 \in G_1,\; \forall g_2 \in G_2,\; d(c, g_1) < d(c, g_2)$), then the closed
Voronoi cell of any $c \in G_{\mathrm{in}}$ is disjoint from the closed Voronoi cell of every
$g_2 \in G_2$ relative to $G_1 \cup G_2 \cup G_{\mathrm{in}}$. -/
theorem disjoint_voronoiCell_of_isInterfaceSafe
    {G₁ G₂ : Finset E} (hG₁ : G₁.Nonempty) (hG₂ : G₂.Nonempty)
    {G_in : Set E} (hsafe : IsInterfaceSafe (G₁ : Set E) (G₂ : Set E) G_in)
    (hside : ∀ c ∈ G_in, ∃ g₁ ∈ G₁, ∀ g₂ ∈ G₂, dist c g₁ < dist c g₂)
    {c g₂ : E} (hc : c ∈ G_in) (hg₂ : g₂ ∈ G₂) :
    Disjoint (voronoiCell ((G₁ : Set E) ∪ G₂ ∪ G_in) c)
      (voronoiCell ((G₁ : Set E) ∪ G₂ ∪ G_in) g₂) := by
  refine Set.disjoint_left.2 fun y hyc hyg₂ ↦ ?_
  rw [mem_voronoiCell_iff] at hyc hyg₂
  let γ : ℝ → E := fun t ↦ (1 - t) • c + t • y
  let f : ℝ → ℝ := fun t ↦
    G₁.inf' hG₁ (fun g ↦ dist (γ t) g) - G₂.inf' hG₂ (fun g ↦ dist (γ t) g)
  have hγ : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hf : Continuous f :=
    ((continuous_finset_inf'_dist G₁ hG₁).comp hγ).sub
      ((continuous_finset_inf'_dist G₂ hG₂).comp hγ)
  have hf0 : f 0 < 0 := by
    have hγ0 : γ 0 = c := by simp [γ]
    obtain ⟨g₁, hg₁, hg₁_lt⟩ := hside c hc
    obtain ⟨g₂', hg₂', hmin₂⟩ := Finset.exists_mem_eq_inf' hG₂ (fun g ↦ dist c g)
    have hlt : G₁.inf' hG₁ (fun g ↦ dist c g) < G₂.inf' hG₂ (fun g ↦ dist c g) :=
      (Finset.inf'_le _ hg₁).trans_lt ((hg₁_lt g₂' hg₂').trans_eq hmin₂.symm)
    simpa only [f, hγ0, sub_neg] using hlt
  have hf1 : 0 ≤ f 1 := by
    have hγ1 : γ 1 = y := by simp [γ]
    have hle₁ : G₂.inf' hG₂ (fun g ↦ dist y g) ≤ dist y g₂ := Finset.inf'_le _ hg₂
    have hle₂ : dist y g₂ ≤ G₁.inf' hG₁ (fun g ↦ dist y g) :=
      Finset.le_inf' hG₁ _ fun g₁ hg₁ ↦
        hyg₂ g₁ (Set.mem_union_left _ (Set.mem_union_left _ (Finset.mem_coe.2 hg₁)))
    simpa only [f, hγ1, sub_nonneg] using hle₁.trans hle₂
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf.continuousOn ⟨hf0.le, hf1⟩
  set x : E := γ t
  have heq_inf : G₁.inf' hG₁ (fun g ↦ dist x g) = G₂.inf' hG₂ (fun g ↦ dist x g) :=
    sub_eq_zero.1 hft
  obtain ⟨g₁', hg₁', hmin₁⟩ := Finset.exists_mem_eq_inf' hG₁ (fun g ↦ dist x g)
  obtain ⟨g₂', hg₂', hmin₂⟩ := Finset.exists_mem_eq_inf' hG₂ (fun g ↦ dist x g)
  have hdist_eq : dist x g₁' = dist x g₂' := hmin₁.symm.trans (heq_inf.trans hmin₂)
  have hx_cell₁ : x ∈ voronoiCell ((G₁ : Set E) ∪ G₂) g₁' := by
    rw [mem_voronoiCell_iff]
    rintro g (hg | hg)
    · exact hmin₁.symm.trans_le (Finset.inf'_le _ (Finset.mem_coe.1 hg))
    · exact hdist_eq.trans_le (hmin₂.symm.trans_le (Finset.inf'_le _ (Finset.mem_coe.1 hg)))
  have hx_cell₂ : x ∈ voronoiCell ((G₁ : Set E) ∪ G₂) g₂' := by
    rw [mem_voronoiCell_iff] at hx_cell₁ ⊢
    intro g hg
    exact hdist_eq.symm.trans_le (hx_cell₁ g hg)
  have hx_if : x ∈ voronoiInterface (G₁ : Set E) (G₂ : Set E) :=
    mem_voronoiInterface_iff.2
      ⟨g₁', Finset.mem_coe.2 hg₁', g₂', Finset.mem_coe.2 hg₂', hx_cell₁, hx_cell₂⟩
  obtain ⟨g, hg, hlt_c⟩ := hsafe x hx_if c hc
  rw [mem_voronoiCell_iff] at hx_cell₂
  have hlt_g₂ : dist x g₂' < dist x c := (hx_cell₂ g hg).trans_lt hlt_c
  have hseg : dist x c + dist x y = dist y c := by
    rw [dist_comm x c, dist_comm y c]
    exact dist_add_dist_of_mem_Icc c y ht
  have hy_le : dist y c ≤ dist y g₂' :=
    hyc g₂' (Set.mem_union_left _ (Set.mem_union_right _ (Finset.mem_coe.2 hg₂')))
  have htri : dist y g₂' ≤ dist x y + dist x g₂' := by
    rw [dist_comm x y]
    exact dist_triangle y x g₂'
  linarith

/-- In a real normed space, inserting an interface-safe candidate set $G_{\mathrm{in}}$ whose
points lie strictly on the $G_1$-side leaves the separating Voronoi interface
$\mathrm{voronoiInterface}(G_1, G_2)$ unchanged. -/
theorem voronoiInterface_union_eq_of_isInterfaceSafe
    {G₁ G₂ : Finset E} (hG₁ : G₁.Nonempty) (hG₂ : G₂.Nonempty)
    {G_in : Set E} (hsafe : IsInterfaceSafe (G₁ : Set E) (G₂ : Set E) G_in)
    (hside : ∀ c ∈ G_in, ∃ g₁ ∈ G₁, ∀ g₂ ∈ G₂, dist c g₁ < dist c g₂) :
    voronoiInterface ((G₁ : Set E) ∪ G_in) (G₂ : Set E) =
      voronoiInterface (G₁ : Set E) (G₂ : Set E) :=
  voronoiInterface_insert_eq_of_isInterfaceSafe hsafe fun _ hc _ hg₂ ↦
    disjoint_voronoiCell_of_isInterfaceSafe hG₁ hG₂ hsafe hside hc hg₂

/-- Infimal-distance formulation of `PaperLib.Metric.disjoint_voronoiCell_of_isInterfaceSafe`:
replacing the strict $G_1$-side condition by `G₁.inf' hG₁ (dist c) < G₂.inf' hG₂ (dist c)` yields
the same cell disjointness conclusion. -/
theorem disjoint_voronoiCell_of_isInterfaceSafe_inf'
    {G₁ G₂ : Finset E} (hG₁ : G₁.Nonempty) (hG₂ : G₂.Nonempty)
    {G_in : Set E} (hsafe : IsInterfaceSafe (G₁ : Set E) (G₂ : Set E) G_in)
    (hside : ∀ c ∈ G_in, G₁.inf' hG₁ (dist c) < G₂.inf' hG₂ (dist c))
    {c g₂ : E} (hc : c ∈ G_in) (hg₂ : g₂ ∈ G₂) :
    Disjoint (voronoiCell ((G₁ : Set E) ∪ G₂ ∪ G_in) c)
      (voronoiCell ((G₁ : Set E) ∪ G₂ ∪ G_in) g₂) := by
  refine disjoint_voronoiCell_of_isInterfaceSafe hG₁ hG₂ hsafe (fun c' hc' ↦ ?_) hc hg₂
  obtain ⟨g₁, hg₁, hmin₁⟩ := Finset.exists_mem_eq_inf' hG₁ (dist c')
  exact ⟨g₁, hg₁, fun g₂' hg₂' ↦
    hmin₁.symm.trans_lt ((hside c' hc').trans_le (Finset.inf'_le (dist c') hg₂'))⟩

/-- Infimal-distance formulation of `PaperLib.Metric.voronoiInterface_union_eq_of_isInterfaceSafe`.
-/
theorem voronoiInterface_union_eq_of_isInterfaceSafe_inf'
    {G₁ G₂ : Finset E} (hG₁ : G₁.Nonempty) (hG₂ : G₂.Nonempty)
    {G_in : Set E} (hsafe : IsInterfaceSafe (G₁ : Set E) (G₂ : Set E) G_in)
    (hside : ∀ c ∈ G_in, G₁.inf' hG₁ (dist c) < G₂.inf' hG₂ (dist c)) :
    voronoiInterface ((G₁ : Set E) ∪ G_in) (G₂ : Set E) =
      voronoiInterface (G₁ : Set E) (G₂ : Set E) :=
  voronoiInterface_insert_eq_of_isInterfaceSafe hsafe fun _ hc _ hg₂ ↦
    disjoint_voronoiCell_of_isInterfaceSafe_inf' hG₁ hG₂ hsafe hside hc hg₂

end NormedSpace

/-! ### Finite Iterative Boundary-Violation Filtering -/

section BoundaryFiltering

variable {X : Type*} [PseudoMetricSpace X]

/-- The finite subset of candidate sites $c \in C$ whose closed Voronoi cell relative to
$C \cup G_1 \cup G_2$ intersects the closed Voronoi cell of some opposing site $g_2 \in G_2$. -/
noncomputable def voronoiBoundaryCandidates (G₁ G₂ C : Finset X) : Finset X := by
  classical
  exact C.filter fun c ↦ ∃ g₂ ∈ G₂,
    (voronoiCell ((C ∪ G₁ ∪ G₂ : Finset X) : Set X) c ∩
      voronoiCell ((C ∪ G₁ ∪ G₂ : Finset X) : Set X) g₂).Nonempty

/-- Membership characterization for `PaperLib.Metric.voronoiBoundaryCandidates`. -/
@[grind =]
lemma mem_voronoiBoundaryCandidates_iff {G₁ G₂ C : Finset X} {c : X} :
    c ∈ voronoiBoundaryCandidates G₁ G₂ C ↔
      c ∈ C ∧ ∃ g₂ ∈ G₂,
        (voronoiCell ((C : Set X) ∪ G₁ ∪ G₂) c ∩
          voronoiCell ((C : Set X) ∪ G₁ ∪ G₂) g₂).Nonempty := by
  classical
  unfold voronoiBoundaryCandidates
  simp only [Finset.mem_filter, Finset.coe_union]

/-- Every boundary-violating candidate belongs to the input candidate set $C$. -/
lemma voronoiBoundaryCandidates_subset (G₁ G₂ C : Finset X) :
    voronoiBoundaryCandidates G₁ G₂ C ⊆ C :=
  fun _ hc ↦ (mem_voronoiBoundaryCandidates_iff.1 hc).1

/-- One filtering step removing all boundary-violating candidates from $C$ relative to
$(G_1, G_2)$. -/
noncomputable def voronoiFilterStep (G₁ G₂ C : Finset X) : Finset X := by
  classical
  exact C \ voronoiBoundaryCandidates G₁ G₂ C

/-- Membership characterization for `PaperLib.Metric.voronoiFilterStep`. -/
@[grind =]
lemma mem_voronoiFilterStep_iff {G₁ G₂ C : Finset X} {c : X} :
    c ∈ voronoiFilterStep G₁ G₂ C ↔
      c ∈ C ∧ c ∉ voronoiBoundaryCandidates G₁ G₂ C := by
  classical
  unfold voronoiFilterStep
  exact Finset.mem_sdiff

/-- One filtering step produces a subset of the input candidate set $C$. -/
lemma voronoiFilterStep_subset (G₁ G₂ C : Finset X) :
    voronoiFilterStep G₁ G₂ C ⊆ C :=
  fun _ hc ↦ (mem_voronoiFilterStep_iff.1 hc).1

/-- Iterating `PaperLib.Metric.voronoiFilterStep` any number of times produces a subset of $C$. -/
lemma iterate_voronoiFilterStep_subset (G₁ G₂ C : Finset X) (n : ℕ) :
    (voronoiFilterStep G₁ G₂)^[n] C ⊆ C := by
  induction n generalizing C with
  | zero => exact Finset.Subset.refl C
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (voronoiFilterStep G₁ G₂ C)).trans (voronoiFilterStep_subset G₁ G₂ C)

/-- Whenever `PaperLib.Metric.voronoiBoundaryCandidates G₁ G₂ C` is nonempty, one filtering step
strictly decreases the cardinality of $C$. -/
theorem card_voronoiFilterStep_lt {G₁ G₂ C : Finset X}
    (hne : (voronoiBoundaryCandidates G₁ G₂ C).Nonempty) :
    (voronoiFilterStep G₁ G₂ C).card < C.card := by
  obtain ⟨c, hc⟩ := hne
  have hcC : c ∈ C := (mem_voronoiBoundaryCandidates_iff.1 hc).1
  have hc_not : c ∉ voronoiFilterStep G₁ G₂ C := fun h ↦ (mem_voronoiFilterStep_iff.1 h).2 hc
  exact Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset (voronoiFilterStep_subset G₁ G₂ C)).2 ⟨c, hcC, hc_not⟩)

/-- When no boundary-violating candidates remain, `PaperLib.Metric.voronoiFilterStep` leaves $C$
fixed. -/
lemma voronoiFilterStep_eq_self_of_voronoiBoundaryCandidates_eq_empty {G₁ G₂ C : Finset X}
    (hempty : voronoiBoundaryCandidates G₁ G₂ C = ∅) :
    voronoiFilterStep G₁ G₂ C = C := by
  ext c
  simp only [mem_voronoiFilterStep_iff, hempty, Finset.notMem_empty, not_false_eq_true, and_true]

private lemma exists_fixed_voronoiFilterStep_aux (G₁ G₂ : Finset X) :
    ∀ k : ℕ, ∀ C : Finset X, C.card ≤ k →
      ∃ n ≤ C.card,
        voronoiBoundaryCandidates G₁ G₂ ((voronoiFilterStep G₁ G₂)^[n] C) = ∅ ∧
        voronoiFilterStep G₁ G₂ ((voronoiFilterStep G₁ G₂)^[n] C) =
          (voronoiFilterStep G₁ G₂)^[n] C
  | 0, C, hC => by
    have hC_empty : C = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hC)
    subst hC_empty
    have hcand : voronoiBoundaryCandidates G₁ G₂ ∅ = ∅ :=
      Finset.subset_empty.1 (voronoiBoundaryCandidates_subset G₁ G₂ ∅)
    exact ⟨0, le_rfl, hcand, voronoiFilterStep_eq_self_of_voronoiBoundaryCandidates_eq_empty hcand⟩
  | k + 1, C, hC => by
    by_cases hcand : voronoiBoundaryCandidates G₁ G₂ C = ∅
    · exact ⟨0, Nat.zero_le _, hcand,
        voronoiFilterStep_eq_self_of_voronoiBoundaryCandidates_eq_empty hcand⟩
    · have hne : (voronoiBoundaryCandidates G₁ G₂ C).Nonempty :=
        Finset.nonempty_iff_ne_empty.2 hcand
      have hlt : (voronoiFilterStep G₁ G₂ C).card < C.card := card_voronoiFilterStep_lt hne
      have hk : (voronoiFilterStep G₁ G₂ C).card ≤ k := Nat.lt_succ_iff.1 (hlt.trans_le hC)
      obtain ⟨m, hm_le, hm_cand, hm_fix⟩ :=
        exists_fixed_voronoiFilterStep_aux G₁ G₂ k (voronoiFilterStep G₁ G₂ C) hk
      refine ⟨m + 1, Nat.succ_le_of_lt (hm_le.trans_lt hlt), ?_, ?_⟩
      · simpa only [Function.iterate_succ_apply] using hm_cand
      · simpa only [Function.iterate_succ_apply] using hm_fix

/-- Iterating `PaperLib.Metric.voronoiFilterStep G₁ G₂` reaches a fixed point in at most `C.card`
steps at which `PaperLib.Metric.voronoiBoundaryCandidates` is empty. -/
theorem exists_fixed_voronoiFilterStep (G₁ G₂ C : Finset X) :
    ∃ n ≤ C.card,
      voronoiBoundaryCandidates G₁ G₂ ((voronoiFilterStep G₁ G₂)^[n] C) = ∅ ∧
      voronoiFilterStep G₁ G₂ ((voronoiFilterStep G₁ G₂)^[n] C) =
        (voronoiFilterStep G₁ G₂)^[n] C :=
  exists_fixed_voronoiFilterStep_aux G₁ G₂ C.card C le_rfl

/-- When `PaperLib.Metric.voronoiBoundaryCandidates G₁ G₂ C = ∅`, the closed Voronoi cell of every
candidate $c \in C$ is disjoint from the closed Voronoi cell of every $g_2 \in G_2$ relative to
$C \cup G_1 \cup G_2$. -/
theorem disjoint_voronoiCell_of_voronoiBoundaryCandidates_eq_empty {G₁ G₂ C : Finset X}
    (hempty : voronoiBoundaryCandidates G₁ G₂ C = ∅)
    {c g₂ : X} (hc : c ∈ C) (hg₂ : g₂ ∈ G₂) :
    Disjoint (voronoiCell ((C : Set X) ∪ G₁ ∪ G₂) c)
      (voronoiCell ((C : Set X) ∪ G₁ ∪ G₂) g₂) := by
  refine Set.disjoint_left.2 fun y hyc hyg₂ ↦ ?_
  have hmem : c ∈ voronoiBoundaryCandidates G₁ G₂ C :=
    mem_voronoiBoundaryCandidates_iff.2 ⟨hc, g₂, hg₂, y, hyc, hyg₂⟩
  rw [hempty] at hmem
  exact Finset.notMem_empty c hmem

/-- When `PaperLib.Metric.voronoiBoundaryCandidates G₁ G₂ C = ∅` and $C$ is interface-safe relative
to $(G_1, G_2)$, inserting $C$ into $G_1$ preserves the separating Voronoi interface
$\mathrm{voronoiInterface}(G_1, G_2)$. -/
theorem voronoiInterface_union_eq_of_voronoiBoundaryCandidates_eq_empty {G₁ G₂ C : Finset X}
    (hsafe : IsInterfaceSafe (G₁ : Set X) (G₂ : Set X) (C : Set X))
    (hempty : voronoiBoundaryCandidates G₁ G₂ C = ∅) :
    voronoiInterface ((G₁ : Set X) ∪ C) (G₂ : Set X) =
      voronoiInterface (G₁ : Set X) (G₂ : Set X) := by
  have hunion : (G₁ : Set X) ∪ G₂ ∪ C = (C : Set X) ∪ G₁ ∪ G₂ := by
    ext y
    simp only [Set.mem_union]
    tauto
  refine voronoiInterface_insert_eq_of_isInterfaceSafe hsafe fun c hc g₂ hg₂ ↦ ?_
  rw [hunion]
  exact disjoint_voronoiCell_of_voronoiBoundaryCandidates_eq_empty hempty hc hg₂

/-- Starting from any interface-safe finite candidate set $C$, iterating
`PaperLib.Metric.voronoiFilterStep` reaches in at most `C.card` steps a fixed subset
$C_{\mathrm{fixed}} \subseteq C$ whose insertion into $G_1$ preserves the separating Voronoi
interface $\mathrm{voronoiInterface}(G_1, G_2)$. -/
theorem voronoiInterface_union_fixed_voronoiFilterStep_eq {G₁ G₂ C : Finset X}
    (hsafe : IsInterfaceSafe (G₁ : Set X) (G₂ : Set X) (C : Set X)) :
    ∃ n ≤ C.card,
      voronoiFilterStep G₁ G₂ ((voronoiFilterStep G₁ G₂)^[n] C) =
        (voronoiFilterStep G₁ G₂)^[n] C ∧
      voronoiInterface ((G₁ : Set X) ∪ ((voronoiFilterStep G₁ G₂)^[n] C : Finset X))
        (G₂ : Set X) = voronoiInterface (G₁ : Set X) (G₂ : Set X) := by
  obtain ⟨n, hn, hcand, hfix⟩ := exists_fixed_voronoiFilterStep G₁ G₂ C
  have hsub : (((voronoiFilterStep G₁ G₂)^[n] C : Finset X) : Set X) ⊆ (C : Set X) :=
    Finset.coe_subset.2 (iterate_voronoiFilterStep_subset G₁ G₂ C n)
  exact ⟨n, hn, hfix, voronoiInterface_union_eq_of_voronoiBoundaryCandidates_eq_empty
    (isInterfaceSafe_mono hsub hsafe) hcand⟩

end BoundaryFiltering

/-! ### Private Concrete Witnesses on $\mathbb{R}$ and $\mathbb{R}^3$ -/

section ConcreteWitnesses

-- On $\mathbb{R}$, the separating Voronoi interface between $\{-1\}$ and $\{1\}$ is $\{0\}$.
private theorem voronoiInterface_real_neg_one_one :
    voronoiInterface ({(-1 : ℝ)} : Set ℝ) ({(1 : ℝ)} : Set ℝ) = {(0 : ℝ)} := by
  ext x
  simp only [mem_voronoiInterface_iff, Set.mem_singleton_iff, exists_eq_left,
    mem_voronoiCell_iff, Set.mem_union, Real.dist_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have ha : |x - (-1)| ≤ |x - 1| := h1 1 (Or.inr rfl)
    have hb : |x - 1| ≤ |x - (-1)| := h2 (-1) (Or.inl rfl)
    have hsq1 : (x - (-1)) ^ 2 ≤ (x - 1) ^ 2 := sq_le_sq.2 ha
    have hsq2 : (x - 1) ^ 2 ≤ (x - (-1)) ^ 2 := sq_le_sq.2 hb
    linarith
  · rintro rfl
    refine ⟨?_, ?_⟩ <;> rintro z (rfl | rfl) <;> norm_num

-- On $\mathbb{R}$, the interior site $\{-3\}$ is interface-safe relative to $(\{-1\}, \{1\})$.
private theorem isInterfaceSafe_real_neg_three :
    IsInterfaceSafe ({(-1 : ℝ)} : Set ℝ) ({(1 : ℝ)} : Set ℝ) ({(-3 : ℝ)} : Set ℝ) := by
  rw [isInterfaceSafe_iff, voronoiInterface_real_neg_one_one]
  rintro x rfl c rfl
  exact ⟨-1, Or.inl rfl, by norm_num [Real.dist_eq]⟩

-- On $\mathbb{R}$, inserting the interface-safe interior site $-3$ into $\{-1\}$ preserves the
-- separating Voronoi interface against $\{1\}$.
private theorem voronoiInterface_union_real_neg_three :
    voronoiInterface (({(-1 : ℝ)} : Set ℝ) ∪ {(-3 : ℝ)}) ({(1 : ℝ)} : Set ℝ) =
      voronoiInterface ({(-1 : ℝ)} : Set ℝ) ({(1 : ℝ)} : Set ℝ) := by
  have h1 : (({(-1 : ℝ)} : Finset ℝ) : Set ℝ) = {(-1 : ℝ)} := by simp
  have h2 : (({(1 : ℝ)} : Finset ℝ) : Set ℝ) = {(1 : ℝ)} := by simp
  rw [← h1, ← h2]
  refine voronoiInterface_union_eq_of_isInterfaceSafe ⟨(-1 : ℝ), by simp⟩ ⟨(1 : ℝ), by simp⟩
    (by simpa only [h1, h2] using isInterfaceSafe_real_neg_three) ?_
  rintro c rfl
  exact ⟨-1, by simp, by norm_num [Real.dist_eq]⟩

-- On $\mathbb{R}$, for $G_1 = \{-2\}$, $G_2 = \{2\}$, and candidate set $C = \{-4, -1\}$,
-- the boundary-violating candidate set is $\{-1\}$ (witnessed by the midpoint $1/2$).
private theorem voronoiBoundaryCandidates_real_witness :
    voronoiBoundaryCandidates ({(-2 : ℝ)} : Finset ℝ) ({(2 : ℝ)} : Finset ℝ)
      ({(-4 : ℝ), (-1 : ℝ)} : Finset ℝ) = {(-1 : ℝ)} := by
  ext c
  rw [mem_voronoiBoundaryCandidates_iff, Finset.mem_singleton]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_left, Set.Nonempty,
    Set.mem_inter_iff, mem_voronoiCell_iff, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Real.dist_eq]
  constructor
  · rintro ⟨rfl | rfl, y, hy4, hy2⟩
    · have h42 : |y - (-4)| ≤ |y - (-2)| := hy4 (-2) (Or.inl (Or.inr rfl))
      have h24 : |y - 2| ≤ |y - (-4)| := hy2 (-4) (Or.inl (Or.inl (Or.inl rfl)))
      have hs1 : (y - (-4)) ^ 2 ≤ (y - (-2)) ^ 2 := sq_le_sq.2 h42
      have hs3 : (y - 2) ^ 2 ≤ (y - (-4)) ^ 2 := sq_le_sq.2 h24
      linarith [hs1, hs3]
    · rfl
  · rintro rfl
    refine ⟨Or.inr rfl, 1 / 2, ?_, ?_⟩ <;>
      rintro z (((rfl | rfl) | rfl) | rfl) <;> norm_num

-- On $\mathbb{R}$, one step of `PaperLib.Metric.voronoiFilterStep` removes the
-- boundary-violating candidate $-1$ from $\{-4, -1\}$ and leaves $\{-4\}$.
private theorem voronoiFilterStep_real_witness :
    voronoiFilterStep ({(-2 : ℝ)} : Finset ℝ) ({(2 : ℝ)} : Finset ℝ)
      ({(-4 : ℝ), (-1 : ℝ)} : Finset ℝ) = {(-4 : ℝ)} := by
  ext c
  rw [mem_voronoiFilterStep_iff, voronoiBoundaryCandidates_real_witness]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  aesop

-- On $\mathbb{R}$, after one filtering step on $\{-4, -1\}$, inserting the filtered candidate
-- set into $\{-2\}$ preserves the separating Voronoi interface against $\{2\}$.
private theorem voronoiInterface_union_filterStep_real_witness :
    voronoiInterface (({(-2 : ℝ)} : Finset ℝ) ∪
        (voronoiFilterStep ({(-2 : ℝ)} : Finset ℝ) ({(2 : ℝ)} : Finset ℝ)
          ({(-4 : ℝ), (-1 : ℝ)} : Finset ℝ) : Finset ℝ))
      (({(2 : ℝ)} : Finset ℝ) : Set ℝ) =
      voronoiInterface (({(-2 : ℝ)} : Finset ℝ) : Set ℝ)
        (({(2 : ℝ)} : Finset ℝ) : Set ℝ) := by
  rw [voronoiFilterStep_real_witness]
  refine voronoiInterface_union_eq_of_isInterfaceSafe
    ⟨(-2 : ℝ), Finset.mem_singleton_self _⟩ ⟨(2 : ℝ), Finset.mem_singleton_self _⟩ ?_ ?_
  · rw [isInterfaceSafe_iff]
    rintro x hx c hcm
    simp only [mem_voronoiInterface_iff, Finset.coe_singleton, Set.mem_singleton_iff,
      exists_eq_left, mem_voronoiCell_iff, Real.dist_eq] at hx
    rcases hx with ⟨hL, hR⟩
    have ha : |x - (-2)| ≤ |x - 2| := hL 2 (Or.inr rfl)
    have hb : |x - 2| ≤ |x - (-2)| := hR (-2) (Or.inl rfl)
    have hs1 : (x - (-2)) ^ 2 ≤ (x - 2) ^ 2 := sq_le_sq.2 ha
    have hs2 : (x - 2) ^ 2 ≤ (x - (-2)) ^ 2 := sq_le_sq.2 hb
    have hx0 : x = 0 := by linarith
    subst hx0
    rcases Finset.mem_singleton.1 (Finset.mem_coe.1 hcm) with rfl
    exact ⟨-2, Or.inl (Finset.mem_singleton_self _), by norm_num [Real.dist_eq]⟩
  · rintro c hcm
    rcases Finset.mem_singleton.1 (Finset.mem_coe.1 hcm) with rfl
    exact ⟨-2, Finset.mem_singleton_self _, by norm_num [Real.dist_eq]⟩

private noncomputable abbrev euclid3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[x, y, z]

private lemma euclid3_dist_le_iff (y x z : EuclideanSpace ℝ (Fin 3)) :
    dist y x ≤ dist y z ↔
      2 * (y 0 * (z 0 - x 0) + y 1 * (z 1 - x 1) + y 2 * (z 2 - x 2)) ≤
        (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
  rw [dist_le_dist_iff_mem_bisectorHalfSpace, mem_bisectorHalfSpace_iff,
    PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_three, Real.inner_apply, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private lemma euclid3_dist_lt_iff (y x z : EuclideanSpace ℝ (Fin 3)) :
    dist y x < dist y z ↔
      2 * (y 0 * (z 0 - x 0) + y 1 * (z 1 - x 1) + y 2 * (z 2 - x 2)) <
        (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
  rw [dist_lt_dist_iff_two_mul_inner_lt, PiLp.inner_apply, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_three, Real.inner_apply, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

-- In $\mathbb{R}^3$, the separating Voronoi interface between $\{(-1, 0, 0)\}$ and
-- $\{(1, 0, 0)\}$ is the coordinate plane $\{x \in \mathbb{R}^3 : x_0 = 0\}$.
private theorem voronoiInterface_euclidean3_witness :
    voronoiInterface ({(!₂[(-1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3))} : Set _)
      ({!₂[(1 : ℝ), 0, 0]} : Set _) = {x : EuclideanSpace ℝ (Fin 3) | x 0 = 0} := by
  ext x
  simp only [mem_voronoiInterface_iff, Set.mem_singleton_iff, exists_eq_left,
    mem_voronoiCell_iff, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have ha := (euclid3_dist_le_iff x (euclid3 (-1) 0 0) (euclid3 1 0 0)).1
      (h1 (euclid3 1 0 0) (Or.inr rfl))
    have hb := (euclid3_dist_le_iff x (euclid3 1 0 0) (euclid3 (-1) 0 0)).1
      (h2 (euclid3 (-1) 0 0) (Or.inl rfl))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons] at ha hb
    linarith
  · intro hx0
    refine ⟨?_, ?_⟩ <;> rintro z (rfl | rfl) <;> rw [euclid3_dist_le_iff] <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons] <;> linarith

-- In $\mathbb{R}^3$, the interior generator $\{(-2, 0, 0)\}$ is interface-safe relative to
-- $(\{(-1, 0, 0)\}, \{(1, 0, 0)\})$.
private theorem isInterfaceSafe_euclidean3_witness :
    IsInterfaceSafe ({(!₂[(-1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3))} : Set _)
      ({!₂[(1 : ℝ), 0, 0]} : Set _) ({!₂[(-2 : ℝ), 0, 0]} : Set _) := by
  rw [isInterfaceSafe_iff, voronoiInterface_euclidean3_witness]
  rintro x hx0 c rfl
  refine ⟨euclid3 (-1) 0 0, Or.inl rfl, ?_⟩
  rw [euclid3_dist_lt_iff]
  simp only [Set.mem_ofPred_eq] at hx0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons]
  linarith

-- In $\mathbb{R}^3$, inserting the interface-safe interior generator $(-2, 0, 0)$ into
-- $\{(-1, 0, 0)\}$ preserves the separating Voronoi interface against $\{(1, 0, 0)\}$.
private theorem voronoiInterface_union_euclidean3_witness :
    voronoiInterface (({(!₂[(-1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3))} : Set _) ∪
        {!₂[(-2 : ℝ), 0, 0]})
      ({!₂[(1 : ℝ), 0, 0]} : Set _) =
      voronoiInterface ({(!₂[(-1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3))} : Set _)
        ({!₂[(1 : ℝ), 0, 0]} : Set _) := by
  have h1 : (({euclid3 (-1) 0 0} : Finset (EuclideanSpace ℝ (Fin 3))) : Set _) =
      {euclid3 (-1) 0 0} := by simp
  have h2 : (({euclid3 1 0 0} : Finset (EuclideanSpace ℝ (Fin 3))) : Set _) =
      {euclid3 1 0 0} := by simp
  change voronoiInterface ({euclid3 (-1) 0 0} ∪ {euclid3 (-2) 0 0}) {euclid3 1 0 0} =
    voronoiInterface {euclid3 (-1) 0 0} {euclid3 1 0 0}
  rw [← h1, ← h2]
  refine voronoiInterface_union_eq_of_isInterfaceSafe ⟨euclid3 (-1) 0 0, by simp⟩
    ⟨euclid3 1 0 0, by simp⟩
    (by simpa only [h1, h2] using isInterfaceSafe_euclidean3_witness) ?_
  rintro c rfl
  refine ⟨euclid3 (-1) 0 0, by simp, fun g₂ hg₂ ↦ ?_⟩
  rcases Finset.mem_singleton.1 hg₂ with rfl
  rw [euclid3_dist_lt_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons]
  norm_num

-- In $\mathbb{R}^3$, for $G_1 = \{(-1, 0, 0)\}$, $G_2 = \{(1, 0, 0)\}$, and candidate set
-- $C = \{(-2, 0, 0), (-2, 3, 6)\}$, the boundary-violating candidate set is $\{(-2, 3, 6)\}$
-- (witnessed by $(7, 3, 6)$, where both $(-2, 3, 6)$ and $(1, 0, 0)$ have squared distance $81$).
private theorem voronoiBoundaryCandidates_euclidean3_witness :
    voronoiBoundaryCandidates
      ({(!₂[(-1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3))} : Finset _)
      ({!₂[(1 : ℝ), 0, 0]} : Finset _)
      ({!₂[(-2 : ℝ), 0, 0], !₂[(-2 : ℝ), 3, 6]} : Finset _) = {!₂[(-2 : ℝ), 3, 6]} := by
  classical
  change voronoiBoundaryCandidates {euclid3 (-1) 0 0} {euclid3 1 0 0}
    {euclid3 (-2) 0 0, euclid3 (-2) 3 6} = {euclid3 (-2) 3 6}
  ext c
  rw [mem_voronoiBoundaryCandidates_iff, Finset.mem_singleton]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_left, Set.Nonempty,
    Set.mem_inter_iff, mem_voronoiCell_iff, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, y, hy_safe, hy_right⟩
    · have h1 := (euclid3_dist_le_iff y (euclid3 (-2) 0 0) (euclid3 (-1) 0 0)).1
        (hy_safe (euclid3 (-1) 0 0) (Or.inl (Or.inr rfl)))
      have h2 := (euclid3_dist_le_iff y (euclid3 1 0 0) (euclid3 (-1) 0 0)).1
        (hy_right (euclid3 (-1) 0 0) (Or.inl (Or.inr rfl)))
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons] at h1 h2
      linarith
    · rfl
  · rintro rfl
    refine ⟨Or.inr rfl, euclid3 7 3 6, ?_, ?_⟩ <;>
      rintro z (((rfl | rfl) | rfl) | rfl) <;> rw [euclid3_dist_le_iff] <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons] <;> norm_num

-- In $\mathbb{R}^3$, one step of `PaperLib.Metric.voronoiFilterStep` removes the off-axis
-- boundary-violating candidate $(-2, 3, 6)$ from $\{(-2, 0, 0), (-2, 3, 6)\}$ and leaves
-- $\{(-2, 0, 0)\}$.
private theorem voronoiFilterStep_euclidean3_witness :
    voronoiFilterStep
      ({(!₂[(-1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3))} : Finset _)
      ({!₂[(1 : ℝ), 0, 0]} : Finset _)
      ({!₂[(-2 : ℝ), 0, 0], !₂[(-2 : ℝ), 3, 6]} : Finset _) = {!₂[(-2 : ℝ), 0, 0]} := by
  classical
  ext c
  rw [mem_voronoiFilterStep_iff, voronoiBoundaryCandidates_euclidean3_witness]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  aesop

-- In $\mathbb{R}^3$, after one filtering step on $\{(-2, 0, 0), (-2, 3, 6)\}$, inserting the
-- filtered candidate set into $\{(-1, 0, 0)\}$ preserves the separating Voronoi interface against
-- $\{(1, 0, 0)\}$.
private theorem voronoiInterface_union_filterStep_euclidean3_witness :
    voronoiInterface
      ((({!₂[(-1 : ℝ), 0, 0]} : Finset (EuclideanSpace ℝ (Fin 3))) ∪
        voronoiFilterStep
          ({!₂[(-1 : ℝ), 0, 0]} : Finset (EuclideanSpace ℝ (Fin 3)))
          ({!₂[(1 : ℝ), 0, 0]} : Finset (EuclideanSpace ℝ (Fin 3)))
          ({!₂[(-2 : ℝ), 0, 0], !₂[(-2 : ℝ), 3, 6]} : Finset (EuclideanSpace ℝ (Fin 3))) :
          Finset (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))
      (({!₂[(1 : ℝ), 0, 0]} : Finset (EuclideanSpace ℝ (Fin 3))) : Set _) =
      voronoiInterface
        (({!₂[(-1 : ℝ), 0, 0]} : Finset (EuclideanSpace ℝ (Fin 3))) : Set _)
        (({!₂[(1 : ℝ), 0, 0]} : Finset (EuclideanSpace ℝ (Fin 3))) : Set _) := by
  rw [voronoiFilterStep_euclidean3_witness, Finset.coe_union, Finset.coe_singleton,
    Finset.coe_singleton, Finset.coe_singleton]
  exact voronoiInterface_union_euclidean3_witness

end ConcreteWitnesses

end PaperLib.Metric

end
