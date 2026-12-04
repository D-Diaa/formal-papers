module

public import PaperLib.Geometry.Metric.CutMetric.Defs
public import PaperLib.Combinatorics.SimpleGraph.CliqueCover
public import PaperLib.Geometry.Metric.GromovHausdorff.ScaledSimplex
import PaperLib.Geometry.Metric.GromovHausdorff.Borsuk
import PaperLib.Geometry.Metric.CutMetric.Assouad

/-!
# Nesting Resolution Simple Graphs, Two-Distance GH Bounds, and $\ell_1$-Dimension

This module develops the simple-graph resolution of the Bandelt--Chepoi--Laurent nesting hypergraph
and the Gromov--Hausdorff characterizations of graph chromatic numbers, clique cover numbers, and
rectilinear ($\ell_1$) dimension:

- **Asteroid triplets and resolution simple graphs** (`PaperLib.Metric.asteroidTriplets`,
  `PaperLib.Metric.nestingResolutionGraph`, `PaperLib.Metric.nestingResolutionGraphs`):
  the finite family of `3`-element asteroid subsets of a cut family `C : Finset (Cut X)`, the
  simple graph `nestingResolutionGraph C σ` obtained by replacing each asteroid triplet `t` by a
  chosen `2`-element edge `σ t` alongside all incompatible cut pairs, and the resolution family
  `nestingResolutionGraphs C` of cardinality at most `3 ^ (asteroidTriplets C).card`.
- **Resolution reduction for nesting hypergraph colorability**
  (`PaperLib.Metric.exists_subtype_isProperColoring_nestingHypergraph_iff_exists_colorable`,
  `PaperLib.Metric.exists_isProperColoring_nestingHypergraph_iff_exists_colorable`,
  `PaperLib.Metric.iInf_chromaticNumber_nestingResolutionGraphs_le_iff`):
  `m`-colorability of `nestingHypergraph C` is equivalent to `m`-colorability of at least one
  simple graph in `nestingResolutionGraphs C`.
- **Two-distance Gromov--Hausdorff characterizations**
  (`PaperLib.SimpleGraph.two_mul_ghDist_twoDistSpace_le_b`,
  `PaperLib.SimpleGraph.colorable_iff_two_mul_ghDist_le_a`,
  `PaperLib.SimpleGraph.colorable_iff_two_mul_ghDist_lt_b`,
  `PaperLib.SimpleGraph.two_mul_ghDist_eq_b_of_not_colorable`,
  `PaperLib.SimpleGraph.chromaticNumber_eq_add_one_sSup_ghDist`,
  `PaperLib.SimpleGraph.isCliqueCoverable_iff_two_mul_ghDist_lt_b`,
  `PaperLib.SimpleGraph.cliqueCoverNumber_eq_add_one_sSup_ghDist`):
  for any finite nonempty simple graph `G` and real parameters `0 < a < b ≤ 2 * a`, comparing the
  scaled simplex `PaperLib.Metric.FinSimplex k a` against
  `PaperLib.SimpleGraph.TwoDistSpace G a b` in Gromov--Hausdorff distance characterizes
  `k`-colorability, `G.chromaticNumber`, and dually `k`-clique-coverability and
  `G.cliqueCoverNumber` via `Gᶜ`.
- **Gromov--Hausdorff criterion for $\ell_1$-dimension**
  (`PaperLib.Metric.minChromatic_nestingResolutionGraphs_eq_iff_least_ghDist_lt`,
  `PaperLib.Metric.l1Dim_eq_iff_least_cutDecomposition_ghDist_lt`):
  characterization of `l1Dim X` on nontrivial finite metric spaces as the least `m ≥ 1` admitting a
  positive cut decomposition `(C, w)` and resolution graph `G ∈ nestingResolutionGraphs C` with
  `2 * ghDist (FinSimplex m a) (TwoDistSpace G a b) < b`.

## Main definitions

- `PaperLib.Metric.asteroidTriplets`, `PaperLib.Metric.nestingResolutionGraph`,
  `PaperLib.Metric.nestingResolutionGraphs`.

## Main results

- `PaperLib.Metric.mem_asteroidTriplets_iff`,
  `PaperLib.Metric.isAsteroidTriplet_of_mem_asteroidTriplets`.
- `PaperLib.Metric.nestingResolutionGraph_adj`,
  `PaperLib.Metric.nestingResolutionGraphs_nonempty`,
  `PaperLib.Metric.finite_nestingResolutionGraphs`,
  `PaperLib.Metric.ncard_nestingResolutionGraphs_le`.
- `PaperLib.Metric.exists_subtype_isProperColoring_nestingHypergraph_iff_exists_colorable`,
  `PaperLib.Metric.exists_isProperColoring_nestingHypergraph_iff_exists_colorable`,
  `PaperLib.Metric.iInf_chromaticNumber_nestingResolutionGraphs_le_iff`,
  `PaperLib.Metric.iInf_chromaticNumber_nestingResolutionGraphs_le_iff_exists_isProperColoring`.
- `PaperLib.SimpleGraph.two_mul_ghDist_twoDistSpace_le_b`,
  `PaperLib.SimpleGraph.colorable_iff_two_mul_ghDist_le_a`,
  `PaperLib.SimpleGraph.colorable_iff_two_mul_ghDist_lt_b`,
  `PaperLib.SimpleGraph.two_mul_ghDist_eq_b_of_not_colorable`,
  `PaperLib.SimpleGraph.lt_chromaticNumber_of_two_mul_ghDist_eq`,
  `PaperLib.SimpleGraph.finite_two_mul_ghDist_eq_b_set`,
  `PaperLib.SimpleGraph.chromaticNumber_eq_add_one_sSup_ghDist`,
  `PaperLib.SimpleGraph.isCliqueCoverable_iff_two_mul_ghDist_le_a`,
  `PaperLib.SimpleGraph.isCliqueCoverable_iff_two_mul_ghDist_lt_b`,
  `PaperLib.SimpleGraph.two_mul_ghDist_compl_eq_b_of_not_isCliqueCoverable`,
  `PaperLib.SimpleGraph.lt_cliqueCoverNumber_of_two_mul_ghDist_compl_eq`,
  `PaperLib.SimpleGraph.finite_two_mul_ghDist_compl_eq_b_set`,
  `PaperLib.SimpleGraph.cliqueCoverNumber_eq_add_one_sSup_ghDist`.
- `PaperLib.Metric.HasCutDecomposition.nonempty_of_nontrivial`,
  `PaperLib.Metric.minChromatic_nestingResolutionGraphs_eq_iff_least_ghDist_lt`,
  `PaperLib.Metric.isRectilinearEmbeddable_iff_exists_cutDecomposition_ghDist_lt`,
  `PaperLib.Metric.l1Dim_eq_iInf_cutDecomposition_ghDist_lt`,
  `PaperLib.Metric.l1Dim_eq_iff_least_cutDecomposition_ghDist_lt`.

## References

- Michel Marie Deza and Monique Laurent, *Geometry of Cuts and Metrics*, Algorithms and
  Combinatorics 15, Springer, Berlin, 1997, `doi:10.1007/978-3-642-04295-9`.
- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*,
  Grundlehren der mathematischen Wissenschaften 319, Springer, Berlin, 1999,
  `doi:10.1007/978-3-662-12494-9`.
- Jiří Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer,
  New York, 2002, `doi:10.1007/978-1-4613-0039-7`.
-/

public section

open scoped BigOperators

namespace PaperLib.Metric

/-! ### 1. Asteroid Triplets and Resolution Simple Graphs -/

section ResolutionGraphs

variable {X : Type*}

/-- The finite family $\mathcal{A}(\mathcal{C})$ of all `3`-element subsets `t : Finset ↥C` whose
three cuts form an asteroid triplet in `C : Finset (Cut X)`. -/
noncomputable def asteroidTriplets (C : Finset (Cut X)) : Finset (Finset ↥C) :=
  let _ : DecidableEq (Cut X) := Classical.decEq _
  (C.attach.powersetCard 3).filter fun t ↦
    @decide (∃ a b c : ↥C, (t : Set ↥C) = {a, b, c} ∧ Cut.IsAsteroidTriplet a.1 b.1 c.1)
      (Classical.propDecidable _)

/-- Equational unfolding of `PaperLib.Metric.asteroidTriplets`. -/
theorem asteroidTriplets_def (C : Finset (Cut X)) :
    asteroidTriplets C =
      let _ : DecidableEq (Cut X) := Classical.decEq _
      Finset.filter (fun t : Finset ↥C ↦
        @decide (∃ a b c : ↥C, (t : Set ↥C) = {a, b, c} ∧ Cut.IsAsteroidTriplet a.1 b.1 c.1)
          (Classical.propDecidable _))
        (C.attach.powersetCard 3) := by
  rfl

/-- Membership characterization for `PaperLib.Metric.asteroidTriplets C` via `Set` coercion. -/
@[simp, grind =]
theorem mem_asteroidTriplets_iff_coe {C : Finset (Cut X)} {t : Finset ↥C} :
    t ∈ asteroidTriplets C ↔
      t.card = 3 ∧ ∃ a b c : ↥C, (t : Set ↥C) = {a, b, c} ∧ Cut.IsAsteroidTriplet a.1 b.1 c.1 := by
  classical
  change t ∈ (C.attach.powersetCard 3).filter _ ↔ _
  simp only [Finset.mem_filter, Finset.mem_powersetCard, decide_eq_true_eq]
  have hsub : t ⊆ C.attach := fun x _ ↦ Finset.mem_attach C x
  exact ⟨fun ⟨⟨_, hcard⟩, hex⟩ ↦ ⟨hcard, hex⟩, fun ⟨hcard, hex⟩ ↦ ⟨⟨hsub, hcard⟩, hex⟩⟩

/-- Membership characterization for `PaperLib.Metric.asteroidTriplets C` as a `3`-element
`Finset`. -/
theorem mem_asteroidTriplets_iff {C : Finset (Cut X)} [DecidableEq ↥C] {t : Finset ↥C} :
    t ∈ asteroidTriplets C ↔
      t.card = 3 ∧ ∃ a b c : ↥C, t = {a, b, c} ∧ Cut.IsAsteroidTriplet a.1 b.1 c.1 := by
  rw [mem_asteroidTriplets_iff_coe]
  exact and_congr_right fun _ ↦ exists_congr fun a ↦ exists_congr fun b ↦ exists_congr fun c ↦
    and_congr_left fun _ ↦ by rw [← Finset.coe_inj]; simp

/-- Every element `t ∈ asteroidTriplets C` has cardinality `3`. -/
theorem card_eq_three_of_mem_asteroidTriplets {C : Finset (Cut X)} {t : Finset ↥C}
    (ht : t ∈ asteroidTriplets C) : t.card = 3 :=
  (mem_asteroidTriplets_iff_coe.mp ht).1

/-- Any three pairwise distinct cuts inside an asteroid-triplet subset `t ∈ asteroidTriplets C`
form an asteroid triplet. -/
theorem isAsteroidTriplet_of_mem_asteroidTriplets {C : Finset (Cut X)} {t : Finset ↥C}
    (ht : t ∈ asteroidTriplets C) {u v w : ↥C} (hu : u ∈ t) (hv : v ∈ t) (hw : w ∈ t)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    Cut.IsAsteroidTriplet u.1 v.1 w.1 := by
  obtain ⟨_, a, b, c, ht_eq, hat⟩ := mem_asteroidTriplets_iff_coe.mp ht
  have hu' : u ∈ ({a, b, c} : Set ↥C) := ht_eq ▸ Finset.mem_coe.mpr hu
  have hv' : v ∈ ({a, b, c} : Set ↥C) := ht_eq ▸ Finset.mem_coe.mpr hv
  have hw' : w ∈ ({a, b, c} : Set ↥C) := ht_eq ▸ Finset.mem_coe.mpr hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu' hv' hw'
  rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;>
    rcases hw' with rfl | rfl | rfl <;>
    first | exact (huv rfl).elim | exact (hvw rfl).elim | exact (huw rfl).elim |
      exact hat | exact hat.swap_right | exact hat.swap_left |
      exact hat.cycle | exact hat.cycle.cycle | exact hat.symm_outer

/-- Constructing a `3`-element asteroid-triplet subset from three cuts forming an asteroid triplet
in `C`. -/
theorem pair_insert_mem_asteroidTriplets {C : Finset (Cut X)} [DecidableEq ↥C]
    {a b c : ↥C} (hat : Cut.IsAsteroidTriplet a.1 b.1 c.1) :
    ({a, b, c} : Finset ↥C) ∈ asteroidTriplets C := by
  have hat' := (Cut.isAsteroidTriplet_iff a.1 b.1 c.1).mp hat
  have hab : a ≠ b := fun h ↦ hat'.1 (congrArg Subtype.val h)
  have hbc : b ≠ c := fun h ↦ hat'.2.1 (congrArg Subtype.val h)
  have hac : a ≠ c := fun h ↦ hat'.2.2.1 (congrArg Subtype.val h)
  refine mem_asteroidTriplets_iff.mpr ⟨?_, a, b, c, rfl, hat⟩
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

/-- The *resolution simple graph* $G_\sigma$ on `↥C` determined by a choice function `σ` picking a
non-diagonal `2`-element edge `σ t` inside each `3`-element asteroid triplet
`t ∈ asteroidTriplets C`, together with all incompatible pairs in `C`. -/
def nestingResolutionGraph (C : Finset (Cut X))
    (σ : (t : {t : Finset ↥C // t ∈ asteroidTriplets C}) →
      {e : Sym2 ↥C // ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ t.1}) :
    SimpleGraph ↥C where
  Adj u v := u.1.Incompatible v.1 ∨ ∃ t, (σ t).1 = s(u, v)
  symm := ⟨fun _ _ h ↦ h.elim (Or.inl ∘ Cut.Incompatible.symm)
    fun ⟨t, ht⟩ ↦ Or.inr ⟨t, ht.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun u h ↦ h.elim (Cut.Incompatible.irrefl u.1)
    fun ⟨t, ht⟩ ↦ (σ t).2.1 (ht ▸ Sym2.mk_isDiag_iff.mpr rfl)⟩

/-- Equational unfolding of adjacency in `PaperLib.Metric.nestingResolutionGraph`. -/
theorem nestingResolutionGraph_def (C : Finset (Cut X))
    (σ : (t : {t : Finset ↥C // t ∈ asteroidTriplets C}) →
      {e : Sym2 ↥C // ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ t.1}) (u v : ↥C) :
    (nestingResolutionGraph C σ).Adj u v = (u.1.Incompatible v.1 ∨ ∃ t, (σ t).1 = s(u, v)) := by
  rfl

/-- Adjacency characterization for `PaperLib.Metric.nestingResolutionGraph C σ`. -/
@[simp, grind =]
theorem nestingResolutionGraph_adj {C : Finset (Cut X)}
    {σ : (t : {t : Finset ↥C // t ∈ asteroidTriplets C}) →
      {e : Sym2 ↥C // ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ t.1}} {u v : ↥C} :
    (nestingResolutionGraph C σ).Adj u v ↔ u.1.Incompatible v.1 ∨ ∃ t, (σ t).1 = s(u, v) := by
  rfl

private lemma card_validEdges_eq_three {C : Finset (Cut X)} [DecidableEq ↥C]
    (t : {t : Finset ↥C // t ∈ asteroidTriplets C}) :
    Fintype.card {e : Sym2 ↥C // ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ t.1} = 3 := by
  obtain ⟨_, a, b, c, ht_eq, hat⟩ := mem_asteroidTriplets_iff.mp t.2
  have hat' := (Cut.isAsteroidTriplet_iff a.1 b.1 c.1).mp hat
  have hab : a ≠ b := fun h ↦ hat'.1 (congrArg Subtype.val h)
  have hbc : b ≠ c := fun h ↦ hat'.2.1 (congrArg Subtype.val h)
  have hac : a ≠ c := fun h ↦ hat'.2.2.1 (congrArg Subtype.val h)
  let S : Finset (Sym2 ↥C) := {s(a, b), s(b, c), s(a, c)}
  have hmem_iff : ∀ e : Sym2 ↥C, (¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ t.1) ↔ e ∈ S := by
    rintro ⟨u, v⟩
    simp only [Sym2.mk_isDiag_iff, Sym2.mem_iff, forall_eq_or_imp, forall_eq, ht_eq,
      Finset.mem_insert, Finset.mem_singleton, S, Sym2.eq_iff]
    constructor
    · rintro ⟨huv, hu, hv⟩
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> tauto
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
      · exact ⟨hab, Or.inl rfl, Or.inr (Or.inl rfl)⟩
      · exact ⟨hab.symm, Or.inr (Or.inl rfl), Or.inl rfl⟩
      · exact ⟨hbc, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
      · exact ⟨hbc.symm, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
      · exact ⟨hac, Or.inl rfl, Or.inr (Or.inr rfl)⟩
      · exact ⟨hac.symm, Or.inr (Or.inr rfl), Or.inl rfl⟩
  have hS12 : (s(a, b) : Sym2 ↥C) ≠ s(b, c) := by
    rw [Ne, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨h1, _⟩); exacts [hab h1, hac h1]
  have hS13 : (s(a, b) : Sym2 ↥C) ≠ s(a, c) := by
    rw [Ne, Sym2.eq_iff]; rintro (⟨_, h2⟩ | ⟨h1, _⟩); exacts [hbc h2, hac h1]
  have hS23 : (s(b, c) : Sym2 ↥C) ≠ s(a, c) := by
    rw [Ne, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨h1, _⟩); exacts [hab h1.symm, hbc h1]
  have hScard : S.card = 3 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by simp [hS12, hS13]),
      Finset.card_insert_of_notMem (by simp [hS23]), Finset.card_singleton]
  let eqv : {e : Sym2 ↥C // ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ t.1} ≃ ↥S :=
    { toFun := fun e ↦ ⟨e.1, (hmem_iff e.1).mp e.2⟩
      invFun := fun e ↦ ⟨e.1, (hmem_iff e.1).mpr e.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr eqv, Fintype.card_coe, hScard]

/-- Every asteroid triplet `t ∈ asteroidTriplets C` admits at least one valid `2`-element edge, so
the type of resolution choice functions is inhabited. -/
theorem resolutionChoice_nonempty (C : Finset (Cut X)) :
    Nonempty ((t : {t : Finset ↥C // t ∈ asteroidTriplets C}) →
      {e : Sym2 ↥C // ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ t.1}) := by
  classical
  refine ⟨fun t ↦ (Fintype.card_pos_iff.mp ?_).some⟩
  rw [card_validEdges_eq_three t]; decide

/-- The *resolution family* $\mathcal{G}(\mathcal{C})$ of simple graphs on `↥C` obtained as the
range of `PaperLib.Metric.nestingResolutionGraph C` over all asteroid-triplet pair selections
`σ`. -/
def nestingResolutionGraphs (C : Finset (Cut X)) : Set (SimpleGraph ↥C) :=
  Set.range (nestingResolutionGraph C)

/-- Equational unfolding of `PaperLib.Metric.nestingResolutionGraphs`. -/
theorem nestingResolutionGraphs_def (C : Finset (Cut X)) :
    nestingResolutionGraphs C = Set.range (nestingResolutionGraph C) := by
  rfl

/-- Membership characterization for `PaperLib.Metric.nestingResolutionGraphs C`. -/
@[grind =]
theorem mem_nestingResolutionGraphs_iff {C : Finset (Cut X)} {G : SimpleGraph ↥C} :
    G ∈ nestingResolutionGraphs C ↔ ∃ σ, nestingResolutionGraph C σ = G := by
  rfl

/-- The resolution family `nestingResolutionGraphs C` is always nonempty. -/
theorem nestingResolutionGraphs_nonempty (C : Finset (Cut X)) :
    (nestingResolutionGraphs C).Nonempty := by
  obtain ⟨σ⟩ := resolutionChoice_nonempty C
  exact ⟨nestingResolutionGraph C σ, mem_nestingResolutionGraphs_iff.mpr ⟨σ, rfl⟩⟩

/-- The resolution family `nestingResolutionGraphs C` is finite. -/
theorem finite_nestingResolutionGraphs (C : Finset (Cut X)) :
    (nestingResolutionGraphs C).Finite := by
  classical exact Set.finite_range (nestingResolutionGraph C)

/-- Upper bound `|\mathcal{G}(\mathcal{C})| ≤ 3^{|\mathcal{A}(\mathcal{C})|}` on the number of
resolution simple graphs of a finite cut family `C`. -/
theorem ncard_nestingResolutionGraphs_le (C : Finset (Cut X)) :
    (nestingResolutionGraphs C).ncard ≤ 3 ^ (asteroidTriplets C).card := by
  classical
  let Choice := (t : {t : Finset ↥C // t ∈ asteroidTriplets C}) →
    {e : Sym2 ↥C // ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ t.1}
  have hcard : Fintype.card Choice = 3 ^ (asteroidTriplets C).card := by
    dsimp only [Choice]
    rw [Fintype.card_pi]
    simp_rw [card_validEdges_eq_three]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  rw [nestingResolutionGraphs_def, ← Set.image_univ]
  calc
    (nestingResolutionGraph C '' (Set.univ : Set Choice)).ncard
        ≤ (Set.univ : Set Choice).ncard := Set.ncard_image_le Set.finite_univ
    _ = 3 ^ (asteroidTriplets C).card := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, hcard]

/-- **Resolution reduction (subtype coloring form).** For any finite cut family `C : Finset (Cut X)`
and any `m : ℕ`, there exists a map `col : ↥C → Fin m` with no monochromatic incompatible pairs and
no monochromatic asteroid triplets if and only if some simple graph `G ∈ nestingResolutionGraphs C`
is `m`-colorable. -/
theorem exists_subtype_isProperColoring_nestingHypergraph_iff_exists_colorable
    (C : Finset (Cut X)) (m : ℕ) :
    (∃ col : ↥C → Fin m,
      (∀ c₁ c₂ : ↥C, c₁.1.Incompatible c₂.1 → col c₁ ≠ col c₂) ∧
      (∀ c₁ c₂ c₃ : ↥C, Cut.IsAsteroidTriplet c₁.1 c₂.1 c₃.1 →
        ¬ (col c₁ = col c₂ ∧ col c₂ = col c₃))) ↔
      ∃ G ∈ nestingResolutionGraphs C, G.Colorable m := by
  classical
  constructor
  · rintro ⟨col, hinc, hast⟩
    have hex_edge : ∀ t : {t : Finset ↥C // t ∈ asteroidTriplets C},
        ∃ e : {e : Sym2 ↥C // ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ t.1},
          ∀ u v : ↥C, e.1 = s(u, v) → col u ≠ col v := fun t ↦ by
      obtain ⟨_, a, b, c, ht_eq, hat⟩ := mem_asteroidTriplets_iff.mp t.2
      have hat' := (Cut.isAsteroidTriplet_iff a.1 b.1 c.1).mp hat
      have hab : a ≠ b := fun h ↦ hat'.1 (congrArg Subtype.val h)
      have hbc : b ≠ c := fun h ↦ hat'.2.1 (congrArg Subtype.val h)
      have hnot_mono := hast a b c hat
      by_cases hcol_ab : col a = col b
      · have hcol_bc : col b ≠ col c := fun h ↦ hnot_mono ⟨hcol_ab, h⟩
        refine ⟨⟨s(b, c), Sym2.mk_isDiag_iff.not.mpr hbc, ?_⟩, fun u v huv ↦ ?_⟩
        · intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp [ht_eq]
        · rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hcol_bc
          · exact Ne.symm hcol_bc
      · refine ⟨⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab, ?_⟩, fun u v huv ↦ ?_⟩
        · intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp [ht_eq]
        · rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hcol_ab
          · exact Ne.symm hcol_ab
    let σ := fun t ↦ (hex_edge t).choose
    refine ⟨nestingResolutionGraph C σ, ⟨σ, rfl⟩,
      ⟨_root_.SimpleGraph.Coloring.mk col fun {u v} hadj ↦ ?_⟩⟩
    exact (nestingResolutionGraph_adj.mp hadj).elim (hinc u v) fun ⟨t, ht⟩ ↦
      (hex_edge t).choose_spec u v ht
  · rintro ⟨_, ⟨σ, rfl⟩, ⟨col⟩⟩
    refine ⟨col, fun c₁ c₂ hinc ↦ col.valid (nestingResolutionGraph_adj.mpr (Or.inl hinc)), ?_⟩
    intro c₁ c₂ c₃ hat ⟨h12, h23⟩
    let t : {t : Finset ↥C // t ∈ asteroidTriplets C} :=
      ⟨{c₁, c₂, c₃}, pair_insert_mem_asteroidTriplets hat⟩
    let u₀ : ↥C := (σ t).1.out.fst
    let v₀ : ↥C := (σ t).1.out.snd
    have he_eq : (σ t).1 = s(u₀, v₀) := (Sym2.mk_fst_out_snd_out (σ t).1).symm
    have huv_col : col u₀ ≠ col v₀ :=
      col.valid (nestingResolutionGraph_adj.mpr (Or.inr ⟨t, he_eq⟩))
    have hu_mem : u₀ ∈ ({c₁, c₂, c₃} : Finset ↥C) := (σ t).2.2 u₀ (Sym2.out_fst_mem (σ t).1)
    have hv_mem : v₀ ∈ ({c₁, c₂, c₃} : Finset ↥C) := (σ t).2.2 v₀ (Sym2.out_snd_mem (σ t).1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem hv_mem
    have h13 : col c₁ = col c₃ := h12.trans h23
    rcases hu_mem with hu | hu | hu <;> rcases hv_mem with hv | hv | hv <;>
      rw [hu, hv] at huv_col <;>
      first | exact huv_col rfl | exact huv_col h12 | exact huv_col h13 |
        exact huv_col h12.symm | exact huv_col h23 | exact huv_col h13.symm | exact huv_col h23.symm

/-- **Resolution reduction (ambient hypergraph coloring form).** When `0 < m` or `C` is nonempty,
`nestingHypergraph C` admits a proper ambient `m`-coloring `col : Cut X → Fin m` if and only if
`nestingResolutionGraphs C` contains an `m`-colorable simple graph. -/
theorem exists_isProperColoring_nestingHypergraph_iff_exists_colorable
    (C : Finset (Cut X)) {m : ℕ} (hm : 0 < m ∨ C.Nonempty) :
    (∃ col : Cut X → Fin m, (nestingHypergraph (C : Set (Cut X))).IsProperColoring col) ↔
      ∃ G ∈ nestingResolutionGraphs C, G.Colorable m := by
  classical
  rw [← exists_subtype_isProperColoring_nestingHypergraph_iff_exists_colorable]
  constructor
  · rintro ⟨col, hcol⟩
    rw [isProperColoring_nestingHypergraph_iff] at hcol
    exact ⟨fun c ↦ col c.1, fun c₁ c₂ hinc ↦ hcol.1 c₁.1 c₁.2 c₂.1 c₂.2 hinc,
      fun c₁ c₂ c₃ hat ↦ hcol.2 c₁.1 c₁.2 c₂.1 c₂.2 c₃.1 c₃.2 hat⟩
  · rintro ⟨col_sub, hinc, hast⟩
    have hdef : Nonempty (Fin m) :=
      hm.elim (fun hm_pos ↦ ⟨⟨0, hm_pos⟩⟩) fun ⟨c₀, hc₀⟩ ↦ ⟨col_sub ⟨c₀, hc₀⟩⟩
    let col : Cut X → Fin m := fun c ↦ if hc : c ∈ C then col_sub ⟨c, hc⟩ else hdef.some
    refine ⟨col, isProperColoring_nestingHypergraph_iff.mpr ⟨?_, ?_⟩⟩
    · intro c₁ hc₁ c₂ hc₂ hinc₁₂
      have hc₁' : c₁ ∈ C := Finset.mem_coe.mp hc₁
      have hc₂' : c₂ ∈ C := Finset.mem_coe.mp hc₂
      simp only [col, dite_eq_left hc₁', dite_eq_left hc₂']
      exact hinc ⟨c₁, hc₁'⟩ ⟨c₂, hc₂'⟩ hinc₁₂
    · intro c₁ hc₁ c₂ hc₂ c₃ hc₃ hat
      have hc₁' : c₁ ∈ C := Finset.mem_coe.mp hc₁
      have hc₂' : c₂ ∈ C := Finset.mem_coe.mp hc₂
      have hc₃' : c₃ ∈ C := Finset.mem_coe.mp hc₃
      simp only [col, dite_eq_left hc₁', dite_eq_left hc₂', dite_eq_left hc₃']
      exact hast ⟨c₁, hc₁'⟩ ⟨c₂, hc₂'⟩ ⟨c₃, hc₃'⟩ hat

/-- For any finite cut family `C : Finset (Cut X)` and `m : ℕ`, the minimum chromatic number over
`nestingResolutionGraphs C` is at most `m` if and only if some `G ∈ nestingResolutionGraphs C` is
`m`-colorable. -/
theorem iInf_chromaticNumber_nestingResolutionGraphs_le_iff (C : Finset (Cut X)) (m : ℕ) :
    (⨅ G ∈ nestingResolutionGraphs C, G.chromaticNumber) ≤ (m : ℕ∞) ↔
      ∃ G ∈ nestingResolutionGraphs C, G.Colorable m := by
  refine ⟨fun hle ↦ ?_, fun ⟨G, hG, hcol⟩ ↦
    iInf₂_le_of_le G hG (_root_.SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol)⟩
  by_contra hnot
  push Not at hnot
  have hge : ((m + 1 : ℕ) : ℕ∞) ≤ ⨅ G ∈ nestingResolutionGraphs C, G.chromaticNumber := by
    refine le_iInf₂ fun G hG ↦ ?_
    have hnc : ¬ G.chromaticNumber ≤ (m : ℕ∞) := by
      rw [_root_.SimpleGraph.chromaticNumber_le_iff_colorable]
      exact hnot G hG
    exact Order.add_one_le_of_lt (not_le.mp hnc)
  exact absurd (Nat.cast_le.mp (hge.trans hle)) (by omega)

/-- When `0 < m` or `C.Nonempty`, the minimum chromatic number over `nestingResolutionGraphs C` is
at most `m` if and only if `nestingHypergraph C` admits a proper ambient `m`-coloring. -/
theorem iInf_chromaticNumber_nestingResolutionGraphs_le_iff_exists_isProperColoring
    (C : Finset (Cut X)) {m : ℕ} (hm : 0 < m ∨ C.Nonempty) :
    (⨅ G ∈ nestingResolutionGraphs C, G.chromaticNumber) ≤ (m : ℕ∞) ↔
      ∃ col : Cut X → Fin m, (nestingHypergraph (C : Set (Cut X))).IsProperColoring col := by
  rw [iInf_chromaticNumber_nestingResolutionGraphs_le_iff,
    exists_isProperColoring_nestingHypergraph_iff_exists_colorable C hm]

end ResolutionGraphs

end PaperLib.Metric

/-! ### 2. Two-Distance Graph Metric Characterizations via Gromov--Hausdorff Distance -/

namespace PaperLib.SimpleGraph

section TwoDistGromovHausdorff

variable {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V)
variable {a b : ℝ} [Fact (0 < a)] [Fact (a ≤ b)] [Fact (b ≤ 2 * a)]

/-- Universal Gromov--Hausdorff upper bound `2 * ghDist (FinSimplex k a) (TwoDistSpace G a b) ≤ b`
for any finite nonempty simple graph `G`, `k ≥ 1`, and `0 < a ≤ b ≤ 2 * a`. -/
theorem two_mul_ghDist_twoDistSpace_le_b {k : ℕ} [NeZero k] :
    2 * GromovHausdorff.ghDist (Metric.FinSimplex k a) (TwoDistSpace G a b) ≤ b := by
  have ha : 0 < a := Fact.out
  have hab_le : a ≤ b := Fact.out
  have hdiam_S : Metric.diam (Set.univ : Set (Metric.FinSimplex k a)) ≤ b := by
    rw [Metric.diam_univ_finSimplex]; split_ifs
    · rw [max_eq_left ha.le]; exact hab_le
    · linarith
  have hgh := GromovHausdorff.ghDist_le_half_max_diam
    (X := Metric.FinSimplex k a) (Y := TwoDistSpace G a b)
  have hmax : max (Metric.diam (Set.univ : Set (Metric.FinSimplex k a)))
      (Metric.diam (Set.univ : Set (TwoDistSpace G a b))) ≤ b :=
    max_le hdiam_S TwoDistSpace.diam_univ_le_b
  linarith

omit [Nonempty V] in
private lemma exists_surjective_coloring_of_le_card {k : ℕ}
    (hkV : k ≤ Nat.card V) (hcol : G.Colorable k) :
    ∃ f : V → Fin k, Function.Surjective f ∧ ∀ {u v : V}, G.Adj u v → f u ≠ f v := by
  classical
  have := Fintype.ofFinite V
  have hkV' : k ≤ Fintype.card V := by simpa [Nat.card_eq_fintype_card] using hkV
  have hstep : ∀ (r : ℕ) (f : V → Fin k),
      (∀ {u v : V}, G.Adj u v → f u ≠ f v) → (Finset.univ.image f).card = r → r < k →
      ∃ f' : V → Fin k, (∀ {u v : V}, G.Adj u v → f' u ≠ f' v) ∧
        r < (Finset.univ.image f').card := by
    intro r f hproper hrcard hrk
    have hnot_sub : ¬ Finset.univ ⊆ Finset.univ.image f := fun hsub ↦ by
      have hle := Finset.card_le_card hsub; rw [Finset.card_fin, hrcard] at hle; omega
    obtain ⟨c₀, -, hc₀_not⟩ := Finset.not_subset.mp hnot_sub
    have hnot_inj : ¬ Function.Injective f := fun hinj ↦ by
      have hcard_img : (Finset.univ.image f).card = Fintype.card V :=
        Finset.card_image_of_injective Finset.univ hinj
      omega
    rw [Function.Injective] at hnot_inj; push Not at hnot_inj
    obtain ⟨v₀, v₁, hfv, hvne⟩ := hnot_inj
    let f' : V → Fin k := Function.update f v₀ c₀
    have hf'_proper : ∀ {u v : V}, G.Adj u v → f' u ≠ f' v := fun {u v} hadj ↦ by
      have huv_ne : u ≠ v := G.ne_of_adj hadj
      by_cases hu : u = v₀ <;> by_cases hv : v = v₀
      · exact (huv_ne (hu.trans hv.symm)).elim
      · subst hu; simp only [f', Function.update_self, Function.update_of_ne hv]
        exact fun heq ↦ hc₀_not (heq ▸ Finset.mem_image_of_mem f (Finset.mem_univ v))
      · subst hv; simp only [f', Function.update_self, Function.update_of_ne hu]
        exact fun heq ↦ hc₀_not (heq.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ u))
      · simp only [f', Function.update_of_ne hu, Function.update_of_ne hv]; exact hproper hadj
    have hsub_img : Insert.insert c₀ (Finset.univ.image f) ⊆ Finset.univ.image f' := fun c hc ↦ by
      rcases Finset.mem_insert.mp hc with rfl | hc_old
      · exact Finset.mem_image.mpr ⟨v₀, Finset.mem_univ v₀, by simp [f']⟩
      · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hc_old
        by_cases hw : w = v₀
        · subst hw; exact Finset.mem_image.mpr ⟨v₁, Finset.mem_univ v₁, by
            simp [f', Function.update_of_ne (Ne.symm hvne), hfv.symm]⟩
        · exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, by simp [f', Function.update_of_ne hw]⟩
    refine ⟨f', hf'_proper, ?_⟩
    have hcard_ins : (Insert.insert c₀ (Finset.univ.image f)).card = r + 1 := by
      rw [Finset.card_insert_of_notMem hc₀_not, hrcard]
    have hle := Finset.card_le_card hsub_img; omega
  have haux : ∀ d : ℕ, ∀ f : V → Fin k,
      (∀ {u v : V}, G.Adj u v → f u ≠ f v) → k - (Finset.univ.image f).card ≤ d →
      ∃ g : V → Fin k, Function.Surjective g ∧ ∀ {u v : V}, G.Adj u v → g u ≠ g v := fun d ↦ by
    induction d with
    | zero =>
      intro f hproper hd
      have hcard_le : (Finset.univ.image f).card ≤ k :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
      have hcard_eq : (Finset.univ.image f).card = k := by omega
      have huniv : Finset.univ.image f = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hcard_eq])
      refine ⟨f, fun c ↦ ?_, hproper⟩
      obtain ⟨v, -, hfv⟩ := Finset.mem_image.mp (huniv.symm ▸ Finset.mem_univ c)
      exact ⟨v, hfv⟩
    | succ d ih =>
      intro f hproper hd
      by_cases hrk : (Finset.univ.image f).card < k
      · obtain ⟨f', hf'_prop, hlt⟩ := hstep _ f hproper rfl hrk
        exact ih f' hf'_prop (by omega)
      · have := (Finset.card_le_univ (Finset.univ.image f)).trans_eq (Fintype.card_fin k)
        exact ih f hproper (by omega)
  obtain ⟨col₀⟩ := hcol
  exact haux k col₀ (fun hadj ↦ col₀.valid hadj) (Nat.sub_le _ _)

/-- If `G` is `k`-colorable (`k ≥ 1`), then
`2 * ghDist (FinSimplex k a) (TwoDistSpace G a b) ≤ a`. -/
theorem two_mul_ghDist_le_a_of_colorable {k : ℕ} [NeZero k] (hcol : G.Colorable k) :
    2 * GromovHausdorff.ghDist (Metric.FinSimplex k a) (TwoDistSpace G a b) ≤ a := by
  classical
  have ha : 0 < a := Fact.out
  have hab_le : a ≤ b := Fact.out
  have hba : b ≤ 2 * a := Fact.out
  rcases le_or_gt k (Nat.card V) with hkV | hVk
  · obtain ⟨f, hf_surj, hf_prop⟩ := exists_surjective_coloring_of_le_card G hkV hcol
    let R : Set (Metric.FinSimplex k a × TwoDistSpace G a b) := {p | p.1 = ⟨f p.2.val⟩}
    have hR : Metric.IsCorrespondence R :=
      ⟨fun ⟨i⟩ ↦ let ⟨v, hv⟩ := hf_surj i; ⟨⟨v⟩, hv ▸ rfl⟩, fun y ↦ ⟨⟨f y.val⟩, rfl⟩⟩
    have hedis : Metric.edistortion R ≤ ENNReal.ofReal a := by
      refine Metric.edistortion_le_iff.mpr fun p hp q hq ↦ ?_
      have hp' : p.1 = ⟨f p.2.val⟩ := hp
      have hq' : q.1 = ⟨f q.2.val⟩ := hq
      rw [edist_dist, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hpq2 : p.2 = q.2
      · have hpq1 : p.1 = q.1 := by rw [hp', hq', hpq2]
        rw [hpq1, hpq2, _root_.dist_self, _root_.dist_self, sub_self, abs_zero]
        exact ha.le
      · by_cases hcol_eq : f p.2.val = f q.2.val
        · have hpq1 : p.1 = q.1 := by rw [hp', hq', hcol_eq]
          have hnadj : ¬ G.Adj p.2.val q.2.val := fun hadj ↦ hf_prop hadj hcol_eq
          rw [hpq1, _root_.dist_self, TwoDistSpace.dist_eq_a_of_not_adj hpq2 hnadj, zero_sub,
            abs_neg, abs_of_pos ha]
        · have hpq1 : p.1 ≠ q.1 := by
            rw [hp', hq']; exact fun h ↦ hcol_eq (Metric.ScaledSimplex.mk.inj h)
          rw [Metric.ScaledSimplex.dist_eq_of_ne_of_nonneg hpq1 ha.le]
          by_cases hadj : G.Adj p.2.val q.2.val
          · rw [TwoDistSpace.dist_eq_b_of_adj hadj, abs_le]; exact ⟨by linarith, by linarith⟩
          · rw [TwoDistSpace.dist_eq_a_of_not_adj hpq2 hadj, sub_self, abs_zero]; exact ha.le
    have hdis : Metric.distortion R ≤ a := by
      rw [Metric.distortion_def]; exact ENNReal.toReal_le_of_le_ofReal ha.le hedis
    linarith [GromovHausdorff.ghDist_le_half_distortion hR]
  · have hcard_G : Nat.card (TwoDistSpace G a b) < k := by rwa [Nat.card_congr TwoDistSpace.equiv]
    rw [GromovHausdorff.ghDist_finSimplex_of_card_lt hcard_G a]
    exact max_le le_rfl (by linarith [TwoDistSpace.diam_univ_le_b (G := G) (a := a) (b := b)])

/-- When `G` is not `k`-colorable (`k ≥ 1`) and `a < b`, the Gromov--Hausdorff distance satisfies
`2 * ghDist (FinSimplex k a) (TwoDistSpace G a b) = b`. -/
theorem two_mul_ghDist_eq_b_of_not_colorable {k : ℕ} [NeZero k] (hab : a < b)
    (hncol : ¬ G.Colorable k) :
    2 * GromovHausdorff.ghDist (Metric.FinSimplex k a) (TwoDistSpace G a b) = b := by
  have ha : 0 < a := Fact.out
  refine le_antisymm (two_mul_ghDist_twoDistSpace_le_b G) ?_
  let R := GromovHausdorff.optimalCorrespondence (Metric.FinSimplex k a) (TwoDistSpace G a b)
  have hR : Metric.IsCorrespondence R :=
    GromovHausdorff.isCorrespondence_optimalCorrespondence _ _
  let f : V → Fin k := fun v ↦ (hR.exists_left ⟨v⟩).choose.val
  have hf : ∀ v : V, (⟨f v⟩, (⟨v⟩ : TwoDistSpace G a b)) ∈ R := fun v ↦ by
    simpa only [Metric.ScaledSimplex.mk_val] using (hR.exists_left ⟨v⟩).choose_spec
  have hnot_proper : ¬ (∀ u v : V, G.Adj u v → f u ≠ f v) := fun hprop ↦
    hncol ⟨_root_.SimpleGraph.Coloring.mk f fun {u v} hadj ↦ hprop u v hadj⟩
  push Not at hnot_proper
  obtain ⟨u, v, hadj, hfeq⟩ := hnot_proper
  have hsub := Metric.abs_dist_sub_le_distortion (Metric.edistortion_ne_top_of_compactSpace R)
    (hf u) (hf v)
  dsimp only at hsub
  have h1 : Dist.dist (⟨f u⟩ : Metric.FinSimplex k a) ⟨f v⟩ = 0 := by rw [hfeq, _root_.dist_self]
  have h2 : Dist.dist (⟨u⟩ : TwoDistSpace G a b) ⟨v⟩ = b := TwoDistSpace.dist_eq_b_of_adj hadj
  rw [h1, h2, zero_sub, abs_neg, abs_of_nonneg (ha.le.trans hab.le),
    GromovHausdorff.distortion_optimalCorrespondence] at hsub
  exact hsub

/-- **Two-distance Gromov--Hausdorff `≤ a` colorability criterion.** For a finite nonempty simple
graph `G`, `k ≥ 1`, and `0 < a < b ≤ 2 * a`, `G` is `k`-colorable if and only if
`2 * ghDist (FinSimplex k a) (TwoDistSpace G a b) ≤ a`. -/
theorem colorable_iff_two_mul_ghDist_le_a {k : ℕ} [NeZero k] (hab : a < b) :
    G.Colorable k ↔
      2 * GromovHausdorff.ghDist (Metric.FinSimplex k a) (TwoDistSpace G a b) ≤ a := by
  refine ⟨two_mul_ghDist_le_a_of_colorable G, fun hle ↦ by_contra fun hncol ↦ ?_⟩
  linarith [two_mul_ghDist_eq_b_of_not_colorable G hab hncol]

/-- **Two-distance Gromov--Hausdorff `< b` colorability criterion.** For a finite nonempty simple
graph `G`, `k ≥ 1`, and `0 < a < b ≤ 2 * a`, `G` is `k`-colorable if and only if
`2 * ghDist (FinSimplex k a) (TwoDistSpace G a b) < b`. -/
theorem colorable_iff_two_mul_ghDist_lt_b {k : ℕ} [NeZero k] (hab : a < b) :
    G.Colorable k ↔
      2 * GromovHausdorff.ghDist (Metric.FinSimplex k a) (TwoDistSpace G a b) < b := by
  refine ⟨fun hcol ↦ (two_mul_ghDist_le_a_of_colorable G hcol).trans_lt hab,
    fun hlt ↦ by_contra fun hncol ↦ ?_⟩
  linarith [two_mul_ghDist_eq_b_of_not_colorable G hab hncol]

/-- Whenever `2 * ghDist (FinSimplex k a) (TwoDistSpace G a b) = b` (with `a < b`), `G` is not
`k`-colorable and hence `(k : ℕ∞) < G.chromaticNumber`. -/
theorem lt_chromaticNumber_of_two_mul_ghDist_eq {k : ℕ} [NeZero k] (hab : a < b)
    (heq : 2 * GromovHausdorff.ghDist (Metric.FinSimplex k a) (TwoDistSpace G a b) = b) :
    (k : ℕ∞) < G.chromaticNumber := by
  rw [← not_le, _root_.SimpleGraph.chromaticNumber_le_iff_colorable,
    colorable_iff_two_mul_ghDist_lt_b G hab]
  linarith

/-- Finiteness of the obstruction index set
`{k : ℕ | ∃ _ : 1 ≤ k, ∀ [NeZero k], 2 * ghDist (FinSimplex k a) (TwoDistSpace G a b) = b}`. -/
theorem finite_two_mul_ghDist_eq_b_set (hab : a < b) :
    {k : ℕ | ∃ _ : 1 ≤ k, ∀ [NeZero k],
      2 * GromovHausdorff.ghDist (Metric.FinSimplex k a) (TwoDistSpace G a b) = b}.Finite := by
  have := Fintype.ofFinite V
  refine (Set.finite_le_nat (Fintype.card V)).subset fun k ⟨hk1, heq⟩ ↦ ?_
  let _ : NeZero k := ⟨by omega⟩
  exact (Nat.cast_lt.mp ((lt_chromaticNumber_of_two_mul_ghDist_eq G hab heq).trans_le
    G.chromaticNumber_le_card)).le

/-- **Chromatic number formula via Gromov--Hausdorff distance.** For any finite nonempty simple
graph `G` and `0 < a < b ≤ 2 * a`, `G.chromaticNumber` equals `1 + sSup S` where `S` is the finite
set of positive integers `k ≥ 1` with `2 * ghDist (FinSimplex k a) (TwoDistSpace G a b) = b`
(recalling `sSup ∅ = 0` in `ℕ`). -/
theorem chromaticNumber_eq_add_one_sSup_ghDist (hab : a < b) :
    G.chromaticNumber =
      ((sSup {k : ℕ | ∃ _ : 1 ≤ k, ∀ [NeZero k],
        2 * GromovHausdorff.ghDist (Metric.FinSimplex k a) (TwoDistSpace G a b) = b} + 1 : ℕ) :
          ℕ∞) := by
  classical
  have := Fintype.ofFinite V
  set S : Set ℕ := {k : ℕ | ∃ _ : 1 ≤ k, ∀ [NeZero k],
    2 * GromovHausdorff.ghDist (Metric.FinSimplex k a) (TwoDistSpace G a b) = b}
  have hS_fin : S.Finite := finite_two_mul_ghDist_eq_b_set G hab
  have hne_top : G.chromaticNumber ≠ ⊤ :=
    _root_.SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card V,
      G.colorable_of_fintype⟩
  have hpos : 0 < G.chromaticNumber := G.colorable_of_fintype.chromaticNumber_pos
  set c : ℕ := G.chromaticNumber.toNat
  have hc_cast : (c : ℕ∞) = G.chromaticNumber := ENat.natCast_toNat hne_top
  have hc_pos : 1 ≤ c := by
    by_contra hc0; rw [show c = 0 by omega, Nat.cast_zero] at hc_cast; exact hpos.ne hc_cast
  have hmem_iff : ∀ k : ℕ, k ∈ S ↔ 1 ≤ k ∧ k < c := fun k ↦ by
    refine ⟨fun ⟨hk1, heq⟩ ↦ ?_, fun ⟨hk1, hkc⟩ ↦ ⟨hk1, fun [NeZero k] ↦ ?_⟩⟩
    · let _ : NeZero k := ⟨by omega⟩
      have hlt := lt_chromaticNumber_of_two_mul_ghDist_eq G hab heq
      rw [← hc_cast, Nat.cast_lt] at hlt; exact ⟨hk1, hlt⟩
    · refine two_mul_ghDist_eq_b_of_not_colorable G hab ?_
      rw [← _root_.SimpleGraph.chromaticNumber_le_iff_colorable, ← hc_cast, Nat.cast_le]
      exact Nat.not_le.mpr hkc
  rw [← hc_cast]; congr 1
  rcases eq_or_lt_of_le hc_pos with hc1 | hc2
  · have hS_emp : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
      have := (hmem_iff k).mp hk; omega
    have hsSup0 : sSup S = 0 := by rw [hS_emp, csSup_empty]; rfl
    rw [hsSup0]; omega
  · have hc_pred : c - 1 ∈ S := (hmem_iff (c - 1)).mpr ⟨by omega, by omega⟩
    have hsSup_eq : sSup S = c - 1 := le_antisymm
      (csSup_le ⟨c - 1, hc_pred⟩ fun k hk ↦ by have := (hmem_iff k).mp hk; omega)
      (le_csSup hS_fin.bddAbove hc_pred)
    rw [hsSup_eq]; omega

/-- **Dual two-distance Gromov--Hausdorff `≤ a` clique-coverability criterion.** For a finite
nonempty simple graph `G`, `k ≥ 1`, and `0 < a < b ≤ 2 * a`, `G` is `k`-clique-coverable if and
only if `2 * ghDist (FinSimplex k a) (TwoDistSpace Gᶜ a b) ≤ a`. -/
theorem isCliqueCoverable_iff_two_mul_ghDist_le_a {k : ℕ} [NeZero k] (hab : a < b) :
    IsCliqueCoverable G k ↔
      2 * GromovHausdorff.ghDist (Metric.FinSimplex k a) (TwoDistSpace Gᶜ a b) ≤ a := by
  rw [isCliqueCoverable_iff, colorable_iff_two_mul_ghDist_le_a Gᶜ hab]

/-- **Dual two-distance Gromov--Hausdorff `< b` clique-coverability criterion.** For a finite
nonempty simple graph `G`, `k ≥ 1`, and `0 < a < b ≤ 2 * a`, `G` is `k`-clique-coverable if and
only if `2 * ghDist (FinSimplex k a) (TwoDistSpace Gᶜ a b) < b`. -/
theorem isCliqueCoverable_iff_two_mul_ghDist_lt_b {k : ℕ} [NeZero k] (hab : a < b) :
    IsCliqueCoverable G k ↔
      2 * GromovHausdorff.ghDist (Metric.FinSimplex k a) (TwoDistSpace Gᶜ a b) < b := by
  rw [isCliqueCoverable_iff, colorable_iff_two_mul_ghDist_lt_b Gᶜ hab]

/-- When `G` is not `k`-clique-coverable (`k ≥ 1`) and `a < b`, the complementary two-distance
space satisfies `2 * ghDist (FinSimplex k a) (TwoDistSpace Gᶜ a b) = b`. -/
theorem two_mul_ghDist_compl_eq_b_of_not_isCliqueCoverable {k : ℕ} [NeZero k] (hab : a < b)
    (hncc : ¬ IsCliqueCoverable G k) :
    2 * GromovHausdorff.ghDist (Metric.FinSimplex k a) (TwoDistSpace Gᶜ a b) = b :=
  two_mul_ghDist_eq_b_of_not_colorable Gᶜ hab (by rwa [← isCliqueCoverable_iff])

/-- Whenever `2 * ghDist (FinSimplex k a) (TwoDistSpace Gᶜ a b) = b` (with `a < b`),
`(k : ℕ∞) < G.cliqueCoverNumber`. -/
theorem lt_cliqueCoverNumber_of_two_mul_ghDist_compl_eq {k : ℕ} [NeZero k] (hab : a < b)
    (heq : 2 * GromovHausdorff.ghDist (Metric.FinSimplex k a) (TwoDistSpace Gᶜ a b) = b) :
    (k : ℕ∞) < cliqueCoverNumber G := by
  rw [← not_le, cliqueCoverNumber_le_iff_isCliqueCoverable,
    isCliqueCoverable_iff_two_mul_ghDist_lt_b G hab]
  linarith

/-- Finiteness of the clique-cover obstruction index set on `TwoDistSpace Gᶜ a b`. -/
theorem finite_two_mul_ghDist_compl_eq_b_set (hab : a < b) :
    {k : ℕ | ∃ _ : 1 ≤ k, ∀ [NeZero k],
      2 * GromovHausdorff.ghDist (Metric.FinSimplex k a) (TwoDistSpace Gᶜ a b) = b}.Finite :=
  finite_two_mul_ghDist_eq_b_set Gᶜ hab

/-- **Clique cover number formula via Gromov--Hausdorff distance.** For any finite nonempty simple
graph `G` and `0 < a < b ≤ 2 * a`, `G.cliqueCoverNumber` equals `1 + sSup S` where `S` is the
finite set of positive integers `k ≥ 1` with
`2 * ghDist (FinSimplex k a) (TwoDistSpace Gᶜ a b) = b`. -/
theorem cliqueCoverNumber_eq_add_one_sSup_ghDist (hab : a < b) :
    cliqueCoverNumber G =
      ((sSup {k : ℕ | ∃ _ : 1 ≤ k, ∀ [NeZero k],
        2 * GromovHausdorff.ghDist (Metric.FinSimplex k a) (TwoDistSpace Gᶜ a b) = b} + 1 : ℕ) :
          ℕ∞) := by
  rw [cliqueCoverNumber_def G, chromaticNumber_eq_add_one_sSup_ghDist Gᶜ hab]

end TwoDistGromovHausdorff

end PaperLib.SimpleGraph

/-! ### 3. Gromov--Hausdorff Criterion for $\ell_1$-Dimension and Concrete Witnesses -/

namespace PaperLib.Metric

section L1DimGromovHausdorff

/-- Every positive cut decomposition `(C, w)` of a nontrivial metric space `X` has a nonempty cut
family `C`. -/
theorem HasCutDecomposition.nonempty_of_nontrivial {X : Type*} [MetricSpace X] [Nontrivial X]
    {C : Finset (Cut X)} {w : Cut X → ℝ} (hdec : HasCutDecomposition X C w) : C.Nonempty := by
  by_contra hC
  rw [Finset.not_nonempty_iff_eq_empty] at hC; subst hC
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact hxy (eq_of_dist_eq_zero (by rw [hdec.dist_eq x y, cutSumDist_empty]))

/-- On a nonempty finite cut family `C`, the minimum chromatic number over
`nestingResolutionGraphs C` equals `m` (`m ≥ 1`) if and only if `m` is the least positive integer
admitting a resolution graph `G ∈ nestingResolutionGraphs C` with
`2 * ghDist (FinSimplex m a) (TwoDistSpace G a b) < b`. -/
theorem minChromatic_nestingResolutionGraphs_eq_iff_least_ghDist_lt {X : Type*}
    {C : Finset (Cut X)} (hC : C.Nonempty)
    {a b : ℝ} [Fact (0 < a)] [Fact (a ≤ b)] [Fact (b ≤ 2 * a)] (hab : a < b)
    {m : ℕ} [NeZero m] :
    (⨅ G ∈ nestingResolutionGraphs C, G.chromaticNumber) = (m : ℕ∞) ↔
      (∃ G ∈ nestingResolutionGraphs C,
        ∀ [Nonempty ↥C],
          2 * GromovHausdorff.ghDist (FinSimplex m a)
            (SimpleGraph.TwoDistSpace G a b) < b) ∧
      ∀ k : ℕ, [NeZero k] → k < m → ∀ G ∈ nestingResolutionGraphs C, ∀ [Nonempty ↥C],
        ¬ (2 * GromovHausdorff.ghDist (FinSimplex k a)
            (SimpleGraph.TwoDistSpace G a b) < b) := by
  let _ : Nonempty ↥C := hC.to_subtype
  constructor
  · intro heq
    obtain ⟨G₀, hG₀, hcol₀⟩ :=
      (iInf_chromaticNumber_nestingResolutionGraphs_le_iff C m).mp heq.le
    refine ⟨⟨G₀, hG₀, fun [Nonempty ↥C] ↦
      (SimpleGraph.colorable_iff_two_mul_ghDist_lt_b G₀ hab).mp hcol₀⟩, ?_⟩
    intro k _ hkm G hG _ hlt
    have hle_k : (⨅ G' ∈ nestingResolutionGraphs C, G'.chromaticNumber) ≤ (k : ℕ∞) :=
      (iInf_chromaticNumber_nestingResolutionGraphs_le_iff C k).mpr
        ⟨G, hG, (SimpleGraph.colorable_iff_two_mul_ghDist_lt_b G hab).mpr hlt⟩
    rw [heq, Nat.cast_le] at hle_k; omega
  · rintro ⟨⟨G₀, hG₀, hlt₀⟩, hmin⟩
    refine le_antisymm ((iInf_chromaticNumber_nestingResolutionGraphs_le_iff C m).mpr
      ⟨G₀, hG₀, (SimpleGraph.colorable_iff_two_mul_ghDist_lt_b G₀ hab).mpr hlt₀⟩) ?_
    refine le_iInf₂ fun G hG ↦ ?_
    have hpos : 0 < G.chromaticNumber := G.colorable_of_fintype.chromaticNumber_pos
    by_contra hnot_le; rw [not_le] at hnot_le
    set k : ℕ := G.chromaticNumber.toNat
    have hk_cast : (k : ℕ∞) = G.chromaticNumber := ENat.natCast_toNat (ne_top_of_lt hnot_le)
    have hk_pos : 0 < k := by
      by_contra hk0; rw [show k = 0 by omega, Nat.cast_zero] at hk_cast; exact hpos.ne hk_cast
    let _ : NeZero k := ⟨hk_pos.ne'⟩
    have hcol_k : G.Colorable k := by
      rw [← _root_.SimpleGraph.chromaticNumber_le_iff_colorable, hk_cast]
    exact hmin k (Nat.cast_lt.mp (hk_cast.trans_lt hnot_le)) G hG
      ((SimpleGraph.colorable_iff_two_mul_ghDist_lt_b G hab).mp hcol_k)

/-- **Gromov--Hausdorff embeddability criterion (`\label{cor:l1-dim-gh}`).** For a nontrivial finite
metric space `X`, `m ≥ 1`, and `0 < a < b ≤ 2 * a`, `X` embeds isometrically into `ℝ^m_1` if and
only if there exist a positive cut decomposition `(C, w)` of `X` (with `C.Nonempty`) and a
resolution graph `G ∈ nestingResolutionGraphs C` satisfying
`2 * ghDist (FinSimplex m a) (TwoDistSpace G a b) < b`. -/
theorem isRectilinearEmbeddable_iff_exists_cutDecomposition_ghDist_lt {X : Type*}
    [MetricSpace X] [Finite X] [Nontrivial X]
    {a b : ℝ} [Fact (0 < a)] [Fact (a ≤ b)] [Fact (b ≤ 2 * a)] (hab : a < b)
    {m : ℕ} [NeZero m] :
    IsRectilinearEmbeddable X m ↔
      ∃ (C : Finset (Cut X)) (w : Cut X → ℝ) (_ : C.Nonempty),
        HasCutDecomposition X C w ∧
        ∃ G ∈ nestingResolutionGraphs C,
          ∀ [Nonempty ↥C],
            2 * GromovHausdorff.ghDist (FinSimplex m a)
              (SimpleGraph.TwoDistSpace G a b) < b := by
  rw [isRectilinearEmbeddable_iff_exists_cutDecomposition_colorable]
  constructor
  · rintro ⟨C, w, hdec, col, hcol⟩
    have hC : C.Nonempty := hdec.nonempty_of_nontrivial
    let _ : Nonempty ↥C := hC.to_subtype
    obtain ⟨G, hG, hGcol⟩ :=
      (exists_isProperColoring_nestingHypergraph_iff_exists_colorable C (Or.inr hC)).mp ⟨col, hcol⟩
    exact ⟨C, w, hC, hdec, G, hG, fun [Nonempty ↥C] ↦
      (SimpleGraph.colorable_iff_two_mul_ghDist_lt_b G hab).mp hGcol⟩
  · rintro ⟨C, w, hC, hdec, G, hG, hlt⟩
    let _ : Nonempty ↥C := hC.to_subtype
    obtain ⟨col, hcol⟩ :=
      (exists_isProperColoring_nestingHypergraph_iff_exists_colorable C (Or.inr hC)).mpr
        ⟨G, hG, (SimpleGraph.colorable_iff_two_mul_ghDist_lt_b G hab).mpr hlt⟩
    exact ⟨C, w, hdec, col, hcol⟩

/-- **Gromov--Hausdorff infimum formula for $\ell_1$-dimension (`\label{cor:l1-dim-gh}`).** On any
nontrivial finite metric space `X` with `0 < a < b ≤ 2 * a`, `l1Dim X` equals the infimum of all
positive integers `m ≥ 1` admitting a positive cut decomposition `(C, w)` and resolution graph
`G ∈ nestingResolutionGraphs C` with `2 * ghDist (FinSimplex m a) (TwoDistSpace G a b) < b`. -/
theorem l1Dim_eq_iInf_cutDecomposition_ghDist_lt {X : Type*}
    [MetricSpace X] [Finite X] [Nontrivial X]
    {a b : ℝ} [Fact (0 < a)] [Fact (a ≤ b)] [Fact (b ≤ 2 * a)] (hab : a < b) :
    l1Dim X =
      ⨅ (m : ℕ) (_ : NeZero m)
        (_ : ∃ (C : Finset (Cut X)) (w : Cut X → ℝ) (_ : C.Nonempty),
          HasCutDecomposition X C w ∧
          ∃ G ∈ nestingResolutionGraphs C,
            ∀ [Nonempty ↥C],
              2 * GromovHausdorff.ghDist (FinSimplex m a)
                (SimpleGraph.TwoDistSpace G a b) < b),
        (m : ℕ∞) := by
  rw [l1Dim_def]
  refine iInf_congr fun m ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    have hnot0 : ¬ IsRectilinearEmbeddable X 0 := fun h0 ↦
      hxy (eq_of_dist_eq_zero (isRectilinearEmbeddable_zero_iff.mp h0 x y))
    have hnot_nz : ¬ NeZero 0 := fun h ↦ h.out rfl
    simp only [hnot0, hnot_nz, iInf_false]
  · let _ : NeZero m := ⟨hm_pos.ne'⟩
    rw [iInf_pos ‹NeZero m›]
    simp_rw [isRectilinearEmbeddable_iff_exists_cutDecomposition_ghDist_lt hab]

/-- **Least-dimension Gromov--Hausdorff criterion for `l1Dim X = m` (`\label{cor:l1-dim-gh}`).** For
a nontrivial finite metric space `X`, `m ≥ 1`, and `0 < a < b ≤ 2 * a`, `l1Dim X = m` if and only
if `m` is the least positive integer admitting a positive cut decomposition `(C, w)` and resolution
graph `G ∈ nestingResolutionGraphs C` with
`2 * ghDist (FinSimplex m a) (TwoDistSpace G a b) < b`. -/
theorem l1Dim_eq_iff_least_cutDecomposition_ghDist_lt {X : Type*}
    [MetricSpace X] [Finite X] [Nontrivial X]
    {a b : ℝ} [Fact (0 < a)] [Fact (a ≤ b)] [Fact (b ≤ 2 * a)] (hab : a < b)
    {m : ℕ} [NeZero m] :
    l1Dim X = (m : ℕ∞) ↔
      (∃ (C : Finset (Cut X)) (w : Cut X → ℝ) (_ : C.Nonempty),
        HasCutDecomposition X C w ∧
        ∃ G ∈ nestingResolutionGraphs C,
          ∀ [Nonempty ↥C],
            2 * GromovHausdorff.ghDist (FinSimplex m a)
              (SimpleGraph.TwoDistSpace G a b) < b) ∧
      ∀ k : ℕ, [NeZero k] → k < m →
        ∀ (C : Finset (Cut X)) (w : Cut X → ℝ) (_ : C.Nonempty),
          HasCutDecomposition X C w →
          ∀ G ∈ nestingResolutionGraphs C, ∀ [Nonempty ↥C],
            ¬ (2 * GromovHausdorff.ghDist (FinSimplex k a)
                (SimpleGraph.TwoDistSpace G a b) < b) := by
  constructor
  · intro heq
    refine ⟨(isRectilinearEmbeddable_iff_exists_cutDecomposition_ghDist_lt hab).mp
      (l1Dim_le_iff.mp heq.le), fun k _ hkm C w hC hdec G hG _ hlt ↦ ?_⟩
    have hle_k : l1Dim X ≤ (k : ℕ∞) := l1Dim_le_iff.mpr
      ((isRectilinearEmbeddable_iff_exists_cutDecomposition_ghDist_lt hab).mpr
        ⟨C, w, hC, hdec, G, hG, fun [Nonempty ↥C] ↦ hlt⟩)
    rw [heq, Nat.cast_le] at hle_k; omega
  · rintro ⟨hex, hmin⟩
    refine le_antisymm (l1Dim_le_iff.mpr
      ((isRectilinearEmbeddable_iff_exists_cutDecomposition_ghDist_lt hab).mpr hex)) ?_
    rw [le_l1Dim_iff]
    intro k hk_emb
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · obtain ⟨x, y, hxy⟩ := exists_pair_ne X
      exact (hxy (eq_of_dist_eq_zero (isRectilinearEmbeddable_zero_iff.mp hk_emb x y))).elim
    · let _ : NeZero k := ⟨hk_pos.ne'⟩
      by_contra hnot_le
      obtain ⟨C, w, hC, hdec, G, hG, hlt⟩ :=
        (isRectilinearEmbeddable_iff_exists_cutDecomposition_ghDist_lt hab).mp hk_emb
      let _ : Nonempty ↥C := hC.to_subtype
      exact hmin k (by omega) C w hC hdec G hG hlt

/-- **Concrete witness on the unit equilateral `4`-point metric space `K₄`:**
verifies all hypotheses and conclusions of `l1Dim_eq_iff_least_cutDecomposition_ghDist_lt` and
`minChromatic_nestingResolutionGraphs_eq_iff_least_ghDist_lt` jointly at `a = 1, b = 2`:
- `K₄` is a `4`-element metric space with `l1Dim K₄ = 2`;
- its singleton cut decomposition `(C₀, w₀)` is nonempty and realizes the optimal Gromov--Hausdorff
  bound `2 * ghDist (FinSimplex 2 1) (TwoDistSpace G₀ 1 2) < 2` for some
  `G₀ ∈ nestingResolutionGraphs C₀` (with minimum resolution chromatic number `2`);
- its balanced bipartition cut decomposition `(C₁, w₁)` is nonempty and has minimum resolution
  chromatic number `3`, with `2 * ghDist (FinSimplex 2 1) (TwoDistSpace G 1 2) = 2` for every
  `G ∈ nestingResolutionGraphs C₁` while `2 * ghDist (FinSimplex 3 1) (TwoDistSpace G₁ 1 2) < 2`. -/
private theorem exists_k4_ghDist_witness :
    let _ : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
    let _ : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩
    let _ : Fact ((2 : ℝ) ≤ 2 * 1) := ⟨by norm_num⟩
    ∃ (K4 : Type) (_ : MetricSpace K4) (_ : Fintype K4) (_ : Nontrivial K4),
      Fintype.card K4 = 4 ∧
      (∀ x y : K4, x ≠ y → dist x y = 1) ∧
      l1Dim K4 = 2 ∧
      ∃ (C₀ C₁ : Finset (Cut K4)) (w₀ w₁ : Cut K4 → ℝ) (_ : C₀.Nonempty) (_ : C₁.Nonempty),
        HasCutDecomposition K4 C₀ w₀ ∧
        HasCutDecomposition K4 C₁ w₁ ∧
        (⨅ G ∈ nestingResolutionGraphs C₀, G.chromaticNumber) = 2 ∧
        (⨅ G ∈ nestingResolutionGraphs C₁, G.chromaticNumber) = 3 ∧
        (∃ G₀ ∈ nestingResolutionGraphs C₀,
          ∀ [Nonempty ↥C₀],
            2 * GromovHausdorff.ghDist (FinSimplex 2 1)
              (SimpleGraph.TwoDistSpace G₀ 1 2) < 2) ∧
        (∀ G ∈ nestingResolutionGraphs C₁, ∀ [Nonempty ↥C₁],
          2 * GromovHausdorff.ghDist (FinSimplex 2 1)
            (SimpleGraph.TwoDistSpace G 1 2) = 2) ∧
        (∃ G₁ ∈ nestingResolutionGraphs C₁,
          ∀ [Nonempty ↥C₁],
            2 * GromovHausdorff.ghDist (FinSimplex 3 1)
              (SimpleGraph.TwoDistSpace G₁ 1 2) < 2) := by
  classical
  let _ : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let _ : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩
  let _ : Fact ((2 : ℝ) ≤ 2 * 1) := ⟨by norm_num⟩
  have hab : (1 : ℝ) < 2 := by norm_num
  obtain ⟨K4, instM, instF, hcard, hdist, hl1, C₀, -, w₀, -, hdec₀, -, hcol₀, -⟩ :=
    exists_k4_cutDecompositions_nonunique_l1Dim
  have hnt : Nontrivial K4 := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let e : Fin 4 ≃ K4 := (Fintype.equivFinOfCardEq hcard).symm
  let bal : Fin 3 → Cut K4 := fun r ↦
    Cut.mk' {e 0, e r.succ} (Set.insert_nonempty _ _)
      (by fin_cases r <;> [exact ⟨e 2, by simp [e.injective.eq_iff]⟩;
        exact ⟨e 1, by simp [e.injective.eq_iff]⟩; exact ⟨e 1, by simp [e.injective.eq_iff]⟩])
  have hbal_inj : Function.Injective bal := fun r s hrs ↦ by
    rcases Cut.mk'_eq_mk'_iff.mp hrs with h1 | h2
    · rcases (h1 ▸ by simp : e r.succ ∈ ({e 0, e s.succ} : Set K4)) with h0 | hs
      · exact absurd (e.injective h0) (Fin.succ_ne_zero r)
      · exact Fin.succ_injective _ (e.injective hs)
    · exact ((h2 ▸ by simp : e 0 ∈ ({e 0, e s.succ} : Set K4)ᶜ) (by simp)).elim
  let C₁ : Finset (Cut K4) := Finset.univ.image bal
  let w₁ : Cut K4 → ℝ := fun _ ↦ 1 / 2
  have hdec₁ : HasCutDecomposition K4 C₁ w₁ := by
    refine hasCutDecomposition_iff.mpr ⟨fun _ _ ↦ by norm_num, fun x y ↦ ?_⟩
    obtain ⟨i, rfl⟩ := e.surjective x; obtain ⟨j, rfl⟩ := e.surjective y
    rw [cutSumDist_def, Finset.sum_image (fun _ _ _ _ h ↦ hbal_inj h)]
    have hcd : ∀ r : Fin 3, (bal r).cutDist (e i) (e j) =
        if (i = 0 ∨ i = r.succ ↔ j = 0 ∨ j = r.succ) then 0 else 1 := fun r ↦ by
      dsimp only [bal]; rw [Cut.cutDist_mk']
      by_cases hi : i = 0 ∨ i = r.succ <;> by_cases hj : j = 0 ∨ j = r.succ <;>
        simp [hi, hj, e.injective.eq_iff]
    simp_rw [hcd, w₁, Fin.sum_univ_three]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [hdist (e i) (e j) (e.injective.ne hij)]
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
  have hC₀ : C₀.Nonempty := hdec₀.nonempty_of_nontrivial
  have hC₁ : C₁.Nonempty := ⟨bal 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  let _ : Nonempty ↥C₀ := hC₀.to_subtype
  let _ : Nonempty ↥C₁ := hC₁.to_subtype
  have hmin₀_le : (⨅ G ∈ nestingResolutionGraphs C₀, G.chromaticNumber) ≤ 2 :=
    (iInf_chromaticNumber_nestingResolutionGraphs_le_iff_exists_isProperColoring C₀
      (Or.inr hC₀)).mpr hcol₀
  have hmin₀_ge : (2 : ℕ∞) ≤ ⨅ G ∈ nestingResolutionGraphs C₀, G.chromaticNumber := by
    by_contra hlt; rw [not_le] at hlt
    have hlt2 : (⨅ G ∈ nestingResolutionGraphs C₀, G.chromaticNumber) < ((1 + 1 : ℕ) : ℕ∞) := hlt
    obtain ⟨col1, hcol1⟩ :=
      (iInf_chromaticNumber_nestingResolutionGraphs_le_iff_exists_isProperColoring C₀
        (Or.inr hC₀)).mp (Order.le_of_lt_add_one hlt2)
    have hl1_le1 : l1Dim K4 ≤ 1 := l1Dim_le_of_isProperColoring_nestingHypergraph hdec₀ hcol1
    rw [hl1] at hl1_le1; exact absurd hl1_le1 (by decide)
  obtain ⟨G₀, hG₀, hG₀_col⟩ :=
    (iInf_chromaticNumber_nestingResolutionGraphs_le_iff C₀ 2).mp hmin₀_le
  have hG₁_not2 : ∀ G ∈ nestingResolutionGraphs C₁, ¬ G.Colorable 2 := fun G hG hcolG ↦ by
    obtain ⟨col, hcol⟩ :=
      (exists_isProperColoring_nestingHypergraph_iff_exists_colorable C₁ (Or.inr hC₁)).mpr
        ⟨G, hG, hcolG⟩
    have hpair := (isProperColoring_nestingHypergraph_iff.mp hcol).1
    have hmem : ∀ r : Fin 3, bal r ∈ (C₁ : Set (Cut K4)) :=
      fun r ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ r))
    have hc01 := hpair _ (hmem 0) _ (hmem 1) (Cut.incompatible_mk'.mpr ⟨⟨e 0, by simp⟩,
      ⟨e 1, by simp [e.injective.eq_iff]⟩, ⟨e 2, by simp [e.injective.eq_iff]⟩,
      ⟨e 3, by simp [e.injective.eq_iff]⟩⟩)
    have hc12 := hpair _ (hmem 1) _ (hmem 2) (Cut.incompatible_mk'.mpr ⟨⟨e 0, by simp⟩,
      ⟨e 2, by simp [e.injective.eq_iff]⟩, ⟨e 3, by simp [e.injective.eq_iff]⟩,
      ⟨e 1, by simp [e.injective.eq_iff]⟩⟩)
    have hc02 := hpair _ (hmem 0) _ (hmem 2) (Cut.incompatible_mk'.mpr ⟨⟨e 0, by simp⟩,
      ⟨e 1, by simp [e.injective.eq_iff]⟩, ⟨e 3, by simp [e.injective.eq_iff]⟩,
      ⟨e 2, by simp [e.injective.eq_iff]⟩⟩)
    omega
  obtain ⟨G₁, hG₁⟩ := nestingResolutionGraphs_nonempty C₁
  have hG₁_col3 : G₁.Colorable 3 := by
    have hcard_coe : Fintype.card ↥C₁ = 3 := by
      rw [Fintype.card_coe, Finset.card_image_of_injective Finset.univ hbal_inj, Finset.card_fin]
    exact hcard_coe ▸ G₁.colorable_of_fintype
  have hmin₁_ge3 : (3 : ℕ∞) ≤ ⨅ G ∈ nestingResolutionGraphs C₁, G.chromaticNumber := by
    refine le_iInf₂ fun G hG ↦
      Order.add_one_le_of_lt (not_le.mp (show ¬ _ ≤ ((2 : ℕ) : ℕ∞) from ?_))
    rw [_root_.SimpleGraph.chromaticNumber_le_iff_colorable]; exact hG₁_not2 G hG
  exact ⟨K4, instM, instF, hnt, hcard, hdist, hl1, C₀, C₁, w₀, w₁, hC₀, hC₁, hdec₀, hdec₁,
    le_antisymm hmin₀_le hmin₀_ge, le_antisymm
      ((iInf_chromaticNumber_nestingResolutionGraphs_le_iff C₁ 3).mpr ⟨G₁, hG₁, hG₁_col3⟩)
      hmin₁_ge3,
    ⟨G₀, hG₀, fun [Nonempty ↥C₀] ↦
      (SimpleGraph.colorable_iff_two_mul_ghDist_lt_b G₀ hab).mp hG₀_col⟩,
    fun G hG [Nonempty ↥C₁] ↦
      SimpleGraph.two_mul_ghDist_eq_b_of_not_colorable G hab (hG₁_not2 G hG),
    ⟨G₁, hG₁, fun [Nonempty ↥C₁] ↦
      (SimpleGraph.colorable_iff_two_mul_ghDist_lt_b G₁ hab).mp hG₁_col3⟩⟩

end L1DimGromovHausdorff

end PaperLib.Metric
