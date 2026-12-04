module

public import PaperLib.Combinatorics.FractionalColoring.Basic
public import PaperLib.Combinatorics.SmallUnitDistance.Basic

/-!
# Geometric Fractional Colorings, Distance Compatibility, and Additive Coset Structure

Reusable Layer-3 metric and algebraic theory for geometric fractional colorings, distance-compatible
proper vertex colorings, and their subgroup/coset characterization on seminormed and normed additive
commutative groups.

## Main declarations

- **Isometric finite subsets** (`Metric`): `Metric.IsIsometricSubsets`,
  `Metric.IsIsometricSubsets.refl`, `Metric.IsIsometricSubsets.symm`,
  `Metric.IsIsometricSubsets.trans`, `Metric.IsIsometricSubsets.card_eq`,
  `Metric.IsIsometricSubsets.nonempty_iff`, `Metric.isIsometricSubsets_empty_iff`,
  `Metric.isIsometricSubsets_singleton`, `Metric.isIsometricSubsets_pair_iff`.
- **Geometric fractional colorings** (`SimpleGraph`):
  `SimpleGraph.IsGeometricFractionalColoring`, `SimpleGraph.IsIndepGeometricFractionalColoring`,
  `SimpleGraph.IsIntegralGeometricColoring`, `SimpleGraph.geometricFractionalChromaticNumber`,
  `SimpleGraph.isGeometricFractionalColoring_singletonWeight`,
  `SimpleGraph.isIntegralGeometricColoring_singletonWeight`,
  `SimpleGraph.geometricFractionalChromaticNumber_nonneg`,
  `SimpleGraph.fractionalChromaticNumber_le_geometricFractionalChromaticNumber`,
  `SimpleGraph.geometricFractionalChromaticNumber_le_totalWeight`,
  `SimpleGraph.geometricFractionalChromaticNumber_le_card`,
  `SimpleGraph.le_geometricFractionalChromaticNumber_of_forall`,
  `SimpleGraph.isIndepSet_iff_of_isIsometricSubsets`,
  `SimpleGraph.isGeometricFractionalColoring_iff_isIndepGeometricFractionalColoring`,
  `SimpleGraph.unitDistGraph_induce_adj_iff`,
  `SimpleGraph.isGeometricFractionalColoring_unitDistGraph_induce_iff`.
- **Distance compatibility and integral geometric characterization** (`Metric`, `SimpleGraph`):
  `Metric.IsDistanceCompatible`, `Metric.IsDistanceCompatible.comp_injective`,
  `Metric.IsDistanceCompatible.comp_equiv`, `Metric.IsDistanceCompatible.of_comp_injective`,
  `Metric.IsDistanceCompatible.comp_isometry`, `Metric.IsDistanceCompatible.restrict`,
  `SimpleGraph.Coloring.IsGeometric`, `SimpleGraph.Coloring.IsGeometric.comp_equiv`,
  `SimpleGraph.Coloring.IsGeometric.comap_isometry`, `SimpleGraph.Coloring.IsGeometric.induce`,
  `SimpleGraph.Coloring.isGeometricFractionalColoring_integralWeight_iff`,
  `SimpleGraph.Coloring.isIntegralGeometricColoring_integralWeight_iff`,
  `SimpleGraph.Coloring.geometricFractionalChromaticNumber_le_of_isGeometric`,
  `SimpleGraph.IsIntegralColoring.isGeometricFractionalColoring_iff_toColoring`,
  `SimpleGraph.IsIntegralColoring.isGeometricFractionalColoring_iff_inducedColoring`.
- **Zero-color subgroups, cosets, and quotient unit-distance colorings** (`Metric`, `AddSubgroup`):
  `Metric.zeroColorSubgroup`, `Metric.mem_zeroColorSubgroup_iff`,
  `Metric.eq_iff_sub_mem_zeroColorSubgroup`, `Metric.colorPreimage_eq_leftCoset`,
  `Metric.colorPreimage_eq_leftAddCoset`, `Metric.quotientColorEquivRange`,
  `Metric.quotientColorEquiv`, `Metric.index_zeroColorSubgroup_eq_ncard_range`,
  `Metric.index_zeroColorSubgroup_eq_card`, `Metric.finiteIndex_zeroColorSubgroup`,
  `Metric.index_zeroColorSubgroup_le_card`, `Metric.eq_zeroColorSubgroup_of_le_of_index_eq`,
  `Metric.colorEquivOfZeroColorSubgroupEq`, `Metric.existsUnique_equiv_of_zeroColorSubgroup_eq`,
  `Metric.existsUnique_perm_of_zeroColorSubgroup_eq`, `AddSubgroup.IsNormSaturated`,
  `AddSubgroup.isDistanceCompatible_quotientMk_iff`, `AddSubgroup.zeroColorSubgroup_quotientMk`,
  `AddSubgroup.unitDistColoring`, `AddSubgroup.isGeometric_unitDistColoring_iff`.
- **Nontrivial witnesses**: positive and negative witnesses on `ℂ` and `ℝ` for
  `SimpleGraph.geometricFractionalChromaticNumber`, `SimpleGraph.Coloring.IsGeometric`,
  `SimpleGraph.IsGeometricFractionalColoring`, `Metric.IsDistanceCompatible`, and
  `AddSubgroup.IsNormSaturated`.
-/

@[expose] public section

open scoped Pointwise

/-! ### 1. Isometric Finite Subsets -/

namespace Metric

section IsometricSubsets

variable {V : Type*} [PseudoMetricSpace V]

/-- Two finite subsets `S, S' : Finset V` of a pseudometric space are isometric if there exists a
bijective isometry `(S : Set V) ≃ᵢ (S' : Set V)` between them. -/
def IsIsometricSubsets (S S' : Finset V) : Prop :=
  Nonempty ((S : Set V) ≃ᵢ (S' : Set V))

theorem isIsometricSubsets_def (S S' : Finset V) :
    IsIsometricSubsets S S' ↔ Nonempty ((S : Set V) ≃ᵢ (S' : Set V)) := Iff.rfl

theorem IsIsometricSubsets.refl (S : Finset V) : IsIsometricSubsets S S :=
  ⟨IsometryEquiv.refl (S : Set V)⟩

theorem IsIsometricSubsets.symm {S S' : Finset V} (h : IsIsometricSubsets S S') :
    IsIsometricSubsets S' S := let ⟨e⟩ := h; ⟨e.symm⟩

theorem IsIsometricSubsets.trans {S₁ S₂ S₃ : Finset V}
    (h₁ : IsIsometricSubsets S₁ S₂) (h₂ : IsIsometricSubsets S₂ S₃) :
    IsIsometricSubsets S₁ S₃ :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩

theorem IsIsometricSubsets.card_eq {S S' : Finset V} (h : IsIsometricSubsets S S') :
    S.card = S'.card := by
  obtain ⟨e⟩ := h
  simpa only [Finset.coe_sort_coe, Fintype.card_coe] using Fintype.card_congr e.toEquiv

theorem IsIsometricSubsets.nonempty_iff {S S' : Finset V} (h : IsIsometricSubsets S S') :
    S.Nonempty ↔ S'.Nonempty := by
  rw [← Finset.card_pos, ← Finset.card_pos, h.card_eq]

@[simp]
theorem isIsometricSubsets_empty_iff {S : Finset V} :
    IsIsometricSubsets (∅ : Finset V) S ↔ S = ∅ :=
  ⟨fun h ↦ Finset.card_eq_zero.mp (h.card_eq.symm.trans Finset.card_empty),
    fun h ↦ h ▸ IsIsometricSubsets.refl ∅⟩

theorem isIsometricSubsets_singleton (x y : V) :
    IsIsometricSubsets ({x} : Finset V) {y} := by
  refine ⟨⟨⟨fun _ ↦ ⟨y, by simp⟩, fun _ ↦ ⟨x, by simp⟩,
    fun a ↦ Subtype.ext (Finset.mem_singleton.mp a.2).symm,
    fun b ↦ Subtype.ext (Finset.mem_singleton.mp b.2).symm⟩, fun a b ↦ ?_⟩⟩
  have ha : (a : V) = x := Finset.mem_singleton.mp a.2
  have hb : (b : V) = x := Finset.mem_singleton.mp b.2
  simp [Subtype.edist_eq, ha, hb]

end IsometricSubsets

section IsometricPair

variable {V : Type*} [MetricSpace V]

/-- Two doubletons `{x, y}` and `{z, w}` in a metric space are isometric if and only if
`dist x y = dist z w`. -/
theorem isIsometricSubsets_pair_iff [DecidableEq V] (x y z w : V) :
    IsIsometricSubsets ({x, y} : Finset V) {z, w} ↔ dist x y = dist z w := by
  constructor
  · rintro ⟨e⟩
    by_cases hxy : x = y
    · have hcard : ({z, w} : Finset V).card = 1 := by
        have hc := IsIsometricSubsets.card_eq ⟨e⟩
        rw [hxy, Finset.pair_eq_singleton, Finset.card_singleton] at hc
        exact hc.symm
      have hzw : z = w := by by_contra hne; rw [Finset.card_pair hne] at hcard; omega
      rw [hxy, hzw, dist_self, dist_self]
    · let u : ↥(({x, y} : Finset V) : Set V) := ⟨x, by simp⟩
      let v : ↥(({x, y} : Finset V) : Set V) := ⟨y, by simp⟩
      have huv : (e u : V) ≠ (e v : V) := fun heq ↦
        hxy (congrArg Subtype.val (e.injective (Subtype.ext heq)))
      have hu : (e u : V) = z ∨ (e u : V) = w := by simpa using (e u).2
      have hv : (e v : V) = z ∨ (e v : V) = w := by simpa using (e v).2
      have hdist : dist x y = dist (e u : V) (e v : V) := by
        simpa [u, v, Subtype.dist_eq] using (e.dist_eq u v).symm
      rcases hu with huz | huw <;> rcases hv with hvz | hvw
      · exact False.elim (huv (huz.trans hvz.symm))
      · rw [hdist, huz, hvw]
      · rw [hdist, huw, hvz, dist_comm]
      · exact False.elim (huv (huw.trans hvw.symm))
  · intro hd
    by_cases hxy : x = y
    · have hzw : z = w := dist_eq_zero.mp (hd.symm.trans (by rw [hxy, dist_self]))
      rw [hxy, hzw, Finset.pair_eq_singleton, Finset.pair_eq_singleton]
      exact isIsometricSubsets_singleton y w
    · have hzw : z ≠ w := fun h ↦ hxy (dist_eq_zero.mp (hd.trans (by rw [h, dist_self])))
      let toF : ↥(({x, y} : Finset V) : Set V) → ↥(({z, w} : Finset V) : Set V) :=
        fun a ↦ if (a : V) = x then ⟨z, by simp⟩ else ⟨w, by simp⟩
      let invF : ↥(({z, w} : Finset V) : Set V) → ↥(({x, y} : Finset V) : Set V) :=
        fun b ↦ if (b : V) = z then ⟨x, by simp⟩ else ⟨y, by simp⟩
      refine ⟨⟨⟨toF, invF, fun a ↦ ?_, fun b ↦ ?_⟩,
        isometry_iff_dist_eq.mpr fun a b ↦ ?_⟩⟩
      · rcases (by simpa using a.2 : (a : V) = x ∨ (a : V) = y) with ha | ha <;>
          exact Subtype.ext (by simp [toF, invF, ha, Ne.symm hxy, Ne.symm hzw])
      · rcases (by simpa using b.2 : (b : V) = z ∨ (b : V) = w) with hb | hb <;>
          exact Subtype.ext (by simp [toF, invF, hb, Ne.symm hxy, Ne.symm hzw])
      · rcases (by simpa using a.2 : (a : V) = x ∨ (a : V) = y) with ha | ha <;>
          rcases (by simpa using b.2 : (b : V) = x ∨ (b : V) = y) with hb | hb <;>
          simp [toF, Subtype.dist_eq, ha, hb, Ne.symm hxy, dist_comm, hd]

end IsometricPair

end Metric

/-! ### 2. Geometric Fractional Colorings and Faithful Unit-Distance Graphs -/

namespace SimpleGraph

section GeometricFractional

variable {V : Type*} [PseudoMetricSpace V] [Fintype V]

/-- A fractional vertex coloring `γ` of `G` is geometric if isometric vertex subsets have equal
container weights under `γ`. -/
def IsGeometricFractionalColoring (G : SimpleGraph V) (γ : Finset V → ℝ) : Prop :=
  G.IsFractionalColoring γ ∧
    ∀ S S' : Finset V, Metric.IsIsometricSubsets S S' →
      G.subsetContainerWeight γ S = G.subsetContainerWeight γ S'

theorem isGeometricFractionalColoring_def (G : SimpleGraph V) (γ : Finset V → ℝ) :
    G.IsGeometricFractionalColoring γ ↔
      G.IsFractionalColoring γ ∧
        ∀ S S' : Finset V, Metric.IsIsometricSubsets S S' →
          G.subsetContainerWeight γ S = G.subsetContainerWeight γ S' := Iff.rfl

/-- A fractional vertex coloring `γ` of `G` is independent-set geometric if isometric independent
subsets of `G` have equal container weights under `γ`. -/
def IsIndepGeometricFractionalColoring (G : SimpleGraph V) (γ : Finset V → ℝ) : Prop :=
  G.IsFractionalColoring γ ∧
    ∀ S S' : Finset V, S ∈ G.indepSets → S' ∈ G.indepSets →
      Metric.IsIsometricSubsets S S' →
      G.subsetContainerWeight γ S = G.subsetContainerWeight γ S'

theorem isIndepGeometricFractionalColoring_def (G : SimpleGraph V) (γ : Finset V → ℝ) :
    G.IsIndepGeometricFractionalColoring γ ↔
      G.IsFractionalColoring γ ∧
        ∀ S S' : Finset V, S ∈ G.indepSets → S' ∈ G.indepSets →
          Metric.IsIsometricSubsets S S' →
          G.subsetContainerWeight γ S = G.subsetContainerWeight γ S' := Iff.rfl

/-- An integral geometric coloring of `G` is an integral coloring that is also a geometric
fractional coloring. -/
def IsIntegralGeometricColoring (G : SimpleGraph V) (γ : Finset V → ℝ) : Prop :=
  G.IsIntegralColoring γ ∧ G.IsGeometricFractionalColoring γ

theorem isIntegralGeometricColoring_def (G : SimpleGraph V) (γ : Finset V → ℝ) :
    G.IsIntegralGeometricColoring γ ↔
      G.IsIntegralColoring γ ∧ G.IsGeometricFractionalColoring γ := Iff.rfl

/-- The geometric fractional chromatic number $\chi_{gf}(G)$: the infimum of total weights over
all geometric fractional colorings of `G`. -/
noncomputable def geometricFractionalChromaticNumber (G : SimpleGraph V) : ℝ :=
  sInf {w : ℝ | ∃ γ : Finset V → ℝ,
    G.IsGeometricFractionalColoring γ ∧ G.totalWeight γ = w}

theorem geometricFractionalChromaticNumber_def (G : SimpleGraph V) :
    G.geometricFractionalChromaticNumber =
      sInf {w : ℝ | ∃ γ : Finset V → ℝ,
        G.IsGeometricFractionalColoring γ ∧ G.totalWeight γ = w} := rfl

theorem IsGeometricFractionalColoring.isFractionalColoring {G : SimpleGraph V}
    {γ : Finset V → ℝ} (hγ : G.IsGeometricFractionalColoring γ) :
    G.IsFractionalColoring γ := hγ.1

theorem IsGeometricFractionalColoring.isIndepGeometric {G : SimpleGraph V}
    {γ : Finset V → ℝ} (hγ : G.IsGeometricFractionalColoring γ) :
    G.IsIndepGeometricFractionalColoring γ :=
  ⟨hγ.1, fun S S' _ _ hIso ↦ hγ.2 S S' hIso⟩

/-- The singleton weight function is a geometric fractional coloring of every finite simple graph
on a pseudometric space. -/
theorem isGeometricFractionalColoring_singletonWeight (G : SimpleGraph V) :
    G.IsGeometricFractionalColoring singletonWeight := by
  refine ⟨isFractionalColoring_singletonWeight G, fun S S' hIso ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [Metric.isIsometricSubsets_empty_iff.mp hIso]
  · rw [subsetContainerWeight_singletonWeight_of_nonempty G hS,
      subsetContainerWeight_singletonWeight_of_nonempty G (hIso.nonempty_iff.mp hS), hIso.card_eq]

/-- The singleton weight function is an integral geometric coloring of every finite simple graph
on a pseudometric space. -/
theorem isIntegralGeometricColoring_singletonWeight (G : SimpleGraph V) :
    G.IsIntegralGeometricColoring singletonWeight :=
  ⟨isIntegralColoring_singletonWeight G, isGeometricFractionalColoring_singletonWeight G⟩

/-- General lower-bound principle for `geometricFractionalChromaticNumber`. -/
theorem le_geometricFractionalChromaticNumber_of_forall {G : SimpleGraph V} {c : ℝ}
    (h : ∀ γ : Finset V → ℝ, G.IsGeometricFractionalColoring γ → c ≤ G.totalWeight γ) :
    c ≤ G.geometricFractionalChromaticNumber := by
  refine le_csInf ⟨G.totalWeight singletonWeight, singletonWeight,
    isGeometricFractionalColoring_singletonWeight G, rfl⟩ ?_
  rintro w ⟨γ, hγ, rfl⟩; exact h γ hγ

/-- The geometric fractional chromatic number is nonnegative. -/
theorem geometricFractionalChromaticNumber_nonneg (G : SimpleGraph V) :
    0 ≤ G.geometricFractionalChromaticNumber :=
  le_geometricFractionalChromaticNumber_of_forall fun _ hγ ↦ hγ.1.totalWeight_nonneg

/-- The fractional chromatic number is bounded above by the geometric fractional chromatic
number. -/
theorem fractionalChromaticNumber_le_geometricFractionalChromaticNumber (G : SimpleGraph V) :
    G.fractionalChromaticNumber ≤ G.geometricFractionalChromaticNumber :=
  le_geometricFractionalChromaticNumber_of_forall fun _ hγ ↦
    fractionalChromaticNumber_le_totalWeight hγ.1

/-- Every geometric fractional coloring bounds `G.geometricFractionalChromaticNumber` from above. -/
theorem geometricFractionalChromaticNumber_le_totalWeight {G : SimpleGraph V}
    {γ : Finset V → ℝ} (hγ : G.IsGeometricFractionalColoring γ) :
    G.geometricFractionalChromaticNumber ≤ G.totalWeight γ := by
  refine csInf_le ⟨0, ?_⟩ ⟨γ, hγ, rfl⟩
  rintro w ⟨γ', hγ', rfl⟩; exact hγ'.1.totalWeight_nonneg

/-- The geometric fractional chromatic number of a finite graph is at most its vertex count. -/
theorem geometricFractionalChromaticNumber_le_card (G : SimpleGraph V) :
    G.geometricFractionalChromaticNumber ≤ (Fintype.card V : ℝ) :=
  (geometricFractionalChromaticNumber_le_totalWeight
    (isGeometricFractionalColoring_singletonWeight G)).trans_eq (totalWeight_singletonWeight G)

end GeometricFractional

section FaithfulUnitDistance

variable {V : Type*} [PseudoMetricSpace V]

private lemma isIndepSet_of_isometryEquiv {G : SimpleGraph V}
    (hG : ∀ x y : V, G.Adj x y ↔ Dist.dist x y = 1) {S S' : Finset V}
    (e : (S : Set V) ≃ᵢ (S' : Set V)) (hS' : G.IsIndepSet (S' : Set V)) :
    G.IsIndepSet (S : Set V) := fun x hx y hy hne hadj ↦ by
  let u : ↥(S' : Set V) := e ⟨x, hx⟩
  let v : ↥(S' : Set V) := e ⟨y, hy⟩
  have huv : (u : V) ≠ (v : V) := fun heq ↦
    hne (congrArg Subtype.val (e.injective (Subtype.ext heq)))
  have hdist : Dist.dist (u : V) (v : V) = 1 :=
    (by simpa [u, v, Subtype.dist_eq] using e.dist_eq ⟨x, hx⟩ ⟨y, hy⟩ :
      Dist.dist (u : V) (v : V) = Dist.dist x y).trans ((hG x y).mp hadj)
  exact hS' u.2 v.2 huv ((hG u v).mpr hdist)

/-- In a faithful unit-distance graph (`G.Adj x y ↔ Dist.dist x y = 1`), isometric subsets
preserve independence. -/
theorem isIndepSet_iff_of_isIsometricSubsets {G : SimpleGraph V}
    (hG : ∀ x y : V, G.Adj x y ↔ Dist.dist x y = 1) {S S' : Finset V}
    (hIso : Metric.IsIsometricSubsets S S') :
    G.IsIndepSet (S : Set V) ↔ G.IsIndepSet (S' : Set V) :=
  let ⟨e⟩ := hIso
  ⟨isIndepSet_of_isometryEquiv hG e.symm, isIndepSet_of_isometryEquiv hG e⟩

/-- In a finite faithful unit-distance graph, a fractional coloring is geometric if and only if it
is independent-set geometric. -/
theorem isGeometricFractionalColoring_iff_isIndepGeometricFractionalColoring [Fintype V]
    {G : SimpleGraph V} (hG : ∀ x y : V, G.Adj x y ↔ Dist.dist x y = 1)
    (γ : Finset V → ℝ) :
    G.IsGeometricFractionalColoring γ ↔ G.IsIndepGeometricFractionalColoring γ := by
  refine ⟨fun h ↦ h.isIndepGeometric,
    fun ⟨hfrac, hind⟩ ↦ ⟨hfrac, fun S S' hIso ↦ ?_⟩⟩
  by_cases hS : G.IsIndepSet (S : Set V)
  · have hS' := (isIndepSet_iff_of_isIsometricSubsets hG hIso).mp hS
    exact hind S S' (mem_indepSets_iff.mpr hS) (mem_indepSets_iff.mpr hS') hIso
  · have hS' : ¬ G.IsIndepSet (S' : Set V) :=
      fun h ↦ hS ((isIndepSet_iff_of_isIsometricSubsets hG hIso).mpr h)
    rw [subsetContainerWeight_eq_zero_of_not_isIndepSet G γ hS,
      subsetContainerWeight_eq_zero_of_not_isIndepSet G γ hS']

/-- Adjacency in an induced subgraph of `SimpleGraph.unitDistGraph E` coincides with unit metric
distance on the subtype. -/
@[grind =]
theorem unitDistGraph_induce_adj_iff {E : Type*} [MetricSpace E] (s : Set E) (x y : s) :
    ((unitDistGraph E).induce s).Adj x y ↔ Dist.dist x y = 1 := Iff.rfl

/-- For any finite subset `S` of a metric space `E`, geometric and independent-set geometric
fractional colorings coincide on `(unitDistGraph E).induce (S : Set E)`. -/
theorem isGeometricFractionalColoring_unitDistGraph_induce_iff {E : Type*} [MetricSpace E]
    (S : Finset E) (γ : Finset (S : Set E) → ℝ) :
    ((unitDistGraph E).induce (S : Set E)).IsGeometricFractionalColoring γ ↔
      ((unitDistGraph E).induce (S : Set E)).IsIndepGeometricFractionalColoring γ :=
  isGeometricFractionalColoring_iff_isIndepGeometricFractionalColoring
    (unitDistGraph_induce_adj_iff (S : Set E)) γ

end FaithfulUnitDistance

end SimpleGraph

/-! ### 3. Distance-Compatible Maps and Characterization of Integral Geometric Colorings -/

namespace Metric

section DistanceCompatible

variable {V W α β : Type*} [PseudoMetricSpace V] [PseudoMetricSpace W]

/-- A map `π : V → α` on a pseudometric space is distance-compatible if equal pairwise distances
enforce equivalent monochromaticity: `dist x y = dist z w → (π x = π y ↔ π z = π w)`. -/
def IsDistanceCompatible (π : V → α) : Prop :=
  ∀ x y z w : V, dist x y = dist z w → (π x = π y ↔ π z = π w)

theorem isDistanceCompatible_def (π : V → α) :
    IsDistanceCompatible π ↔
      ∀ x y z w : V, dist x y = dist z w → (π x = π y ↔ π z = π w) := Iff.rfl

theorem IsDistanceCompatible.const (a : α) : IsDistanceCompatible (fun _ : V ↦ a) :=
  fun _ _ _ _ _ ↦ Iff.rfl

theorem IsDistanceCompatible.comp_injective {π : V → α} {f : α → β}
    (hf : Function.Injective f) (hπ : IsDistanceCompatible π) :
    IsDistanceCompatible (f ∘ π) := fun x y z w hd ↦ by
  simp only [Function.comp_apply, hf.eq_iff]; exact hπ x y z w hd

theorem IsDistanceCompatible.comp_equiv {π : V → α} (e : α ≃ β)
    (hπ : IsDistanceCompatible π) : IsDistanceCompatible (e ∘ π) :=
  hπ.comp_injective e.injective

theorem IsDistanceCompatible.of_comp_injective {π : V → α} {f : α → β}
    (hf : Function.Injective f) (h : IsDistanceCompatible (f ∘ π)) :
    IsDistanceCompatible π := fun x y z w hd ↦ by
  simpa only [Function.comp_apply, hf.eq_iff] using h x y z w hd

theorem isDistanceCompatible_comp_injective_iff {π : V → α} {f : α → β}
    (hf : Function.Injective f) :
    IsDistanceCompatible (f ∘ π) ↔ IsDistanceCompatible π :=
  ⟨IsDistanceCompatible.of_comp_injective hf, IsDistanceCompatible.comp_injective hf⟩

theorem IsDistanceCompatible.comp_isometry {π : V → α} {f : W → V}
    (hf : Isometry f) (hπ : IsDistanceCompatible π) :
    IsDistanceCompatible (π ∘ f) := fun x y z w hd ↦
  hπ (f x) (f y) (f z) (f w) (by rw [hf.dist_eq, hf.dist_eq, hd])

theorem IsDistanceCompatible.restrict {π : V → α} (hπ : IsDistanceCompatible π) (s : Set V) :
    IsDistanceCompatible (s.domRestrict π) := fun x y z w hd ↦ hπ x y z w hd

theorem IsDistanceCompatible.of_injective {X : Type*} [MetricSpace X] {π : X → α}
    (hπ : Function.Injective π) : IsDistanceCompatible π := fun x y z w hd ↦ by
  rw [hπ.eq_iff, hπ.eq_iff, ← dist_eq_zero (x := x), ← dist_eq_zero (x := z), hd]

end DistanceCompatible

end Metric

namespace SimpleGraph

section ColoringGeometric

variable {V W α β : Type*} [PseudoMetricSpace V] [PseudoMetricSpace W]

/-- A proper vertex coloring `C : G.Coloring α` on a pseudometric vertex set is geometric if it is
distance-compatible. -/
def Coloring.IsGeometric {G : SimpleGraph V} (C : G.Coloring α) : Prop :=
  Metric.IsDistanceCompatible C

theorem Coloring.isGeometric_def {G : SimpleGraph V} (C : G.Coloring α) :
    C.IsGeometric ↔ Metric.IsDistanceCompatible C := Iff.rfl

theorem Coloring.IsGeometric.comp_equiv {G : SimpleGraph V} {C : G.Coloring α}
    (hC : C.IsGeometric) (e : α ≃ β) : (G.recolorOfEquiv e C).IsGeometric :=
  Metric.IsDistanceCompatible.comp_equiv e hC

theorem Coloring.isGeometric_recolorOfEquiv_iff {G : SimpleGraph V} (C : G.Coloring α)
    (e : α ≃ β) : (G.recolorOfEquiv e C).IsGeometric ↔ C.IsGeometric :=
  Metric.isDistanceCompatible_comp_injective_iff e.injective

theorem Coloring.IsGeometric.comap_isometry {G : SimpleGraph V} {H : SimpleGraph W}
    {C : G.Coloring α} (hC : C.IsGeometric) (f : H →g G) (hf : Isometry f) :
    Coloring.IsGeometric (C.comp f) := fun x y z w hd ↦
  hC (f x) (f y) (f z) (f w) (by rw [hf.dist_eq, hf.dist_eq, hd])

theorem Coloring.IsGeometric.induce {G : SimpleGraph V} {C : G.Coloring α}
    (hC : C.IsGeometric) (s : Set V) :
    Coloring.IsGeometric (C.comp (Embedding.induce s).toHom) :=
  hC.comap_isometry (Embedding.induce s).toHom isometry_subtype_coe

end ColoringGeometric

section IntegralGeometricChar

private lemma exists_const_of_isometryEquiv {V β : Type*} [MetricSpace V] {π : V → β}
    (hπ : Metric.IsDistanceCompatible π) {S S' : Finset V} (hS : S.Nonempty)
    (e : (S : Set V) ≃ᵢ (S' : Set V)) (hS' : ∃ b : β, ∀ v ∈ S', π v = b) :
    ∃ b : β, ∀ v ∈ S, π v = b := by
  obtain ⟨b, hb⟩ := hS'
  obtain ⟨v₀, hv₀⟩ := hS
  refine ⟨π v₀, fun v hv ↦ ?_⟩
  have hd : Dist.dist (e ⟨v, hv⟩ : V) (e ⟨v₀, hv₀⟩ : V) = Dist.dist v v₀ := by
    simpa [Subtype.dist_eq] using e.dist_eq ⟨v, hv⟩ ⟨v₀, hv₀⟩
  exact (hπ _ _ _ _ hd).mp ((hb _ (e ⟨v, hv⟩).2).trans (hb _ (e ⟨v₀, hv₀⟩).2).symm)

variable {V α : Type*} [MetricSpace V] [Fintype V] {G : SimpleGraph V}

private lemma isGeometricFractionalColoring_iff_isDistanceCompatible_of_containerWeight
    {γ : Finset V → ℝ} {β : Type*} {π : V → β}
    (hγ : G.IsFractionalColoring γ)
    (hconst : ∀ S : Finset V, S.Nonempty → (∃ b : β, ∀ v ∈ S, π v = b) →
      G.subsetContainerWeight γ S = 1)
    (hnot : ∀ S : Finset V, S.Nonempty → ¬ (∃ b : β, ∀ v ∈ S, π v = b) →
      G.subsetContainerWeight γ S = 0) :
    G.IsGeometricFractionalColoring γ ↔ Metric.IsDistanceCompatible π := by
  classical
  have hpair : ∀ x y : V,
      G.subsetContainerWeight γ ({x, y} : Finset V) = if π x = π y then 1 else 0 := by
    intro x y
    have hne : ({x, y} : Finset V).Nonempty := ⟨x, by simp⟩
    split_ifs with hxy
    · refine hconst _ hne ⟨π y, fun v hv ↦ ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact hxy
      · rw [Finset.mem_singleton.mp hv']
    · exact hnot _ hne fun ⟨b, hb⟩ ↦ hxy ((hb x (by simp)).trans (hb y (by simp)).symm)
  constructor
  · intro hgeom x y z w hd
    have heq := hgeom.2 {x, y} {z, w} ((Metric.isIsometricSubsets_pair_iff x y z w).mpr hd)
    rw [hpair x y, hpair z w] at heq
    by_cases h1 : π x = π y <;> by_cases h2 : π z = π w <;> simp_all
  · intro hπ
    refine ⟨hγ, fun S S' hIso ↦ ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [Metric.isIsometricSubsets_empty_iff.mp hIso]
    · have hS' : S'.Nonempty := hIso.nonempty_iff.mp hS
      obtain ⟨e⟩ := hIso
      have hiff : (∃ b : β, ∀ v ∈ S, π v = b) ↔ (∃ b : β, ∀ v ∈ S', π v = b) :=
        ⟨exists_const_of_isometryEquiv hπ hS' e.symm, exists_const_of_isometryEquiv hπ hS e⟩
      by_cases hc : ∃ b : β, ∀ v ∈ S, π v = b
      · rw [hconst S hS hc, hconst S' hS' (hiff.mp hc)]
      · rw [hnot S hS hc, hnot S' hS' (mt hiff.mpr hc)]

/-- The integral weight function of a proper vertex coloring `C` is a geometric fractional coloring
if and only if `C` is geometric (distance-compatible). -/
theorem Coloring.isGeometricFractionalColoring_integralWeight_iff (C : G.Coloring α) :
    G.IsGeometricFractionalColoring C.integralWeight ↔ C.IsGeometric := by
  classical
  refine isGeometricFractionalColoring_iff_isDistanceCompatible_of_containerWeight
    C.isFractionalColoring_integralWeight
    (fun S hS hc ↦ by rw [C.subsetContainerWeight_integralWeight_of_nonempty hS]; simp [hc])
    (fun S hS hnc ↦ by rw [C.subsetContainerWeight_integralWeight_of_nonempty hS]; simp [hnc])

/-- The integral weight function of a proper vertex coloring `C` is an integral geometric coloring
if and only if `C` is geometric. -/
theorem Coloring.isIntegralGeometricColoring_integralWeight_iff (C : G.Coloring α) :
    G.IsIntegralGeometricColoring C.integralWeight ↔ C.IsGeometric := by
  rw [isIntegralGeometricColoring_def, C.isGeometricFractionalColoring_integralWeight_iff]
  exact and_iff_right C.isIntegralColoring_integralWeight

/-- Any geometric proper coloring `C : G.Coloring α` with finite color type `α` bounds
`G.geometricFractionalChromaticNumber` above by `|α|`. -/
theorem Coloring.geometricFractionalChromaticNumber_le_of_isGeometric [Fintype α]
    {C : G.Coloring α} (hC : C.IsGeometric) :
    G.geometricFractionalChromaticNumber ≤ (Fintype.card α : ℝ) :=
  (geometricFractionalChromaticNumber_le_totalWeight
    (C.isGeometricFractionalColoring_integralWeight_iff.mpr hC)).trans
    C.totalWeight_integralWeight_le

/-- An integral coloring `γ` with unit vertex weights is geometric if and only if its induced
proper coloring `hγ.toColoring hvw` is geometric. -/
theorem IsIntegralColoring.isGeometricFractionalColoring_iff_toColoring {γ : Finset V → ℝ}
    (hγ : G.IsIntegralColoring γ) (hvw : ∀ v : V, G.vertexWeight γ v = 1) :
    G.IsGeometricFractionalColoring γ ↔ (hγ.toColoring hvw).IsGeometric := by
  classical
  refine isGeometricFractionalColoring_iff_isDistanceCompatible_of_containerWeight
    hγ.isFractionalColoring
    (fun S hS hc ↦ by rw [hγ.subsetContainerWeight_of_nonempty hvw hS]; simp [hc])
    (fun S hS hnc ↦ by rw [hγ.subsetContainerWeight_of_nonempty hvw hS]; simp [hnc])

/-- An integral coloring `γ` with unit vertex weights is geometric if and only if its indexed
`Fin k`-coloring `hγ.inducedColoring hvw idx` is geometric. -/
theorem IsIntegralColoring.isGeometricFractionalColoring_iff_inducedColoring {k : ℕ}
    {γ : Finset V → ℝ} (hγ : G.IsIntegralColoring γ)
    (hvw : ∀ v : V, G.vertexWeight γ v = 1) (idx : G.activeIndepSets γ ≃ Fin k) :
    G.IsGeometricFractionalColoring γ ↔ (hγ.inducedColoring hvw idx).IsGeometric := by
  rw [hγ.isGeometricFractionalColoring_iff_toColoring hvw, Coloring.isGeometric_def,
    Coloring.isGeometric_def]
  have hfun : (⇑(hγ.inducedColoring hvw idx) : V → Fin k) = idx ∘ ⇑(hγ.toColoring hvw) :=
    funext fun v ↦ hγ.inducedColoring_apply hvw idx v
  rw [hfun, Metric.isDistanceCompatible_comp_injective_iff idx.injective]

end IntegralGeometricChar

end SimpleGraph

/-! ### 4. Zero-Color Subgroups, Coset Partitions, and Quotient Unit-Distance Colorings -/

namespace Metric

section ZeroColorSubgroup

variable {G α β : Type*} [SeminormedAddCommGroup G]

/-- The zero-color subgroup of a distance-compatible map `π : G → α` on a seminormed additive
commutative group `G`: the additive subgroup `{x : G | π x = π 0}`. -/
def zeroColorSubgroup {π : G → α} (hπ : IsDistanceCompatible π) : AddSubgroup G where
  carrier := {x : G | π x = π 0}
  zero_mem' := rfl
  add_mem' {p q} hp hq :=
    ((hπ (p + q) p q 0 (by rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, sub_zero])).mpr
      hq).trans hp
  neg_mem' {p} hp :=
    (hπ (-p) 0 p 0 (by rw [dist_eq_norm, dist_eq_norm, sub_zero, sub_zero, norm_neg])).mpr hp

theorem zeroColorSubgroup_def {π : G → α} (hπ : IsDistanceCompatible π) :
    (zeroColorSubgroup hπ : Set G) = {x : G | π x = π 0} := rfl

@[simp, grind =]
theorem mem_zeroColorSubgroup_iff {π : G → α} (hπ : IsDistanceCompatible π) (x : G) :
    x ∈ zeroColorSubgroup hπ ↔ π x = π 0 := Iff.rfl

/-- Two elements of `G` receive the same value under a distance-compatible map `π` if and only if
their difference lies in `zeroColorSubgroup hπ`. -/
theorem eq_iff_sub_mem_zeroColorSubgroup {π : G → α} (hπ : IsDistanceCompatible π) (x y : G) :
    π x = π y ↔ y - x ∈ zeroColorSubgroup hπ := by
  rw [eq_comm, mem_zeroColorSubgroup_iff]
  exact hπ y x (y - x) 0 (by rw [dist_eq_norm, dist_eq_norm, sub_zero])

theorem eq_iff_sub_mem_zeroColorSubgroup' {π : G → α} (hπ : IsDistanceCompatible π)
    (x y : G) : π x = π y ↔ x - y ∈ zeroColorSubgroup hπ := by
  rw [eq_comm, eq_iff_sub_mem_zeroColorSubgroup hπ]

/-- Every color preimage `{y | π y = π x}` of a distance-compatible map `π : G → α` equals the
translated coset `(fun z ↦ x + z) '' zeroColorSubgroup hπ`. -/
theorem colorPreimage_eq_leftCoset {π : G → α} (hπ : IsDistanceCompatible π) (x : G) :
    {y : G | π y = π x} = (fun z ↦ x + z) '' (zeroColorSubgroup hπ : Set G) := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
  refine ⟨fun hy ↦ ⟨y - x, (eq_iff_sub_mem_zeroColorSubgroup hπ x y).mp hy.symm,
    add_sub_cancel x y⟩, fun ⟨z, hz, hy⟩ ↦ ?_⟩
  rw [← hy]
  exact ((eq_iff_sub_mem_zeroColorSubgroup hπ x (x + z)).mpr (by simpa using hz)).symm

/-- Every color preimage `{y | π y = π x}` equals the pointwise left additive coset
`x +ᵥ (zeroColorSubgroup hπ : Set G)`. -/
theorem colorPreimage_eq_leftAddCoset {π : G → α} (hπ : IsDistanceCompatible π) (x : G) :
    {y : G | π y = π x} = x +ᵥ (zeroColorSubgroup hπ : Set G) :=
  colorPreimage_eq_leftCoset hπ x

/-- Canonical equivalence `(G ⧸ zeroColorSubgroup hπ) ≃ Set.range π` induced by a
distance-compatible map `π : G → α`. -/
noncomputable def quotientColorEquivRange {π : G → α} (hπ : IsDistanceCompatible π) :
    (G ⧸ zeroColorSubgroup hπ) ≃ Set.range π where
  toFun q := Quotient.liftOn' q (fun x ↦ (⟨π x, x, rfl⟩ : Set.range π)) fun x y hxy ↦ by
    apply Subtype.ext
    have hsub : y - x ∈ zeroColorSubgroup hπ := by
      simpa [sub_eq_neg_add] using QuotientAddGroup.leftRel_apply.mp hxy
    exact (eq_iff_sub_mem_zeroColorSubgroup hπ x y).mpr hsub
  invFun y := QuotientAddGroup.mk y.2.choose
  left_inv := Quotient.ind' fun x ↦ by
    change QuotientAddGroup.mk (⟨π x, x, rfl⟩ : Set.range π).2.choose = QuotientAddGroup.mk x
    rw [QuotientAddGroup.eq, ← sub_eq_neg_add]
    exact (eq_iff_sub_mem_zeroColorSubgroup hπ _ x).mp
      (⟨π x, x, rfl⟩ : Set.range π).2.choose_spec
  right_inv y := Subtype.ext y.2.choose_spec

@[simp, grind =]
theorem quotientColorEquivRange_apply_mk {π : G → α} (hπ : IsDistanceCompatible π) (x : G) :
    quotientColorEquivRange hπ (QuotientAddGroup.mk x) = ⟨π x, x, rfl⟩ := rfl

@[simp]
theorem quotientColorEquivRange_symm_apply_range {π : G → α} (hπ : IsDistanceCompatible π)
    (x : G) :
    (quotientColorEquivRange hπ).symm ⟨π x, x, rfl⟩ = QuotientAddGroup.mk x :=
  (quotientColorEquivRange hπ).symm_apply_apply (QuotientAddGroup.mk x)

/-- Canonical equivalence `(G ⧸ zeroColorSubgroup hπ) ≃ α` for a surjective
distance-compatible map `π : G → α`. -/
noncomputable def quotientColorEquiv {π : G → α} (hπ : IsDistanceCompatible π)
    (hsurj : Function.Surjective π) : (G ⧸ zeroColorSubgroup hπ) ≃ α :=
  (quotientColorEquivRange hπ).trans
    ⟨Subtype.val, fun a ↦ ⟨a, hsurj a⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem quotientColorEquiv_apply_mk {π : G → α} (hπ : IsDistanceCompatible π)
    (hsurj : Function.Surjective π) (x : G) :
    quotientColorEquiv hπ hsurj (QuotientAddGroup.mk x) = π x := rfl

@[simp]
theorem quotientColorEquiv_symm_apply_apply {π : G → α} (hπ : IsDistanceCompatible π)
    (hsurj : Function.Surjective π) (x : G) :
    (quotientColorEquiv hπ hsurj).symm (π x) = QuotientAddGroup.mk x :=
  (quotientColorEquiv hπ hsurj).symm_apply_apply (QuotientAddGroup.mk x)

/-- The index of `zeroColorSubgroup hπ` in `G` equals the cardinality of `Set.range π`. -/
theorem index_zeroColorSubgroup_eq_ncard_range {π : G → α} (hπ : IsDistanceCompatible π) :
    (zeroColorSubgroup hπ).index = (Set.range π).ncard := by
  rw [AddSubgroup.index_eq_card, Nat.card_congr (quotientColorEquivRange hπ), Nat.card_coe_set_eq]

/-- `zeroColorSubgroup hπ` has finite index in `G` if and only if `Set.range π` is finite. -/
theorem finiteIndex_zeroColorSubgroup_iff {π : G → α} (hπ : IsDistanceCompatible π) :
    (zeroColorSubgroup hπ).FiniteIndex ↔ (Set.range π).Finite :=
  AddSubgroup.finiteIndex_iff_finite_quotient.trans
    ((quotientColorEquivRange hπ).finite_iff.trans Set.finite_coe_iff)

/-- When the color type `α` is finite, `zeroColorSubgroup hπ` has finite index in `G`. -/
theorem finiteIndex_zeroColorSubgroup [Finite α] {π : G → α} (hπ : IsDistanceCompatible π) :
    (zeroColorSubgroup hπ).FiniteIndex :=
  (finiteIndex_zeroColorSubgroup_iff hπ).mpr (Set.toFinite _)

/-- For a surjective distance-compatible map `π : G → α` onto a finite type `α`, the index of
`zeroColorSubgroup hπ` equals `|α|`. -/
theorem index_zeroColorSubgroup_eq_card [Fintype α] {π : G → α} (hπ : IsDistanceCompatible π)
    (hsurj : Function.Surjective π) :
    (zeroColorSubgroup hπ).index = Fintype.card α := by
  rw [index_zeroColorSubgroup_eq_ncard_range hπ, hsurj.range_eq, Set.ncard_univ,
    Nat.card_eq_fintype_card]

/-- For a distance-compatible map `π : G → α` into a finite type `α`, the index of
`zeroColorSubgroup hπ` is at most `|α|`. -/
theorem index_zeroColorSubgroup_le_card [Fintype α] {π : G → α}
    (hπ : IsDistanceCompatible π) : (zeroColorSubgroup hπ).index ≤ Fintype.card α := by
  rw [index_zeroColorSubgroup_eq_ncard_range hπ]
  exact (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])

/-- If `H ≤ zeroColorSubgroup hπ` has the same nonzero index in `G` as `zeroColorSubgroup hπ`,
then `H = zeroColorSubgroup hπ`. -/
theorem eq_zeroColorSubgroup_of_le_of_index_eq {H : AddSubgroup G} {π : G → α}
    (hπ : IsDistanceCompatible π) (hH : H ≤ zeroColorSubgroup hπ)
    (hidx : H.index = (zeroColorSubgroup hπ).index) (hpos : (zeroColorSubgroup hπ).index ≠ 0) :
    H = zeroColorSubgroup hπ :=
  @AddSubgroup.eq_of_index_dvd_index _ _ _ _ (AddSubgroup.finiteIndex_iff.mpr hpos) hH hidx.dvd

/-- Finite-color-set variant of `eq_zeroColorSubgroup_of_le_of_index_eq` discharging the nonzero
index guard automatically. -/
theorem eq_zeroColorSubgroup_of_le_of_index_eq_of_finite [Finite α] {H : AddSubgroup G}
    {π : G → α} (hπ : IsDistanceCompatible π) (hH : H ≤ zeroColorSubgroup hπ)
    (hidx : H.index = (zeroColorSubgroup hπ).index) :
    H = zeroColorSubgroup hπ :=
  eq_zeroColorSubgroup_of_le_of_index_eq hπ hH hidx
    (@AddSubgroup.index_ne_zero _ _ _ (finiteIndex_zeroColorSubgroup hπ))

/-- Canonical range bijection between two distance-compatible maps sharing the same zero-color
subgroup. -/
noncomputable def colorRangeEquivOfZeroColorSubgroupEq {π₁ : G → α} {π₂ : G → β}
    (hπ₁ : IsDistanceCompatible π₁) (hπ₂ : IsDistanceCompatible π₂)
    (hEq : zeroColorSubgroup hπ₁ = zeroColorSubgroup hπ₂) :
    Set.range π₁ ≃ Set.range π₂ :=
  (quotientColorEquivRange hπ₁).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq hEq).toEquiv.trans (quotientColorEquivRange hπ₂))

@[simp]
theorem colorRangeEquivOfZeroColorSubgroupEq_apply {π₁ : G → α} {π₂ : G → β}
    (hπ₁ : IsDistanceCompatible π₁) (hπ₂ : IsDistanceCompatible π₂)
    (hEq : zeroColorSubgroup hπ₁ = zeroColorSubgroup hπ₂) (x : G) :
    colorRangeEquivOfZeroColorSubgroupEq hπ₁ hπ₂ hEq ⟨π₁ x, x, rfl⟩ =
      ⟨π₂ x, x, rfl⟩ := by
  simp [colorRangeEquivOfZeroColorSubgroupEq]

@[simp]
theorem colorRangeEquivOfZeroColorSubgroupEq_symm_apply {π₁ : G → α} {π₂ : G → β}
    (hπ₁ : IsDistanceCompatible π₁) (hπ₂ : IsDistanceCompatible π₂)
    (hEq : zeroColorSubgroup hπ₁ = zeroColorSubgroup hπ₂) (x : G) :
    (colorRangeEquivOfZeroColorSubgroupEq hπ₁ hπ₂ hEq).symm ⟨π₂ x, x, rfl⟩ =
      ⟨π₁ x, x, rfl⟩ := by
  rw [Equiv.symm_apply_eq, colorRangeEquivOfZeroColorSubgroupEq_apply]

/-- Canonical color bijection between two surjective distance-compatible maps sharing the same
zero-color subgroup. -/
noncomputable def colorEquivOfZeroColorSubgroupEq {π₁ : G → α} {π₂ : G → β}
    (hπ₁ : IsDistanceCompatible π₁) (hπ₂ : IsDistanceCompatible π₂)
    (hsurj₁ : Function.Surjective π₁) (hsurj₂ : Function.Surjective π₂)
    (hEq : zeroColorSubgroup hπ₁ = zeroColorSubgroup hπ₂) : α ≃ β :=
  (quotientColorEquiv hπ₁ hsurj₁).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq hEq).toEquiv.trans (quotientColorEquiv hπ₂ hsurj₂))

@[simp]
theorem colorEquivOfZeroColorSubgroupEq_apply {π₁ : G → α} {π₂ : G → β}
    (hπ₁ : IsDistanceCompatible π₁) (hπ₂ : IsDistanceCompatible π₂)
    (hsurj₁ : Function.Surjective π₁) (hsurj₂ : Function.Surjective π₂)
    (hEq : zeroColorSubgroup hπ₁ = zeroColorSubgroup hπ₂) (x : G) :
    colorEquivOfZeroColorSubgroupEq hπ₁ hπ₂ hsurj₁ hsurj₂ hEq (π₁ x) = π₂ x := by
  simp [colorEquivOfZeroColorSubgroupEq]

@[simp]
theorem colorEquivOfZeroColorSubgroupEq_symm_apply {π₁ : G → α} {π₂ : G → β}
    (hπ₁ : IsDistanceCompatible π₁) (hπ₂ : IsDistanceCompatible π₂)
    (hsurj₁ : Function.Surjective π₁) (hsurj₂ : Function.Surjective π₂)
    (hEq : zeroColorSubgroup hπ₁ = zeroColorSubgroup hπ₂) (x : G) :
    (colorEquivOfZeroColorSubgroupEq hπ₁ hπ₂ hsurj₁ hsurj₂ hEq).symm (π₂ x) =
      π₁ x := by
  rw [Equiv.symm_apply_eq, colorEquivOfZeroColorSubgroupEq_apply]

/-- Two surjective distance-compatible maps on `G` with the same zero-color subgroup differ by a
unique bijection of color types. -/
theorem existsUnique_equiv_of_zeroColorSubgroup_eq {π₁ : G → α} {π₂ : G → β}
    (hπ₁ : IsDistanceCompatible π₁) (hπ₂ : IsDistanceCompatible π₂)
    (hsurj₁ : Function.Surjective π₁) (hsurj₂ : Function.Surjective π₂)
    (hEq : zeroColorSubgroup hπ₁ = zeroColorSubgroup hπ₂) :
    ∃! σ : α ≃ β, ∀ x : G, π₂ x = σ (π₁ x) := by
  refine ⟨colorEquivOfZeroColorSubgroupEq hπ₁ hπ₂ hsurj₁ hsurj₂ hEq,
    fun x ↦ (colorEquivOfZeroColorSubgroupEq_apply hπ₁ hπ₂ hsurj₁ hsurj₂ hEq x).symm,
    fun σ hσ ↦ Equiv.ext fun a ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj₁ a
  rw [← hσ x, colorEquivOfZeroColorSubgroupEq_apply]

/-- Two surjective distance-compatible maps on `G` with the same color type and the same
zero-color subgroup differ by a unique permutation of colors. -/
theorem existsUnique_perm_of_zeroColorSubgroup_eq {π₁ π₂ : G → α}
    (hπ₁ : IsDistanceCompatible π₁) (hπ₂ : IsDistanceCompatible π₂)
    (hsurj₁ : Function.Surjective π₁) (hsurj₂ : Function.Surjective π₂)
    (hEq : zeroColorSubgroup hπ₁ = zeroColorSubgroup hπ₂) :
    ∃! σ : Equiv.Perm α, ∀ x : G, π₂ x = σ (π₁ x) :=
  existsUnique_equiv_of_zeroColorSubgroup_eq hπ₁ hπ₂ hsurj₁ hsurj₂ hEq

end ZeroColorSubgroup

end Metric

namespace AddSubgroup

section NormSaturated

variable {G : Type*} [SeminormedAddCommGroup G]

/-- An additive subgroup `H` of a seminormed additive commutative group `G` is norm-saturated if
membership in `H` depends only on the norm: `‖x‖ = ‖y‖ → (x ∈ H ↔ y ∈ H)`. -/
def IsNormSaturated (H : AddSubgroup G) : Prop :=
  ∀ x y : G, ‖x‖ = ‖y‖ → (x ∈ H ↔ y ∈ H)

theorem isNormSaturated_def (H : AddSubgroup G) :
    H.IsNormSaturated ↔ ∀ x y : G, ‖x‖ = ‖y‖ → (x ∈ H ↔ y ∈ H) := Iff.rfl

/-- The zero-color subgroup of any distance-compatible map on `G` is norm-saturated. -/
theorem isNormSaturated_zeroColorSubgroup {α : Type*} {π : G → α}
    (hπ : Metric.IsDistanceCompatible π) :
    (Metric.zeroColorSubgroup hπ).IsNormSaturated := fun x y hxy ↦
  hπ x 0 y 0 (by rw [dist_eq_norm, dist_eq_norm, sub_zero, sub_zero, hxy])

/-- The canonical quotient map `G → G ⧸ H` is distance-compatible if and only if `H` is
norm-saturated. -/
theorem isDistanceCompatible_quotientMk_iff (H : AddSubgroup G) :
    Metric.IsDistanceCompatible (QuotientAddGroup.mk : G → G ⧸ H) ↔ H.IsNormSaturated := by
  constructor
  · intro hq x y hxy
    simpa [QuotientAddGroup.eq_zero_iff] using
      hq x 0 y 0 (by rw [dist_eq_norm, dist_eq_norm, sub_zero, sub_zero, hxy])
  · intro hH x y z w hd
    have hnorm : ‖y - x‖ = ‖w - z‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm y x, dist_comm w z, hd]
    rw [QuotientAddGroup.eq, QuotientAddGroup.eq, ← sub_eq_neg_add, ← sub_eq_neg_add]
    exact hH (y - x) (w - z) hnorm

/-- When the quotient map `G → G ⧸ H` is distance-compatible, its zero-color subgroup is `H`. -/
@[simp]
theorem zeroColorSubgroup_quotientMk {H : AddSubgroup G}
    (hH : Metric.IsDistanceCompatible (QuotientAddGroup.mk : G → G ⧸ H)) :
    Metric.zeroColorSubgroup hH = H := by
  ext x; simp [Metric.mem_zeroColorSubgroup_iff, QuotientAddGroup.eq_zero_iff]

end NormSaturated

section QuotientUnitDistance

variable {G : Type*} [NormedAddCommGroup G]

/-- An additive subgroup `H ≤ G` containing no element of norm `1` induces a proper vertex
coloring of `SimpleGraph.unitDistGraph G` via the quotient map `G → G ⧸ H`. -/
def unitDistColoring (H : AddSubgroup G) (hunit : ∀ x ∈ H, ‖x‖ ≠ 1) :
    (SimpleGraph.unitDistGraph G).Coloring (G ⧸ H) :=
  SimpleGraph.Coloring.mk (QuotientAddGroup.mk : G → G ⧸ H) fun {x y} hadj hEq ↦ by
    have hmem : y - x ∈ H := by rw [sub_eq_neg_add]; exact QuotientAddGroup.eq.mp hEq
    have hnorm : ‖y - x‖ = 1 := by
      rw [← dist_eq_norm, dist_comm]; exact SimpleGraph.unitDistGraph_adj.mp hadj
    exact hunit (y - x) hmem hnorm

@[simp, grind =]
theorem unitDistColoring_apply (H : AddSubgroup G) (hunit : ∀ x ∈ H, ‖x‖ ≠ 1) (x : G) :
    H.unitDistColoring hunit x = (x : G ⧸ H) := rfl

theorem unitDistColoring_surjective (H : AddSubgroup G) (hunit : ∀ x ∈ H, ‖x‖ ≠ 1) :
    Function.Surjective (H.unitDistColoring hunit) := QuotientAddGroup.mk_surjective

/-- The quotient unit-distance coloring `H.unitDistColoring hunit` is geometric if and only if `H`
is norm-saturated. -/
theorem isGeometric_unitDistColoring_iff (H : AddSubgroup G) (hunit : ∀ x ∈ H, ‖x‖ ≠ 1) :
    (H.unitDistColoring hunit).IsGeometric ↔ H.IsNormSaturated :=
  isDistanceCompatible_quotientMk_iff H

/-- Every geometric proper coloring of `SimpleGraph.unitDistGraph G` has a zero-color subgroup
avoiding the unit sphere. -/
theorem norm_ne_one_of_mem_zeroColorSubgroup_of_unitDistColoring {α : Type*}
    {C : (SimpleGraph.unitDistGraph G).Coloring α} (hC : C.IsGeometric)
    {x : G} (hx : x ∈ Metric.zeroColorSubgroup hC) : ‖x‖ ≠ 1 := fun hnorm ↦
  C.valid (by rw [SimpleGraph.unitDistGraph_adj, dist_eq_norm, sub_zero]; exact hnorm)
    ((Metric.mem_zeroColorSubgroup_iff hC x).mp hx)

end QuotientUnitDistance

end AddSubgroup

/-! ### 5. Nontrivial Witnesses -/

namespace SimpleGraph

section Witnesses

/-- Nontrivial witness on `ℂ`: the induced unit-distance graph on `{0, 1} ⊂ ℂ` has geometric
fractional chromatic number `2`. -/
theorem geometricFractionalChromaticNumber_unitDistGraph_complex_zero_one :
    ((unitDistGraph ℂ).induce
      (({0, 1} : Finset ℂ) : Set ℂ)).geometricFractionalChromaticNumber = 2 := by
  let S : Finset ℂ := {0, 1}
  let G : SimpleGraph ↥(S : Set ℂ) := (unitDistGraph ℂ).induce (S : Set ℂ)
  have hcard : Fintype.card ↥(S : Set ℂ) = 2 := by
    simp [S, Finset.card_pair (by norm_num : (0 : ℂ) ≠ 1)]
  have htop : G = ⊤ := by
    ext x y
    simp only [G, unitDistGraph_induce_adj_iff, top_adj, ne_eq]
    refine ⟨fun hd heq ↦ by rw [heq, _root_.dist_self] at hd; norm_num at hd, fun hne ↦ ?_⟩
    have hx : (x : ℂ) = 0 ∨ (x : ℂ) = 1 := by simpa [S] using x.2
    have hy : (y : ℂ) = 0 ∨ (y : ℂ) = 1 := by simpa [S] using y.2
    have hne' : (x : ℂ) ≠ (y : ℂ) := fun h ↦ hne (Subtype.ext h)
    rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
    · exact False.elim (hne' (hx0.trans hy0.symm))
    · rw [Subtype.dist_eq, hx0, hy1]; norm_num
    · rw [Subtype.dist_eq, hx1, hy0]; norm_num
    · exact False.elim (hne' (hx1.trans hy1.symm))
  refine le_antisymm
    ((geometricFractionalChromaticNumber_le_card G).trans_eq (by rw [hcard]; norm_num)) ?_
  have hfrac : G.fractionalChromaticNumber = 2 := by
    rw [htop, fractionalChromaticNumber_top, hcard]; norm_num
  exact hfrac ▸ fractionalChromaticNumber_le_geometricFractionalChromaticNumber G

/-- Positive witness on `ℂ`: there exists a geometric proper `2`-coloring of the unit-distance
graph induced on `{0, 1} ⊂ ℂ`, whose integral weight is an integral geometric coloring. -/
theorem exists_geometric_coloring_complex_zero_one :
    ∃ C : ((unitDistGraph ℂ).induce (({0, 1} : Finset ℂ) : Set ℂ)).Coloring (Fin 2),
      C.IsGeometric ∧
      ((unitDistGraph ℂ).induce (({0, 1} : Finset ℂ) : Set ℂ)).IsIntegralGeometricColoring
        C.integralWeight := by
  let S : Finset ℂ := {0, 1}
  let G : SimpleGraph ↥(S : Set ℂ) := (unitDistGraph ℂ).induce (S : Set ℂ)
  let f : ↥(S : Set ℂ) → Fin 2 := fun x ↦ if (x : ℂ) = 0 then 0 else 1
  have hinj : Function.Injective f := fun x y hxy ↦ by
    have hx : (x : ℂ) = 0 ∨ (x : ℂ) = 1 := by simpa [S] using x.2
    have hy : (y : ℂ) = 0 ∨ (y : ℂ) = 1 := by simpa [S] using y.2
    rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
    · exact Subtype.ext (hx0.trans hy0.symm)
    · simp [f, hx0, hy1] at hxy
    · simp [f, hx1, hy0] at hxy
    · exact Subtype.ext (hx1.trans hy1.symm)
  let C : G.Coloring (Fin 2) := Coloring.mk f fun {_ _} hadj hEq ↦ hadj.ne (hinj hEq)
  have hC : C.IsGeometric := Metric.IsDistanceCompatible.of_injective hinj
  exact ⟨C, hC, C.isIntegralGeometricColoring_integralWeight_iff.mpr hC⟩

/-- Negative witness on `ℝ`: the unit-distance graph induced on `{0, 1, 2, 3} ⊂ ℝ` admits a
proper `3`-coloring that is not distance-compatible, so its integral weight is an integral
coloring that fails to be a geometric fractional coloring. -/
theorem exists_not_geometric_coloring_real_four :
    ∃ C : ((unitDistGraph ℝ).induce (({0, 1, 2, 3} : Finset ℝ) : Set ℝ)).Coloring (Fin 3),
      ¬ C.IsGeometric ∧
      ((unitDistGraph ℝ).induce (({0, 1, 2, 3} : Finset ℝ) : Set ℝ)).IsIntegralColoring
        C.integralWeight ∧
      ¬ ((unitDistGraph ℝ).induce
        (({0, 1, 2, 3} : Finset ℝ) : Set ℝ)).IsGeometricFractionalColoring
        C.integralWeight := by
  let S : Finset ℝ := {0, 1, 2, 3}
  let G : SimpleGraph ↥(S : Set ℝ) := (unitDistGraph ℝ).induce (S : Set ℝ)
  let f : ↥(S : Set ℝ) → Fin 3 :=
    fun x ↦ if (x : ℝ) = 0 ∨ (x : ℝ) = 2 then 0 else if (x : ℝ) = 1 then 1 else 2
  let C : G.Coloring (Fin 3) := Coloring.mk f fun {x y} hadj hEq ↦ by
    have hd : |(x : ℝ) - (y : ℝ)| = 1 := by
      simpa [G, unitDistGraph_induce_adj_iff, Subtype.dist_eq, Real.dist_eq] using hadj
    have hx : (x : ℝ) = 0 ∨ (x : ℝ) = 1 ∨ (x : ℝ) = 2 ∨ (x : ℝ) = 3 := by
      simpa [S] using x.2
    have hy : (y : ℝ) = 0 ∨ (y : ℝ) = 1 ∨ (y : ℝ) = 2 ∨ (y : ℝ) = 3 := by
      simpa [S] using y.2
    rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
      simp [f, hx, hy] at hd hEq
  have hnot : ¬ C.IsGeometric := fun hC ↦ by
    let p0 : ↥(S : Set ℝ) := ⟨0, by simp [S]⟩
    let p1 : ↥(S : Set ℝ) := ⟨1, by simp [S]⟩
    let p2 : ↥(S : Set ℝ) := ⟨2, by simp [S]⟩
    let p3 : ↥(S : Set ℝ) := ⟨3, by simp [S]⟩
    have hd : Dist.dist p0 p2 = Dist.dist p1 p3 := by
      simp only [p0, p1, p2, p3, Subtype.dist_eq, Real.dist_eq]; norm_num
    have h02 : C p0 = C p2 := by change f p0 = f p2; simp [f, p0, p2]
    have h13 : f p1 = f p3 := (hC p0 p2 p1 p3 hd).mp h02
    simp [f, p1, p3] at h13
  exact ⟨C, hnot, C.isIntegralColoring_integralWeight,
    mt C.isGeometricFractionalColoring_integralWeight_iff.mp hnot⟩

/-- Positive witness for `AddSubgroup.IsNormSaturated` and `AddSubgroup.unitDistColoring` on `ℝ`:
`2ℤ ≤ ℝ` is norm-saturated, avoids norm `1`, and induces a geometric proper coloring of
`unitDistGraph ℝ`. -/
theorem exists_geometric_quotient_unitDistColoring_real :
    ∃ (H : AddSubgroup ℝ) (hunit : ∀ x ∈ H, ‖x‖ ≠ 1),
      H.IsNormSaturated ∧ (H.unitDistColoring hunit).IsGeometric := by
  let H : AddSubgroup ℝ := AddSubgroup.zmultiples (2 : ℝ)
  have hsat : H.IsNormSaturated := fun x y hxy ↦ by
    rcases abs_eq_abs.mp (by simpa [Real.norm_eq_abs] using hxy : |x| = |y|) with rfl | rfl
    · exact Iff.rfl
    · exact ⟨fun hx ↦ by simpa using H.neg_mem hx, fun hy ↦ H.neg_mem hy⟩
  have hunit : ∀ x ∈ H, ‖x‖ ≠ 1 := by
    rintro x ⟨k, rfl⟩ hnorm
    have hk : |(k : ℝ) * 2| = 1 := by simpa [zsmul_eq_mul, Real.norm_eq_abs] using hnorm
    have hk' : (2 : ℤ) * k = 1 ∨ (2 : ℤ) * k = -1 := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hk with h | h
      · left; exact Int.cast_injective (α := ℝ) (by push_cast; linarith)
      · right; exact Int.cast_injective (α := ℝ) (by push_cast; linarith)
    omega
  exact ⟨H, hunit, hsat, (H.isGeometric_unitDistColoring_iff hunit).mpr hsat⟩

/-- Negative witness for `AddSubgroup.IsNormSaturated` on `ℂ`: `2ℤ ≤ ℂ` is not norm-saturated
since `‖(2 : ℂ)‖ = ‖(2 * Complex.I : ℂ)‖`, while `2 ∈ 2ℤ` and `2i ∉ 2ℤ`. -/
theorem exists_not_isNormSaturated_complex :
    ∃ H : AddSubgroup ℂ, ¬ H.IsNormSaturated := by
  refine ⟨AddSubgroup.zmultiples (2 : ℂ), fun hsat ↦ ?_⟩
  obtain ⟨k, hk⟩ := (hsat 2 (2 * Complex.I) (by simp)).mp ⟨1, by simp⟩
  have him : ((k • (2 : ℂ)).im) = (2 * Complex.I : ℂ).im := congrArg Complex.im hk
  simp [zsmul_eq_mul] at him

end Witnesses

end SimpleGraph
