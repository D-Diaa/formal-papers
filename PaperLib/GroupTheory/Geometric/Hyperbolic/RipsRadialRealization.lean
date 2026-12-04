module

public import PaperLib.AlgebraicTopology.Singular.SteenrodHomologyMaps
public import PaperLib.GroupTheory.Geometric.Hyperbolic.RipsScaleInvariance

import Mathlib.Basic.Countable.Defs
import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic.Linarith

/-!
# Radial Geodesic Realization of Regular Complexes in Rips Complexes

This module constructs radial simplicial maps from locally finite regular simplicial complexes over
the Gromov boundary $\partial_\infty(G, d_S)$ of a word-hyperbolic group into its Rips complex
$P_t(G, S)$ ($t > 4\delta + 4$) via admissible height functions along chosen geodesic rays, and
proves height independence and a ray Eilenberg swindle on locally finite cycles under standard
Lean axioms.

## Main definitions

- `PaperLib.Group.boundaryGeodesicRay`: canonical chosen discrete geodesic ray family from $1$ to
  every boundary point of $(G, d_S)$.
- `PaperLib.Group.IsAdmissibleHeight`, `PaperLib.Group.radialSimplicialMap`: admissible height
  functions and proper radial simplicial maps into $P_t(G, S)$ for $t > 4\delta + 4$.

## Main results

- `PaperLib.Group.boundaryGeodesicRay_zero`, `PaperLib.Group.boundaryGeodesicRay_dist`,
  `PaperLib.Group.boundaryGeodesicRay_wordLength`, `PaperLib.Group.isGromovSeq_boundaryGeodesicRay`,
  `PaperLib.Group.mk_boundaryGeodesicRay`, `PaperLib.Group.extGromovProduct_boundaryGeodesicRay_ge`:
  geodesic-ray properties of `PaperLib.Group.boundaryGeodesicRay`.
- `PaperLib.Group.isAdmissibleHeight_def`, `PaperLib.Group.isAdmissibleHeight_iff`,
  `PaperLib.Group.IsAdmissibleHeight.min`, `PaperLib.Group.IsAdmissibleHeight.comp_injective`,
  `PaperLib.Group.IsAdmissibleHeight.sumElim`, `PaperLib.Group.exists_isAdmissibleHeight_le`,
  `PaperLib.Group.exists_isAdmissibleHeight`: closure properties and existence of admissible height
  functions on countable locally finite regular complexes over $\partial_\infty(G, d_S)$.
- `PaperLib.Group.cayleyWordDist_boundaryGeodesicRay_lt`,
  `PaperLib.Group.radialSimplicialMap_apply`,
  `PaperLib.Group.isProperVertexMap_radialSimplicialMap`: distance bounds and properness of
  radial simplicial maps.
- `PaperLib.Group.exists_boundary_eq_radialMap_sub`,
  `PaperLib.Group.exists_boundary_eq_radialMap_of_locallyConst`: height independence on locally
  finite cycles via monotone telescoping prism homotopies, and the ray Eilenberg swindle on locally
  constant boundary maps.

## References

* M. Bestvina and G. Mess, *The boundary of negatively curved groups*, *J. Amer. Math. Soc.* **4**
  (1991), no. 3, 469--481, DOI: 10.2307/2939264.
* M. Bestvina, *Local homology properties of boundaries of groups*, *Michigan Math. J.* **43**
  (1996), no. 1, 123--139, DOI: 10.1307/mmj/1029005393.
* M. Gromov, *Hyperbolic groups*, in *Essays in Group Theory*, Math. Sci. Res. Inst. Publ. 8,
  Springer (1987), 75--263, DOI: 10.1007/978-1-4613-9586-7_3.
-/

public section

open Set Filter Topology
open scoped ENNReal
open _root_.Group _root_.AbstractSimplicialComplex _root_.Metric
open PaperLib.AbstractSimplicialComplex
open PaperLib.Metric (simplicialAdj simplicialAdj_iff simplicialAdj_symm)

namespace PaperLib.Group

universe u v

variable {G : Type u} [Group G] {S : Set G}

/-! ### 1. Canonical Chosen Geodesic Ray Family -/

section BoundaryGeodesicRay

/-- Canonical chosen discrete geodesic ray `ℕ → G` from `1` to a Gromov boundary point `ξ`. -/
noncomputable def boundaryGeodesicRay (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G)
    (ξ : @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)) : ℕ → G :=
  (exists_geodesicRay_gromovBoundary hS hG ξ).choose

/-- Every chosen boundary geodesic ray starts at `1`. -/
@[simp]
theorem boundaryGeodesicRay_zero (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G)
    (ξ : @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)) :
    boundaryGeodesicRay hS hG ξ 0 = 1 :=
  (exists_geodesicRay_gromovBoundary hS hG ξ).choose_spec.1

/-- Every chosen boundary geodesic ray is an isometric embedding of `(ℕ, Nat.dist)`. -/
theorem boundaryGeodesicRay_dist (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G)
    (ξ : @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)) (m n : ℕ) :
    cayleyWordDist S (boundaryGeodesicRay hS hG ξ m) (boundaryGeodesicRay hS hG ξ n) =
      Nat.dist m n :=
  (exists_geodesicRay_gromovBoundary hS hG ξ).choose_spec.2.1 m n

/-- The word length of `boundaryGeodesicRay hS hG ξ m` equals `m`. -/
@[simp]
theorem boundaryGeodesicRay_wordLength (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G)
    (ξ : @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)) (m : ℕ) :
    cayleyWordLength S (boundaryGeodesicRay hS hG ξ m) = m := by
  rw [← cayleyWordDist_one_left, ← boundaryGeodesicRay_zero hS hG ξ,
    boundaryGeodesicRay_dist hS hG ξ 0 m, Nat.dist_zero_left]

/-- Every chosen boundary geodesic ray is a Gromov sequence based at `1`. -/
theorem isGromovSeq_boundaryGeodesicRay (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G)
    (ξ : @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)) :
    @Metric.IsGromovSeq G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (boundaryGeodesicRay hS hG ξ) :=
  (exists_geodesicRay_gromovBoundary hS hG ξ).choose_spec.2.2.choose

/-- Every chosen boundary geodesic ray represents `ξ` in the Gromov boundary. -/
@[simp]
theorem mk_boundaryGeodesicRay (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G)
    (ξ : @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)) :
    @Metric.GromovBoundary.mk G hS.wordMetricSpace.toPseudoMetricSpace
      (hG.isGromovHyperbolic hS) (1 : G) (boundaryGeodesicRay hS hG ξ)
      (isGromovSeq_boundaryGeodesicRay hS hG ξ) = ξ :=
  (exists_geodesicRay_gromovBoundary hS hG ξ).choose_spec.2.2.choose_spec

/-- Along a chosen boundary geodesic ray, `(γ(m) | ξ)_1 ≥ m`. -/
theorem extGromovProduct_boundaryGeodesicRay_ge (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G)
    (ξ : @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)) (m : ℕ) :
    let _ := hS.wordMetricSpace
    let _ := hG.isGromovHyperbolic hS
    ENNReal.ofReal (m : ℝ) ≤
      Metric.extGromovProduct (1 : G) (.inl 1 (boundaryGeodesicRay hS hG ξ m)) (.inr 1 ξ) := by
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  have h := extGromovProduct_geodesicRay_ge hS hG (boundaryGeodesicRay_zero hS hG ξ)
    (boundaryGeodesicRay_dist hS hG ξ) (isGromovSeq_boundaryGeodesicRay hS hG ξ) m
  dsimp only at h ⊢
  rwa [mk_boundaryGeodesicRay hS hG ξ] at h

end BoundaryGeodesicRay

/-! ### 2. Admissible Height Functions -/

section AdmissibleHeight

/-- A height function `h : V → ℕ` on a complex `K` mapped into `∂_∞(G, d_S)` is `δ`-admissible if
it is proper, `1`-Lipschitz along simplicial edges, and stays strictly below `(f u | f v)_1 - 2δ`
on adjacent vertices with distinct boundary images whenever `min (h u) (h v) ≥ 1`. -/
@[expose]
def IsAdmissibleHeight (hS : IsFiniteSymmGenSet S) (hG : TauCeti.IsWordHyperbolicGroup G)
    (δ : ℝ) {V : Type u} (K : AbstractSimplicialComplex V)
    (f : V → @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)) (h : V → ℕ) : Prop :=
  (∀ N : ℕ, {v : V | h v ≤ N}.Finite) ∧
  (∀ u v : V, simplicialAdj K u v → Int.natAbs ((h u : ℤ) - (h v : ℤ)) ≤ 1) ∧
  (∀ u v : V, simplicialAdj K u v → f u ≠ f v → 1 ≤ min (h u) (h v) →
    ENNReal.ofReal ((min (h u) (h v) : ℕ) : ℝ) + ENNReal.ofReal (2 * δ) <
      @Metric.boundaryGromovProduct G hS.wordMetricSpace.toPseudoMetricSpace
        (hG.isGromovHyperbolic hS) (1 : G) (f u) (f v))

/-- Definitional equation for `IsAdmissibleHeight`. -/
theorem isAdmissibleHeight_def (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G) (δ : ℝ) {V : Type u}
    (K : AbstractSimplicialComplex V)
    (f : V → @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)) (h : V → ℕ) :
    IsAdmissibleHeight hS hG δ K f h =
      ((∀ N : ℕ, {v : V | h v ≤ N}.Finite) ∧
      (∀ u v : V, simplicialAdj K u v → Int.natAbs ((h u : ℤ) - (h v : ℤ)) ≤ 1) ∧
      (∀ u v : V, simplicialAdj K u v → f u ≠ f v → 1 ≤ min (h u) (h v) →
        ENNReal.ofReal ((min (h u) (h v) : ℕ) : ℝ) + ENNReal.ofReal (2 * δ) <
          @Metric.boundaryGromovProduct G hS.wordMetricSpace.toPseudoMetricSpace
            (hG.isGromovHyperbolic hS) (1 : G) (f u) (f v))) :=
  rfl

/-- Characterization of `IsAdmissibleHeight`. -/
theorem isAdmissibleHeight_iff (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G) (δ : ℝ) {V : Type u}
    {K : AbstractSimplicialComplex V}
    {f : V → @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)} {h : V → ℕ} :
    IsAdmissibleHeight hS hG δ K f h ↔
      (∀ N : ℕ, {v : V | h v ≤ N}.Finite) ∧
      (∀ u v : V, simplicialAdj K u v → Int.natAbs ((h u : ℤ) - (h v : ℤ)) ≤ 1) ∧
      (∀ u v : V, simplicialAdj K u v → f u ≠ f v → 1 ≤ min (h u) (h v) →
        ENNReal.ofReal ((min (h u) (h v) : ℕ) : ℝ) + ENNReal.ofReal (2 * δ) <
          @Metric.boundaryGromovProduct G hS.wordMetricSpace.toPseudoMetricSpace
            (hG.isGromovHyperbolic hS) (1 : G) (f u) (f v)) :=
  Iff.rfl

/-- Pointwise minimum of two admissible height functions is admissible. -/
theorem IsAdmissibleHeight.min {hS : IsFiniteSymmGenSet S}
    {hG : TauCeti.IsWordHyperbolicGroup G} {δ : ℝ} {V : Type u}
    {K : AbstractSimplicialComplex V}
    {f : V → @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)} {h₁ h₂ : V → ℕ}
    (hh₁ : IsAdmissibleHeight hS hG δ K f h₁) (hh₂ : IsAdmissibleHeight hS hG δ K f h₂) :
    IsAdmissibleHeight hS hG δ K f (fun v ↦ Min.min (h₁ v) (h₂ v)) := by
  refine ⟨fun N ↦ ?_, fun u v hadj ↦ ?_, fun u v hadj hne hpos ↦ ?_⟩
  · refine ((hh₁.1 N).union (hh₂.1 N)).subset fun v hv ↦ ?_
    change Min.min (h₁ v) (h₂ v) ≤ N at hv
    exact min_le_iff.mp hv
  · have h1 := hh₁.2.1 u v hadj
    have h2 := hh₂.2.1 u v hadj
    dsimp only; omega
  · have hle : Min.min (Min.min (h₁ u) (h₂ u)) (Min.min (h₁ v) (h₂ v)) ≤
        Min.min (h₁ u) (h₁ v) :=
      le_min ((min_le_left _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_left _ _))
    have hpos1 : 1 ≤ Min.min (h₁ u) (h₁ v) := hpos.trans hle
    exact lt_of_le_of_lt
      (add_le_add_left (ENNReal.ofReal_le_ofReal (by exact_mod_cast hle)) _)
      (hh₁.2.2 u v hadj hne hpos1)

/-- Pulling an admissible height back along an injective simplicial embedding preserves
admissibility. -/
theorem IsAdmissibleHeight.comp_injective {hS : IsFiniteSymmGenSet S}
    {hG : TauCeti.IsWordHyperbolicGroup G} {δ : ℝ} {V₁ V₂ : Type u}
    {K₁ : AbstractSimplicialComplex V₁} {K₂ : AbstractSimplicialComplex V₂}
    {f₁ : V₁ → @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)}
    {f₂ : V₂ → @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)}
    {ι : V₁ → V₂} (hι : Function.Injective ι)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨ι, hι⟩ s ∈ K₂.faces) (hf : f₂ ∘ ι = f₁)
    {h₂ : V₂ → ℕ} (hh₂ : IsAdmissibleHeight hS hG δ K₂ f₂ h₂) :
    IsAdmissibleHeight hS hG δ K₁ f₁ (h₂ ∘ ι) := by
  have hadj_map : ∀ u v : V₁, simplicialAdj K₁ u v → simplicialAdj K₂ (ι u) (ι v) :=
    fun u v hadj ↦ by
      rw [simplicialAdj_iff] at hadj ⊢
      obtain ⟨s, hs, hu, hv⟩ := hadj
      exact ⟨Finset.map ⟨ι, hι⟩ s, hMap s hs, Finset.mem_map_of_mem _ hu,
        Finset.mem_map_of_mem _ hv⟩
  refine ⟨fun N ↦ (hh₂.1 N).preimage hι.injOn,
    fun u v hadj ↦ hh₂.2.1 (ι u) (ι v) (hadj_map u v hadj),
    fun u v hadj hne hpos ↦ ?_⟩
  have hfu : f₂ (ι u) = f₁ u := congrFun hf u
  have hfv : f₂ (ι v) = f₁ v := congrFun hf v
  rw [← hfu, ← hfv] at hne ⊢
  exact hh₂.2.2 (ι u) (ι v) (hadj_map u v hadj) hne hpos

/-- The disjoint-union elimination `Sum.elim h₁ h₂` of two admissible heights is admissible on
`disjointUnionComplex K₁ K₂`. -/
theorem IsAdmissibleHeight.sumElim {hS : IsFiniteSymmGenSet S}
    {hG : TauCeti.IsWordHyperbolicGroup G} {δ : ℝ} {V₁ V₂ : Type u}
    {K₁ : AbstractSimplicialComplex V₁} {K₂ : AbstractSimplicialComplex V₂}
    {f₁ : V₁ → @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)}
    {f₂ : V₂ → @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)}
    {h₁ : V₁ → ℕ} {h₂ : V₂ → ℕ}
    (hh₁ : IsAdmissibleHeight hS hG δ K₁ f₁ h₁) (hh₂ : IsAdmissibleHeight hS hG δ K₂ f₂ h₂) :
    IsAdmissibleHeight hS hG δ (Metric.disjointUnionComplex K₁ K₂) (Sum.elim f₁ f₂)
      (Sum.elim h₁ h₂) := by
  have hadj_sum : ∀ x y : V₁ ⊕ V₂, simplicialAdj (Metric.disjointUnionComplex K₁ K₂) x y →
      (∃ u v, x = Sum.inl u ∧ y = Sum.inl v ∧ simplicialAdj K₁ u v) ∨
      (∃ u v, x = Sum.inr u ∧ y = Sum.inr v ∧ simplicialAdj K₂ u v) := by
    intro x y hadj
    rw [simplicialAdj_iff] at hadj
    obtain ⟨s, (⟨s₁, hs₁, rfl⟩ | ⟨s₂, hs₂, rfl⟩), hx, hy⟩ := hadj
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
      exact Or.inl ⟨u, v, rfl, rfl, simplicialAdj_iff.mpr ⟨s₁, hs₁, hu, hv⟩⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
      exact Or.inr ⟨u, v, rfl, rfl, simplicialAdj_iff.mpr ⟨s₂, hs₂, hu, hv⟩⟩
  refine ⟨fun N ↦ ?_, fun x y hadj ↦ ?_, fun x y hadj hne hpos ↦ ?_⟩
  · refine (((hh₁.1 N).image Sum.inl).union ((hh₂.1 N).image Sum.inr)).subset fun x hx ↦ ?_
    cases x with
    | inl u => exact Or.inl ⟨u, hx, rfl⟩
    | inr v => exact Or.inr ⟨v, hx, rfl⟩
  · rcases hadj_sum x y hadj with ⟨u, v, rfl, rfl, h1⟩ | ⟨u, v, rfl, rfl, h2⟩
    · exact hh₁.2.1 u v h1
    · exact hh₂.2.1 u v h2
  · rcases hadj_sum x y hadj with ⟨u, v, rfl, rfl, h1⟩ | ⟨u, v, rfl, rfl, h2⟩
    · exact hh₁.2.2 u v h1 hne hpos
    · exact hh₂.2.2 u v h2 hne hpos

end AdmissibleHeight

/-! ### 3. Existence of Admissible Height Functions -/

section ExistenceOfHeight

private inductive SimplicialDistLe {V : Type u} (K : AbstractSimplicialComplex V) :
    ℕ → V → V → Prop
  | zero (v : V) : SimplicialDistLe K 0 v v
  | succ {d : ℕ} {v v' w : V} : simplicialAdj K v v' →
      SimplicialDistLe K d v' w → SimplicialDistLe K (d + 1) v w

private theorem finite_simplicialDistLe {V : Type u} {K : AbstractSimplicialComplex V}
    (hK : K.IsLocallyFinite) :
    ∀ (d : ℕ) (w : V), {v : V | SimplicialDistLe K d v w}.Finite := by
  classical
  intro d
  induction d with
  | zero =>
    intro w
    refine (Set.finite_singleton w).subset fun v hv ↦ ?_
    cases hv; rfl
  | succ d ih =>
    intro w
    let nbrs : V → Set V := fun v' ↦ ⋃ s ∈ (hK v').toFinset, (s : Set V)
    have hnbrs_fin : ∀ v' : V, (nbrs v').Finite := fun v' ↦
      (hK v').toFinset.finite_toSet.biUnion fun s _ ↦ s.finite_toSet
    refine ((ih w).biUnion fun v' _ ↦ hnbrs_fin v').subset fun v hv ↦ ?_
    cases hv with
    | succ hadj hdist =>
      obtain ⟨s, hs, hv_s, hv'_s⟩ := simplicialAdj_iff.mp hadj
      exact Set.mem_biUnion hdist
        (Set.mem_biUnion ((hK _).mem_toFinset.mpr ⟨hs, hv'_s⟩) hv_s)

private theorem finset_fold_min_le_init {α : Type*} (s : Finset α) (init : ℕ) (g : α → ℕ) :
    s.fold min init g ≤ init := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.fold_insert ha]
    exact (min_le_right _ _).trans ih

private theorem finset_fold_min_le_mem {α : Type*} (s : Finset α) (init : ℕ) (g : α → ℕ)
    {a : α} (ha : a ∈ s) :
    s.fold min init g ≤ g a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd ha (Finset.notMem_empty a)
  | insert b t hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | hat
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hat)

private theorem finset_fold_min_le_iff {α : Type*} (s : Finset α) (init : ℕ) (g : α → ℕ)
    (N : ℕ) (h : s.fold min init g ≤ N) :
    init ≤ N ∨ ∃ a ∈ s, g a ≤ N := by
  classical
  induction s using Finset.induction_on with
  | empty => left; simpa using h
  | insert b t hb ih =>
    rw [Finset.fold_insert hb] at h
    rcases min_le_iff.mp h with h1 | h2
    · exact Or.inr ⟨b, Finset.mem_insert_self b t, h1⟩
    · rcases ih h2 with hinit | ⟨a, hat, haN⟩
      · exact Or.inl hinit
      · exact Or.inr ⟨a, Finset.mem_insert_of_mem hat, haN⟩

/-- Every locally finite regular complex over `∂_∞(G, d_S)` admits a `δ`-admissible height function
bounded above by any given proper function `upper : V → ℕ`. -/
theorem exists_isAdmissibleHeight_le (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G) {δ : ℝ}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    {a : ℝ} (ha : 0 < a) (haδ : 2 * a * δ ≤ Real.log 2)
    {V : Type u} {K : AbstractSimplicialComplex V} (hK : K.IsLocallyFinite)
    {f : V → @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)}
    (hf : @AbstractSimplicialComplex.IsRegularVertexMap V _
      (@Metric.metricSpaceOfVisualDist G hS.wordMetricSpace.toPseudoMetricSpace
        (hG.isGromovHyperbolic hS) δ hδ (1 : G) a ha haδ).toPseudoMetricSpace K f)
    (upper : V → ℕ) (hupper : ∀ N : ℕ, {v : V | upper v ≤ N}.Finite) :
    ∃ h : V → ℕ, IsAdmissibleHeight hS hG δ K f h ∧ ∀ v, h v ≤ upper v := by
  classical
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  let mVis := Metric.metricSpaceOfVisualDist hδ (1 : G) ha haδ
  have hδ0 : 0 ≤ δ := (Metric.isGromovHyperbolicWith_iff.mp hδ).1
  let edgeCeiling : V → V → ℕ := fun u v ↦
    ⌊max (0 : ℝ) ((Metric.boundaryGromovProduct (1 : G) (f u) (f v)).toReal - 2 * δ - 1)⌋₊
  have hceil_lt : ∀ u v : V, f u ≠ f v → ∀ m : ℕ, 1 ≤ m → m ≤ edgeCeiling u v →
      ENNReal.ofReal (m : ℝ) + ENNReal.ofReal (2 * δ) <
        Metric.boundaryGromovProduct (1 : G) (f u) (f v) := by
    intro u v hne m hm1 hmle
    have hne_top : Metric.boundaryGromovProduct (1 : G) (f u) (f v) ≠ ⊤ := fun htop ↦
      hne ((Metric.boundaryGromovProduct_eq_top_iff (1 : G) (f u) (f v)).mp htop)
    have hreal_le : (m : ℝ) ≤
        max (0 : ℝ) ((Metric.boundaryGromovProduct (1 : G) (f u) (f v)).toReal - 2 * δ - 1) :=
      (by exact_mod_cast hmle : (m : ℝ) ≤ (edgeCeiling u v : ℝ)).trans
        (Nat.floor_le (le_max_left _ _))
    have hpos_m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hsub_pos : 0 < (Metric.boundaryGromovProduct (1 : G) (f u) (f v)).toReal - 2 * δ - 1 := by
      by_contra hle; push Not at hle
      rw [max_eq_left hle] at hreal_le; linarith
    rw [max_eq_right hsub_pos.le] at hreal_le
    rw [← ENNReal.ofReal_add (Nat.cast_nonneg m) (by linarith : 0 ≤ 2 * δ),
      ← ENNReal.ofReal_toReal hne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  let nbrs : V → Finset V := fun v ↦ (hK v).toFinset.biUnion id
  have hmem_nbrs : ∀ v u : V, u ∈ nbrs v ↔ simplicialAdj K v u := fun v u ↦ by
    simp only [nbrs, Finset.mem_biUnion, Set.Finite.mem_toFinset, id_eq, simplicialAdj_iff]
    exact ⟨fun ⟨s, ⟨hs, hv⟩, hu⟩ ↦ ⟨s, hs, hv, hu⟩, fun ⟨s, hs, hv, hu⟩ ↦ ⟨s, ⟨hs, hv⟩, hu⟩⟩
  let B : V → ℕ := fun v ↦
    (nbrs v).fold min (upper v) (fun u ↦ if f v ≠ f u then edgeCeiling v u else upper v)
  have hB_upper : ∀ v, B v ≤ upper v := fun v ↦ finset_fold_min_le_init (nbrs v) (upper v) _
  have hB_edge : ∀ v u, simplicialAdj K v u → f v ≠ f u → B v ≤ edgeCeiling v u :=
    fun v u hadj hne ↦ by
      have h := finset_fold_min_le_mem (nbrs v) (upper v)
        (fun u ↦ if f v ≠ f u then edgeCeiling v u else upper v) ((hmem_nbrs v u).mpr hadj)
      simpa only [ite_eq_left hne] using h
  have hB_fin : ∀ N : ℕ, {v : V | B v ≤ N}.Finite := by
    intro N
    let ε : ℝ := (1 / 4 : ℝ) * Real.exp (-a * ((N : ℝ) + 2 * δ + 2))
    have hε : 0 < ε := by positivity
    have hbad_fin : {s ∈ K.faces |
        ¬ ∀ x ∈ s, ∀ y ∈ s, @dist _ mVis.toDist (f x) (f y) < ε}.Finite :=
      (@AbstractSimplicialComplex.isRegularVertexMap_iff V _
        mVis.toPseudoMetricSpace K f).mp hf ε hε
    have hbad_verts : (⋃ s ∈ hbad_fin.toFinset, (s : Set V)).Finite :=
      hbad_fin.toFinset.finite_toSet.biUnion fun s _ ↦ s.finite_toSet
    refine ((hupper N).union hbad_verts).subset fun v hv ↦ ?_
    rcases finset_fold_min_le_iff (nbrs v) (upper v) _ N hv with hup | ⟨u, hu_nbr, hu_le⟩
    · exact Or.inl hup
    · by_cases hne : f v ≠ f u
      · right
        rw [ite_eq_left hne] at hu_le
        obtain ⟨s, hs, hv_s, hu_s⟩ := simplicialAdj_iff.mp ((hmem_nbrs v u).mp hu_nbr)
        have hne_top : Metric.boundaryGromovProduct (1 : G) (f v) (f u) ≠ ⊤ := fun htop ↦
          hne ((Metric.boundaryGromovProduct_eq_top_iff (1 : G) (f v) (f u)).mp htop)
        have hlt_floor :
            max (0 : ℝ) ((Metric.boundaryGromovProduct (1 : G) (f v) (f u)).toReal - 2 * δ - 1) <
              (N : ℝ) + 1 := by
          have h1 : max (0 : ℝ)
              ((Metric.boundaryGromovProduct (1 : G) (f v) (f u)).toReal - 2 * δ - 1) <
              (edgeCeiling v u : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : (edgeCeiling v u : ℝ) ≤ (N : ℝ) := by exact_mod_cast hu_le
          linarith
        have hbgp_lt : (Metric.boundaryGromovProduct (1 : G) (f v) (f u)).toReal <
            (N : ℝ) + 2 * δ + 2 := by
          linarith [le_max_right (0 : ℝ)
            ((Metric.boundaryGromovProduct (1 : G) (f v) (f u)).toReal - 2 * δ - 1)]
        have hdist_ge : ε ≤ @dist _ mVis.toDist (f v) (f u) := by
          rw [Metric.dist_metricSpaceOfVisualDist]
          have hvis := (Metric.isVisualMetricWith_visualDist hδ (1 : G) ha haδ).lower_le (f v) (f u)
          rw [Metric.visualPremetric_def,
            Metric.expNegMulENNReal_eq_exp_of_ne_top a hne_top] at hvis
          have hexp : Real.exp (-a * ((N : ℝ) + 2 * δ + 2)) ≤
              Real.exp (-a * (Metric.boundaryGromovProduct (1 : G) (f v) (f u)).toReal) :=
            Real.exp_le_exp.mpr (by nlinarith)
          dsimp only [ε]
          linarith
        have hs_bad : s ∈ hbad_fin.toFinset :=
          hbad_fin.mem_toFinset.mpr ⟨hs, fun hall ↦ not_lt_of_ge hdist_ge (hall v hv_s u hu_s)⟩
        exact Set.mem_biUnion hs_bad hv_s
      · rw [ite_eq_right hne] at hu_le
        exact Or.inl hu_le
  let cand : V → Set ℕ := fun v ↦
    {k : ℕ | ∃ (w : V) (d : ℕ), SimplicialDistLe K d v w ∧ k = B w + d}
  have hcand_ne : ∀ v, (cand v).Nonempty := fun v ↦ ⟨B v + 0, v, 0, SimplicialDistLe.zero v, rfl⟩
  let h : V → ℕ := fun v ↦ sInf (cand v)
  have hh_le_B : ∀ v, h v ≤ B v := fun v ↦ by
    have hmem : B v + 0 ∈ cand v := ⟨v, 0, SimplicialDistLe.zero v, rfl⟩
    have := Nat.sInf_le hmem
    simpa only [add_zero] using this
  refine ⟨h, ⟨fun N ↦ ?_, fun u v hadj ↦ ?_, fun u v hadj hne hpos ↦ ?_⟩,
    fun v ↦ (hh_le_B v).trans (hB_upper v)⟩
  · -- Properness of `h`
    have hfin_union :
        (⋃ w ∈ (hB_fin N).toFinset, ⋃ d ∈ Finset.range (N + 1),
          {v : V | SimplicialDistLe K d v w}).Finite :=
      (hB_fin N).toFinset.finite_toSet.biUnion fun w _ ↦
        (Finset.range (N + 1)).finite_toSet.biUnion fun d _ ↦ finite_simplicialDistLe hK d w
    refine hfin_union.subset fun v hv ↦ ?_
    change h v ≤ N at hv
    obtain ⟨w, d, hdist, heq⟩ := Nat.sInf_mem (hcand_ne v)
    change h v = B w + d at heq
    have hBw : B w ≤ N := by omega
    have hdN : d < N + 1 := by omega
    exact Set.mem_biUnion ((hB_fin N).mem_toFinset.mpr hBw)
      (Set.mem_biUnion (Finset.mem_range.mpr hdN) hdist)
  · -- 1-Lipschitz along simplicial edges
    have hstep : ∀ x y : V, simplicialAdj K x y → h x ≤ h y + 1 := fun x y hxy ↦ by
      obtain ⟨w, d, hdist, heq⟩ := Nat.sInf_mem (hcand_ne y)
      change h y = B w + d at heq
      have hmem : B w + (d + 1) ∈ cand x := ⟨w, d + 1, SimplicialDistLe.succ hxy hdist, rfl⟩
      have hle := Nat.sInf_le hmem
      change h x ≤ B w + (d + 1) at hle
      omega
    have h1 := hstep u v hadj
    have h2 := hstep v u (simplicialAdj_symm hadj)
    omega
  · -- Gromov-product ceiling
    have hle : min (h u) (h v) ≤ edgeCeiling u v :=
      (min_le_left (h u) (h v)).trans ((hh_le_B u).trans (hB_edge u v hadj hne))
    exact hceil_lt u v hne (min (h u) (h v)) hpos hle

/-- Every countable locally finite regular complex over `∂_∞(G, d_S)` admits a `δ`-admissible
height function. -/
theorem exists_isAdmissibleHeight (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G) {δ : ℝ}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    {a : ℝ} (ha : 0 < a) (haδ : 2 * a * δ ≤ Real.log 2)
    {V : Type u} [Countable V] {K : AbstractSimplicialComplex V} (hK : K.IsLocallyFinite)
    {f : V → @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)}
    (hf : @AbstractSimplicialComplex.IsRegularVertexMap V _
      (@Metric.metricSpaceOfVisualDist G hS.wordMetricSpace.toPseudoMetricSpace
        (hG.isGromovHyperbolic hS) δ hδ (1 : G) a ha haδ).toPseudoMetricSpace K f) :
    ∃ h : V → ℕ, IsAdmissibleHeight hS hG δ K f h := by
  let _ : Encodable V := Encodable.ofCountable V
  have hupper : ∀ N : ℕ, {v : V | Encodable.encode v ≤ N}.Finite := fun N ↦ by
    refine ((Finset.range (N + 1)).finite_toSet.preimage Encodable.encode_injective.injOn).subset
      fun v hv ↦ ?_
    change Encodable.encode v ≤ N at hv
    rw [Set.mem_preimage, Finset.mem_coe, Finset.mem_range]; omega
  obtain ⟨h, hh, _⟩ := exists_isAdmissibleHeight_le hS hG hδ ha haδ hK hf Encodable.encode hupper
  exact ⟨h, hh⟩

end ExistenceOfHeight

/-! ### 4. Radial Simplicial Maps, Height Independence, and Ray Eilenberg Swindle -/

section RadialRealization

/-- Distance bound between two chosen boundary geodesic rays at heights differing by at most `2`
below their boundary Gromov product threshold. -/
theorem cayleyWordDist_boundaryGeodesicRay_lt (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G) {δ t : ℝ}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t)
    {ξ₁ ξ₂ : @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)} {m₁ m₂ : ℕ}
    (hdiff : Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ)) ≤ 2)
    (hbd : ξ₁ ≠ ξ₂ → 1 ≤ min m₁ m₂ →
      ENNReal.ofReal ((min m₁ m₂ : ℕ) : ℝ) + ENNReal.ofReal (2 * δ) <
        @Metric.boundaryGromovProduct G hS.wordMetricSpace.toPseudoMetricSpace
          (hG.isGromovHyperbolic hS) (1 : G) ξ₁ ξ₂) :
    (cayleyWordDist S (boundaryGeodesicRay hS hG ξ₁ m₁) (boundaryGeodesicRay hS hG ξ₂ m₂) : ℝ) <
      t := by
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  have hδ0 : 0 ≤ δ := (Metric.isGromovHyperbolicWith_iff.mp hδ).1
  by_cases hξ : ξ₁ = ξ₂
  · subst hξ
    rw [boundaryGeodesicRay_dist hS hG ξ₁ m₁ m₂]
    have hle : (Nat.dist m₁ m₂ : ℝ) ≤ 2 := by
      have : Nat.dist m₁ m₂ ≤ 2 := by rw [Nat.dist]; omega
      exact_mod_cast this
    linarith
  · by_cases hmin0 : min m₁ m₂ = 0
    · have hsum : m₁ + m₂ ≤ 2 := by omega
      have htri : dist (boundaryGeodesicRay hS hG ξ₁ m₁) (boundaryGeodesicRay hS hG ξ₂ m₂) ≤
          dist (boundaryGeodesicRay hS hG ξ₁ m₁) 1 + dist 1 (boundaryGeodesicRay hS hG ξ₂ m₂) :=
        dist_triangle _ 1 _
      rw [hS.wordMetricSpace_dist, hS.wordMetricSpace_dist, hS.wordMetricSpace_dist,
        hS.cayleyWordDist_comm _ 1, cayleyWordDist_one_left, cayleyWordDist_one_left,
        boundaryGeodesicRay_wordLength, boundaryGeodesicRay_wordLength] at htri
      have hcast : (m₁ : ℝ) + (m₂ : ℝ) ≤ 2 := by exact_mod_cast hsum
      linarith
    · have hpos : 1 ≤ min m₁ m₂ := Nat.one_le_iff_ne_zero.mpr hmin0
      have hbound : ENNReal.ofReal ((min m₁ m₂ : ℕ) : ℝ) + ENNReal.ofReal (2 * δ) <
          @Metric.boundaryGromovProduct G hS.wordMetricSpace.toPseudoMetricSpace
            (hG.isGromovHyperbolic hS) (1 : G)
            (@Metric.GromovBoundary.mk G hS.wordMetricSpace.toPseudoMetricSpace
              (hG.isGromovHyperbolic hS) (1 : G) (boundaryGeodesicRay hS hG ξ₁)
              (isGromovSeq_boundaryGeodesicRay hS hG ξ₁))
            (@Metric.GromovBoundary.mk G hS.wordMetricSpace.toPseudoMetricSpace
              (hG.isGromovHyperbolic hS) (1 : G) (boundaryGeodesicRay hS hG ξ₂)
              (isGromovSeq_boundaryGeodesicRay hS hG ξ₂)) := by
        rw [mk_boundaryGeodesicRay, mk_boundaryGeodesicRay]
        exact hbd hξ hpos
      have hle := cayleyWordDist_geodesicRays_le hS hG hδ
        (boundaryGeodesicRay_zero hS hG ξ₁) (boundaryGeodesicRay_dist hS hG ξ₁)
        (isGromovSeq_boundaryGeodesicRay hS hG ξ₁)
        (boundaryGeodesicRay_zero hS hG ξ₂) (boundaryGeodesicRay_dist hS hG ξ₂)
        (isGromovSeq_boundaryGeodesicRay hS hG ξ₂) hbound
      have habs : |(m₁ : ℝ) - (m₂ : ℝ)| ≤ 2 := by
        have h1 : (m₁ : ℝ) - (m₂ : ℝ) ≤ 2 := by
          have : (m₁ : ℤ) - (m₂ : ℤ) ≤ 2 := by omega
          exact_mod_cast this
        have h2 : -2 ≤ (m₁ : ℝ) - (m₂ : ℝ) := by
          have : (-2 : ℤ) ≤ (m₁ : ℤ) - (m₂ : ℤ) := by omega
          exact_mod_cast this
        exact abs_le.mpr ⟨h2, h1⟩
      linarith

/-- Radial simplicial map `K → P_t(G, S)` sending each vertex `v` to
`boundaryGeodesicRay (f v) (h v)`. -/
@[expose]
noncomputable def radialSimplicialMap [DecidableEq G] (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G) {δ t : ℝ}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) {V : Type u} {K : AbstractSimplicialComplex V}
    {f : V → @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)}
    {h : V → ℕ} (hh : IsAdmissibleHeight hS hG δ K f h) :
    PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex
      (ripsComplex hS t
        (pos_of_hyperbolic_scale hS hδ ht_scale)).toPreAbstractSimplicialComplex where
  toFun v := boundaryGeodesicRay hS hG (f v) (h v)
  map_face' s hs := by
    change s.image _ ∈ ripsComplex hS t (pos_of_hyperbolic_scale hS hδ ht_scale)
    rw [mem_ripsComplex_iff]
    refine ⟨(K.isRelLowerSet_faces hs).1.image _, fun x hx y hy ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have hadj : simplicialAdj K u v := simplicialAdj_iff.mpr ⟨s, hs, hu, hv⟩
    exact cayleyWordDist_boundaryGeodesicRay_lt hS hG hδ ht_scale
      ((hh.2.1 u v hadj).trans (by decide)) (hh.2.2 u v hadj)

/-- Evaluation formula for `radialSimplicialMap`. -/
@[simp]
theorem radialSimplicialMap_apply [DecidableEq G] (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G) {δ t : ℝ}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) {V : Type u} {K : AbstractSimplicialComplex V}
    {f : V → @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)}
    {h : V → ℕ} (hh : IsAdmissibleHeight hS hG δ K f h) (v : V) :
    radialSimplicialMap hS hG hδ ht_scale hh v = boundaryGeodesicRay hS hG (f v) (h v) :=
  rfl

/-- Every `radialSimplicialMap` is a proper vertex map. -/
theorem isProperVertexMap_radialSimplicialMap [DecidableEq G] (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G) {δ t : ℝ}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) {V : Type u} {K : AbstractSimplicialComplex V}
    {f : V → @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)}
    {h : V → ℕ} (hh : IsAdmissibleHeight hS hG δ K f h) :
    IsProperVertexMap (radialSimplicialMap hS hG hδ ht_scale hh) := by
  intro g
  refine (hh.1 (cayleyWordLength S g)).subset fun v hv ↦ ?_
  have heq : boundaryGeodesicRay hS hG (f v) (h v) = g := hv
  have hlen := congrArg (cayleyWordLength S) heq
  rw [boundaryGeodesicRay_wordLength] at hlen
  exact hlen.le

private theorem map_single_apply_eq_zero_of_not_mem {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    {R : Type v} [Ring R] {p : ℕ}
    (φ : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {s : K.RealizationCell p} {d : L.RealizationCell p}
    {v : ι} (hv : v ∈ s.1.1) (hnot : φ v ∉ d.1.1) :
    TauCeti.OrderedSimplicialChain.map R φ p (Finsupp.single s 1) d = 0 := by
  by_contra hne
  rw [TauCeti.OrderedSimplicialChain.map_single, one_smul] at hne
  have hinj : Function.Injective (⇑φ ∘ ⇑s.vertexEmbedding) := by
    by_contra h
    rw [TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective h] at hne
    exact hne rfl
  have hmem : Finset.univ.image (⇑φ ∘ ⇑s.vertexEmbedding) ∈ L := by
    by_contra h
    rw [TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_image_notMem h] at hne
    exact hne rfl
  obtain ⟨c, σ, hσ⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj hmem
  rw [hσ, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Finsupp.smul_apply,
    Finsupp.single_apply] at hne
  have hcd : c = d := by
    by_contra h
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, smul_zero] at hne
    exact hne rfl
  subst hcd
  have hv' : v ∈ Finset.univ.image s.vertexEmbedding := by
    rwa [RealizationCell.image_vertexEmbedding]
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv'
  apply hnot
  have hmem_img : φ (s.vertexEmbedding k) ∈ Finset.univ.image (⇑φ ∘ ⇑s.vertexEmbedding) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ k)
  rw [hσ, Finset.image_comp, Finset.image_univ_of_surjective σ.surjective,
    RealizationCell.image_vertexEmbedding] at hmem_img
  exact hmem_img

private theorem finite_cells_subset_finite {V : Type u} {K : AbstractSimplicialComplex V} {p : ℕ}
    {A : Set V} (hA : A.Finite) :
    {s : K.RealizationCell p | (s.1.1 : Set V) ⊆ A}.Finite := by
  classical
  have hinj : Function.Injective (fun s : K.RealizationCell p ↦ s.1.1) :=
    fun _ _ h ↦ RealizationCell.ext h
  refine (hA.toFinset.powerset.finite_toSet.preimage hinj.injOn).subset fun s hs ↦ ?_
  rw [Set.mem_preimage, Finset.mem_coe, Finset.mem_powerset]
  intro v hv
  exact hA.mem_toFinset.mpr (hs hv)

private theorem properMap_congr {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    {f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hfg : f = g) (hf : IsProperVertexMap f) (hg : IsProperVertexMap g)
    (R : Type v) [Ring R] (p : ℕ) (c : K.LocallyFiniteChain R p) :
    LocallyFiniteChain.properMap f hf R p c = LocallyFiniteChain.properMap g hg R p c := by
  subst hfg; rfl

private theorem exists_boundary_eq_radialMap_sub_of_le (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G) {δ t : ℝ}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) {V : Type u} [LinearOrder V] [LinearOrder G]
    {K : AbstractSimplicialComplex V} (hK : K.IsLocallyFinite)
    {f : V → @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)}
    {h₁ h₂ : V → ℕ} (hh₁ : IsAdmissibleHeight hS hG δ K f h₁)
    (hh₂ : IsAdmissibleHeight hS hG δ K f h₂) (hle : ∀ v, h₁ v ≤ h₂ v)
    {R : Type v} [Ring R] {m : ℕ} (z : K.LocallyFiniteChain R (m + 1))
    (hz : locallyFiniteBoundary hK R m z = 0) :
    let ht := pos_of_hyperbolic_scale hS hδ ht_scale
    ∃ w : (ripsComplex hS t ht).LocallyFiniteChain R (m + 2),
      locallyFiniteBoundary (isLocallyFinite_ripsComplex hS t ht) R (m + 1) w =
        LocallyFiniteChain.properMap (radialSimplicialMap hS hG hδ ht_scale hh₂)
          (isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale hh₂) R (m + 1) z -
        LocallyFiniteChain.properMap (radialSimplicialMap hS hG hδ ht_scale hh₁)
          (isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale hh₁) R (m + 1) z := by
  let ht := pos_of_hyperbolic_scale hS hδ ht_scale
  let L := ripsComplex hS t ht
  let hStep : ℕ → V → ℕ := fun n v ↦ min (h₂ v) (h₁ v + n)
  have hhStep : ∀ n, IsAdmissibleHeight hS hG δ K f (hStep n) := fun n ↦ by
    refine ⟨fun N ↦ ?_, fun u v hadj ↦ ?_, fun u v hadj hne hpos ↦ ?_⟩
    · refine ((hh₁.1 N).union (hh₂.1 N)).subset fun v hv ↦ ?_
      change min (h₂ v) (h₁ v + n) ≤ N at hv
      rcases min_le_iff.mp hv with h2 | h1
      · exact Or.inr h2
      · exact Or.inl (by change h₁ v ≤ N; omega)
    · have h1 := hh₁.2.1 u v hadj
      have h2 := hh₂.2.1 u v hadj
      dsimp only [hStep]; omega
    · have hle2 : min (hStep n u) (hStep n v) ≤ min (h₂ u) (h₂ v) :=
        le_min ((min_le_left _ _).trans (min_le_left _ _))
          ((min_le_right _ _).trans (min_le_left _ _))
      exact lt_of_le_of_lt
        (add_le_add_left (ENNReal.ofReal_le_ofReal (by exact_mod_cast hle2)) _)
        (hh₂.2.2 u v hadj hne (hpos.trans hle2))
  let φ : ℕ → PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex :=
    fun n ↦ radialSimplicialMap hS hG hδ ht_scale (hhStep n)
  have hφ_prop : ∀ n, IsProperVertexMap (φ n) :=
    fun n ↦ isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale (hhStep n)
  let φ₂ := radialSimplicialMap hS hG hδ ht_scale hh₂
  have hφ₂_prop := isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale hh₂
  have hcontig : ∀ n, PreAbstractSimplicialComplex.AreContiguous (φ n) (φ (n + 1)) := by
    intro n s hs
    change s.image (φ n) ∪ s.image (φ (n + 1)) ∈ ripsComplex hS t ht
    rw [mem_ripsComplex_iff]
    refine ⟨((K.isRelLowerSet_faces hs).1.image _).mono Finset.subset_union_left,
      fun x hx y hy ↦ ?_⟩
    have hpair : ∀ {a b : ℕ} {u v : V}, (a = n ∨ a = n + 1) → (b = n ∨ b = n + 1) →
        u ∈ s → v ∈ s → (cayleyWordDist S (φ a u) (φ b v) : ℝ) < t := by
      intro a b u v ha hb hu hv
      have hadj : simplicialAdj K u v := simplicialAdj_iff.mpr ⟨s, hs, hu, hv⟩
      have h1 := hh₁.2.1 u v hadj
      have h2 := hh₂.2.1 u v hadj
      have hdiff : Int.natAbs ((hStep a u : ℤ) - (hStep b v : ℤ)) ≤ 2 := by
        dsimp only [hStep]; omega
      refine cayleyWordDist_boundaryGeodesicRay_lt hS hG hδ ht_scale hdiff fun hne hpos ↦ ?_
      have hle2 : min (hStep a u) (hStep b v) ≤ min (h₂ u) (h₂ v) :=
        le_min ((min_le_left _ _).trans (min_le_left _ _))
          ((min_le_right _ _).trans (min_le_left _ _))
      exact lt_of_le_of_lt
        (add_le_add_left (ENNReal.ofReal_le_ofReal (by exact_mod_cast hle2)) _)
        (hh₂.2.2 u v hadj hne (hpos.trans hle2))
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact hpair (Or.inl rfl) (Or.inl rfl) hu hv
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact hpair (Or.inl rfl) (Or.inr rfl) hu hv
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact hpair (Or.inr rfl) (Or.inl rfl) hu hv
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact hpair (Or.inr rfl) (Or.inr rfl) hu hv
  have hfin_prism : ∀ e : L.RealizationCell (m + 2),
      {x : ℕ × K.RealizationCell (m + 1) |
        prism R (φ x.1) (φ (x.1 + 1)) (m + 1) (Finsupp.single x.2 1) e ≠ 0}.Finite := by
    intro e
    let M : ℕ := e.1.1.sup (cayleyWordLength S)
    refine ((Finset.range (M + 1)).finite_toSet.prod
      (finite_cells_subset_finite (K := K) (p := m + 1) (hh₁.1 M))).subset fun ⟨n, s⟩ hne ↦ ?_
    obtain ⟨hall, v, hv_s, hv_ne, hv_mem, _⟩ := prism_single_apply_ne_zero_imp (φ n) (φ (n + 1)) hne
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_range]
      have hstep_ne : hStep n v ≠ hStep (n + 1) v := fun heq ↦ hv_ne (by
        change boundaryGeodesicRay hS hG (f v) (hStep n v) =
          boundaryGeodesicRay hS hG (f v) (hStep (n + 1) v)
        rw [heq])
      have hlt : h₁ v + n < h₂ v := by dsimp only [hStep] at hstep_ne; omega
      have hlen_le : cayleyWordLength S (φ n v) ≤ M := Finset.le_sup hv_mem
      rw [radialSimplicialMap_apply, boundaryGeodesicRay_wordLength] at hlen_le
      dsimp only [hStep] at hlen_le; omega
    · intro u hu
      change h₁ u ≤ M
      rcases hall u hu with hmem | hmem
      · have hlen : cayleyWordLength S (φ n u) ≤ M := Finset.le_sup hmem
        rw [radialSimplicialMap_apply, boundaryGeodesicRay_wordLength] at hlen
        have := hle u; dsimp only [hStep] at hlen; omega
      · have hlen : cayleyWordLength S (φ (n + 1) u) ≤ M := Finset.le_sup hmem
        rw [radialSimplicialMap_apply, boundaryGeodesicRay_wordLength] at hlen
        have := hle u; dsimp only [hStep] at hlen; omega
  have hstab : ∀ d : L.RealizationCell (m + 1), ∃ N : ℕ, ∀ n ≥ N,
      ∀ s : K.RealizationCell (m + 1),
        TauCeti.OrderedSimplicialChain.map R (φ n) (m + 1) (Finsupp.single s 1) d =
          TauCeti.OrderedSimplicialChain.map R φ₂ (m + 1) (Finsupp.single s 1) d := by
    intro d
    let M : ℕ := d.1.1.sup (cayleyWordLength S)
    let FM : Finset V := (hh₁.1 M).toFinset
    refine ⟨FM.sup h₂, fun n hn s ↦ ?_⟩
    by_cases hsub : ∀ v ∈ s.1.1, h₁ v ≤ M
    · have hcomp : ⇑(φ n) ∘ ⇑s.vertexEmbedding = ⇑φ₂ ∘ ⇑s.vertexEmbedding := by
        funext i
        have hv : s.vertexEmbedding i ∈ FM :=
          (hh₁.1 M).mem_toFinset.mpr (hsub _ (s.vertexEmbedding_mem i))
        have hle_N : h₂ (s.vertexEmbedding i) ≤ n := (Finset.le_sup hv).trans hn
        change boundaryGeodesicRay hS hG (f (s.vertexEmbedding i))
            (hStep n (s.vertexEmbedding i)) =
          boundaryGeodesicRay hS hG (f (s.vertexEmbedding i)) (h₂ (s.vertexEmbedding i))
        dsimp only [hStep]
        rw [min_eq_left (by omega : h₂ (s.vertexEmbedding i) ≤ h₁ (s.vertexEmbedding i) + n)]
      rw [TauCeti.OrderedSimplicialChain.map_single, TauCeti.OrderedSimplicialChain.map_single,
        hcomp]
    · push Not at hsub
      obtain ⟨v, hv_s, hv_gt⟩ := hsub
      have hnot_n : φ n v ∉ d.1.1 := fun hmem ↦ by
        have hlen : cayleyWordLength S (φ n v) ≤ M := Finset.le_sup hmem
        rw [radialSimplicialMap_apply, boundaryGeodesicRay_wordLength] at hlen
        have := hle v; dsimp only [hStep] at hlen; omega
      have hnot_2 : φ₂ v ∉ d.1.1 := fun hmem ↦ by
        have hlen : cayleyWordLength S (φ₂ v) ≤ M := Finset.le_sup hmem
        rw [radialSimplicialMap_apply, boundaryGeodesicRay_wordLength] at hlen
        have := hle v; omega
      rw [map_single_apply_eq_zero_of_not_mem (φ n) hv_s hnot_n,
        map_single_apply_eq_zero_of_not_mem φ₂ hv_s hnot_2]
  obtain ⟨w, hw⟩ := exists_boundary_eq_properMap_sub_of_telescoping hK
    (isLocallyFinite_ripsComplex hS t ht) φ hφ_prop hcontig φ₂ hφ₂_prop hfin_prism hstab z hz
  have hφ0_eq : φ 0 = radialSimplicialMap hS hG hδ ht_scale hh₁ :=
    DFunLike.ext _ _ fun v ↦ by
      change boundaryGeodesicRay hS hG (f v) (hStep 0 v) =
        boundaryGeodesicRay hS hG (f v) (h₁ v)
      dsimp only [hStep]
      rw [add_zero, min_eq_right (hle v)]
  refine ⟨w, ?_⟩
  rw [hw, properMap_congr hφ0_eq (hφ_prop 0)
    (isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale hh₁) R (m + 1) z]

/-- **Height Independence Theorem**: any two `δ`-admissible height functions on a locally finite
complex `K` over `∂_∞(G, d_S)` induce homologous radial pushforwards of every locally finite
`(m + 1)`-cycle in `P_t(G, S)` ($t > 4\delta + 4$). -/
theorem exists_boundary_eq_radialMap_sub (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G) {δ t : ℝ}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) {V : Type u} [LinearOrder V] [LinearOrder G]
    {K : AbstractSimplicialComplex V} (hK : K.IsLocallyFinite)
    {f : V → @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)}
    {h₁ h₂ : V → ℕ} (hh₁ : IsAdmissibleHeight hS hG δ K f h₁)
    (hh₂ : IsAdmissibleHeight hS hG δ K f h₂)
    {R : Type v} [Ring R] {m : ℕ} (z : K.LocallyFiniteChain R (m + 1))
    (hz : locallyFiniteBoundary hK R m z = 0) :
    let ht := pos_of_hyperbolic_scale hS hδ ht_scale
    ∃ w : (ripsComplex hS t ht).LocallyFiniteChain R (m + 2),
      locallyFiniteBoundary (isLocallyFinite_ripsComplex hS t ht) R (m + 1) w =
        LocallyFiniteChain.properMap (radialSimplicialMap hS hG hδ ht_scale hh₂)
          (isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale hh₂) R (m + 1) z -
        LocallyFiniteChain.properMap (radialSimplicialMap hS hG hδ ht_scale hh₁)
          (isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale hh₁) R (m + 1) z := by
  have hhMin := hh₁.min hh₂
  obtain ⟨w₁, hw₁⟩ := exists_boundary_eq_radialMap_sub_of_le hS hG hδ ht_scale hK hhMin hh₁
    (fun v ↦ min_le_left (h₁ v) (h₂ v)) z hz
  obtain ⟨w₂, hw₂⟩ := exists_boundary_eq_radialMap_sub_of_le hS hG hδ ht_scale hK hhMin hh₂
    (fun v ↦ min_le_right (h₁ v) (h₂ v)) z hz
  refine ⟨w₂ - w₁, ?_⟩
  rw [map_sub, hw₂, hw₁, sub_sub_sub_cancel_right]

/-- **Ray Eilenberg Swindle**: if `f : V → ∂_∞(G, d_S)` is locally constant along simplicial edges
of `K` and `h : V → ℕ` is proper and `1`-Lipschitz, then the radial pushforward of every locally
finite `(m + 1)`-cycle on `K` bounds a locally finite `(m + 2)`-chain in `P_t(G, S)`. -/
theorem exists_boundary_eq_radialMap_of_locallyConst (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G) {δ t : ℝ}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) {V : Type u} [LinearOrder V] [LinearOrder G]
    {K : AbstractSimplicialComplex V} (hK : K.IsLocallyFinite)
    {f : V → @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
      (hG.isGromovHyperbolic hS)}
    (hconst : ∀ u v : V, simplicialAdj K u v → f u = f v)
    {h : V → ℕ} (hh : IsAdmissibleHeight hS hG δ K f h)
    {R : Type v} [Ring R] {m : ℕ} (z : K.LocallyFiniteChain R (m + 1))
    (hz : locallyFiniteBoundary hK R m z = 0) :
    let ht := pos_of_hyperbolic_scale hS hδ ht_scale
    ∃ w : (ripsComplex hS t ht).LocallyFiniteChain R (m + 2),
      locallyFiniteBoundary (isLocallyFinite_ripsComplex hS t ht) R (m + 1) w =
        LocallyFiniteChain.properMap (radialSimplicialMap hS hG hδ ht_scale hh)
          (isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale hh) R (m + 1) z := by
  let ht := pos_of_hyperbolic_scale hS hδ ht_scale
  let L := ripsComplex hS t ht
  let hShift : ℕ → V → ℕ := fun n v ↦ h v + n
  have hhShift : ∀ n, IsAdmissibleHeight hS hG δ K f (hShift n) := fun n ↦
    ⟨fun N ↦ (hh.1 N).subset fun v hv ↦ by
      change h v + n ≤ N at hv; change h v ≤ N; omega,
     fun u v hadj ↦ by have := hh.2.1 u v hadj; dsimp only [hShift]; omega,
     fun u v hadj hne _ ↦ absurd (hconst u v hadj) hne⟩
  let φ : ℕ → PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex :=
    fun n ↦ radialSimplicialMap hS hG hδ ht_scale (hhShift n)
  have hφ_prop : ∀ n, IsProperVertexMap (φ n) :=
    fun n ↦ isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale (hhShift n)
  have hcontig : ∀ n, PreAbstractSimplicialComplex.AreContiguous (φ n) (φ (n + 1)) := by
    intro n s hs
    change s.image (φ n) ∪ s.image (φ (n + 1)) ∈ ripsComplex hS t ht
    rw [mem_ripsComplex_iff]
    refine ⟨((K.isRelLowerSet_faces hs).1.image _).mono Finset.subset_union_left,
      fun x hx y hy ↦ ?_⟩
    have hpair : ∀ {a b : ℕ} {u v : V}, (a = n ∨ a = n + 1) → (b = n ∨ b = n + 1) →
        u ∈ s → v ∈ s → (cayleyWordDist S (φ a u) (φ b v) : ℝ) < t := by
      intro a b u v ha hb hu hv
      have hadj : simplicialAdj K u v := simplicialAdj_iff.mpr ⟨s, hs, hu, hv⟩
      have h1 := hh.2.1 u v hadj
      exact cayleyWordDist_boundaryGeodesicRay_lt hS hG hδ ht_scale
        (by dsimp only [hShift]; omega) (fun hne _ ↦ absurd (hconst u v hadj) hne)
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact hpair (Or.inl rfl) (Or.inl rfl) hu hv
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact hpair (Or.inl rfl) (Or.inr rfl) hu hv
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact hpair (Or.inr rfl) (Or.inl rfl) hu hv
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact hpair (Or.inr rfl) (Or.inr rfl) hu hv
  have hfin_prism : ∀ e : L.RealizationCell (m + 2),
      {x : ℕ × K.RealizationCell (m + 1) |
        prism R (φ x.1) (φ (x.1 + 1)) (m + 1) (Finsupp.single x.2 1) e ≠ 0}.Finite := by
    intro e
    let M : ℕ := e.1.1.sup (cayleyWordLength S)
    refine ((Finset.range (M + 1)).finite_toSet.prod
      (finite_cells_subset_finite (K := K) (p := m + 1) (hh.1 M))).subset fun ⟨n, s⟩ hne ↦ ?_
    obtain ⟨hall, v, _, _, hv_mem, _⟩ := prism_single_apply_ne_zero_imp (φ n) (φ (n + 1)) hne
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_range]
      have hlen : cayleyWordLength S (φ n v) ≤ M := Finset.le_sup hv_mem
      rw [radialSimplicialMap_apply, boundaryGeodesicRay_wordLength] at hlen
      dsimp only [hShift] at hlen; omega
    · intro u hu
      change h u ≤ M
      rcases hall u hu with hmem | hmem
      · have hlen : cayleyWordLength S (φ n u) ≤ M := Finset.le_sup hmem
        rw [radialSimplicialMap_apply, boundaryGeodesicRay_wordLength] at hlen
        dsimp only [hShift] at hlen; omega
      · have hlen : cayleyWordLength S (φ (n + 1) u) ≤ M := Finset.le_sup hmem
        rw [radialSimplicialMap_apply, boundaryGeodesicRay_wordLength] at hlen
        dsimp only [hShift] at hlen; omega
  have hesc : ∀ d : L.RealizationCell (m + 1), ∃ N : ℕ, ∀ n ≥ N,
      ∀ s : K.RealizationCell (m + 1),
        TauCeti.OrderedSimplicialChain.map R (φ n) (m + 1) (Finsupp.single s 1) d = 0 := by
    intro d
    let M : ℕ := d.1.1.sup (cayleyWordLength S)
    refine ⟨M + 1, fun n hn s ↦ ?_⟩
    obtain ⟨v, hv_s⟩ := (K.isRelLowerSet_faces s.1.2).1
    have hnot : φ n v ∉ d.1.1 := fun hmem ↦ by
      have hlen : cayleyWordLength S (φ n v) ≤ M := Finset.le_sup hmem
      rw [radialSimplicialMap_apply, boundaryGeodesicRay_wordLength] at hlen
      dsimp only [hShift] at hlen; omega
    exact map_single_apply_eq_zero_of_not_mem (φ n) hv_s hnot
  obtain ⟨w, hw⟩ := exists_boundary_eq_neg_properMap_of_escaping hK
    (isLocallyFinite_ripsComplex hS t ht) φ hφ_prop hcontig hfin_prism hesc z hz
  refine ⟨-w, ?_⟩
  rw [map_neg, hw, neg_neg]

end RadialRealization

end PaperLib.Group
