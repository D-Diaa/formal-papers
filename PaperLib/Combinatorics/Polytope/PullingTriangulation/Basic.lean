module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Hom.Basic

/-!
# Pulling Triangulations of Ordered Face Posets

Reusable, domain-agnostic theory of pulling triangulations (Lee 1991;
Baumann--Chapoton--Hohlweg--Thomas) for finite coatomic face posets equipped with a partial order
on their vertices in which every nonempty face has a unique minimum vertex.

The pulling simplices of a face $R$ are defined strictly non-circularly by strong recursion on
$|R|$ through maximal proper faces (facets) of $R$ avoiding the minimum vertex $\min(R)$.

## Main declarations

- `PaperLib.OrderedFacePoset`: finite coatomic face poset on a partially ordered vertex type `V`
  with unique face-minimum vertices and closure under nonempty intersections.
- `PaperLib.OrderedFacePoset.facets`, `PaperLib.OrderedFacePoset.minVertex`,
  `PaperLib.OrderedFacePoset.exists_mem_facets_of_ssubset_of_notMem`: facets of a face and
  face-minimum vertices.
- `PaperLib.OrderedFacePoset.IsPullingSimplex`, `PaperLib.OrderedFacePoset.isPullingSimplex_iff`,
  `PaperLib.OrderedFacePoset.subset_of_isPullingSimplex`,
  `PaperLib.OrderedFacePoset.isPullingSimplex_of_subset`,
  `PaperLib.OrderedFacePoset.isPullingSimplex_insert_minVertex`,
  `PaperLib.OrderedFacePoset.isPullingSimplex_erase_minVertex`,
  `PaperLib.OrderedFacePoset.pullingSimplices`,
  `PaperLib.OrderedFacePoset.nonemptyPullingSimplices`: non-circular facet-recursive pulling
  triangulation and its simplicial complex API.
- `PaperLib.OrderedFacePoset.isPullingSimplex_subface_iff`,
  `PaperLib.OrderedFacePoset.isPullingSimplex_iff_exists_ssubset`: restriction of the pulling
  triangulation to any subface and the equivalent arbitrary-proper-face characterization.
- `PaperLib.OrderedFacePoset.smallestFace`, `PaperLib.OrderedFacePoset.smallestFace_mem`,
  `PaperLib.OrderedFacePoset.smallestFace_eq_iff`,
  `PaperLib.OrderedFacePoset.minVertex_smallestFace_mem`: smallest containing face of a nonempty
  vertex subset and membership of its minimum vertex in every nonempty pulling simplex.
- `PaperLib.OrderedFacePoset.isPullingSimplex_image_of_faceIso`,
  `PaperLib.OrderedFacePoset.map`, `PaperLib.OrderedFacePoset.isPullingSimplex_map_iff`:
  transport of pulling simplices under local face order-isomorphisms and global vertex
  order-isomorphisms.
- `PaperLib.OrderedFacePoset.squareFacePoset`,
  `PaperLib.OrderedFacePoset.squareFacePoset_isPullingSimplex_diag`,
  `PaperLib.OrderedFacePoset.squareFacePoset_not_isPullingSimplex_antiDiag`: nontrivial
  2-dimensional unit square witness on `Bool × Bool`.
-/

namespace PaperLib

public section

/-! ### 1. Ordered face posets, facets, and face-minimum vertices -/

/-- A finite coatomic face poset on a partially ordered vertex type `V` in which every face is a
nonempty finite set of vertices with a unique minimum vertex, nonempty intersections of faces are
faces, and every proper subface avoiding a vertex extends to a facet avoiding that vertex. -/
@[ext]
structure OrderedFacePoset (V : Type*) [PartialOrder V] [DecidableEq V] where
  /-- The finite collection of nonempty faces, represented by their vertex sets. -/
  faces : Finset (Finset V)
  /-- The unique greatest face containing all vertices. -/
  top : Finset V
  /-- The top face belongs to `faces`. -/
  top_mem : top ∈ faces
  /-- Every face is contained in `top`. -/
  subset_top : ∀ R ∈ faces, R ⊆ top
  /-- Every face is nonempty. -/
  nonempty_of_mem : ∀ R ∈ faces, R.Nonempty
  /-- Every face contains a least element with respect to the partial order on `V`. -/
  hasMin_of_mem : ∀ R ∈ faces, ∃ v ∈ R, ∀ x ∈ R, v ≤ x
  /-- Any nonempty intersection of two faces is again a face. -/
  inter_mem :
    ∀ R₁ ∈ faces, ∀ R₂ ∈ faces, (R₁ ∩ R₂).Nonempty → R₁ ∩ R₂ ∈ faces
  /-- Coatomicity with vertex avoidance: every proper subface `R' ⊂ R` omitting `v ∈ R` lies in
  a maximal proper subface (facet) `F ⊂ R` still omitting `v`. -/
  coatomic : ∀ R ∈ faces, ∀ R' ∈ faces, R' ⊂ R → ∀ v ∈ R, v ∉ R' →
    ∃ F ∈ faces, F ⊂ R ∧
      (∀ G ∈ faces, F ⊂ G → G ⊆ R → G = R) ∧ R' ⊆ F ∧ v ∉ F

namespace OrderedFacePoset

section Basic

variable {V : Type*} [PartialOrder V] [DecidableEq V]

/-- The finite set of maximal proper subfaces (facets) of `R` in `P`. -/
def facets (P : OrderedFacePoset V) (R : Finset V) : Finset (Finset V) :=
  P.faces.filter fun F ↦ F ⊂ R ∧ ∀ G ∈ P.faces, F ⊂ G → G ⊆ R → G = R

/-- Definitional unfolding of `OrderedFacePoset.facets`. -/
theorem facets_def (P : OrderedFacePoset V) (R : Finset V) :
    P.facets R =
      P.faces.filter fun F ↦ F ⊂ R ∧ ∀ G ∈ P.faces, F ⊂ G → G ⊆ R → G = R := by
  rfl

@[simp]
theorem mem_facets (P : OrderedFacePoset V) {R F : Finset V} :
    F ∈ P.facets R ↔
      F ∈ P.faces ∧ F ⊂ R ∧ ∀ G ∈ P.faces, F ⊂ G → G ⊆ R → G = R := by
  simp [facets]

/-- Every facet of `R` is a face of `P`. -/
theorem mem_faces_of_mem_facets (P : OrderedFacePoset V) {R F : Finset V}
    (hF : F ∈ P.facets R) : F ∈ P.faces :=
  (P.mem_facets.mp hF).1

/-- Every facet of `R` is a strict subset of `R`. -/
theorem ssubset_of_mem_facets (P : OrderedFacePoset V) {R F : Finset V}
    (hF : F ∈ P.facets R) : F ⊂ R :=
  (P.mem_facets.mp hF).2.1

/-- Every facet of `R` is a subset of `R`. -/
theorem subset_of_mem_facets (P : OrderedFacePoset V) {R F : Finset V}
    (hF : F ∈ P.facets R) : F ⊆ R :=
  (P.ssubset_of_mem_facets hF).subset

/-- Every facet of `R` has strictly smaller cardinality than `R`. -/
theorem card_lt_of_mem_facets (P : OrderedFacePoset V) {R F : Finset V}
    (hF : F ∈ P.facets R) : F.card < R.card :=
  Finset.card_lt_card (P.ssubset_of_mem_facets hF)

/-- Every proper subface `R' ⊂ R` avoiding `v ∈ R` is contained in a facet `F ∈ P.facets R`
avoiding `v`. -/
theorem exists_mem_facets_of_ssubset_of_notMem (P : OrderedFacePoset V) {R R' : Finset V}
    (hR : R ∈ P.faces) (hR' : R' ∈ P.faces) (hss : R' ⊂ R) {v : V} (hvR : v ∈ R)
    (hvR' : v ∉ R') :
    ∃ F ∈ P.facets R, R' ⊆ F ∧ v ∉ F := by
  obtain ⟨F, hF, hFss, hFmax, hR'F, hvF⟩ := P.coatomic R hR R' hR' hss v hvR hvR'
  exact ⟨F, P.mem_facets.mpr ⟨hF, hFss, hFmax⟩, hR'F, hvF⟩

/-- The unique minimum vertex of a face `R ∈ P.faces`. -/
noncomputable def minVertex (P : OrderedFacePoset V) {R : Finset V} (hR : R ∈ P.faces) : V :=
  (P.hasMin_of_mem R hR).choose

/-- The minimum vertex of a face `R` belongs to `R`. -/
theorem minVertex_mem (P : OrderedFacePoset V) {R : Finset V} (hR : R ∈ P.faces) :
    P.minVertex hR ∈ R :=
  (P.hasMin_of_mem R hR).choose_spec.1

/-- The minimum vertex of a face `R` lies below every vertex of `R`. -/
theorem minVertex_le (P : OrderedFacePoset V) {R : Finset V} (hR : R ∈ P.faces) {x : V}
    (hx : x ∈ R) : P.minVertex hR ≤ x :=
  (P.hasMin_of_mem R hR).choose_spec.2 x hx

/-- Uniqueness of the minimum vertex of a face `R`. -/
theorem eq_minVertex_of_le (P : OrderedFacePoset V) {R : Finset V} (hR : R ∈ P.faces) {v : V}
    (hv : v ∈ R) (hle : ∀ x ∈ R, v ≤ x) : v = P.minVertex hR :=
  le_antisymm (hle _ (P.minVertex_mem hR)) (P.minVertex_le hR hv)

/-- If a subface `R' ⊆ R` contains `P.minVertex hR`, then `R'` and `R` share the same minimum
vertex. -/
theorem minVertex_eq_of_subset (P : OrderedFacePoset V) {R R' : Finset V}
    (hR : R ∈ P.faces) (hR' : R' ∈ P.faces) (hsub : R' ⊆ R) (hmem : P.minVertex hR ∈ R') :
    P.minVertex hR' = P.minVertex hR :=
  (P.eq_minVertex_of_le hR' hmem fun _ hx ↦ P.minVertex_le hR (hsub hx)).symm

/-! ### 2. Non-circular facet-recursive pulling triangulation -/

/-- `P.IsPullingSimplex R σ` holds when `R` is a face of `P` and `σ` belongs to the pulling
triangulation of `R`, defined recursively via facets `F ∈ P.facets R` not containing
`P.minVertex hR`. -/
def IsPullingSimplex (P : OrderedFacePoset V) (R : Finset V) (σ : Finset V) : Prop :=
  if hR : R ∈ P.faces then
    σ = ∅ ∨ σ = {P.minVertex hR} ∨
      ∃ F : Finset V, ∃ (_ : F ∈ P.facets R), P.minVertex hR ∉ F ∧
        P.IsPullingSimplex F (σ.erase (P.minVertex hR))
  else False
termination_by R.card
decreasing_by
  exact P.card_lt_of_mem_facets ‹_›

/-- If `P.IsPullingSimplex R σ` holds, then `R` is a face of `P`. -/
theorem mem_faces_of_isPullingSimplex (P : OrderedFacePoset V) {R σ : Finset V}
    (h : P.IsPullingSimplex R σ) : R ∈ P.faces := by
  rw [IsPullingSimplex] at h
  split_ifs at h with hR
  exact hR

/-- Unfolding characterization of `OrderedFacePoset.IsPullingSimplex` on a face `R ∈ P.faces`. -/
theorem isPullingSimplex_iff (P : OrderedFacePoset V) {R : Finset V} (hR : R ∈ P.faces)
    (σ : Finset V) :
    P.IsPullingSimplex R σ ↔
      σ = ∅ ∨ σ = {P.minVertex hR} ∨
        ∃ F ∈ P.facets R, P.minVertex hR ∉ F ∧
          P.IsPullingSimplex F (σ.erase (P.minVertex hR)) := by
  rw [IsPullingSimplex]
  simp only [hR, ↓reduceDIte, exists_prop]

/-- The empty set is a pulling simplex of every face. -/
theorem isPullingSimplex_empty (P : OrderedFacePoset V) {R : Finset V} (hR : R ∈ P.faces) :
    P.IsPullingSimplex R ∅ :=
  (P.isPullingSimplex_iff hR ∅).mpr (Or.inl rfl)

/-- The singleton `{P.minVertex hR}` is a pulling simplex of `R`. -/
theorem isPullingSimplex_singleton_minVertex (P : OrderedFacePoset V) {R : Finset V}
    (hR : R ∈ P.faces) :
    P.IsPullingSimplex R {P.minVertex hR} :=
  (P.isPullingSimplex_iff hR _).mpr (Or.inr (Or.inl rfl))

/-- Every pulling simplex of a face `R` is a subset of `R`. -/
theorem subset_of_isPullingSimplex (P : OrderedFacePoset V) {R σ : Finset V}
    (h : P.IsPullingSimplex R σ) : σ ⊆ R := by
  induction hcard : R.card using Nat.strong_induction_on generalizing R σ with
  | ind n ih =>
    have hR : R ∈ P.faces := P.mem_faces_of_isPullingSimplex h
    rcases (P.isPullingSimplex_iff hR σ).mp h with rfl | rfl | ⟨F, hF, _, hFσ⟩
    · exact Finset.empty_subset R
    · exact Finset.singleton_subset_iff.mpr (P.minVertex_mem hR)
    · have hsubF : σ.erase (P.minVertex hR) ⊆ F :=
        ih F.card (hcard ▸ P.card_lt_of_mem_facets hF) hFσ rfl
      intro x hx
      by_cases hxv : x = P.minVertex hR
      · exact hxv ▸ P.minVertex_mem hR
      · exact P.subset_of_mem_facets hF (hsubF (Finset.mem_erase.mpr ⟨hxv, hx⟩))

/-- The pulling triangulation of any face `R` is downward closed (forms an abstract simplicial
complex). -/
theorem isPullingSimplex_of_subset (P : OrderedFacePoset V) {R σ τ : Finset V}
    (h : P.IsPullingSimplex R σ) (hsub : τ ⊆ σ) : P.IsPullingSimplex R τ := by
  induction hcard : R.card using Nat.strong_induction_on generalizing R σ τ with
  | ind n ih =>
    have hR : R ∈ P.faces := P.mem_faces_of_isPullingSimplex h
    rcases (P.isPullingSimplex_iff hR σ).mp h with rfl | rfl | ⟨F, hF, hvF, hFσ⟩
    · rw [Finset.subset_empty.mp hsub]
      exact P.isPullingSimplex_empty hR
    · rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
      · exact P.isPullingSimplex_empty hR
      · exact P.isPullingSimplex_singleton_minVertex hR
    · have hFτ : P.IsPullingSimplex F (τ.erase (P.minVertex hR)) :=
        ih F.card (hcard ▸ P.card_lt_of_mem_facets hF) hFσ
          (Finset.erase_subset_erase _ hsub) rfl
      exact (P.isPullingSimplex_iff hR τ).mpr (Or.inr (Or.inr ⟨F, hF, hvF, hFτ⟩))

/-- Removing `P.minVertex hR` from a pulling simplex of `R` yields a pulling simplex of `R`. -/
theorem isPullingSimplex_erase_minVertex (P : OrderedFacePoset V) {R : Finset V}
    (hR : R ∈ P.faces) {σ : Finset V} (h : P.IsPullingSimplex R σ) :
    P.IsPullingSimplex R (σ.erase (P.minVertex hR)) :=
  P.isPullingSimplex_of_subset h (Finset.erase_subset _ _)

/-- Inserting `P.minVertex hR` into a pulling simplex of `R` yields a pulling simplex of `R`
(cone property at the minimum vertex). -/
theorem isPullingSimplex_insert_minVertex (P : OrderedFacePoset V) {R : Finset V}
    (hR : R ∈ P.faces) {σ : Finset V} (h : P.IsPullingSimplex R σ) :
    P.IsPullingSimplex R (insert (P.minVertex hR) σ) := by
  rcases (P.isPullingSimplex_iff hR σ).mp h with rfl | rfl | ⟨F, hF, hvF, hFσ⟩
  · exact P.isPullingSimplex_singleton_minVertex hR
  · simpa using P.isPullingSimplex_singleton_minVertex hR
  · refine (P.isPullingSimplex_iff hR _).mpr (Or.inr (Or.inr ⟨F, hF, hvF, ?_⟩))
    rwa [Finset.erase_insert_eq_erase]

/-- `insert (P.minVertex hR) σ` is a pulling simplex of `R` if and only if `σ` is. -/
theorem isPullingSimplex_insert_minVertex_iff (P : OrderedFacePoset V) {R : Finset V}
    (hR : R ∈ P.faces) (σ : Finset V) :
    P.IsPullingSimplex R (insert (P.minVertex hR) σ) ↔ P.IsPullingSimplex R σ :=
  ⟨fun h ↦ P.isPullingSimplex_of_subset h (Finset.subset_insert _ _),
    P.isPullingSimplex_insert_minVertex hR⟩

/-- The finite set of all pulling simplices of `P.top`. -/
noncomputable def pullingSimplices (P : OrderedFacePoset V) : Finset (Finset V) := by
  classical
  exact P.top.powerset.filter (P.IsPullingSimplex P.top)

@[simp]
theorem mem_pullingSimplices (P : OrderedFacePoset V) {σ : Finset V} :
    σ ∈ P.pullingSimplices ↔ P.IsPullingSimplex P.top σ := by
  classical
  simp only [pullingSimplices, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  exact P.subset_of_isPullingSimplex

/-- The finite set of all nonempty pulling simplices of `P.top`. -/
noncomputable def nonemptyPullingSimplices (P : OrderedFacePoset V) : Finset (Finset V) :=
  P.pullingSimplices.filter Finset.Nonempty

/-- Definitional unfolding of `OrderedFacePoset.nonemptyPullingSimplices`. -/
theorem nonemptyPullingSimplices_def (P : OrderedFacePoset V) :
    P.nonemptyPullingSimplices = P.pullingSimplices.filter Finset.Nonempty := by
  rfl

@[simp]
theorem mem_nonemptyPullingSimplices (P : OrderedFacePoset V) {σ : Finset V} :
    σ ∈ P.nonemptyPullingSimplices ↔ P.IsPullingSimplex P.top σ ∧ σ.Nonempty := by
  simp [nonemptyPullingSimplices]

/-! ### 3. Face restriction and arbitrary-proper-face characterization -/

/-- Restriction of the pulling triangulation to any subface `R' ⊆ R`: `σ` is a pulling simplex of
`R'` if and only if `σ` is a pulling simplex of `R` contained in `R'`. -/
theorem isPullingSimplex_subface_iff (P : OrderedFacePoset V) {R R' : Finset V}
    (hR : R ∈ P.faces) (hR' : R' ∈ P.faces) (hsub : R' ⊆ R) (σ : Finset V) :
    P.IsPullingSimplex R' σ ↔ P.IsPullingSimplex R σ ∧ σ ⊆ R' := by
  induction hcard : R.card using Nat.strong_induction_on generalizing R R' σ with
  | ind n ih =>
    by_cases hEq : R' = R
    · subst hEq
      exact ⟨fun h ↦ ⟨h, P.subset_of_isPullingSimplex h⟩, fun h ↦ h.1⟩
    · have hss : R' ⊂ R := ssubset_iff_subset_ne.mpr ⟨hsub, hEq⟩
      have hcardR' : R'.card < n := hcard ▸ Finset.card_lt_card hss
      by_cases hvR' : P.minVertex hR ∈ R'
      · have hminEq : P.minVertex hR' = P.minVertex hR :=
          P.minVertex_eq_of_subset hR hR' hsub hvR'
        constructor
        · intro hσ
          refine ⟨?_, P.subset_of_isPullingSimplex hσ⟩
          rcases (P.isPullingSimplex_iff hR' σ).mp hσ with rfl | rfl | ⟨F', hF', hvF', hF'σ⟩
          · exact P.isPullingSimplex_empty hR
          · rw [hminEq]
            exact P.isPullingSimplex_singleton_minVertex hR
          · rw [hminEq] at hvF' hF'σ
            have hF'ss : F' ⊂ R := (P.ssubset_of_mem_facets hF').trans hss
            obtain ⟨F, hF, hF'F, hvF⟩ :=
              P.exists_mem_facets_of_ssubset_of_notMem hR (P.mem_faces_of_mem_facets hF') hF'ss
                (P.minVertex_mem hR) hvF'
            have hFσ : P.IsPullingSimplex F (σ.erase (P.minVertex hR)) :=
              ((ih F.card (hcard ▸ P.card_lt_of_mem_facets hF) (P.mem_faces_of_mem_facets hF)
                (P.mem_faces_of_mem_facets hF') hF'F _ rfl).mp hF'σ).1
            exact (P.isPullingSimplex_iff hR σ).mpr (Or.inr (Or.inr ⟨F, hF, hvF, hFσ⟩))
        · rintro ⟨hσ, hσsub⟩
          rcases (P.isPullingSimplex_iff hR σ).mp hσ with rfl | rfl | ⟨F, hF, hvF, hFσ⟩
          · exact P.isPullingSimplex_empty hR'
          · rw [← hminEq]
            exact P.isPullingSimplex_singleton_minVertex hR'
          · by_cases herase : (σ.erase (P.minVertex hR)).Nonempty
            · have hsubFR' : σ.erase (P.minVertex hR) ⊆ F ∩ R' :=
                Finset.subset_inter (P.subset_of_isPullingSimplex hFσ)
                  ((Finset.erase_subset _ _).trans hσsub)
              have hneFR' : (F ∩ R').Nonempty := herase.mono hsubFR'
              have hFR'_mem : F ∩ R' ∈ P.faces :=
                P.inter_mem F (P.mem_faces_of_mem_facets hF) R' hR' hneFR'
              have hvFR' : P.minVertex hR ∉ F ∩ R' := fun h ↦ hvF (Finset.mem_inter.mp h).1
              have hFR'ss : F ∩ R' ⊂ R' :=
                ssubset_iff_subset_ne.mpr
                  ⟨Finset.inter_subset_right, fun h ↦ hvFR' (h.symm ▸ hvR')⟩
              obtain ⟨F', hF', hFR'F', hvF'⟩ :=
                P.exists_mem_facets_of_ssubset_of_notMem hR' hFR'_mem hFR'ss hvR' hvFR'
              have hFR'σ : P.IsPullingSimplex (F ∩ R') (σ.erase (P.minVertex hR)) :=
                (ih F.card (hcard ▸ P.card_lt_of_mem_facets hF) (P.mem_faces_of_mem_facets hF)
                  hFR'_mem Finset.inter_subset_left _ rfl).mpr ⟨hFσ, hsubFR'⟩
              have hF'σ : P.IsPullingSimplex F' (σ.erase (P.minVertex hR)) :=
                ((ih F'.card ((P.card_lt_of_mem_facets hF').trans hcardR')
                  (P.mem_faces_of_mem_facets hF') hFR'_mem hFR'F' _ rfl).mp hFR'σ).1
              refine (P.isPullingSimplex_iff hR' σ).mpr (Or.inr (Or.inr ⟨F', hF', ?_, ?_⟩))
              · rwa [hminEq]
              · rwa [hminEq]
            · rw [Finset.not_nonempty_iff_eq_empty] at herase
              have hsubSing : σ ⊆ {P.minVertex hR} := by
                intro x hx
                rw [Finset.mem_singleton]
                by_contra hne
                have : x ∈ σ.erase (P.minVertex hR) := Finset.mem_erase.mpr ⟨hne, hx⟩
                simp [herase] at this
              rcases Finset.subset_singleton_iff.mp hsubSing with rfl | rfl
              · exact P.isPullingSimplex_empty hR'
              · rw [← hminEq]
                exact P.isPullingSimplex_singleton_minVertex hR'
      · constructor
        · intro hσ
          have hσsub : σ ⊆ R' := P.subset_of_isPullingSimplex hσ
          refine ⟨?_, hσsub⟩
          obtain ⟨F₀, hF₀, hR'F₀, hvF₀⟩ :=
            P.exists_mem_facets_of_ssubset_of_notMem hR hR' hss (P.minVertex_mem hR) hvR'
          have hF₀σ : P.IsPullingSimplex F₀ σ :=
            ((ih F₀.card (hcard ▸ P.card_lt_of_mem_facets hF₀)
              (P.mem_faces_of_mem_facets hF₀) hR' hR'F₀ σ rfl).mp hσ).1
          have hvσ : P.minVertex hR ∉ σ := fun h ↦ hvR' (hσsub h)
          refine (P.isPullingSimplex_iff hR σ).mpr (Or.inr (Or.inr ⟨F₀, hF₀, hvF₀, ?_⟩))
          rwa [Finset.erase_eq_of_notMem hvσ]
        · rintro ⟨hσ, hσsub⟩
          rcases (P.isPullingSimplex_iff hR σ).mp hσ with rfl | rfl | ⟨F, hF, _, hFσ⟩
          · exact P.isPullingSimplex_empty hR'
          · exact absurd (hσsub (Finset.mem_singleton_self _)) hvR'
          · have hvσ : P.minVertex hR ∉ σ := fun h ↦ hvR' (hσsub h)
            rw [Finset.erase_eq_of_notMem hvσ] at hFσ
            by_cases hne : σ.Nonempty
            · have hsubFR' : σ ⊆ F ∩ R' :=
                Finset.subset_inter (P.subset_of_isPullingSimplex hFσ) hσsub
              have hFR'_mem : F ∩ R' ∈ P.faces :=
                P.inter_mem F (P.mem_faces_of_mem_facets hF) R' hR' (hne.mono hsubFR')
              have hFR'σ : P.IsPullingSimplex (F ∩ R') σ :=
                (ih F.card (hcard ▸ P.card_lt_of_mem_facets hF) (P.mem_faces_of_mem_facets hF)
                  hFR'_mem Finset.inter_subset_left σ rfl).mpr ⟨hFσ, hsubFR'⟩
              exact ((ih R'.card hcardR' hR' hFR'_mem Finset.inter_subset_right σ rfl).mp hFR'σ).1
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
              exact P.isPullingSimplex_empty hR'

/-- Arbitrary-proper-face characterization of pulling simplices: `σ` is a pulling simplex of `R`
iff `σ = ∅`, `σ = {P.minVertex hR}`, or `σ.erase (P.minVertex hR)` is a pulling simplex of some
proper subface `F ⊂ R` avoiding `P.minVertex hR`. -/
theorem isPullingSimplex_iff_exists_ssubset (P : OrderedFacePoset V) {R : Finset V}
    (hR : R ∈ P.faces) (σ : Finset V) :
    P.IsPullingSimplex R σ ↔
      σ = ∅ ∨ σ = {P.minVertex hR} ∨
        ∃ F ∈ P.faces, F ⊂ R ∧ P.minVertex hR ∉ F ∧
          P.IsPullingSimplex F (σ.erase (P.minVertex hR)) := by
  constructor
  · intro h
    rcases (P.isPullingSimplex_iff hR σ).mp h with h1 | h2 | ⟨F, hF, hvF, hFσ⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr
        ⟨F, P.mem_faces_of_mem_facets hF, P.ssubset_of_mem_facets hF, hvF, hFσ⟩)
  · rintro (rfl | rfl | ⟨F, hF, hFss, hvF, hFσ⟩)
    · exact P.isPullingSimplex_empty hR
    · exact P.isPullingSimplex_singleton_minVertex hR
    · obtain ⟨G, hG, hFG, hvG⟩ :=
        P.exists_mem_facets_of_ssubset_of_notMem hR hF hFss (P.minVertex_mem hR) hvF
      have hGσ : P.IsPullingSimplex G (σ.erase (P.minVertex hR)) :=
        ((P.isPullingSimplex_subface_iff (P.mem_faces_of_mem_facets hG) hF hFG _).mp hFσ).1
      exact (P.isPullingSimplex_iff hR σ).mpr (Or.inr (Or.inr ⟨G, hG, hvG, hGσ⟩))

/-! ### 4. Smallest containing face and minimal vertex -/

private theorem inf'_faces_mem_and_subset (P : OrderedFacePoset V) {σ : Finset V}
    (hne : σ.Nonempty) (S : Finset (Finset V)) (hS : S.Nonempty)
    (hSfaces : ∀ R ∈ S, R ∈ P.faces) (hSsub : ∀ R ∈ S, σ ⊆ R) :
    S.inf' hS id ∈ P.faces ∧ σ ⊆ S.inf' hS id := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton R =>
    exact ⟨hSfaces R (Finset.mem_singleton_self R), hSsub R (Finset.mem_singleton_self R)⟩
  | cons R S hRnot hSne ih =>
    have hRmem : R ∈ P.faces := hSfaces R (Finset.mem_cons_self R S)
    have hRsub : σ ⊆ R := hSsub R (Finset.mem_cons_self R S)
    obtain ⟨hSmem, hSinfSub⟩ := ih
      (fun T hT ↦ hSfaces T (Finset.mem_cons_of_mem hT))
      (fun T hT ↦ hSsub T (Finset.mem_cons_of_mem hT))
    rw [Finset.inf'_cons hSne]
    have hsubInter : σ ⊆ R ∩ S.inf' hSne id := Finset.subset_inter hRsub hSinfSub
    exact ⟨P.inter_mem R hRmem _ hSmem (hne.mono hsubInter), hsubInter⟩

private def smallestFaceSpec (P : OrderedFacePoset V) {σ : Finset V} (hne : σ.Nonempty)
    (hsub : σ ⊆ P.top) :
    { F : Finset V // F ∈ P.faces ∧ σ ⊆ F ∧ ∀ R ∈ P.faces, σ ⊆ R → F ⊆ R } :=
  let S := P.faces.filter (σ ⊆ ·)
  have hS : S.Nonempty := ⟨P.top, Finset.mem_filter.mpr ⟨P.top_mem, hsub⟩⟩
  have hspec := P.inf'_faces_mem_and_subset hne S hS
    (fun _ hR ↦ (Finset.mem_filter.mp hR).1)
    (fun _ hR ↦ (Finset.mem_filter.mp hR).2)
  ⟨S.inf' hS id, hspec.1, hspec.2, fun _ hR hσR ↦
    Finset.inf'_le (f := id) (Finset.mem_filter.mpr ⟨hR, hσR⟩)⟩

/-- The smallest face of `P` containing a nonempty vertex subset `σ ⊆ P.top`, computed as the
intersection of all faces `R ∈ P.faces` containing `σ`. -/
def smallestFace (P : OrderedFacePoset V) {σ : Finset V} (hne : σ.Nonempty)
    (hsub : σ ⊆ P.top) : Finset V :=
  (P.smallestFaceSpec hne hsub).1

/-- Definitional unfolding of `OrderedFacePoset.smallestFace`. -/
theorem smallestFace_def (P : OrderedFacePoset V) {σ : Finset V} (hne : σ.Nonempty)
    (hsub : σ ⊆ P.top) :
    P.smallestFace hne hsub =
      (P.faces.filter (σ ⊆ ·)).inf'
        ⟨P.top, Finset.mem_filter.mpr ⟨P.top_mem, hsub⟩⟩ id := by
  rfl

/-- The smallest face containing a nonempty subset `σ ⊆ P.top` is a face of `P`. -/
theorem smallestFace_mem (P : OrderedFacePoset V) {σ : Finset V} (hne : σ.Nonempty)
    (hsub : σ ⊆ P.top) :
    P.smallestFace hne hsub ∈ P.faces :=
  (P.smallestFaceSpec hne hsub).2.1

/-- `σ` is contained in its smallest containing face. -/
theorem subset_smallestFace (P : OrderedFacePoset V) {σ : Finset V} (hne : σ.Nonempty)
    (hsub : σ ⊆ P.top) :
    σ ⊆ P.smallestFace hne hsub :=
  (P.smallestFaceSpec hne hsub).2.2.1

/-- Every face of `P` containing `σ` contains `P.smallestFace hne hsub`. -/
theorem smallestFace_subset (P : OrderedFacePoset V) {σ : Finset V} (hne : σ.Nonempty)
    (hsub : σ ⊆ P.top) {R : Finset V} (hR : R ∈ P.faces) (hσR : σ ⊆ R) :
    P.smallestFace hne hsub ⊆ R :=
  (P.smallestFaceSpec hne hsub).2.2.2 R hR hσR

/-- Membership in `P.smallestFace hne hsub` holds iff a vertex belongs to every face containing
`σ`. -/
theorem mem_smallestFace (P : OrderedFacePoset V) {σ : Finset V} (hne : σ.Nonempty)
    (hsub : σ ⊆ P.top) {v : V} :
    v ∈ P.smallestFace hne hsub ↔ ∀ R ∈ P.faces, σ ⊆ R → v ∈ R :=
  ⟨fun hv _ hR hσR ↦ P.smallestFace_subset hne hsub hR hσR hv,
    fun h ↦ h _ (P.smallestFace_mem hne hsub) (P.subset_smallestFace hne hsub)⟩

/-- Uniqueness characterization of `P.smallestFace hne hsub`. -/
theorem smallestFace_eq_iff (P : OrderedFacePoset V) {σ : Finset V} (hne : σ.Nonempty)
    (hsub : σ ⊆ P.top) {F : Finset V} :
    P.smallestFace hne hsub = F ↔
      F ∈ P.faces ∧ σ ⊆ F ∧ ∀ R ∈ P.faces, σ ⊆ R → F ⊆ R := by
  constructor
  · rintro rfl
    exact ⟨P.smallestFace_mem hne hsub, P.subset_smallestFace hne hsub,
      fun _ hR hσR ↦ P.smallestFace_subset hne hsub hR hσR⟩
  · rintro ⟨hF, hσF, hmin⟩
    exact Finset.Subset.antisymm
      (P.smallestFace_subset hne hsub hF hσF)
      (hmin _ (P.smallestFace_mem hne hsub) (P.subset_smallestFace hne hsub))

/-- Every nonempty pulling simplex `σ` of `P.top` contains the minimum vertex of its smallest
containing face. -/
theorem minVertex_smallestFace_mem (P : OrderedFacePoset V) {σ : Finset V}
    (hσ : P.IsPullingSimplex P.top σ) (hne : σ.Nonempty) :
    P.minVertex (P.smallestFace_mem hne (P.subset_of_isPullingSimplex hσ)) ∈ σ := by
  have hsubTop : σ ⊆ P.top := P.subset_of_isPullingSimplex hσ
  have hR : P.smallestFace hne hsubTop ∈ P.faces := P.smallestFace_mem hne hsubTop
  have hRσ : P.IsPullingSimplex (P.smallestFace hne hsubTop) σ :=
    (P.isPullingSimplex_subface_iff P.top_mem hR (P.subset_top _ hR) σ).mpr
      ⟨hσ, P.subset_smallestFace hne hsubTop⟩
  change P.minVertex hR ∈ σ
  by_contra hvσ
  rcases (P.isPullingSimplex_iff hR σ).mp hRσ with hEmp | hSing | ⟨F, hF, _, hFσ⟩
  · exact hne.ne_empty hEmp
  · have hmem : P.minVertex hR ∈ {P.minVertex hR} := Finset.mem_singleton_self _
    rw [← hSing] at hmem
    exact hvσ hmem
  · rw [Finset.erase_eq_of_notMem hvσ] at hFσ
    have hRF : P.smallestFace hne hsubTop ⊆ F :=
      P.smallestFace_subset hne hsubTop (P.mem_faces_of_mem_facets hF)
        (P.subset_of_isPullingSimplex hFσ)
    exact (P.ssubset_of_mem_facets hF).not_subset hRF

end Basic

/-! ### 5. Local face-isomorphism transport and global order-isomorphism invariance -/

section ImageHelpers

variable {V₁ V₂ : Type*} [DecidableEq V₂]

private theorem image_subset_image_iff_of_injOn {R₁ A B : Finset V₁} {f : V₁ → V₂}
    (hf_inj : Set.InjOn f R₁) (hA : A ⊆ R₁) (hB : B ⊆ R₁) :
    A.image f ⊆ B.image f ↔ A ⊆ B := by
  constructor
  · intro h x hx
    obtain ⟨y, hyB, hyx⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem f hx))
    rwa [hf_inj (hB hyB) (hA hx) hyx] at hyB
  · exact Finset.image_subset_image

private theorem image_ssubset_image_iff_of_injOn {R₁ A B : Finset V₁} {f : V₁ → V₂}
    (hf_inj : Set.InjOn f R₁) (hA : A ⊆ R₁) (hB : B ⊆ R₁) :
    A.image f ⊂ B.image f ↔ A ⊂ B := by
  rw [Finset.ssubset_iff_subset_ne, Finset.ssubset_iff_subset_ne,
    image_subset_image_iff_of_injOn hf_inj hA hB]
  constructor
  · rintro ⟨hAB, hne⟩
    exact ⟨hAB, fun h ↦ hne (congrArg (Finset.image f) h)⟩
  · rintro ⟨hAB, hne⟩
    refine ⟨hAB, fun h ↦ hne (Finset.Subset.antisymm hAB ?_)⟩
    exact (image_subset_image_iff_of_injOn hf_inj hB hA).mp h.symm.subset

private theorem image_erase_of_injOn [DecidableEq V₁] {R₁ σ : Finset V₁} {v : V₁}
    {f : V₁ → V₂} (hf_inj : Set.InjOn f R₁) (hσ : σ ⊆ R₁) (hv : v ∈ R₁) :
    (σ.erase v).image f = (σ.image f).erase (f v) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨x, ⟨hxv, hxσ⟩, rfl⟩
    exact ⟨fun h ↦ hxv (hf_inj (hσ hxσ) hv h), x, hxσ, rfl⟩
  · rintro ⟨hy, x, hxσ, rfl⟩
    exact ⟨x, ⟨fun h ↦ hy (congrArg f h), hxσ⟩, rfl⟩

end ImageHelpers

section Morphisms

variable {V₁ V₂ V₃ : Type*}
  [PartialOrder V₁] [DecidableEq V₁]
  [PartialOrder V₂] [DecidableEq V₂]
  [PartialOrder V₃] [DecidableEq V₃]

/-- Local face-isomorphism transport of pulling simplices: if `f : V₁ → V₂` maps a face `R₁`
of `P₁` injectively and order-isomorphically onto a face `R₂` of `P₂` and establishes a
bijection between subfaces of `R₁` and subfaces of `R₂`, then `f` preserves and reflects
pulling simplices inside `R₁`. -/
theorem isPullingSimplex_image_of_faceIso (P₁ : OrderedFacePoset V₁)
    (P₂ : OrderedFacePoset V₂) {R₁ : Finset V₁} {R₂ : Finset V₂}
    (hR₁ : R₁ ∈ P₁.faces) (hR₂ : R₂ ∈ P₂.faces)
    {f : V₁ → V₂} (hf_inj : Set.InjOn f R₁) (hf_map : R₁.image f = R₂)
    (hf_le : ∀ x ∈ R₁, ∀ y ∈ R₁, f x ≤ f y ↔ x ≤ y)
    (hf_faces : ∀ F ⊆ R₁, F ∈ P₁.faces ↔ F.image f ∈ P₂.faces)
    (hf_surj : ∀ G ⊆ R₂, G ∈ P₂.faces →
      ∃ F ⊆ R₁, F ∈ P₁.faces ∧ F.image f = G)
    {σ : Finset V₁} (hσ : σ ⊆ R₁) :
    P₁.IsPullingSimplex R₁ σ ↔ P₂.IsPullingSimplex R₂ (σ.image f) := by
  induction hcard : R₁.card using Nat.strong_induction_on generalizing R₁ R₂ σ with
  | ind n ih =>
    have hmin_eq : f (P₁.minVertex hR₁) = P₂.minVertex hR₂ := by
      refine P₂.eq_minVertex_of_le hR₂ ?_ ?_
      · rw [← hf_map]
        exact Finset.mem_image_of_mem f (P₁.minVertex_mem hR₁)
      · intro y hy
        rw [← hf_map] at hy
        obtain ⟨x, hxR₁, rfl⟩ := Finset.mem_image.mp hy
        exact (hf_le _ (P₁.minVertex_mem hR₁) _ hxR₁).mpr (P₁.minVertex_le hR₁ hxR₁)
    have hfacet_fwd : ∀ F ∈ P₁.facets R₁, F.image f ∈ P₂.facets R₂ := by
      intro F hF
      have hFsub : F ⊆ R₁ := P₁.subset_of_mem_facets hF
      refine P₂.mem_facets.mpr
        ⟨(hf_faces F hFsub).mp (P₁.mem_faces_of_mem_facets hF), ?_, ?_⟩
      · rw [← hf_map]
        exact (image_ssubset_image_iff_of_injOn hf_inj hFsub Finset.Subset.rfl).mpr
          (P₁.ssubset_of_mem_facets hF)
      · intro G hG hFG hGR₂
        obtain ⟨H, hHR₁, hHmem, rfl⟩ := hf_surj G hGR₂ hG
        have hFH : F ⊂ H :=
          (image_ssubset_image_iff_of_injOn hf_inj hFsub hHR₁).mp hFG
        rw [(P₁.mem_facets.mp hF).2.2 H hHmem hFH hHR₁, hf_map]
    have hfacet_bwd : ∀ G ∈ P₂.facets R₂, ∃ F ∈ P₁.facets R₁, F.image f = G := by
      intro G hG
      obtain ⟨F, hFR₁, hFmem, rfl⟩ :=
        hf_surj G (P₂.subset_of_mem_facets hG) (P₂.mem_faces_of_mem_facets hG)
      refine ⟨F, P₁.mem_facets.mpr ⟨hFmem, ?_, ?_⟩, rfl⟩
      · exact (image_ssubset_image_iff_of_injOn hf_inj hFR₁ Finset.Subset.rfl).mp
          (hf_map.symm ▸ P₂.ssubset_of_mem_facets hG)
      · intro H hHmem hFH hHR₁
        have hHimg : H.image f ∈ P₂.faces := (hf_faces H hHR₁).mp hHmem
        have hFHimg : F.image f ⊂ H.image f :=
          (image_ssubset_image_iff_of_injOn hf_inj hFR₁ hHR₁).mpr hFH
        have hHR₂ : H.image f ⊆ R₂ := hf_map ▸ Finset.image_subset_image hHR₁
        have hEqImg : H.image f = R₁.image f :=
          ((P₂.mem_facets.mp hG).2.2 _ hHimg hFHimg hHR₂).trans hf_map.symm
        exact Finset.Subset.antisymm hHR₁
          ((image_subset_image_iff_of_injOn hf_inj Finset.Subset.rfl hHR₁).mp
            hEqImg.symm.subset)
    have hfacet_ih :
        ∀ {F : Finset V₁} (hF : F ∈ P₁.facets R₁) {τ : Finset V₁}, τ ⊆ F →
          (P₁.IsPullingSimplex F τ ↔ P₂.IsPullingSimplex (F.image f) (τ.image f)) := by
      intro F hF τ hτ
      have hFsub : F ⊆ R₁ := P₁.subset_of_mem_facets hF
      exact ih F.card (hcard ▸ P₁.card_lt_of_mem_facets hF)
        (P₁.mem_faces_of_mem_facets hF)
        ((hf_faces F hFsub).mp (P₁.mem_faces_of_mem_facets hF))
        (hf_inj.mono hFsub) rfl
        (fun x hx y hy ↦ hf_le x (hFsub hx) y (hFsub hy))
        (fun H hHF ↦ hf_faces H (hHF.trans hFsub))
        (fun G hGF hGmem ↦ by
          obtain ⟨H, hHR₁, hHmem, rfl⟩ :=
            hf_surj G (hGF.trans (hf_map ▸ Finset.image_subset_image hFsub)) hGmem
          exact ⟨H, (image_subset_image_iff_of_injOn hf_inj hHR₁ hFsub).mp hGF,
            hHmem, rfl⟩)
        hτ rfl
    have herase :
        (σ.erase (P₁.minVertex hR₁)).image f = (σ.image f).erase (P₂.minVertex hR₂) := by
      rw [← hmin_eq]
      exact image_erase_of_injOn hf_inj hσ (P₁.minVertex_mem hR₁)
    rw [P₁.isPullingSimplex_iff hR₁ σ, P₂.isPullingSimplex_iff hR₂ (σ.image f)]
    constructor
    · rintro (rfl | rfl | ⟨F, hF, hvF, hFσ⟩)
      · exact Or.inl (Finset.image_empty f)
      · exact Or.inr (Or.inl (by rw [Finset.image_singleton, hmin_eq]))
      · refine Or.inr (Or.inr ⟨F.image f, hfacet_fwd F hF, ?_, ?_⟩)
        · rw [← hmin_eq, Finset.mem_image]
          rintro ⟨x, hxF, hxf⟩
          exact hvF (hf_inj (P₁.subset_of_mem_facets hF hxF)
            (P₁.minVertex_mem hR₁) hxf ▸ hxF)
        · rw [← herase]
          exact (hfacet_ih hF (P₁.subset_of_isPullingSimplex hFσ)).mp hFσ
    · rintro (hEmp | hSing | ⟨G, hG, hvG, hGσ⟩)
      · exact Or.inl (Finset.image_eq_empty.mp hEmp)
      · refine Or.inr (Or.inl ?_)
        have hEqImg : σ.image f = ({P₁.minVertex hR₁} : Finset V₁).image f := by
          rw [Finset.image_singleton, hmin_eq, hSing]
        have hminSub : ({P₁.minVertex hR₁} : Finset V₁) ⊆ R₁ :=
          Finset.singleton_subset_iff.mpr (P₁.minVertex_mem hR₁)
        exact Finset.Subset.antisymm
          ((image_subset_image_iff_of_injOn hf_inj hσ hminSub).mp hEqImg.subset)
          ((image_subset_image_iff_of_injOn hf_inj hminSub hσ).mp hEqImg.symm.subset)
      · obtain ⟨F, hF, rfl⟩ := hfacet_bwd G hG
        have hFsub : F ⊆ R₁ := P₁.subset_of_mem_facets hF
        have hvF : P₁.minVertex hR₁ ∉ F := fun h ↦
          hvG (hmin_eq ▸ Finset.mem_image_of_mem f h)
        rw [← herase] at hGσ
        have hσF : σ.erase (P₁.minVertex hR₁) ⊆ F :=
          (image_subset_image_iff_of_injOn hf_inj
            ((Finset.erase_subset _ _).trans hσ) hFsub).mp
            (P₂.subset_of_isPullingSimplex hGσ)
        exact Or.inr (Or.inr ⟨F, hF, hvF, (hfacet_ih hF hσF).mpr hGσ⟩)

/-- Transport an ordered face poset `P` along an order isomorphism `e : V₁ ≃o V₂`. -/
def map (e : V₁ ≃o V₂) (P : OrderedFacePoset V₁) : OrderedFacePoset V₂ where
  faces := P.faces.image (Finset.image e)
  top := P.top.image e
  top_mem := Finset.mem_image_of_mem _ P.top_mem
  subset_top := by
    intro R hR
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hR
    exact Finset.image_subset_image (P.subset_top F hF)
  nonempty_of_mem := by
    intro R hR
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hR
    exact (P.nonempty_of_mem F hF).image e
  hasMin_of_mem := by
    intro R hR
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨v, hvF, hvle⟩ := P.hasMin_of_mem F hF
    refine ⟨e v, Finset.mem_image_of_mem e hvF, fun y hy ↦ ?_⟩
    obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hy
    exact e.monotone (hvle x hxF)
  inter_mem := by
    intro R₁ hR₁ R₂ hR₂ hne
    obtain ⟨F₁, hF₁, rfl⟩ := Finset.mem_image.mp hR₁
    obtain ⟨F₂, hF₂, rfl⟩ := Finset.mem_image.mp hR₂
    rw [← Finset.image_inter F₁ F₂ e.injective] at hne ⊢
    exact Finset.mem_image_of_mem _
      (P.inter_mem F₁ hF₁ F₂ hF₂ (Finset.Nonempty.of_image hne))
  coatomic := by
    intro R hR R' hR' hss w hwR hwR'
    obtain ⟨F₁, hF₁, rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨F₂, hF₂, rfl⟩ := Finset.mem_image.mp hR'
    obtain ⟨v, hvF₁, rfl⟩ := Finset.mem_image.mp hwR
    have hvF₂ : v ∉ F₂ := fun h ↦ hwR' (Finset.mem_image_of_mem e h)
    have hFss : F₂ ⊂ F₁ :=
      (image_ssubset_image_iff_of_injOn (e.injective.injOn) (P.subset_top F₂ hF₂)
        (P.subset_top F₁ hF₁)).mp hss
    obtain ⟨F, hF, hFss₁, hFmax, hF₂F, hvF⟩ :=
      P.coatomic F₁ hF₁ F₂ hF₂ hFss v hvF₁ hvF₂
    refine ⟨F.image e, Finset.mem_image_of_mem _ hF, ?_, ?_,
      Finset.image_subset_image hF₂F, ?_⟩
    · exact (image_ssubset_image_iff_of_injOn (e.injective.injOn) (P.subset_top F hF)
        (P.subset_top F₁ hF₁)).mpr hFss₁
    · intro G hG hFG hGF₁
      obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hG
      have hFH : F ⊂ H :=
        (image_ssubset_image_iff_of_injOn (e.injective.injOn) (P.subset_top F hF)
          (P.subset_top H hH)).mp hFG
      have hHF₁ : H ⊆ F₁ :=
        (image_subset_image_iff_of_injOn (e.injective.injOn) (P.subset_top H hH)
          (P.subset_top F₁ hF₁)).mp hGF₁
      rw [hFmax H hH hFH hHF₁]
    · rw [Finset.mem_image]
      rintro ⟨x, hxF, hxe⟩
      exact hvF (e.injective hxe ▸ hxF)

@[simp]
theorem map_top (e : V₁ ≃o V₂) (P : OrderedFacePoset V₁) :
    (P.map e).top = P.top.image e := by
  rfl

/-- Explicit description of `(P.map e).faces`. -/
theorem map_faces (e : V₁ ≃o V₂) (P : OrderedFacePoset V₁) :
    (P.map e).faces = P.faces.image (Finset.image e) := by
  rfl

@[simp]
theorem mem_map_faces (e : V₁ ≃o V₂) (P : OrderedFacePoset V₁) {R : Finset V₂} :
    R ∈ (P.map e).faces ↔ ∃ F ∈ P.faces, F.image e = R :=
  Finset.mem_image

/-- `F.image e` is a face of `P.map e` if and only if `F` is a face of `P`. -/
theorem image_mem_map_faces_iff (e : V₁ ≃o V₂) (P : OrderedFacePoset V₁) {F : Finset V₁} :
    F.image e ∈ (P.map e).faces ↔ F ∈ P.faces := by
  constructor
  · intro h
    obtain ⟨F', hF', hEq⟩ := (P.mem_map_faces e).mp h
    have hFF' : F' = F := Finset.image_injective e.injective hEq
    rwa [← hFF']
  · exact fun h ↦ (P.mem_map_faces e).mpr ⟨F, h, rfl⟩

@[simp]
theorem map_refl (P : OrderedFacePoset V₁) :
    P.map (OrderIso.refl V₁) = P := by
  ext R
  · simp
  · simp

/-- Functoriality of `OrderedFacePoset.map` under composition of order isomorphisms. -/
theorem map_trans (e₁ : V₁ ≃o V₂) (e₂ : V₂ ≃o V₃) (P : OrderedFacePoset V₁) :
    (P.map e₁).map e₂ = P.map (e₁.trans e₂) := by
  ext R
  · simp only [mem_map_faces]
    constructor
    · rintro ⟨_, ⟨F, hF, rfl⟩, rfl⟩
      exact ⟨F, hF, by rw [Finset.image_image]; rfl⟩
    · rintro ⟨F, hF, rfl⟩
      exact ⟨F.image e₁, ⟨F, hF, rfl⟩, by rw [Finset.image_image]; rfl⟩
  · simp [Finset.image_image]

/-- `OrderedFacePoset.map` transports face-minimum vertices via `e`. -/
theorem minVertex_map (e : V₁ ≃o V₂) (P : OrderedFacePoset V₁) {R : Finset V₁}
    (hR : R ∈ P.faces) :
    (P.map e).minVertex ((P.image_mem_map_faces_iff e).mpr hR) = e (P.minVertex hR) := by
  refine ((P.map e).eq_minVertex_of_le _ (Finset.mem_image_of_mem e (P.minVertex_mem hR))
    fun y hy ↦ ?_).symm
  obtain ⟨x, hxR, rfl⟩ := Finset.mem_image.mp hy
  exact e.monotone (P.minVertex_le hR hxR)

/-- Global order-isomorphism invariance of pulling simplices. -/
theorem isPullingSimplex_map_iff (e : V₁ ≃o V₂) (P : OrderedFacePoset V₁)
    (R σ : Finset V₁) :
    (P.map e).IsPullingSimplex (R.image e) (σ.image e) ↔ P.IsPullingSimplex R σ := by
  by_cases hR : R ∈ P.faces
  · by_cases hσ : σ ⊆ R
    · symm
      exact P.isPullingSimplex_image_of_faceIso (P.map e) hR
        ((P.image_mem_map_faces_iff e).mpr hR) e.injective.injOn rfl
        (fun x _ y _ ↦ e.le_iff_le)
        (fun F _ ↦ (P.image_mem_map_faces_iff e).symm)
        (fun G hG hGmem ↦ by
          obtain ⟨F, hF, rfl⟩ := (P.mem_map_faces e).mp hGmem
          refine ⟨F, fun x hx ↦ ?_, hF, rfl⟩
          obtain ⟨y, hyR, hyx⟩ := Finset.mem_image.mp (hG (Finset.mem_image_of_mem e hx))
          rwa [e.injective hyx] at hyR)
        hσ
    · constructor
      · intro h
        have hsubImg : σ.image e ⊆ R.image e := (P.map e).subset_of_isPullingSimplex h
        refine absurd (fun x hx ↦ ?_) hσ
        obtain ⟨y, hyR, hyx⟩ := Finset.mem_image.mp (hsubImg (Finset.mem_image_of_mem e hx))
        rwa [e.injective hyx] at hyR
      · intro h
        exact absurd (P.subset_of_isPullingSimplex h) hσ
  · constructor
    · intro h
      exact absurd ((P.image_mem_map_faces_iff e).mp ((P.map e).mem_faces_of_isPullingSimplex h)) hR
    · intro h
      exact absurd (P.mem_faces_of_isPullingSimplex h) hR

/-- Specialization of `isPullingSimplex_map_iff` to the top face `P.top`. -/
theorem isPullingSimplex_map_top_iff (e : V₁ ≃o V₂) (P : OrderedFacePoset V₁)
    (σ : Finset V₁) :
    (P.map e).IsPullingSimplex (P.map e).top (σ.image e) ↔ P.IsPullingSimplex P.top σ :=
  P.isPullingSimplex_map_iff e P.top σ

end Morphisms

/-! ### 6. Nontrivial 2-dimensional witness: the unit square on `Bool × Bool` -/

section SquareWitness

/-- The ordered face poset of the 2-dimensional unit square on `Bool × Bool` with the product
partial order (`4` vertices, `4` edges, and `1` top face). -/
def squareFacePoset : OrderedFacePoset (Bool × Bool) where
  faces := {
    {(false, false)},
    {(false, true)},
    {(true, false)},
    {(true, true)},
    {(false, false), (false, true)},
    {(false, false), (true, false)},
    {(false, true), (true, true)},
    {(true, false), (true, true)},
    {(false, false), (false, true), (true, false), (true, true)}
  }
  top := {(false, false), (false, true), (true, false), (true, true)}
  top_mem := by decide
  subset_top := by decide
  nonempty_of_mem := by decide
  hasMin_of_mem := by decide
  inter_mem := by decide
  coatomic := by
    intro R hR
    simp only [Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Explicit top face of `squareFacePoset`. -/
theorem squareFacePoset_top :
    squareFacePoset.top = {(false, false), (false, true), (true, false), (true, true)} := by
  rfl

/-- The minimum vertex of `squareFacePoset.top` is `(false, false)`. -/
theorem squareFacePoset_minVertex_top :
    squareFacePoset.minVertex squareFacePoset.top_mem = (false, false) :=
  (squareFacePoset.eq_minVertex_of_le squareFacePoset.top_mem (by decide) (by decide)).symm

/-- The main diagonal `{(false, false), (true, true)}` is a pulling simplex of `squareFacePoset`. -/
theorem squareFacePoset_isPullingSimplex_diag :
    squareFacePoset.IsPullingSimplex squareFacePoset.top {(false, false), (true, true)} := by
  let F : Finset (Bool × Bool) := {(false, true), (true, true)}
  have hF : F ∈ squareFacePoset.facets squareFacePoset.top := by decide
  have hFmem : F ∈ squareFacePoset.faces := squareFacePoset.mem_faces_of_mem_facets hF
  have hminF : squareFacePoset.minVertex hFmem = (false, true) :=
    (squareFacePoset.eq_minVertex_of_le hFmem (by decide) (by decide)).symm
  let G : Finset (Bool × Bool) := {(true, true)}
  have hG : G ∈ squareFacePoset.facets F := by decide
  have hGmem : G ∈ squareFacePoset.faces := squareFacePoset.mem_faces_of_mem_facets hG
  have hminG : squareFacePoset.minVertex hGmem = (true, true) :=
    (squareFacePoset.eq_minVertex_of_le hGmem (by decide) (by decide)).symm
  refine (squareFacePoset.isPullingSimplex_iff squareFacePoset.top_mem _).mpr
    (Or.inr (Or.inr ⟨F, hF, ?_, ?_⟩))
  · rw [squareFacePoset_minVertex_top]
    decide
  · rw [squareFacePoset_minVertex_top]
    refine (squareFacePoset.isPullingSimplex_iff hFmem _).mpr
      (Or.inr (Or.inr ⟨G, hG, ?_, ?_⟩))
    · rw [hminF]
      decide
    · rw [hminF]
      have hEq :
          (({(false, false), (true, true)} : Finset (Bool × Bool)).erase (false, false)).erase
            (false, true) = {squareFacePoset.minVertex hGmem} := by
        rw [hminG]
        decide
      rw [hEq]
      exact squareFacePoset.isPullingSimplex_singleton_minVertex hGmem

/-- The anti-diagonal `{(false, true), (true, false)}` is not a pulling simplex of
`squareFacePoset`. -/
theorem squareFacePoset_not_isPullingSimplex_antiDiag :
    ¬ squareFacePoset.IsPullingSimplex squareFacePoset.top {(false, true), (true, false)} := by
  intro h
  rcases (squareFacePoset.isPullingSimplex_iff squareFacePoset.top_mem _).mp h with
    hEmp | hSing | ⟨F, hF, hvF, hFσ⟩
  · exact absurd hEmp (by decide)
  · rw [squareFacePoset_minVertex_top] at hSing
    exact absurd hSing (by decide)
  · rw [squareFacePoset_minVertex_top] at hvF hFσ
    have hsub : {(false, true), (true, false)} ⊆ F := by
      have hsub' := squareFacePoset.subset_of_isPullingSimplex hFσ
      have heq :
          ({(false, true), (true, false)} : Finset (Bool × Bool)).erase (false, false) =
            {(false, true), (true, false)} := by decide
      rwa [heq] at hsub'
    have hno :
        ¬ ∃ F ∈ squareFacePoset.facets squareFacePoset.top,
          (false, false) ∉ F ∧ {(false, true), (true, false)} ⊆ F := by decide
    exact hno ⟨F, hF, hvF, hsub⟩

/-- Non-vacuity and non-tautology witness on the nontrivial vertex poset `Bool × Bool`:
`squareFacePoset` admits both a pulling simplex and a non-pulling subset of `top`. -/
private theorem squareFacePoset_nonvacuous :
    Nontrivial (Bool × Bool) ∧
      (∃ σ ⊆ squareFacePoset.top,
        squareFacePoset.IsPullingSimplex squareFacePoset.top σ) ∧
      (∃ τ ⊆ squareFacePoset.top,
        ¬ squareFacePoset.IsPullingSimplex squareFacePoset.top τ) :=
  ⟨inferInstance,
    ⟨{(false, false), (true, true)}, by decide, squareFacePoset_isPullingSimplex_diag⟩,
    ⟨{(false, true), (true, false)}, by decide,
      squareFacePoset_not_isPullingSimplex_antiDiag⟩⟩

end SquareWitness

end OrderedFacePoset

end

end PaperLib
