module

public import PaperLib.Combinatorics.Quiver.HigherRankGraph.Defs

/-!
# Higher-Rank Graphs: Commuting Squares, Local Convexity, and Edge-Level Non-Degeneracy

This module develops bi-coloured commuting squares
(`PaperLib.CategoryTheory.KGraph.CommutingSquare`), edge incidence in commuting squares
(`PaperLib.CategoryTheory.KGraph.CommutingSquare.containsEdge`), local convexity
(`PaperLib.CategoryTheory.KGraph.IsLocallyConvex`), vertex colour emission and reception sets
(`PaperLib.CategoryTheory.KGraph.emittedColors`, `PaperLib.CategoryTheory.KGraph.receivedColors`),
and edge-level non-degeneracy (`PaperLib.CategoryTheory.KGraph.IsEdgeNonDegenerate`), proving the
boxing criterion
(`PaperLib.CategoryTheory.KGraph.exists_square_iff_mem_emittedColors_or_receivedColors`)
and backward propagation of emitted colours along edges
(`PaperLib.CategoryTheory.KGraph.backward_propagation`).

## Main definitions

- `PaperLib.CategoryTheory.KGraph.CommutingSquare`: an `(i, j)`-square (`i ≠ j`) of degree
  `basisVec i + basisVec j`, with unique cofactorisations (`factorIJ`, `factorJI`), four sides,
  and edge membership `CommutingSquare.containsEdge`.
- `PaperLib.CategoryTheory.KGraph.IsLocallyConvex`: local convexity in the sense of
  Raeburn–Sims–Yeend, requiring that whenever edges of distinct colours `i ≠ j` share a range
  `v`, the source of the `i`-edge emits a `j`-edge.
- `PaperLib.CategoryTheory.KGraph.emittedColors`,
  `PaperLib.CategoryTheory.KGraph.receivedColors`: finite sets of colours emitted (`rge = v`) or
  received (`src = v`) at a vertex `v`.
- `PaperLib.CategoryTheory.KGraph.IsEdgeNonDegenerate`: edge-level non-degeneracy requiring every
  edge of colour `i` to lie in an `(i, j)`-square for every colour `j ≠ i`.

## Main results

- `PaperLib.CategoryTheory.KGraph.exists_square_iff_mem_emittedColors_or_receivedColors`: boxing
  criterion characterizing when an edge `e` of colour `i` lies in an `(i, j)`-square, and the
  resulting emission/reception union characterization of edge-level non-degeneracy
  (`isEdgeNonDegenerate_iff_emittedColors_union_receivedColors`).
- `PaperLib.CategoryTheory.KGraph.backward_propagation`: monotonicity of emitted colours along
  every edge (`insert i (emittedColors k e.src) ⊆ emittedColors k e.rge`).

## References

- I. Raeburn, A. Sims, and T. Yeend, *Higher-rank graphs and their C*-algebras*,
  Proc. Edinb. Math. Soc. 46 (2003), 99–115, DOI `10.1017/s0013091501000645`.
- C. Farthing, P. S. Muhly, and T. Yeend, *Higher-rank graph C*-algebras: an inverse semigroup
  and groupoid approach*, Semigroup Forum 71 (2005), 159–187, DOI `10.1007/s00233-005-0512-2`.
- R. Hazlewood, I. Raeburn, A. Sims, and S. B. G. Webster, *Remarks on some fundamental results
  about higher-rank graphs and their C*-algebras*, Proc. Edinb. Math. Soc. 56 (2013), 575–597,
  DOI `10.1017/s0013091512000338`.
-/

public section

open _root_.CategoryTheory

namespace PaperLib.CategoryTheory

namespace KGraph

universe v u

section CommutingSquareDef

/-- An **unfactored commuting `(i, j)`-square** (`i ≠ j`) in a $k$-graph `Λ`: a morphism
`hom : rge ⟶ src` of degree `basisVec i + basisVec j`. -/
@[ext]
structure CommutingSquare (k : ℕ) (Λ : Type u) [Category.{v} Λ] [KGraph k Λ]
    (i j : Fin k) : Type max u v where
  /-- Distinctness of the two edge colours `i ≠ j`. -/
  ne : i ≠ j
  /-- Top-left corner (range of the square). -/
  rge : Λ
  /-- Bottom-right corner (source of the square). -/
  src : Λ
  /-- Total morphism of degree `basisVec i + basisVec j`. -/
  hom : rge ⟶ src
  /-- Degree condition `degree hom = basisVec i + basisVec j`. -/
  degree_eq : degree (k := k) hom = basisVec i + basisVec j

end CommutingSquareDef

section Squares

variable {k : ℕ} {Λ : Type u} [Category.{v} Λ] [KGraph k Λ]

namespace CommutingSquare

/-- Unique `(i, j)`-factorisation `μ ≫ ν = sq.hom` of a commuting `(i, j)`-square `sq`. -/
noncomputable def factorIJ {i j : Fin k} (sq : CommutingSquare k Λ i j) :
    Σ v : Λ, (sq.rge ⟶ v) × (v ⟶ sq.src) :=
  (KGraph.factorisation sq.hom (basisVec i) (basisVec j) sq.degree_eq).choose

/-- Specification of `CommutingSquare.factorIJ`. -/
lemma factorIJ_spec {i j : Fin k} (sq : CommutingSquare k Λ i j) :
    degree (k := k) sq.factorIJ.2.1 = basisVec i ∧
      degree (k := k) sq.factorIJ.2.2 = basisVec j ∧
      sq.factorIJ.2.1 ≫ sq.factorIJ.2.2 = sq.hom :=
  (KGraph.factorisation sq.hom (basisVec i) (basisVec j) sq.degree_eq).choose_spec.1

/-- Uniqueness of `(i, j)`-factorisation of `sq.hom`. -/
lemma factorIJ_eq {i j : Fin k} (sq : CommutingSquare k Λ i j)
    {v : Λ} {μ : sq.rge ⟶ v} {ν : v ⟶ sq.src}
    (hμ : degree (k := k) μ = basisVec i) (hν : degree (k := k) ν = basisVec j)
    (hcomp : μ ≫ ν = sq.hom) :
    (⟨v, μ, ν⟩ : Σ w : Λ, (sq.rge ⟶ w) × (w ⟶ sq.src)) = sq.factorIJ :=
  (KGraph.factorisation sq.hom (basisVec i) (basisVec j) sq.degree_eq).choose_spec.2
    ⟨v, μ, ν⟩ ⟨hμ, hν, hcomp⟩

/-- Unique `(j, i)`-cofactorisation `ν' ≫ μ' = sq.hom` of a commuting `(i, j)`-square `sq`. -/
noncomputable def factorJI {i j : Fin k} (sq : CommutingSquare k Λ i j) :
    Σ v : Λ, (sq.rge ⟶ v) × (v ⟶ sq.src) :=
  (KGraph.factorisation sq.hom (basisVec j) (basisVec i)
    (sq.degree_eq.trans (add_comm _ _))).choose

/-- Specification of `CommutingSquare.factorJI`. -/
lemma factorJI_spec {i j : Fin k} (sq : CommutingSquare k Λ i j) :
    degree (k := k) sq.factorJI.2.1 = basisVec j ∧
      degree (k := k) sq.factorJI.2.2 = basisVec i ∧
      sq.factorJI.2.1 ≫ sq.factorJI.2.2 = sq.hom :=
  (KGraph.factorisation sq.hom (basisVec j) (basisVec i)
    (sq.degree_eq.trans (add_comm _ _))).choose_spec.1

/-- Uniqueness of `(j, i)`-cofactorisation of `sq.hom`. -/
lemma factorJI_eq {i j : Fin k} (sq : CommutingSquare k Λ i j)
    {v : Λ} {ν' : sq.rge ⟶ v} {μ' : v ⟶ sq.src}
    (hν' : degree (k := k) ν' = basisVec j) (hμ' : degree (k := k) μ' = basisVec i)
    (hcomp : ν' ≫ μ' = sq.hom) :
    (⟨v, ν', μ'⟩ : Σ w : Λ, (sq.rge ⟶ w) × (w ⟶ sq.src)) = sq.factorJI :=
  (KGraph.factorisation sq.hom (basisVec j) (basisVec i)
    (sq.degree_eq.trans (add_comm _ _))).choose_spec.2 ⟨v, ν', μ'⟩ ⟨hν', hμ', hcomp⟩

/-- The `i`-side `μ : sq.rge ⟶ _` exiting `sq.rge`. -/
noncomputable def sideIOut {i j : Fin k} (sq : CommutingSquare k Λ i j) : TotalHom Λ :=
  ⟨sq.rge, sq.factorIJ.1, sq.factorIJ.2.1⟩

/-- Definitional unfolding of `CommutingSquare.sideIOut`. -/
lemma sideIOut_def {i j : Fin k} (sq : CommutingSquare k Λ i j) :
    sq.sideIOut = ⟨sq.rge, sq.factorIJ.1, sq.factorIJ.2.1⟩ := by rfl

/-- The `j`-side `ν : _ ⟶ sq.src` entering `sq.src`. -/
noncomputable def sideJIn {i j : Fin k} (sq : CommutingSquare k Λ i j) : TotalHom Λ :=
  ⟨sq.factorIJ.1, sq.src, sq.factorIJ.2.2⟩

/-- Definitional unfolding of `CommutingSquare.sideJIn`. -/
lemma sideJIn_def {i j : Fin k} (sq : CommutingSquare k Λ i j) :
    sq.sideJIn = ⟨sq.factorIJ.1, sq.src, sq.factorIJ.2.2⟩ := by rfl

/-- The `j`-side `ν' : sq.rge ⟶ _` exiting `sq.rge`. -/
noncomputable def sideJOut {i j : Fin k} (sq : CommutingSquare k Λ i j) : TotalHom Λ :=
  ⟨sq.rge, sq.factorJI.1, sq.factorJI.2.1⟩

/-- Definitional unfolding of `CommutingSquare.sideJOut`. -/
lemma sideJOut_def {i j : Fin k} (sq : CommutingSquare k Λ i j) :
    sq.sideJOut = ⟨sq.rge, sq.factorJI.1, sq.factorJI.2.1⟩ := by rfl

/-- The `i`-side `μ' : _ ⟶ sq.src` entering `sq.src`. -/
noncomputable def sideIIn {i j : Fin k} (sq : CommutingSquare k Λ i j) : TotalHom Λ :=
  ⟨sq.factorJI.1, sq.src, sq.factorJI.2.2⟩

/-- Definitional unfolding of `CommutingSquare.sideIIn`. -/
lemma sideIIn_def {i j : Fin k} (sq : CommutingSquare k Λ i j) :
    sq.sideIIn = ⟨sq.factorJI.1, sq.src, sq.factorJI.2.2⟩ := by rfl

@[simp]
lemma degree_sideIOut {i j : Fin k} (sq : CommutingSquare k Λ i j) :
    sq.sideIOut.degree k = basisVec i := by
  rw [sideIOut_def, TotalHom.degree_mk]
  exact sq.factorIJ_spec.1

@[simp]
lemma degree_sideJIn {i j : Fin k} (sq : CommutingSquare k Λ i j) :
    sq.sideJIn.degree k = basisVec j := by
  rw [sideJIn_def, TotalHom.degree_mk]
  exact sq.factorIJ_spec.2.1

@[simp]
lemma degree_sideJOut {i j : Fin k} (sq : CommutingSquare k Λ i j) :
    sq.sideJOut.degree k = basisVec j := by
  rw [sideJOut_def, TotalHom.degree_mk]
  exact sq.factorJI_spec.1

@[simp]
lemma degree_sideIIn {i j : Fin k} (sq : CommutingSquare k Λ i j) :
    sq.sideIIn.degree k = basisVec i := by
  rw [sideIIn_def, TotalHom.degree_mk]
  exact sq.factorJI_spec.2.1

/-- An edge `e : TotalHom Λ` **lies in** (borders) the commuting `(i, j)`-square `sq` if it equals
one of the four sides `sideIOut`, `sideJIn`, `sideJOut`, or `sideIIn`. -/
def containsEdge {i j : Fin k} (sq : CommutingSquare k Λ i j) (e : TotalHom Λ) : Prop :=
  e = sq.sideIOut ∨ e = sq.sideJIn ∨ e = sq.sideJOut ∨ e = sq.sideIIn

/-- Characterization of `CommutingSquare.containsEdge`. -/
@[simp, grind =]
lemma containsEdge_iff {i j : Fin k} (sq : CommutingSquare k Λ i j) (e : TotalHom Λ) :
    sq.containsEdge e ↔
      e = sq.sideIOut ∨ e = sq.sideJIn ∨ e = sq.sideJOut ∨ e = sq.sideIIn := Iff.rfl

/-- An edge of colour `i` lies in an `(i, j)`-square `sq` (`i ≠ j`) if and only if it equals
`sq.sideIOut` or `sq.sideIIn`. -/
theorem containsEdge_iff_sideI_of_degree {i j : Fin k} (sq : CommutingSquare k Λ i j)
    {e : TotalHom Λ} (he : e.degree k = basisVec i) :
    sq.containsEdge e ↔ e = sq.sideIOut ∨ e = sq.sideIIn := by
  rw [containsEdge_iff]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exfalso
      have hdeg := congrArg (TotalHom.degree k) h
      rw [he, degree_sideJIn, basisVec_inj] at hdeg
      exact sq.ne hdeg
    · exfalso
      have hdeg := congrArg (TotalHom.degree k) h
      rw [he, degree_sideJOut, basisVec_inj] at hdeg
      exact sq.ne hdeg
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))

end CommutingSquare

variable (k Λ) in
/-- A $k$-graph `Λ` is **locally convex** (Raeburn–Sims–Yeend) if for every pair of distinct
colours `i ≠ j` and any edges `e : v ⟶ w₁` of degree `basisVec i` and `f : v ⟶ w₂` of degree
`basisVec j` sharing a range `v`, there exists an edge exiting `w₁` of degree `basisVec j`
(and by symmetry in `i ≠ j`, an edge exiting `w₂` of degree `basisVec i`). -/
def IsLocallyConvex : Prop :=
  ∀ {i j : Fin k}, i ≠ j → ∀ {v w₁ w₂ : Λ} (e : v ⟶ w₁) (f : v ⟶ w₂),
    degree (k := k) e = basisVec i → degree (k := k) f = basisVec j →
      ∃ (d : Λ) (f' : w₁ ⟶ d), degree (k := k) f' = basisVec j

/-- Characterization of `KGraph.IsLocallyConvex`. -/
@[grind =]
lemma isLocallyConvex_iff :
    IsLocallyConvex k Λ ↔
      ∀ {i j : Fin k}, i ≠ j → ∀ {v w₁ w₂ : Λ} (e : v ⟶ w₁) (f : v ⟶ w₂),
        degree (k := k) e = basisVec i → degree (k := k) f = basisVec j →
          ∃ (d : Λ) (f' : w₁ ⟶ d), degree (k := k) f' = basisVec j := Iff.rfl

variable (k) in
/-- The finite set `emittedColors k v` of colours emitted at vertex `v`
(`{i | ∃ w e, d(e) = ε_i}`). -/
noncomputable def emittedColors (v : Λ) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i ↦ ∃ (w : Λ) (e : v ⟶ w), degree (k := k) e = basisVec i

/-- Membership characterization for `KGraph.emittedColors`. -/
@[grind =]
lemma mem_emittedColors_iff {v : Λ} {i : Fin k} :
    i ∈ emittedColors k v ↔ ∃ (w : Λ) (e : v ⟶ w), degree (k := k) e = basisVec i := by
  classical
  unfold emittedColors
  simp

/-- Emission-set characterization of `KGraph.IsLocallyConvex`: for all `i ≠ j` and edges
`e : v ⟶ w₁` of degree `basisVec i` and `f : v ⟶ w₂` of degree `basisVec j`, `w₁` emits colour
`j`. -/
theorem isLocallyConvex_iff_emittedColors :
    IsLocallyConvex k Λ ↔
      ∀ {i j : Fin k}, i ≠ j → ∀ {v w₁ w₂ : Λ} (e : v ⟶ w₁) (f : v ⟶ w₂),
        degree (k := k) e = basisVec i → degree (k := k) f = basisVec j →
          j ∈ emittedColors k w₁ := by
  simp only [isLocallyConvex_iff, mem_emittedColors_iff]

variable (k) in
/-- The finite set `receivedColors k v` of colours received at vertex `v`
(`{i | ∃ u e, d(e) = ε_i}`). -/
noncomputable def receivedColors (v : Λ) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i ↦ ∃ (u : Λ) (e : u ⟶ v), degree (k := k) e = basisVec i

/-- Membership characterization for `KGraph.receivedColors`. -/
@[grind =]
lemma mem_receivedColors_iff {v : Λ} {i : Fin k} :
    i ∈ receivedColors k v ↔ ∃ (u : Λ) (e : u ⟶ v), degree (k := k) e = basisVec i := by
  classical
  unfold receivedColors
  simp

variable (k Λ) in
/-- A $k$-graph `Λ` is **edge-level non-degenerate** if every colour-`i` edge lies in some
commuting `(i, j)`-square for every other colour `j ≠ i`. -/
def IsEdgeNonDegenerate : Prop :=
  ∀ {i j : Fin k}, i ≠ j → ∀ (e : TotalHom Λ), e.degree k = basisVec i →
    ∃ sq : CommutingSquare k Λ i j, sq.containsEdge e

/-- Characterization of `KGraph.IsEdgeNonDegenerate`. -/
@[grind =]
lemma isEdgeNonDegenerate_iff :
    IsEdgeNonDegenerate k Λ ↔
      ∀ {i j : Fin k}, i ≠ j → ∀ (e : TotalHom Λ), e.degree k = basisVec i →
        ∃ sq : CommutingSquare k Λ i j, sq.containsEdge e := Iff.rfl

/-- **Boxing criterion**: an edge `e` of colour `i` lies in a commuting `(i, j)`-square
(`i ≠ j`) if and only if `j` is emitted at `e.src` or received at `e.rge`. -/
theorem exists_square_iff_mem_emittedColors_or_receivedColors {i j : Fin k} (hij : i ≠ j)
    {e : TotalHom Λ} (he : e.degree k = basisVec i) :
    (∃ sq : CommutingSquare k Λ i j, sq.containsEdge e) ↔
      j ∈ emittedColors k e.src ∨ j ∈ receivedColors k e.rge := by
  constructor
  · rintro ⟨sq, hmem⟩
    rw [sq.containsEdge_iff_sideI_of_degree he] at hmem
    rcases hmem with rfl | rfl
    · left
      exact mem_emittedColors_iff.mpr
        ⟨sq.src, sq.factorIJ.2.2, sq.factorIJ_spec.2.1⟩
    · right
      exact mem_receivedColors_iff.mpr
        ⟨sq.rge, sq.factorJI.2.1, sq.factorJI_spec.1⟩
  · rintro (hjE | hjR)
    · obtain ⟨x, ν, hν⟩ := mem_emittedColors_iff.mp hjE
      let sq : CommutingSquare k Λ i j :=
        { ne := hij
          rge := e.rge
          src := x
          hom := e.hom ≫ ν
          degree_eq := by rw [degree_comp', ← TotalHom.degree_def, he, hν] }
      refine ⟨sq, (sq.containsEdge_iff_sideI_of_degree he).mpr (Or.inl ?_)⟩
      have hfac := sq.factorIJ_eq ((TotalHom.degree_def k e).symm.trans he) hν rfl
      cases e with | mk r s eh =>
      dsimp [CommutingSquare.sideIOut]
      rw [← hfac]
    · obtain ⟨u, ν', hν'⟩ := mem_receivedColors_iff.mp hjR
      let sq : CommutingSquare k Λ i j :=
        { ne := hij
          rge := u
          src := e.src
          hom := ν' ≫ e.hom
          degree_eq := by rw [degree_comp', hν', ← TotalHom.degree_def, he, add_comm] }
      refine ⟨sq, (sq.containsEdge_iff_sideI_of_degree he).mpr (Or.inr ?_)⟩
      have hfac := sq.factorJI_eq hν' ((TotalHom.degree_def k e).symm.trans he) rfl
      cases e with | mk r s eh =>
      dsimp [CommutingSquare.sideIIn]
      rw [← hfac]

/-- Emission/reception characterization of edge-level non-degeneracy: `Λ` is edge-level
non-degenerate if and only if for every colour-`i` edge `e`,
`Finset.univ.erase i ⊆ emittedColors k e.src ∪ receivedColors k e.rge`. -/
theorem isEdgeNonDegenerate_iff_emittedColors_union_receivedColors :
    IsEdgeNonDegenerate k Λ ↔
      ∀ {i : Fin k} (e : TotalHom Λ), e.degree k = basisVec i →
        Finset.univ.erase i ⊆ emittedColors k e.src ∪ receivedColors k e.rge := by
  constructor
  · intro hnd i e he j hj
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    obtain ⟨sq, hsq⟩ := hnd hne e he
    rw [Finset.mem_union]
    exact (exists_square_iff_mem_emittedColors_or_receivedColors hne he).mp ⟨sq, hsq⟩
  · intro hsub i j hij e he
    have hj : j ∈ emittedColors k e.src ∪ receivedColors k e.rge :=
      hsub e he (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    rw [Finset.mem_union] at hj
    exact (exists_square_iff_mem_emittedColors_or_receivedColors hij he).mpr hj

/-- **Backward propagation**: for every edge `e : v ⟶ w` of colour `i`, the set of colours
emitted at its range `v` contains both `i` and every colour emitted at its source `w`. -/
theorem backward_propagation {v w : Λ} {i : Fin k} (e : v ⟶ w)
    (he : degree (k := k) e = basisVec i) :
    insert i (emittedColors k w) ⊆ emittedColors k v := by
  intro j hj
  rw [Finset.mem_insert] at hj
  rcases hj with rfl | hjw
  · exact mem_emittedColors_iff.mpr ⟨w, e, he⟩
  · by_cases hji : j = i
    · subst hji
      exact mem_emittedColors_iff.mpr ⟨w, e, he⟩
    · obtain ⟨x, ν, hν⟩ := mem_emittedColors_iff.mp hjw
      have hdeg : degree (k := k) (e ≫ ν) = basisVec j + basisVec i := by
        rw [degree_comp', he, hν, add_comm]
      obtain ⟨⟨y, ν', μ'⟩, ⟨hν', _, _⟩, _⟩ :=
        KGraph.factorisation (e ≫ ν) (basisVec j) (basisVec i) hdeg
      exact mem_emittedColors_iff.mpr ⟨y, ν', hν'⟩

/-- Pointwise backward-propagation implication for a single colour `j`. -/
lemma mem_emittedColors_rge_of_mem_src {v w : Λ} {i j : Fin k} (e : v ⟶ w)
    (he : degree (k := k) e = basisVec i) (hj : j ∈ emittedColors k w) :
    j ∈ emittedColors k v :=
  backward_propagation e he (Finset.mem_insert_of_mem hj)

end Squares

end KGraph

end PaperLib.CategoryTheory

end
