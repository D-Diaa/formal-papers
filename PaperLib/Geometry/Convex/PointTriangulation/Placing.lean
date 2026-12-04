module

public import PaperLib.Geometry.Convex.PointTriangulation.Basic
public import TauCeti.Analysis.Convex.SimplicialComplex.Cone

import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Join
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
import TauCeti.Analysis.Convex.SimplicialComplex.Glue

/-!
# Beneath–Beyond Placing Extensions, Visibility, and Carathéodory's Theorem

This module develops point-to-complex visibility, single-point and finite-set beneath–beyond
placing extensions of point-set triangulations in arbitrary real normed spaces (without finite
dimensionality), unconditional existence of point-set triangulations for finite subsets of real
normed spaces, Carathéodory's convex-hull theorem in finite-dimensional real normed spaces, and
one-dimensional exterior-ordering and interior-obstruction benchmarks on `ℝ`. All results are
proved under standard Lean axioms.

## Main definitions

- **Visibility and visible subcomplexes** (`namespace PaperLib.Geometry.SimplicialComplex`):
  - `PaperLib.Geometry.SimplicialComplex.IsVisibleFrom`,
    `PaperLib.Geometry.SimplicialComplex.visibleFaces`,
    `PaperLib.Geometry.SimplicialComplex.visibleSubcomplex`
- **Single-point beneath–beyond placing complex**:
  - `PaperLib.Geometry.SimplicialComplex.placingInsert`
- **Convex-cone dominance partial order**:
  - `PaperLib.Geometry.SimplicialComplex.ConeDominates`
- **One-dimensional benchmark triangulation**:
  - `PaperLib.Geometry.SimplicialComplex.twoPointSegmentTriangulation`

## Main results

- **Visibility and visible subcomplex API**:
  - `PaperLib.Geometry.SimplicialComplex.isVisibleFrom_def`,
    `PaperLib.Geometry.SimplicialComplex.isVisibleFrom_iff`,
    `PaperLib.Geometry.SimplicialComplex.IsVisibleFrom.mem`,
    `PaperLib.Geometry.SimplicialComplex.IsVisibleFrom.eq_of_mem_segment`
  - `PaperLib.Geometry.SimplicialComplex.visibleFaces_def`,
    `PaperLib.Geometry.SimplicialComplex.mem_visibleFaces_iff`,
    `PaperLib.Geometry.SimplicialComplex.visibleFaces_subset_faces`
  - `PaperLib.Geometry.SimplicialComplex.visibleSubcomplex_def`,
    `PaperLib.Geometry.SimplicialComplex.visibleSubcomplex_le`,
    `PaperLib.Geometry.SimplicialComplex.faces_visibleSubcomplex`,
    `PaperLib.Geometry.SimplicialComplex.finite_faces_visibleSubcomplex`,
    `PaperLib.Geometry.SimplicialComplex.isConeApex_visibleSubcomplex`
- **Visibility propagation across convex-complex simplices**:
  - `PaperLib.Geometry.SimplicialComplex.isVisibleFrom_convexHull_of_mem_intrinsicInterior`,
    `PaperLib.Geometry.SimplicialComplex.mem_visibleFaces_of_mem_intrinsicInterior`
- **Single-point beneath–beyond placing extension**:
  - `PaperLib.Geometry.SimplicialComplex.mem_placingInsert_faces_iff`,
    `PaperLib.Geometry.SimplicialComplex.le_placingInsert`,
    `PaperLib.Geometry.SimplicialComplex.finite_faces_placingInsert`,
    `PaperLib.Geometry.SimplicialComplex.vertices_placingInsert`,
    `PaperLib.Geometry.SimplicialComplex.isPointTriangulation_placingInsert`,
    `PaperLib.Geometry.SimplicialComplex.exists_isPointTriangulation_insert_of_notMem`
- **Convex-cone dominance and finite exterior-set placing extensions**:
  - `PaperLib.Geometry.SimplicialComplex.coneDominates_def`,
    `PaperLib.Geometry.SimplicialComplex.coneDominates_iff`,
    `PaperLib.Geometry.SimplicialComplex.coneDominates_refl`,
    `PaperLib.Geometry.SimplicialComplex.coneDominates_trans`,
    `PaperLib.Geometry.SimplicialComplex.coneDominates_antisymm`
  - `PaperLib.Geometry.SimplicialComplex.exists_isPointTriangulation_union_of_disjoint`,
    `PaperLib.Geometry.SimplicialComplex.exists_isPointTriangulation`
- **Carathéodory's theorem via point-set triangulations**:
  - `PaperLib.Geometry.SimplicialComplex.exists_affineIndependent_finset_mem_convexHull`,
    `PaperLib.Geometry.SimplicialComplex.exists_mem_convexHull_range_of_isPointTriangulation`
- **One-dimensional benchmarks and sharpness witnesses**:
  - `PaperLib.Geometry.SimplicialComplex.coneDominates_zero_one_two`,
    `PaperLib.Geometry.SimplicialComplex.not_coneDominates_zero_two_one`,
    `PaperLib.Geometry.SimplicialComplex.twoPointSegmentTriangulation_def`,
    `PaperLib.Geometry.SimplicialComplex.faces_twoPointSegmentTriangulation`,
    `PaperLib.Geometry.SimplicialComplex.isPointTriangulation_twoPointSegmentTriangulation`,
    `PaperLib.Geometry.SimplicialComplex.one_mem_convexHull_zero_two`,
    `PaperLib.Geometry.SimplicialComplex.not_exists_le_and_isPointTriangulation_zero_one_two`

## References

- H. Edelsbrunner, *Algorithms in Combinatorial Geometry*, Springer (1987),
  DOI `10.1007/978-3-642-61568-9`.
- G. M. Ziegler, *Lectures on Polytopes*, Springer (1995), DOI `10.1007/978-1-4613-8431-1`.
- J. Matoušek, *Lectures on Discrete Geometry*, Springer (2002), ISBN `978-0-387-95373-1`,
  DOI `10.1007/978-1-4613-0039-7`.
- D. Avis and K. Fukuda, "A pivoting algorithm for convex hulls and vertex enumeration of
  arrangements and polyhedra", *Proceedings of the Seventh Annual Symposium on Computational
  Geometry* (1991), DOI `10.1145/109648.109659`.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press (1970), ISBN `0-691-08069-0`,
  DOI `10.1515/9781400873173`.
-/

public section

open Set TauCeti

namespace PaperLib.Geometry.SimplicialComplex

open _root_.Geometry (SimplicialComplex)
open _root_.Geometry.SimplicialComplex

/-! ### Visible points, visible faces, and the visible subcomplex -/

section VisibilityModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A point $y \in C$ in a real vector space $E$ is **visible from** $p \in E$ relative to
$C \subseteq E$ if $y \in C$ and the closed segment $[p, y]$ meets $C$ solely at $y$. -/
@[expose]
def IsVisibleFrom (C : Set E) (p y : E) : Prop :=
  y ∈ C ∧ ∀ x ∈ C, x ∈ segment ℝ p y → x = y

/-- Definitional unfolding of `IsVisibleFrom`. -/
theorem isVisibleFrom_def (C : Set E) (p y : E) :
    IsVisibleFrom C p y = (y ∈ C ∧ ∀ x ∈ C, x ∈ segment ℝ p y → x = y) :=
  rfl

/-- Logical characterization of `IsVisibleFrom`. -/
@[grind =]
theorem isVisibleFrom_iff {C : Set E} {p y : E} :
    IsVisibleFrom C p y ↔ y ∈ C ∧ ∀ x ∈ C, x ∈ segment ℝ p y → x = y :=
  Iff.rfl

/-- Every point visible from $p$ relative to $C$ belongs to $C$. -/
theorem IsVisibleFrom.mem {C : Set E} {p y : E} (h : IsVisibleFrom C p y) : y ∈ C :=
  h.1

/-- If $y$ is visible from $p$ relative to $C$, any point $x \in C$ lying on `segment ℝ p y`
equals $y$. -/
theorem IsVisibleFrom.eq_of_mem_segment {C : Set E} {p y x : E} (h : IsVisibleFrom C p y)
    (hxC : x ∈ C) (hx : x ∈ segment ℝ p y) : x = y :=
  h.2 x hxC hx

/-- The set of **visible faces** of a geometric simplicial complex $K$ from a point $p \in E$:
those faces $s \in K.\mathrm{faces}$ such that every point of $\mathrm{conv}(s)$ is visible from
$p$ relative to $K.\mathrm{space}$. -/
@[expose]
def visibleFaces (K : SimplicialComplex ℝ E) (p : E) : Set (Finset E) :=
  {s ∈ K.faces | ∀ y ∈ convexHull ℝ (s : Set E), IsVisibleFrom K.space p y}

/-- Definitional unfolding of `visibleFaces`. -/
theorem visibleFaces_def (K : SimplicialComplex ℝ E) (p : E) :
    visibleFaces K p =
      {s ∈ K.faces | ∀ y ∈ convexHull ℝ (s : Set E), IsVisibleFrom K.space p y} :=
  rfl

/-- Membership characterization for `visibleFaces`. -/
@[grind =]
theorem mem_visibleFaces_iff {K : SimplicialComplex ℝ E} {p : E} {s : Finset E} :
    s ∈ visibleFaces K p ↔
      s ∈ K.faces ∧ ∀ y ∈ convexHull ℝ (s : Set E), IsVisibleFrom K.space p y :=
  Iff.rfl

/-- Every visible face of $K$ from $p$ is a face of $K$. -/
theorem visibleFaces_subset_faces (K : SimplicialComplex ℝ E) (p : E) :
    visibleFaces K p ⊆ K.faces :=
  fun _ hs ↦ hs.1

/-- The **visible subcomplex** of a geometric simplicial complex $K$ from a point $p \in E$,
consisting of all faces $s \in K.\mathrm{faces}$ whose convex hulls are pointwise visible from $p$
relative to $K.\mathrm{space}$. -/
@[expose]
def visibleSubcomplex (K : SimplicialComplex ℝ E) (p : E) : SimplicialComplex ℝ E where
  faces := visibleFaces K p
  isRelLowerSet_faces := by
    rintro s ⟨hs, hvis⟩
    exact ⟨K.nonempty_of_mem_faces hs, fun t hts ht ↦
      ⟨K.down_closed hs hts ht,
        fun y hy ↦ hvis y (convexHull_mono (Finset.coe_subset.2 hts) hy)⟩⟩
  indep hs := K.indep hs.1
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1

/-- Definitional characterization of `visibleSubcomplex` via its face set `visibleFaces`. -/
theorem visibleSubcomplex_def (K : SimplicialComplex ℝ E) (p : E) :
    (visibleSubcomplex K p).faces = visibleFaces K p :=
  rfl

/-- The visible subcomplex `visibleSubcomplex K p` is a subcomplex of `K`. -/
theorem visibleSubcomplex_le (K : SimplicialComplex ℝ E) (p : E) :
    visibleSubcomplex K p ≤ K :=
  fun _ hs ↦ hs.1

/-- The faces of `visibleSubcomplex K p` are `visibleFaces K p`. -/
@[simp, grind =]
theorem faces_visibleSubcomplex (K : SimplicialComplex ℝ E) (p : E) :
    (visibleSubcomplex K p).faces = visibleFaces K p :=
  rfl

/-- If $K$ has finitely many faces, then `visibleSubcomplex K p` has finitely many faces. -/
theorem finite_faces_visibleSubcomplex {K : SimplicialComplex ℝ E} (hfin : K.faces.Finite)
    (p : E) :
    (visibleSubcomplex K p).faces.Finite :=
  hfin.subset (visibleSubcomplex_le K p)

/-- Whenever $p \notin K.\mathrm{space}$, $p$ is a valid cone apex for `visibleSubcomplex K p`. -/
theorem isConeApex_visibleSubcomplex (K : SimplicialComplex ℝ E) {p : E} (hp : p ∉ K.space) :
    (visibleSubcomplex K p).IsConeApex p where
  notMem_space hp_vis := hp (space_mono (visibleSubcomplex_le K p) hp_vis)
  eq_of_mem_segment x y hx hy hxy := by
    have hxK : x ∈ K.space := space_mono (visibleSubcomplex_le K p) hx
    obtain ⟨s, hs, hys⟩ := mem_space_iff.1 hy
    exact (hs.2 y hys).eq_of_mem_segment hxK hxy

end VisibilityModule

/-! ### Visibility propagation across simplices of convex complexes -/

section VisibilityPropagation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Visibility propagation across a simplex in a convex set**: if $C \subseteq E$ is convex in a
real normed space $E$, $\mathrm{conv}(s) \subseteq C$ for a finite set $s$, $p \notin C$, and some
point $y_0 \in \mathrm{relint}(\mathrm{conv}(s))$ is visible from $p$ relative to $C$, then every
point $y \in \mathrm{conv}(s)$ is visible from $p$ relative to $C$. -/
theorem isVisibleFrom_convexHull_of_mem_intrinsicInterior {C : Set E} (hC : Convex ℝ C)
    {s : Finset E} (hsC : convexHull ℝ (s : Set E) ⊆ C) {p y₀ : E} (hp : p ∉ C)
    (hy₀ : y₀ ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hvis : IsVisibleFrom C p y₀) :
    ∀ y ∈ convexHull ℝ (s : Set E), IsVisibleFrom C p y := by
  intro y hy
  refine ⟨hsC hy, fun x hxC hx_seg ↦ ?_⟩
  by_contra hxy
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx_seg
  have ha_pos : 0 < a := ha.lt_of_ne' fun ha0 ↦ by
    subst ha0
    rw [zero_add] at hab
    subst hab
    exact hxy (by simp)
  have hb_pos : 0 < b := hb.lt_of_ne' fun hb0 ↦ by
    subst hb0
    rw [add_zero] at hab
    subst hab
    exact hp (by simpa using hxC)
  have hv : y₀ - y ∈ (affineSpan ℝ (convexHull ℝ (s : Set E))).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hy₀) hy
  obtain ⟨ε, hε_mem, hε_pos⟩ :=
    (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hy₀ hv).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  replace hε_pos : 0 < ε := mem_Ioi.1 hε_pos
  set y₁ : E := y₀ + ε • (y₀ - y)
  have hy₁C : y₁ ∈ C := hsC hε_mem
  have hden_pos : 0 < b + ε := add_pos hb_pos hε_pos
  set u : ℝ := ε * a / (b + ε)
  set v : ℝ := b * (1 + ε) / (b + ε)
  have hu_pos : 0 < u := div_pos (mul_pos hε_pos ha_pos) hden_pos
  have hv_nn : 0 ≤ v := div_nonneg (mul_nonneg hb_pos.le (by linarith)) hden_pos.le
  have huv : u + v = 1 := by
    dsimp [u, v]
    field_simp [hden_pos.ne']
    nlinarith [hab]
  set z : E := (ε / (b + ε)) • (a • p + b • y) + (b / (b + ε)) • y₁
  have hzC : z ∈ C := hC hxC hy₁C (div_nonneg hε_pos.le hden_pos.le)
    (div_nonneg hb_pos.le hden_pos.le) (by field_simp [hden_pos.ne']; ring)
  have hz_eq : z = u • p + v • y₀ := by
    dsimp [z, y₁, u, v]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    module
  have hz_seg : z ∈ segment ℝ p y₀ := ⟨u, v, hu_pos.le, hv_nn, huv, hz_eq.symm⟩
  have hzy₀ : z = y₀ := hvis.eq_of_mem_segment hzC hz_seg
  have hdiff : u • (p - y₀) = 0 := by
    have hv_eq : v = 1 - u := by linarith
    have h1 : u • p + (1 - u) • y₀ = y₀ := by rw [← hv_eq, ← hz_eq, hzy₀]
    calc u • (p - y₀) = (u • p + (1 - u) • y₀) - y₀ := by module
      _ = 0 := sub_eq_zero.2 h1
  have hpy₀ : p = y₀ := sub_eq_zero.1 ((smul_eq_zero.1 hdiff).resolve_left hu_pos.ne')
  exact hp (hpy₀ ▸ hvis.mem)

/-- If $K.\mathrm{space}$ is convex, $p \notin K.\mathrm{space}$, $s \in K.\mathrm{faces}$, and
some relative-interior point $y_0 \in \mathrm{relint}(\mathrm{conv}(s))$ is visible from $p$
relative to $K.\mathrm{space}$, then $s \in K.\mathrm{visibleFaces}\,p$. -/
theorem mem_visibleFaces_of_mem_intrinsicInterior {K : SimplicialComplex ℝ E}
    (hK : Convex ℝ K.space) {p y₀ : E} (hp : p ∉ K.space) {s : Finset E} (hs : s ∈ K.faces)
    (hy₀ : y₀ ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hvis : IsVisibleFrom K.space p y₀) :
    s ∈ visibleFaces K p :=
  ⟨hs, isVisibleFrom_convexHull_of_mem_intrinsicInterior hK (K.convexHull_subset_space hs) hp hy₀
    hvis⟩

end VisibilityPropagation

/-! ### Single-point beneath–beyond placing extension -/

section PlacingInsertModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma cone_visibleSubcomplex_inter_subset [DecidableEq E] {K : SimplicialComplex ℝ E}
    {p : E} (hp : p ∉ K.space) {s t : Finset E}
    (hs : s ∈ ((visibleSubcomplex K p).cone p (isConeApex_visibleSubcomplex K hp)).faces)
    (ht : t ∈ K.faces) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆ convexHull ℝ (s ∩ t : Set E) := by
  rintro x ⟨hxs, hxt⟩
  have hxK : x ∈ K.space := K.convexHull_subset_space ht hxt
  have hxs_ins : x ∈ convexHull ℝ (insert p (s.erase p : Set E)) := by
    refine convexHull_mono ?_ hxs
    rw [← Finset.coe_insert]
    exact_mod_cast Finset.insert_erase_subset p s
  rcases mem_convexHull_insert.1 hxs_ins with rfl | ⟨y, hy, hxy⟩
  · exact (hp hxK).elim
  · rcases (mem_cone_faces (isConeApex_visibleSubcomplex K hp)).1 hs with ⟨-, h0 | hvis⟩
    · simp [h0] at hy
    · have hxy_eq : x = y := (hvis.2 y hy).eq_of_mem_segment hxK hxy
      rw [hxy_eq] at hxt ⊢
      refine convexHull_mono ?_ (K.inter_subset_convexHull hvis.1 ht ⟨hy, hxt⟩)
      exact Set.inter_subset_inter_left _ (Finset.coe_subset.2 (Finset.erase_subset p s))

private noncomputable def placingPiece (K : SimplicialComplex ℝ E) (p : E) (hp : p ∉ K.space) :
    Bool → SimplicialComplex ℝ E
  | false => K
  | true => by
    classical exact (visibleSubcomplex K p).cone p (isConeApex_visibleSubcomplex K hp)

private lemma placingPiece_compat (K : SimplicialComplex ℝ E) (p : E) (hp : p ∉ K.space)
    (i j : Bool) ⦃s t : Finset E⦄ (hs : s ∈ (placingPiece K p hp i).faces)
    (ht : t ∈ (placingPiece K p hp j).faces) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆ convexHull ℝ (s ∩ t : Set E) := by
  classical
  cases i <;> cases j
  · exact K.inter_subset_convexHull hs ht
  · rw [Set.inter_comm, Set.inter_comm (s : Set E)]
    exact cone_visibleSubcomplex_inter_subset hp ht hs
  · exact cone_visibleSubcomplex_inter_subset hp hs ht
  · exact ((visibleSubcomplex K p).cone p
      (isConeApex_visibleSubcomplex K hp)).inter_subset_convexHull hs ht

/-- **Single-point beneath–beyond placing complex**: given a geometric simplicial complex $K$ in a
real vector space $E$ and a point $p \notin K.\mathrm{space}$, `placingInsert K p hp` glues $K$
with the cone from $p$ over `visibleSubcomplex K p`. -/
noncomputable def placingInsert (K : SimplicialComplex ℝ E) (p : E) (hp : p ∉ K.space) :
    SimplicialComplex ℝ E :=
  glue (placingPiece K p hp) (placingPiece_compat K p hp)

/-- Face membership characterization for `placingInsert K p hp`: a finset $s$ is a face of
`placingInsert K p hp` if and only if $s \in K.\mathrm{faces}$, $(s : \mathrm{Set}\,E) = \{p\}$, or
$(s : \mathrm{Set}\,E) = \mathrm{insert}\,p\,(t : \mathrm{Set}\,E)$ for some visible face
$t \in K.\mathrm{visibleFaces}\,p$. -/
theorem mem_placingInsert_faces_iff {K : SimplicialComplex ℝ E} {p : E} (hp : p ∉ K.space)
    {s : Finset E} :
    s ∈ (placingInsert K p hp).faces ↔
      s ∈ K.faces ∨ (s : Set E) = {p} ∨
        ∃ t ∈ visibleFaces K p, (s : Set E) = insert p (t : Set E) := by
  classical
  rw [placingInsert, mem_glue_faces]
  simp only [Bool.exists_bool, placingPiece, mem_cone_faces, faces_visibleSubcomplex]
  constructor
  · rintro (hsK | ⟨hs_ne, h0 | hvis⟩)
    · exact .inl hsK
    · refine .inr (.inl (Subset.antisymm ?_ ?_))
      · intro x hx
        by_cases hxp : x = p
        · exact mem_singleton_iff.2 hxp
        · have hx_er : x ∈ s.erase p := Finset.mem_erase.2 ⟨hxp, hx⟩
          simp [h0] at hx_er
      · obtain ⟨x, hx⟩ := hs_ne
        have hxp : x = p := by
          by_contra hne
          have hx_er : x ∈ s.erase p := Finset.mem_erase.2 ⟨hne, hx⟩
          simp [h0] at hx_er
        exact singleton_subset_iff.2 (hxp ▸ hx)
    · by_cases hps : p ∈ s
      · refine .inr (.inr ⟨s.erase p, hvis, ?_⟩)
        rw [← Finset.coe_insert, Finset.insert_erase hps]
      · rw [Finset.erase_eq_of_notMem hps] at hvis
        exact .inl hvis.1
  · rintro (hsK | hsp | ⟨t, ht_vis, hst⟩)
    · exact .inl hsK
    · have hs_eq : s = {p} := Finset.coe_inj.1 (by simpa using hsp)
      exact .inr ⟨by simp [hs_eq], .inl (by simp [hs_eq])⟩
    · have hs_eq : s = insert p t := Finset.coe_inj.1 (by simpa using hst)
      rw [hs_eq]
      exact .inr ((mem_cone_faces (isConeApex_visibleSubcomplex K hp)).1
        (insert_mem_cone_faces (isConeApex_visibleSubcomplex K hp) ht_vis))

/-- `K` is a subcomplex of `placingInsert K p hp`. -/
theorem le_placingInsert (K : SimplicialComplex ℝ E) (p : E) (hp : p ∉ K.space) :
    K ≤ placingInsert K p hp :=
  le_glue (placingPiece_compat K p hp) false

/-- If `K` has finitely many faces, then `placingInsert K p hp` has finitely many faces. -/
theorem finite_faces_placingInsert {K : SimplicialComplex ℝ E} {p : E} (hp : p ∉ K.space)
    (hfin : K.faces.Finite) :
    (placingInsert K p hp).faces.Finite := by
  classical
  have hfaces : (placingInsert K p hp).faces = ⋃ b : Bool, (placingPiece K p hp b).faces := by
    ext s
    simp [placingInsert, mem_glue_faces]
  rw [hfaces]
  refine finite_iUnion fun b ↦ ?_
  cases b
  · exact hfin
  · dsimp [placingPiece]
    exact (finite_faces_cone_iff (isConeApex_visibleSubcomplex K hp)).2
      (finite_faces_visibleSubcomplex hfin p)

/-- The vertex set of `placingInsert K p hp` is `insert p K.vertices`. -/
@[simp, grind =]
theorem vertices_placingInsert (K : SimplicialComplex ℝ E) (p : E) (hp : p ∉ K.space) :
    (placingInsert K p hp).vertices = insert p K.vertices := by
  classical
  rw [placingInsert, vertices_glue]
  ext x
  simp only [mem_iUnion, Bool.exists_bool, placingPiece, vertices_cone, mem_insert_iff]
  refine ⟨?_, ?_⟩
  · rintro (hxK | rfl | hx_vis)
    · exact .inr hxK
    · exact .inl rfl
    · exact .inr (visibleSubcomplex_le K p hx_vis)
  · rintro (rfl | hxK)
    · exact .inr (.inl rfl)
    · exact .inl hxK

end PlacingInsertModule

section PlacingInsertNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Single-point beneath–beyond placing extension theorem**: if $K$ is a point-set triangulation
of $V \subseteq E$ in a real normed space and $p \notin \mathrm{conv}(V)$, then
`placingInsert K p _` is a point-set triangulation of `insert p V` containing $K$ as a
subcomplex. -/
theorem isPointTriangulation_placingInsert {K : SimplicialComplex ℝ E} {V : Set E} {p : E}
    (hK : IsPointTriangulation K V) (hp : p ∉ convexHull ℝ V) :
    IsPointTriangulation (placingInsert K p (hK.space_eq.symm ▸ hp)) (insert p V) := by
  classical
  set hp' : p ∉ K.space := hK.space_eq.symm ▸ hp
  have hvert : (placingInsert K p hp').vertices = insert p V := by
    rw [vertices_placingInsert K p hp', hK.vertices_eq]
  refine ⟨finite_faces_placingInsert hp' hK.faces_finite, hvert, Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    have hs_sub : (s : Set E) ⊆ insert p V := by
      rw [← hvert, (placingInsert K p hp').vertices_eq]
      exact subset_biUnion_of_mem hs
    exact convexHull_mono hs_sub hxs
  · intro x hx
    rcases mem_convexHull_insert.1 hx with rfl | ⟨z, hzV, hxz⟩
    · exact (placingInsert K x hp').vertices_subset_space (hvert ▸ mem_insert x V)
    · by_cases hxK : x ∈ K.space
      · exact space_mono (le_placingInsert K p hp') hxK
      · have hzK : z ∈ K.space := hK.space_eq.symm ▸ hzV
        have hK_conv : Convex ℝ K.space := hK.space_eq ▸ convex_convexHull ℝ V
        obtain ⟨s_param, ⟨hs0, hs1⟩, rfl⟩ := (segment_eq_image_lineMap ℝ p z ▸ hxz :
          x ∈ AffineMap.lineMap p z '' Icc (0 : ℝ) 1)
        set f : ℝ → E := ⇑(AffineMap.lineMap (k := ℝ) p z)
        have hf_cont : Continuous f := AffineMap.lineMap_continuous
        set T : Set ℝ := Icc 0 1 ∩ f ⁻¹' K.space
        have h1T : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_rfl⟩, by simpa [f] using hzK⟩
        have hT_comp : IsCompact T := isCompact_Icc.inter_right (hK.isClosed_space.preimage hf_cont)
        obtain ⟨t₀, ⟨⟨ht₀0, ht₀1⟩, hy₀K⟩, ht₀_min⟩ := hT_comp.exists_isLeast ⟨1, h1T⟩
        have hs_lt : s_param < t₀ := by
          by_contra hnot
          have ht₀_le_s : t₀ ≤ s_param := not_lt.1 hnot
          have hpre_conv : Convex ℝ (f ⁻¹' K.space) :=
            hK_conv.affine_preimage (AffineMap.lineMap p z)
          have hs_seg : s_param ∈ segment ℝ t₀ 1 := by
            rw [segment_eq_Icc ht₀1]
            exact ⟨ht₀_le_s, hs1⟩
          exact hxK (hpre_conv.segment_subset hy₀K h1T.2 hs_seg)
        have ht₀_pos : 0 < t₀ := hs0.trans_lt hs_lt
        set y₀ : E := f t₀
        have hy₀_vis : IsVisibleFrom K.space p y₀ := by
          refine ⟨hy₀K, fun w hwK hw_seg ↦ ?_⟩
          obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := (segment_eq_image_lineMap ℝ p y₀ ▸ hw_seg :
            w ∈ AffineMap.lineMap p y₀ '' Icc (0 : ℝ) 1)
          have hline : AffineMap.lineMap p y₀ u = f (u * t₀) := by
            dsimp [y₀, f]
            exact AffineMap.lineMap_lineMap_right p z t₀ u
          have hut_T : u * t₀ ∈ T := ⟨⟨mul_nonneg hu0 ht₀0, by nlinarith⟩,
            show f (u * t₀) ∈ K.space by rwa [← hline]⟩
          have hut_eq : u * t₀ = t₀ :=
            le_antisymm (by nlinarith) (ht₀_min hut_T)
          rw [hline, hut_eq]
        obtain ⟨σ, ⟨hσ_face, hy₀_int⟩, -⟩ := existsUnique_mem_intrinsicInterior hy₀K
        have hσ_vis : σ ∈ (visibleSubcomplex K p).faces :=
          mem_visibleFaces_of_mem_intrinsicInterior hK_conv hp' hσ_face hy₀_int hy₀_vis
        have hcone_face : insert p σ ∈ (placingInsert K p hp').faces := by
          refine le_glue (placingPiece_compat K p hp') true ?_
          exact insert_mem_cone_faces (isConeApex_visibleSubcomplex K hp') hσ_vis
        have hx_seg_y₀ : f s_param ∈ segment ℝ p y₀ := by
          rw [segment_eq_image_lineMap]
          refine ⟨s_param / t₀, ⟨div_nonneg hs0 ht₀_pos.le, (div_le_one ht₀_pos).2 hs_lt.le⟩, ?_⟩
          dsimp [y₀, f]
          rw [AffineMap.lineMap_lineMap_right, div_mul_cancel₀ _ ht₀_pos.ne']
        refine (placingInsert K p hp').convexHull_subset_space hcone_face ?_
        rw [Finset.coe_insert]
        exact (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (mem_insert _ _))
          (convexHull_mono (subset_insert _ _) (intrinsicInterior_subset hy₀_int))
          hx_seg_y₀

/-- Existential form of the single-point beneath–beyond placing extension in a real normed space. -/
theorem exists_isPointTriangulation_insert_of_notMem {K : SimplicialComplex ℝ E} {V : Set E}
    {p : E} (hK : IsPointTriangulation K V) (hp : p ∉ convexHull ℝ V) :
    ∃ K' : SimplicialComplex ℝ E, K ≤ K' ∧ IsPointTriangulation K' (insert p V) :=
  ⟨placingInsert K p (hK.space_eq.symm ▸ hp), le_placingInsert K p _,
    isPointTriangulation_placingInsert hK hp⟩

end PlacingInsertNormed

/-! ### Convex-cone dominance partial order and finite exterior-set placing extensions -/

section ConeDominance

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Convex-cone dominance** outside $V \subseteq E$: $p$ is dominated by $q$ over $V$ if
$p \in \mathrm{conv}(\{q\} \cup V)$. -/
@[expose]
def ConeDominates (V : Set E) (p q : E) : Prop :=
  p ∈ convexHull ℝ (insert q V)

/-- Definitional unfolding of `ConeDominates`. -/
theorem coneDominates_def (V : Set E) (p q : E) :
    ConeDominates V p q = (p ∈ convexHull ℝ (insert q V)) :=
  rfl

/-- Unfolding characterization of `ConeDominates`. -/
@[grind =]
theorem coneDominates_iff {V : Set E} {p q : E} :
    ConeDominates V p q ↔ p ∈ convexHull ℝ (insert q V) :=
  Iff.rfl

/-- `ConeDominates V` is reflexive on `E`. -/
@[simp]
theorem coneDominates_refl (V : Set E) (p : E) : ConeDominates V p p :=
  subset_convexHull ℝ (insert p V) (mem_insert p V)

/-- `ConeDominates V` is transitive on `E`. -/
theorem coneDominates_trans {V : Set E} {p q r : E}
    (hpq : ConeDominates V p q) (hqr : ConeDominates V q r) :
    ConeDominates V p r :=
  convexHull_min
    (insert_subset hqr ((subset_insert r V).trans (subset_convexHull ℝ (insert r V))))
    (convex_convexHull ℝ (insert r V)) hpq

/-- If $p \notin \mathrm{conv}(V)$ and $p, q \in E$ mutually cone-dominate each other over $V$,
then $p = q$; in particular, `ConeDominates V` is antisymmetric on $E \setminus \mathrm{conv}(V)$.
-/
theorem coneDominates_antisymm {V : Set E} {p q : E}
    (hp : p ∉ convexHull ℝ V)
    (hpq : ConeDominates V p q) (hqp : ConeDominates V q p) :
    p = q := by
  by_contra hpq_ne
  obtain ⟨y₁, hy₁V, a₁, b₁, ha₁, hb₁, hab₁, hp_eq⟩ :=
    (mem_convexHull_insert.1 hpq).resolve_left hpq_ne
  obtain ⟨y₂, hy₂V, a₂, b₂, ha₂, hb₂, hab₂, hq_eq⟩ :=
    (mem_convexHull_insert.1 hqp).resolve_left (Ne.symm hpq_ne)
  have ha₁_pos : 0 < a₁ := ha₁.lt_of_ne' fun ha0 ↦ by
    subst ha0
    rw [zero_add] at hab₁
    subst hab₁
    exact hp (by simpa [hp_eq.symm] using hy₁V)
  have hb₁_pos : 0 < b₁ := hb₁.lt_of_ne' fun hb0 ↦ by
    subst hb0
    rw [add_zero] at hab₁
    subst hab₁
    exact hpq_ne (by simpa using hp_eq.symm)
  have hb₂_pos : 0 < b₂ := hb₂.lt_of_ne' fun hb0 ↦ by
    subst hb0
    rw [add_zero] at hab₂
    subst hab₂
    exact hpq_ne (by simpa using hq_eq)
  have ha₁_lt : a₁ < 1 := by linarith
  have ha₂_lt : a₂ < 1 := by linarith
  have hd_pos : 0 < 1 - a₁ * a₂ := by
    have hmul : a₁ * a₂ < 1 * 1 := mul_lt_mul_of_nonneg_of_pos' ha₁_lt.le ha₂_lt ha₂ zero_lt_one
    linarith
  set d : ℝ := 1 - a₁ * a₂
  have hp_comb : p = (a₁ * b₂ / d) • y₂ + (b₁ / d) • y₁ := by
    have hlin : d • p = (a₁ * b₂) • y₂ + b₁ • y₁ := by
      dsimp [d]
      calc (1 - a₁ * a₂) • p
          = p - (a₁ * a₂) • p := by module
        _ = (a₁ • q + b₁ • y₁) - (a₁ * a₂) • p := by rw [hp_eq]
        _ = (a₁ • (a₂ • p + b₂ • y₂) + b₁ • y₁) - (a₁ * a₂) • p := by rw [hq_eq]
        _ = (a₁ * b₂) • y₂ + b₁ • y₁ := by module
    calc p = d⁻¹ • (d • p) := (inv_smul_smul₀ hd_pos.ne' p).symm
      _ = (a₁ * b₂ / d) • y₂ + (b₁ / d) • y₁ := by
          rw [hlin, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  have hp_mem : p ∈ convexHull ℝ V := by
    rw [hp_comb]
    refine (convex_convexHull ℝ V) hy₂V hy₁V (div_nonneg (mul_nonneg ha₁_pos.le hb₂) hd_pos.le)
      (div_nonneg hb₁ hd_pos.le) ?_
    have hnum : a₁ * b₂ + b₁ = d := by
      dsimp [d]
      nlinarith [hab₁, hab₂]
    rw [← add_div, hnum, div_self hd_pos.ne']
  exact hp hp_mem

private lemma exists_minimal_coneDominates {V V' : Set E} (hV' : V'.Finite)
    (hne : V'.Nonempty) (hdisj : Disjoint V' (convexHull ℝ V)) :
    ∃ p ∈ V', ∀ q ∈ V', ConeDominates V q p → q = p := by
  classical
  suffices ∀ s : Finset E, s.Nonempty → Disjoint (s : Set E) (convexHull ℝ V) →
      ∃ p ∈ s, ∀ q ∈ s, ConeDominates V q p → q = p by
    obtain ⟨p, hp, hmin⟩ := this hV'.toFinset (hV'.toFinset_nonempty.2 hne) (by simpa using hdisj)
    exact ⟨p, hV'.mem_toFinset.1 hp, fun q hq ↦ hmin q (hV'.mem_toFinset.2 hq)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => intro h; exact (Finset.not_nonempty_empty h).elim
  | @insert a S _ ih =>
    intro _ hdisj
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨a, Finset.mem_insert_self a ∅, fun q hq _ ↦ Finset.mem_singleton.1 hq⟩
    · obtain ⟨p₀, hp₀S, hp₀_min⟩ := ih hSne
        (hdisj.mono_left (Finset.coe_subset.2 (Finset.subset_insert a S)))
      by_cases hap₀ : ConeDominates V a p₀
      · refine ⟨a, Finset.mem_insert_self a S, fun q hq hqa ↦ ?_⟩
        rcases Finset.mem_insert.1 hq with rfl | hqS
        · rfl
        · have hqp₀ : q = p₀ := hp₀_min q hqS (coneDominates_trans hqa hap₀)
          subst hqp₀
          exact coneDominates_antisymm
            (Set.disjoint_left.1 hdisj (Finset.mem_coe.2 (Finset.mem_insert_of_mem hp₀S)))
            hqa hap₀
      · refine ⟨p₀, Finset.mem_insert_of_mem hp₀S, fun q hq hqp₀ ↦ ?_⟩
        rcases Finset.mem_insert.1 hq with rfl | hqS
        · exact (hap₀ hqp₀).elim
        · exact hp₀_min q hqS hqp₀

end ConeDominance

section PlacingExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Finite exterior-set placing extension**: if $K$ is a point-set triangulation of $V \subseteq
E$ in a real normed space and $V' \subseteq E$ is a finite set disjoint from $\mathrm{conv}(V)$,
then there exists a point-set triangulation $K'$ of $V \cup V'$ containing $K$ as a subcomplex. -/
theorem exists_isPointTriangulation_union_of_disjoint {K : SimplicialComplex ℝ E} {V V' : Set E}
    (hK : IsPointTriangulation K V) (hV' : V'.Finite)
    (hdisj : Disjoint V' (convexHull ℝ V)) :
    ∃ K' : SimplicialComplex ℝ E, K ≤ K' ∧ IsPointTriangulation K' (V ∪ V') := by
  suffices ∀ n : ℕ, ∀ {K : SimplicialComplex ℝ E} {V V' : Set E},
      IsPointTriangulation K V → V'.Finite → Disjoint V' (convexHull ℝ V) → V'.ncard = n →
      ∃ K' : SimplicialComplex ℝ E, K ≤ K' ∧ IsPointTriangulation K' (V ∪ V') from
    this V'.ncard hK hV' hdisj rfl
  intro n
  induction n with
  | zero =>
    intro K V V' hK hV' _ hn
    rw [(Set.ncard_eq_zero hV').1 hn, union_empty]
    exact ⟨K, le_rfl, hK⟩
  | succ n ih =>
    intro K V V' hK hV' hdisj hn
    have hne : V'.Nonempty := (Set.ncard_pos hV').1 (by omega)
    obtain ⟨p, hpV', hp_min⟩ := exists_minimal_coneDominates hV' hne hdisj
    have hp_not : p ∉ convexHull ℝ V := Set.disjoint_left.1 hdisj hpV'
    obtain ⟨K₁, hKK₁, hK₁⟩ := exists_isPointTriangulation_insert_of_notMem hK hp_not
    set W : Set E := V' \ {p}
    have hW_fin : W.Finite := hV'.sdiff
    have hW_card : W.ncard = n := by
      have hins : insert p W = V' := insert_sdiff_singleton.trans (insert_eq_of_mem hpV')
      have hcard_ins := Set.ncard_insert_of_notMem (a := p) (s := W) (by simp [W]) hW_fin
      rw [hins, hn] at hcard_ins
      omega
    have hW_disj : Disjoint W (convexHull ℝ (insert p V)) := by
      refine Set.disjoint_left.2 fun q ⟨hqV', hqp⟩ hq_conv ↦ ?_
      exact hqp (mem_singleton_iff.2 (hp_min q hqV' hq_conv))
    obtain ⟨K', hK₁K', hK'⟩ := ih hK₁ hW_fin hW_disj hW_card
    have hunion : insert p V ∪ W = V ∪ V' := by
      ext x
      simp only [W, mem_union, mem_insert_iff, mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ((rfl | hxV) | ⟨hxV', -⟩)
        · exact .inr hpV'
        · exact .inl hxV
        · exact .inr hxV'
      · rintro (hxV | hxV')
        · exact .inl (.inr hxV)
        · by_cases hxp : x = p
          · exact .inl (.inl hxp)
          · exact .inr ⟨hxV', hxp⟩
    rw [hunion] at hK'
    exact ⟨K', hKK₁.trans hK₁K', hK'⟩

/-- **Unconditional existence of point-set triangulations**: every finite subset $V$ of a real
normed space $E$ admits a point-set triangulation. -/
theorem exists_isPointTriangulation {V : Set E} (hV : V.Finite) :
    ∃ K : SimplicialComplex ℝ E, IsPointTriangulation K V := by
  obtain ⟨K, -, hK⟩ := exists_isPointTriangulation_union_of_disjoint
    (isPointTriangulation_bot (E := E)) hV (by simp)
  exact ⟨K, by simpa using hK⟩

end PlacingExtension

/-! ### Carathéodory's theorem deduced from point-set triangulations -/

section Caratheodory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Carrier-simplex form of **Carathéodory's theorem**: for any finite subset $V \subseteq E$ of a
finite-dimensional real normed space $E$ and any $x \in \mathrm{conv}(V)$, there exists a nonempty
affinely independent finset $s$ with $(s : \mathrm{Set}\,E) \subseteq V$,
$|s| \le \dim_{\mathbb{R}} E + 1$, and $x \in \mathrm{conv}(s)$. -/
theorem exists_affineIndependent_finset_mem_convexHull {V : Set E} (hV : V.Finite) {x : E}
    (hx : x ∈ convexHull ℝ V) :
    ∃ s : Finset E, s.Nonempty ∧ (s : Set E) ⊆ V ∧ AffineIndependent ℝ ((↑) : s → E) ∧
      s.card ≤ Module.finrank ℝ E + 1 ∧ x ∈ convexHull ℝ (s : Set E) := by
  obtain ⟨K, hK⟩ := exists_isPointTriangulation hV
  have hxK : x ∈ K.space := hK.space_eq.symm ▸ hx
  obtain ⟨s, ⟨hs, hxs⟩, -⟩ := existsUnique_mem_intrinsicInterior hxK
  have hind : AffineIndependent ℝ ((↑) : s → E) := K.indep hs
  have hcard : s.card ≤ Module.finrank ℝ E + 1 := by
    rw [← Fintype.card_coe]
    exact hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  exact ⟨s, K.nonempty_of_mem_faces hs, hK.subset_vertices hs, hind, hcard,
    intrinsicInterior_subset hxs⟩

/-- **Carathéodory's theorem** deduced from point-set triangulations: in a finite-dimensional real
normed space $E$, every point $x$ in the convex hull of a finite set $V \subseteq E$ lies in the
convex hull of at most $\dim_{\mathbb{R}} E + 1$ points of $V$. -/
theorem exists_mem_convexHull_range_of_isPointTriangulation {V : Set E} (hV : V.Finite) {x : E}
    (hx : x ∈ convexHull ℝ V) :
    ∃ v : Fin (Module.finrank ℝ E + 1) → E, (∀ i, v i ∈ V) ∧ x ∈ convexHull ℝ (Set.range v) := by
  obtain ⟨s, ⟨v₀, hv₀⟩, hsV, -, hcard, hxs⟩ :=
    exists_affineIndependent_finset_mem_convexHull hV hx
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let v : Fin (Module.finrank ℝ E + 1) → E :=
    fun i ↦ if hi : (i : ℕ) < s.card then (e ⟨i, hi⟩ : E) else v₀
  have hv_mem_s : ∀ i, v i ∈ s := fun i ↦ by
    dsimp [v]
    split_ifs with hi
    · exact (e ⟨i, hi⟩).2
    · exact hv₀
  have hrange : Set.range v = (s : Set E) := by
    refine Subset.antisymm (by rintro _ ⟨i, rfl⟩; exact hv_mem_s i) fun y hy ↦ ?_
    let j : Fin s.card := e.symm ⟨y, hy⟩
    refine ⟨⟨j.1, j.2.trans_le hcard⟩, ?_⟩
    simp only [v, j.2, ↓reduceDIte, Fin.eta]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  exact ⟨v, fun i ↦ hsV (hv_mem_s i), hrange.symm ▸ hxs⟩

end Caratheodory

/-! ### Collinear exterior ordering and interior non-extension benchmarks on `ℝ` -/

section RealBenchmarks

/-- Collinear exterior ordering witness on `ℝ`: over $V = \{0\}$, the point $1$ is dominated by
$2$ (`1 ∈ convexHull ℝ {2, 0}`). -/
theorem coneDominates_zero_one_two : ConeDominates ({(0 : ℝ)} : Set ℝ) 1 2 := by
  rw [coneDominates_iff]
  refine segment_subset_convexHull (x := (0 : ℝ)) (y := (2 : ℝ)) (by simp) (by simp) ?_
  exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Strict asymmetry of the collinear exterior pair on `ℝ`: over $V = \{0\}$, $2$ is not dominated
by $1$ (`2 ∉ convexHull ℝ {1, 0}`), so $1$ must be placed before $2$. -/
theorem not_coneDominates_zero_two_one : ¬ ConeDominates ({(0 : ℝ)} : Set ℝ) 2 1 := by
  rw [coneDominates_iff]
  intro hmem
  have hsub : convexHull ℝ (insert (1 : ℝ) {(0 : ℝ)}) ⊆ Icc (0 : ℝ) 1 :=
    convexHull_min (by rintro x (rfl | rfl) <;> norm_num) (convex_Icc 0 1)
  have h2 := hsub hmem
  norm_num at h2

private lemma affineIndependent_zero_two :
    AffineIndependent ℝ ((↑) : ({(0 : ℝ), 2} : Finset ℝ) → ℝ) := by
  let u₀ : ({(0 : ℝ), 2} : Finset ℝ) := ⟨0, by simp⟩
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ u₀]
  refine Fintype.linearIndependent_iff.2 fun g hg i ↦ ?_
  have hi_eq : (i : ({(0 : ℝ), 2} : Finset ℝ)) = ⟨2, by simp⟩ := by
    rcases Finset.mem_insert.1 i.1.2 with h0 | h2
    · exact (i.2 (Subtype.ext h0)).elim
    · exact Subtype.ext (Finset.mem_singleton.1 h2)
  have huniq : ∀ j : {x : ({(0 : ℝ), 2} : Finset ℝ) // x ≠ u₀}, j = i := fun j ↦ by
    apply Subtype.ext
    rcases Finset.mem_insert.1 j.1.2 with h0 | h2
    · exact (j.2 (Subtype.ext h0)).elim
    · exact (Subtype.ext (Finset.mem_singleton.1 h2)).trans hi_eq.symm
  rw [Finset.sum_eq_single i (fun j _ hj ↦ (hj (huniq j)).elim) (by simp)] at hg
  have hval : ((i : ({(0 : ℝ), 2} : Finset ℝ)) : ℝ) -ᵥ (u₀ : ℝ) = 2 := by
    rw [hi_eq]
    norm_num [u₀]
  rw [hval, smul_eq_mul] at hg
  linarith

/-- Single-segment triangulation of $\{0, 2\} \subseteq \mathbb{R}$ with faces
$\{\{0\}, \{2\}, \{0, 2\}\}$. -/
@[expose]
noncomputable def twoPointSegmentTriangulation : SimplicialComplex ℝ ℝ where
  faces := {{0}, {2}, {0, 2}}
  isRelLowerSet_faces := by
    rintro s (rfl | rfl | rfl)
    · refine ⟨by simp, fun t hts ht ↦ ?_⟩
      rw [(Finset.Nonempty.subset_singleton_iff ht).1 hts]
      simp
    · refine ⟨by simp, fun t hts ht ↦ ?_⟩
      rw [(Finset.Nonempty.subset_singleton_iff ht).1 hts]
      simp
    · refine ⟨by simp, fun t hts ht ↦ ?_⟩
      by_cases h0 : (0 : ℝ) ∈ t <;> by_cases h2 : (2 : ℝ) ∈ t
      · have hteq : t = {0, 2} :=
          Finset.Subset.antisymm hts (Finset.insert_subset h0 (Finset.singleton_subset_iff.2 h2))
        simp [hteq]
      · have hteq : t = {0} := by
          refine Finset.Subset.antisymm (fun x hx ↦ ?_) (Finset.singleton_subset_iff.2 h0)
          rcases Finset.mem_insert.1 (hts hx) with rfl | hx2
          · simp
          · exact (h2 (Finset.mem_singleton.1 hx2 ▸ hx)).elim
        simp [hteq]
      · have hteq : t = {2} := by
          refine Finset.Subset.antisymm (fun x hx ↦ ?_) (Finset.singleton_subset_iff.2 h2)
          rcases Finset.mem_insert.1 (hts hx) with rfl | hx2
          · exact (h0 hx).elim
          · exact hx2
        simp [hteq]
      · obtain ⟨x, hx⟩ := ht
        rcases Finset.mem_insert.1 (hts hx) with rfl | hx2
        · exact (h0 hx).elim
        · exact (h2 (Finset.mem_singleton.1 hx2 ▸ hx)).elim
  indep := by
    rintro s (rfl | rfl | rfl)
    · exact affineIndependent_of_subsingleton ℝ _
    · exact affineIndependent_of_subsingleton ℝ _
    · exact affineIndependent_zero_two
  inter_subset_convexHull := by
    rintro s t (rfl | rfl | rfl) (rfl | rfl | rfl)
    · simp
    · intro x ⟨hx0, hx2⟩
      simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hx0 hx2
      linarith
    · intro x ⟨hx0, _⟩
      have hinter : (({(0 : ℝ)} : Finset ℝ) : Set ℝ) ∩ (({0, 2} : Finset ℝ) : Set ℝ) = {0} := by
        ext y; simp
      rw [hinter]
      simpa using hx0
    · intro x ⟨hx2, hx0⟩
      simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hx0 hx2
      linarith
    · simp
    · intro x ⟨hx2, _⟩
      have hinter : (({(2 : ℝ)} : Finset ℝ) : Set ℝ) ∩ (({0, 2} : Finset ℝ) : Set ℝ) = {2} := by
        ext y; simp
      rw [hinter]
      simpa using hx2
    · intro x ⟨_, hx0⟩
      have hinter : (({(0 : ℝ), 2} : Finset ℝ) : Set ℝ) ∩ (({0} : Finset ℝ) : Set ℝ) = {0} := by
        ext y; simp
      rw [hinter]
      simpa using hx0
    · intro x ⟨_, hx2⟩
      have hinter : (({(0 : ℝ), 2} : Finset ℝ) : Set ℝ) ∩ (({2} : Finset ℝ) : Set ℝ) = {2} := by
        ext y; simp
      rw [hinter]
      simpa using hx2
    · simp

/-- Definitional face characterization of `twoPointSegmentTriangulation`. -/
theorem twoPointSegmentTriangulation_def :
    twoPointSegmentTriangulation.faces = ({{0}, {2}, {0, 2}} : Set (Finset ℝ)) :=
  rfl

/-- Simp characterization of the faces of `twoPointSegmentTriangulation`. -/
@[simp, grind =]
theorem faces_twoPointSegmentTriangulation :
    twoPointSegmentTriangulation.faces = ({{0}, {2}, {0, 2}} : Set (Finset ℝ)) :=
  rfl

/-- `twoPointSegmentTriangulation` is a point-set triangulation of `{0, 2}` in `ℝ`. -/
theorem isPointTriangulation_twoPointSegmentTriangulation :
    IsPointTriangulation twoPointSegmentTriangulation ({0, 2} : Set ℝ) := by
  rw [isPointTriangulation_iff_of_finite ((finite_singleton _).insert _)]
  refine ⟨?_, Subset.antisymm ?_ ?_⟩
  · ext x
    simp only [mem_vertices, faces_twoPointSegmentTriangulation, mem_insert_iff,
      mem_singleton_iff, Finset.singleton_inj]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro (rfl | rfl | hpair)
      · exact .inl rfl
      · exact .inr rfl
      · have h0 : (0 : ℝ) ∈ ({x} : Finset ℝ) := hpair ▸ by simp
        have h2 : (2 : ℝ) ∈ ({x} : Finset ℝ) := hpair ▸ by simp
        simp only [Finset.mem_singleton] at h0 h2
        linarith
    · rcases h with rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    rcases hs with rfl | rfl | rfl
    · exact convexHull_mono (by simp) hxs
    · exact convexHull_mono (by simp) hxs
    · simpa using hxs
  · intro x hx
    refine mem_space_iff.2 ⟨{0, 2}, by simp, ?_⟩
    simpa using hx

/-- The midpoint $1 \in \mathbb{R}$ belongs to `convexHull ℝ {0, 2}`. -/
theorem one_mem_convexHull_zero_two : (1 : ℝ) ∈ convexHull ℝ ({0, 2} : Set ℝ) := by
  refine segment_subset_convexHull (x := (0 : ℝ)) (y := (2 : ℝ)) (by simp) (by simp) ?_
  exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Sharpness of the exterior hypothesis `p ∉ convexHull ℝ V`**: for the interior point
$1 \in \mathrm{conv}\{0, 2\} \subseteq \mathbb{R}$, no point-set triangulation of $\{0, 1, 2\}$
contains `twoPointSegmentTriangulation` as a subcomplex. -/
theorem not_exists_le_and_isPointTriangulation_zero_one_two :
    ¬ ∃ K' : SimplicialComplex ℝ ℝ,
      twoPointSegmentTriangulation ≤ K' ∧ IsPointTriangulation K' ({0, 1, 2} : Set ℝ) := by
  rintro ⟨K', hle, hK'⟩
  have h02 : ({(0 : ℝ), 2} : Finset ℝ) ∈ K'.faces := hle (by simp)
  have h1_vert : (1 : ℝ) ∈ K'.vertices := by
    rw [hK'.vertices_eq]
    simp
  have h1 : ({(1 : ℝ)} : Finset ℝ) ∈ K'.faces := K'.mem_vertices.1 h1_vert
  have h1_mem02 : (1 : ℝ) ∈ convexHull ℝ (({(0 : ℝ), 2} : Finset ℝ) : Set ℝ) := by
    rw [Finset.coe_pair]
    exact one_mem_convexHull_zero_two
  have h1_mem1 : (1 : ℝ) ∈ convexHull ℝ (({(1 : ℝ)} : Finset ℝ) : Set ℝ) := by
    simp
  have hinter := K'.inter_subset_convexHull h02 h1 ⟨h1_mem02, h1_mem1⟩
  have hempty : (({(0 : ℝ), 2} : Finset ℝ) : Set ℝ) ∩ (({1} : Finset ℝ) : Set ℝ) = ∅ := by
    ext x
    simp only [mem_inter_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
      mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | rfl) <;> norm_num
  rw [hempty, convexHull_empty] at hinter
  exact hinter

end RealBenchmarks

end PaperLib.Geometry.SimplicialComplex
