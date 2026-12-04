module

public import PaperLib.LinearAlgebra.AffineSpace.SimplexFace
public import PaperLib.Topology.FixedPoint.ColorfulKKM

/-!
# Facet-Cover Knaster–Kuratowski–Mazurkiewicz Theory

This module formalizes opposite facets of standard probability simplices and affine simplices,
together with the classical facet-cover Knaster–Kuratowski–Mazurkiewicz (KKM) intersection theorem
on `kkmSimplex ι` and on arbitrary affine $k$-simplices `Affine.Simplex ℝ E k` in real topological
vector spaces.

## Main definitions

- `PaperLib.Geometry.simplicialFacet`: opposite facets $\Delta_{\iota \setminus \{i\}}$ of the
  standard probability simplex `kkmSimplex ι`.

## Main results

- `PaperLib.Geometry.simplicialFacet_def`, `PaperLib.Geometry.mem_simplicialFacet_iff`,
  `PaperLib.Geometry.simplicialFacet_subset_kkmSimplex`,
  `PaperLib.Geometry.single_mem_simplicialFacet`,
  `PaperLib.Geometry.simplicialFacet_eq_empty_of_subsingleton`,
  `PaperLib.Geometry.convex_simplicialFacet`, `PaperLib.Geometry.isCompact_simplicialFacet`:
  coordinate characterization, containment, convexity, and compactness of opposite facets
  $\Delta_{\iota \setminus \{i\}}$.
- `PaperLib.Geometry.nonempty_kkmSimplex_inter_iInter_of_facet_cover`,
  `PaperLib.Geometry.nonempty_kkmSimplex_inter_iInter_of_isClosed_facet_cover`: classical
  facet-cover KKM theorem on `kkmSimplex ι` for relatively closed and ambiently closed covers.
- `PaperLib.Affine.Simplex.faceSet_univ_erase`,
  `PaperLib.Affine.Simplex.nonempty_closedSimplex_inter_iInter_of_preimage_facet_cover`,
  `PaperLib.Affine.Simplex.nonempty_closedSimplex_inter_iInter_of_facet_cover`,
  `PaperLib.Affine.Simplex.nonempty_closedSimplex_inter_iInter_of_preimage_convexHull`,
  `PaperLib.Affine.Simplex.nonempty_closedSimplex_inter_iInter_of_convexHull_facet_cover`:
  opposite-facet convex-hull formula and classical facet-cover KKM theorems on
  `Affine.Simplex ℝ E k` in arbitrary real topological vector spaces.

## References

- B. Knaster, C. Kuratowski, and S. Mazurkiewicz, *Ein Beweis des Fixpunktsatzes für
  n-dimensionale Simplexe*, Fund. Math. **14** (1929), 132–137,
  DOI: `10.4064/fm-14-1-132-137`.
- J. Matoušek, *Lectures on Discrete Geometry*, Springer, 2002,
  ISBN `978-0-387-95373-1`, DOI: `10.1007/978-1-4613-0039-7`.
- G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995,
  DOI: `10.1007/978-1-4613-8431-1`.
-/

public section

namespace PaperLib.Geometry

section SimplicialFacets

/-- The facet of `kkmSimplex ι` opposite to coordinate $i \in \iota$, defined as the simplicial
face $\Delta_{\iota \setminus \{i\}} = \mathrm{conv}\{e_j \mid j \ne i\} \subseteq \iota \to
\mathbb{R}$. -/
@[expose]
def simplicialFacet (ι : Type*) [DecidableEq ι] (i : ι) : Set (ι → ℝ) :=
  simplicialFace ι ({i}ᶜ)

/-- Definitional unfolding of `PaperLib.Geometry.simplicialFacet`. -/
lemma simplicialFacet_def (ι : Type*) [DecidableEq ι] (i : ι) :
    simplicialFacet ι i = simplicialFace ι ({i}ᶜ) :=
  rfl

/-- On a finite index type $\iota$, a vector $x : \iota \to \mathbb{R}$ belongs to
`PaperLib.Geometry.simplicialFacet ι i` if and only if all its coordinates are nonnegative, sum to
$1$, and satisfy $x_i = 0$. -/
lemma mem_simplicialFacet_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {i : ι} {x : ι → ℝ} :
    x ∈ simplicialFacet ι i ↔ (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1 ∧ x i = 0 := by
  rw [simplicialFacet_def, mem_simplicialFace_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ h i (by simp), ?_⟩
  intro hxi j hj
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hj
  exact hj ▸ hxi

/-- Every opposite facet `PaperLib.Geometry.simplicialFacet ι i` is contained in
`kkmSimplex ι`. -/
lemma simplicialFacet_subset_kkmSimplex (ι : Type*) [Fintype ι] [DecidableEq ι] (i : ι) :
    simplicialFacet ι i ⊆ kkmSimplex ι :=
  simplicialFace_subset_kkmSimplex ι ({i}ᶜ)

/-- Whenever $j \ne i$, the standard basis vector `Pi.single j 1` belongs to
`PaperLib.Geometry.simplicialFacet ι i`. -/
lemma single_mem_simplicialFacet {ι : Type*} [DecidableEq ι] {i j : ι} (hij : j ≠ i) :
    Pi.single j (1 : ℝ) ∈ simplicialFacet ι i :=
  single_mem_simplicialFace hij

/-- On a subsingleton index type $\iota$, every opposite facet
`PaperLib.Geometry.simplicialFacet ι i` is empty. -/
lemma simplicialFacet_eq_empty_of_subsingleton (ι : Type*) [Subsingleton ι] [DecidableEq ι]
    (i : ι) :
    simplicialFacet ι i = ∅ := by
  have hc : ({i}ᶜ : Set ι) = ∅ := by
    ext j
    simp [Subsingleton.elim j i]
  rw [simplicialFacet_def, hc, simplicialFace_empty]

/-- Every opposite facet `PaperLib.Geometry.simplicialFacet ι i` is convex over $\mathbb{R}$. -/
lemma convex_simplicialFacet (ι : Type*) [DecidableEq ι] (i : ι) :
    Convex ℝ (simplicialFacet ι i) :=
  convex_simplicialFace ι ({i}ᶜ)

/-- Every opposite facet `PaperLib.Geometry.simplicialFacet ι i` on a finite index type $\iota$ is
compact in $\iota \to \mathbb{R}$. -/
lemma isCompact_simplicialFacet (ι : Type*) [Finite ι] [DecidableEq ι] (i : ι) :
    IsCompact (simplicialFacet ι i) :=
  isCompact_simplicialFace ι ({i}ᶜ)

end SimplicialFacets

section StandardSimplexFacetKKM

/-- **Classical Facet-Cover KKM Theorem on `kkmSimplex` (Relatively Closed Form)**: let $\iota$ be
a nonempty finite index type and let $(X_i)_{i \in \iota}$ be a family of subsets of
$\iota \to \mathbb{R}$ whose traces on $\Delta_\iota = \mathrm{kkmSimplex}\,\iota$ are closed. If
$\Delta_\iota \subseteq \bigcup_{i \in \iota} X_i$ and each opposite facet $\Delta_{\iota \setminus
\{i\}}$ is contained in $X_i$, then $\Delta_\iota \cap \bigcap_{i \in \iota} X_i \ne \emptyset$. -/
theorem nonempty_kkmSimplex_inter_iInter_of_facet_cover {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {X : ι → Set (ι → ℝ)}
    (hclosed : ∀ i, IsClosed (((↑) : kkmSimplex ι → ι → ℝ) ⁻¹' X i))
    (hcov : kkmSimplex ι ⊆ ⋃ i, X i)
    (hfacet : ∀ i, simplicialFacet ι i ⊆ X i) :
    (kkmSimplex ι ∩ ⋂ i, X i).Nonempty := by
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty] at h_empty
  let C : ι → Set (ι → ℝ) := fun j ↦ (X j)ᶜ
  have hopen : ∀ j, IsOpen (((↑) : kkmSimplex ι → ι → ℝ) ⁻¹' C j) := fun j ↦
    (hclosed j).isOpen_compl
  have hcover : ∀ I : Set ι, simplicialFace ι I ⊆ ⋃ j ∈ I, C j := by
    intro I x hx
    have hx_simp : x ∈ kkmSimplex ι := simplicialFace_subset_kkmSimplex ι I hx
    have hx_not_inter : x ∉ ⋂ j, X j := fun hx_all ↦
      Set.eq_empty_iff_forall_notMem.mp h_empty x ⟨hx_simp, hx_all⟩
    rw [Set.mem_iInter, not_forall] at hx_not_inter
    obtain ⟨j, hxj⟩ := hx_not_inter
    have hjI : j ∈ I := by
      by_contra hj_not
      have hsub : I ⊆ ({j}ᶜ : Set ι) := fun k hk hkj ↦ hj_not (hkj ▸ hk)
      have hx_fac : x ∈ simplicialFacet ι j := by
        rw [simplicialFacet_def]
        exact simplicialFace_mono hsub hx
      exact hxj (hfacet j hx_fac)
    exact Set.mem_iUnion₂.mpr ⟨j, hjI, hxj⟩
  obtain ⟨y, hy_inter, hy_simp⟩ := gale_kkm_open_of_colorful hopen hcover
  obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp (hcov hy_simp)
  exact Set.mem_iInter.mp hy_inter i hyi

/-- **Classical Facet-Cover KKM Theorem on `kkmSimplex` (Closed-Set Form)**: if $(X_i)_{i \in
\iota}$ is a family of closed subsets of $\iota \to \mathbb{R}$ covering `kkmSimplex ι` such that
`PaperLib.Geometry.simplicialFacet ι i ⊆ X i` for every $i \in \iota$, then
`kkmSimplex ι ∩ ⋂ i, X i` is nonempty. -/
theorem nonempty_kkmSimplex_inter_iInter_of_isClosed_facet_cover {ι : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] {X : ι → Set (ι → ℝ)}
    (hclosed : ∀ i, IsClosed (X i))
    (hcov : kkmSimplex ι ⊆ ⋃ i, X i)
    (hfacet : ∀ i, simplicialFacet ι i ⊆ X i) :
    (kkmSimplex ι ∩ ⋂ i, X i).Nonempty :=
  nonempty_kkmSimplex_inter_iInter_of_facet_cover
    (fun i ↦ (hclosed i).preimage continuous_subtype_val) hcov hfacet

end StandardSimplexFacetKKM

end PaperLib.Geometry

namespace PaperLib.Affine.Simplex

open _root_.Affine (Simplex)
open _root_.Affine.Simplex

section AlgebraicFacet

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- For an affine $k$-simplex $s$ in a real vector space $E$ and a vertex index
$i \in \mathrm{Fin}(k + 1)$, the opposite facet `s.faceSet (Finset.univ.erase i)` equals the
convex hull $\mathrm{conv}\{s.\mathrm{points}\,j \mid j \ne i\}$. -/
theorem faceSet_univ_erase {k : ℕ} (s : _root_.Affine.Simplex ℝ E k) (i : Fin (k + 1)) :
    s.faceSet (Finset.univ.erase i) = convexHull ℝ (s.points '' {j | j ≠ i}) := by
  rw [s.faceSet_def]
  congr 2
  ext j
  simp

private lemma sum_smul_mem_faceSet_univ_erase {k : ℕ} (s : _root_.Affine.Simplex ℝ E k)
    {i : Fin (k + 1)} {w : Fin (k + 1) → ℝ}
    (hw : w ∈ PaperLib.Geometry.simplicialFacet (Fin (k + 1)) i) :
    ∑ j, w j • s.points j ∈ s.faceSet (Finset.univ.erase i) := by
  rw [PaperLib.Geometry.mem_simplicialFacet_iff] at hw
  rcases hw with ⟨hw_nn, hw_sum, hwi⟩
  have hsum_erase : ∑ j ∈ Finset.univ.erase i, w j = 1 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hw_sum, hwi, sub_zero]
  have hcomb : ∑ j, w j • s.points j = ∑ j ∈ Finset.univ.erase i, w j • s.points j := by
    rw [← Finset.sum_erase_add Finset.univ (fun j ↦ w j • s.points j) (Finset.mem_univ i),
      hwi, zero_smul, add_zero]
  rw [hcomb, s.faceSet_def]
  exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hw_nn j) hsum_erase
    fun j hj ↦ subset_convexHull ℝ _ (Set.mem_image_of_mem s.points hj)

end AlgebraicFacet

section TopologicalFacetKKM

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- **Classical Facet-Cover KKM Theorem on `Affine.Simplex` (Relatively Closed Form)**: let $E$ be
a real topological vector space, let $s$ be an affine $k$-simplex in $E$, and let
$X_0, \dots, X_k \subseteq E$ have closed traces on `s.closedSimplex`. If `s.closedSimplex` is
covered by $\bigcup_{i=0}^k X_i$ and each opposite facet `s.faceSet (Finset.univ.erase i)` is
contained in $X_i$, then `s.closedSimplex ∩ ⋂ i, X i` is nonempty. -/
theorem nonempty_closedSimplex_inter_iInter_of_preimage_facet_cover {k : ℕ}
    (s : _root_.Affine.Simplex ℝ E k) {X : Fin (k + 1) → Set E}
    (hclosed : ∀ i, IsClosed (((↑) : s.closedSimplex → E) ⁻¹' X i))
    (hcov : s.closedSimplex ⊆ ⋃ i, X i)
    (hfacet : ∀ i, s.faceSet (Finset.univ.erase i) ⊆ X i) :
    (s.closedSimplex ∩ ⋂ i, X i).Nonempty := by
  let Φ : (Fin (k + 1) → ℝ) → E := fun w ↦ ∑ j, w j • s.points j
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum _ fun j _ ↦ (continuous_apply j).smul continuous_const
  have hΦ_mem : ∀ w : kkmSimplex (Fin (k + 1)), Φ w.1 ∈ s.closedSimplex := fun w ↦ by
    have hw := mem_kkmSimplex_iff.mp w.2
    exact s.mem_closedSimplex_iff.mpr ⟨w.1, hw.1, hw.2, rfl⟩
  let Φ₀ : kkmSimplex (Fin (k + 1)) → s.closedSimplex := fun w ↦ ⟨Φ w.1, hΦ_mem w⟩
  have hΦ₀_cont : Continuous Φ₀ := (hΦ_cont.comp continuous_subtype_val).subtype_mk hΦ_mem
  let X' : Fin (k + 1) → Set (Fin (k + 1) → ℝ) := fun i ↦ Φ ⁻¹' X i
  have hclosed' :
      ∀ i, IsClosed (((↑) : kkmSimplex (Fin (k + 1)) → Fin (k + 1) → ℝ) ⁻¹' X' i) := fun i ↦
    (hclosed i).preimage hΦ₀_cont
  have hcov' : kkmSimplex (Fin (k + 1)) ⊆ ⋃ i, X' i := by
    intro w hw
    have hmem : Φ w ∈ s.closedSimplex := by
      rw [mem_kkmSimplex_iff] at hw
      exact s.mem_closedSimplex_iff.mpr ⟨w, hw.1, hw.2, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hmem)
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hfacet' : ∀ i, PaperLib.Geometry.simplicialFacet (Fin (k + 1)) i ⊆ X' i := fun i w hw ↦
    hfacet i (sum_smul_mem_faceSet_univ_erase s hw)
  obtain ⟨w, hw_simp, hw_inter⟩ :=
    PaperLib.Geometry.nonempty_kkmSimplex_inter_iInter_of_facet_cover hclosed' hcov' hfacet'
  rw [mem_kkmSimplex_iff] at hw_simp
  refine ⟨Φ w, s.mem_closedSimplex_iff.mpr ⟨w, hw_simp.1, hw_simp.2, rfl⟩, ?_⟩
  exact Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mp hw_inter i

/-- **Classical Facet-Cover KKM Theorem on `Affine.Simplex`**: let $E$ be a real topological vector
space, let $s$ be an affine $k$-simplex in $E$, and let $X_0, \dots, X_k \subseteq E$ be closed
sets covering `s.closedSimplex` such that each opposite facet `s.faceSet (Finset.univ.erase i)` is
contained in $X_i$. Then `s.closedSimplex ∩ ⋂ i, X i` is nonempty. -/
theorem nonempty_closedSimplex_inter_iInter_of_facet_cover {k : ℕ}
    (s : _root_.Affine.Simplex ℝ E k) {X : Fin (k + 1) → Set E}
    (hclosed : ∀ i, IsClosed (X i))
    (hcov : s.closedSimplex ⊆ ⋃ i, X i)
    (hfacet : ∀ i, s.faceSet (Finset.univ.erase i) ⊆ X i) :
    (s.closedSimplex ∩ ⋂ i, X i).Nonempty :=
  nonempty_closedSimplex_inter_iInter_of_preimage_facet_cover s
    (fun i ↦ (hclosed i).preimage continuous_subtype_val) hcov hfacet

/-- Relatively closed `convexHull` formulation of the classical facet-cover KKM theorem on an
affine $k$-simplex $s$ in a real topological vector space $E$. -/
theorem nonempty_closedSimplex_inter_iInter_of_preimage_convexHull {k : ℕ}
    (s : _root_.Affine.Simplex ℝ E k) {X : Fin (k + 1) → Set E}
    (hclosed : ∀ i, IsClosed (((↑) : s.closedSimplex → E) ⁻¹' X i))
    (hcov : s.closedSimplex ⊆ ⋃ i, X i)
    (hfacet : ∀ i, convexHull ℝ (s.points '' {j | j ≠ i}) ⊆ X i) :
    (s.closedSimplex ∩ ⋂ i, X i).Nonempty :=
  nonempty_closedSimplex_inter_iInter_of_preimage_facet_cover s hclosed hcov
    fun i ↦ (faceSet_univ_erase s i).trans_subset (hfacet i)

/-- Ambiently closed `convexHull` formulation of the classical facet-cover KKM theorem on an affine
$k$-simplex $s$ in a real topological vector space $E$. -/
theorem nonempty_closedSimplex_inter_iInter_of_convexHull_facet_cover {k : ℕ}
    (s : _root_.Affine.Simplex ℝ E k) {X : Fin (k + 1) → Set E}
    (hclosed : ∀ i, IsClosed (X i))
    (hcov : s.closedSimplex ⊆ ⋃ i, X i)
    (hfacet : ∀ i, convexHull ℝ (s.points '' {j | j ≠ i}) ⊆ X i) :
    (s.closedSimplex ∩ ⋂ i, X i).Nonempty :=
  nonempty_closedSimplex_inter_iInter_of_preimage_convexHull s
    (fun i ↦ (hclosed i).preimage continuous_subtype_val) hcov hfacet

end TopologicalFacetKKM

end PaperLib.Affine.Simplex
