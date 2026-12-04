module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector
public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import PaperLib.Combinatorics.LatticePolytope.UnimodularSimplex
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

/-!
# Unimodular Triangulations and Stanley's $h^*$-Polynomial Theorem

This module develops unimodular triangulations of convex lattice polytopes
$P \subseteq \mathbb{R}^\iota$, affine-dimension and Euler-characteristic rigidity for
unimodular triangulations, Stanley's (1980) lattice-point enumeration and $h^*$-polynomial
identification $h^*(P; X) = H_{K, d + 1}(X)$, and the concrete witness of the standard
$d$-simplex in $\mathbb{R}^d$.

## Main declarations

- `LatticePolytope.IsUnimodularTriangulation`, `LatticePolytope.isUnimodularTriangulation_def`,
  `LatticePolytope.isUnimodularTriangulation_iff`,
  `LatticePolytope.IsUnimodularTriangulation.faces_card_le`.
- `LatticePolytope.IsUnimodularTriangulation.affineDim_eq`,
  `LatticePolytope.IsUnimodularTriangulation.eulerChar_eq_one`,
  `LatticePolytope.IsUnimodularTriangulation.hNumber_succ_eq_zero`,
  `LatticePolytope.IsUnimodularTriangulation.natDegree_hPolynomial_le`.
- `LatticePolytope.IsUnimodularTriangulation.ehrCount_eq_sum_faceCount_choose`,
  `LatticePolytope.IsUnimodularTriangulation.one_sub_X_pow_mul_ehrhartSeries`,
  `LatticePolytope.IsUnimodularTriangulation.hStarPoly_eq_map_hPolynomial`,
  `LatticePolytope.IsUnimodularTriangulation.coeff_hStarPoly_eq_hNumber`,
  `LatticePolytope.IsUnimodularTriangulation.hasEhrhartRationalSeries`.
- `LatticePolytope.standardSimplexVertices`, `LatticePolytope.standardSimplexVertices_def`,
  `LatticePolytope.mem_standardSimplexVertices`, `LatticePolytope.standardSimplex`,
  `LatticePolytope.standardSimplex_def`, `LatticePolytope.mem_standardSimplex`,
  `LatticePolytope.convexHull_standardSimplexVertices`, `LatticePolytope.standardSimplexComplex`,
  `LatticePolytope.standardSimplexComplex_toPreAbstractSimplicialComplex`,
  `LatticePolytope.mem_standardSimplexComplex_faces`,
  `LatticePolytope.standardSimplexComplex_isUnimodularTriangulation`,
  `LatticePolytope.hStarPoly_standardSimplex`.
-/

public section

open scoped Pointwise Polynomial

namespace LatticePolytope

/-! ### Unimodular triangulations -/

section TriangulationDefs

/-- A geometric simplicial complex $K$ in $\mathbb{R}^\iota$ is a *unimodular triangulation* of
$P \subseteq \mathbb{R}^\iota$ of dimension $d$ if $K$ has finitely many faces, is pure of
dimension $d$, has underlying space $|K| = P$, and every face of $K$ is a unimodular lattice
simplex. -/
def IsUnimodularTriangulation {ι : Type*} (K : Geometry.SimplicialComplex ℝ (ι → ℝ))
    (P : Set (ι → ℝ)) (d : ℕ) : Prop :=
  K.faces.Finite ∧
    K.toPreAbstractSimplicialComplex.IsPure d ∧
    K.space = P ∧
    ∀ σ ∈ K.faces, IsUnimodularLatticeSimplex σ

/-- Definitional characterization of `LatticePolytope.IsUnimodularTriangulation`. -/
theorem isUnimodularTriangulation_def {ι : Type*} (K : Geometry.SimplicialComplex ℝ (ι → ℝ))
    (P : Set (ι → ℝ)) (d : ℕ) :
    IsUnimodularTriangulation K P d =
      (K.faces.Finite ∧
        K.toPreAbstractSimplicialComplex.IsPure d ∧
        K.space = P ∧
        ∀ σ ∈ K.faces, IsUnimodularLatticeSimplex σ) := by rfl

/-- Characterization of `LatticePolytope.IsUnimodularTriangulation`. -/
@[simp, grind =]
lemma isUnimodularTriangulation_iff {ι : Type*} {K : Geometry.SimplicialComplex ℝ (ι → ℝ)}
    {P : Set (ι → ℝ)} {d : ℕ} :
    IsUnimodularTriangulation K P d ↔
      K.faces.Finite ∧
        K.toPreAbstractSimplicialComplex.IsPure d ∧
        K.space = P ∧
        ∀ σ ∈ K.faces, IsUnimodularLatticeSimplex σ := Iff.rfl

/-- Every face of a $d$-dimensional unimodular triangulation has at most $d + 1$ vertices. -/
theorem IsUnimodularTriangulation.faces_card_le {ι : Type*}
    {K : Geometry.SimplicialComplex ℝ (ι → ℝ)} {P : Set (ι → ℝ)} {d : ℕ}
    (hK : IsUnimodularTriangulation K P d) {σ : Finset (ι → ℝ)} (hσ : σ ∈ K.faces) :
    σ.card ≤ d + 1 :=
  (isUnimodularTriangulation_iff.mp hK).2.1.card_le hσ

end TriangulationDefs

/-! ### Affine dimension, Euler characteristic, and $h$-vector degree bound -/

section DimensionAndEuler

private lemma IsUnimodularTriangulation.exists_facet {ι : Type*}
    {K : Geometry.SimplicialComplex ℝ (ι → ℝ)} {P : Set (ι → ℝ)} {d : ℕ}
    (hK : IsUnimodularTriangulation K P d) (hPne : P.Nonempty) :
    ∃ τ ∈ K.faces, τ.card = d + 1 := by
  rcases hPne with ⟨x, hx⟩
  rw [← (isUnimodularTriangulation_iff.mp hK).2.2.1, Geometry.SimplicialComplex.mem_space_iff] at hx
  rcases hx with ⟨σ, hσ, _⟩
  obtain ⟨τ, hτ, _, hcard⟩ := (isUnimodularTriangulation_iff.mp hK).2.1.exists_coface hσ
  exact ⟨τ, hτ, hcard⟩

private lemma centroid_eq_sum_inv_card {ι : Type*} (τ : Finset (ι → ℝ)) (hτne : τ.Nonempty) :
    τ.centroid ℝ id = ∑ v ∈ τ, ((τ.card : ℝ))⁻¹ • v := by
  have hsum : ∑ v ∈ τ, Finset.centroidWeights ℝ τ v = 1 :=
    Finset.sum_centroidWeights_eq_one_of_nonempty ℝ τ hτne
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _ hsum]
  exact Finset.sum_congr rfl fun v _ ↦ by simp [Finset.centroidWeights_apply]

private lemma centroid_eq_coe_centroid {ι : Type*} (τ : Finset (ι → ℝ)) (hτne : τ.Nonempty) :
    τ.centroid ℝ id = Finset.univ.centroid ℝ ((↑) : τ → (ι → ℝ)) := by
  have : Nonempty τ := Finset.nonempty_coe_sort.mpr hτne
  have hsum : ∑ v : τ, Finset.centroidWeights ℝ Finset.univ v = 1 :=
    Finset.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ Finset.univ_nonempty
  rw [centroid_eq_sum_inv_card τ hτne, Finset.centroid_def,
    Finset.affineCombination_eq_linear_combination _ _ _ hsum,
    ← Finset.sum_coe_sort τ (fun v ↦ ((τ.card : ℝ))⁻¹ • v)]
  exact Finset.sum_congr rfl fun v _ ↦ by simp [Finset.centroidWeights_apply]

private lemma sum_indicator_inv_card {ι : Type*} [DecidableEq (ι → ℝ)] {σ τ : Finset (ι → ℝ)}
    (hσne : σ.Nonempty) (hστ : σ ⊆ τ) :
    (∑ v ∈ τ, if v ∈ σ then ((σ.card : ℝ))⁻¹ else 0) = 1 ∧
      (∑ v ∈ τ, (if v ∈ σ then ((σ.card : ℝ))⁻¹ else 0) • v) = σ.centroid ℝ id := by
  have hcard : (σ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hσne.card_pos.ne'
  constructor
  · rw [← Finset.sum_subset hστ (fun _ _ hv ↦ ite_eq_right hv)]
    rw [Finset.sum_congr rfl fun _ hv ↦ ite_eq_left hv, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hcard]
  · rw [← Finset.sum_subset hστ (fun _ _ hv ↦ by simp [hv]), centroid_eq_sum_inv_card σ hσne]
    exact Finset.sum_congr rfl fun _ hv ↦ by simp [hv]

private lemma IsUnimodularTriangulation.subset_affineSpan_of_card_eq {ι : Type*} [Finite ι]
    {K : Geometry.SimplicialComplex ℝ (ι → ℝ)} {P : Set (ι → ℝ)} {d : ℕ}
    (hPconv : Convex ℝ P) (hK : IsUnimodularTriangulation K P d)
    {τ : Finset (ι → ℝ)} (hτ : τ ∈ K.faces) (hτcard : τ.card = d + 1) :
    P ⊆ affineSpan ℝ (τ : Set (ι → ℝ)) := by
  have := Fintype.ofFinite ι
  rcases isUnimodularTriangulation_iff.mp hK with ⟨hfin, -, hspace, -⟩
  have hτne : τ.Nonempty := K.nonempty_of_mem_faces hτ
  let x₀ : ι → ℝ := τ.centroid ℝ id
  have hx₀_int : x₀ ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (ι → ℝ))) := by
    have := Finset.nonempty_coe_sort.mpr hτne
    rw [show (τ : Set (ι → ℝ)) = Set.range ((↑) : τ → (ι → ℝ)) from Subtype.range_coe.symm,
      show x₀ = Finset.univ.centroid ℝ ((↑) : τ → (ι → ℝ)) from centroid_eq_coe_centroid τ hτne]
    exact (K.indep hτ).centroid_mem_intrinsicInterior_convexHull
  have hx₀P : x₀ ∈ P := hspace ▸ K.convexHull_subset_space hτ (τ.centroid_mem_convexHull hτne)
  let S : Set (ι → ℝ) := ⋃ ρ ∈ hfin.toFinset.erase τ, convexHull ℝ (ρ : Set (ι → ℝ))
  have hx₀_notS : x₀ ∉ S := by
    simp only [S, Set.mem_iUnion, exists_prop, Finset.mem_erase, Set.Finite.mem_toFinset]
    rintro ⟨ρ, ⟨hne, hρ⟩, hxρ⟩
    obtain ⟨u, hu, huρ, hxu⟩ :=
      Geometry.SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior hρ hxρ
    have hτu := Geometry.SimplicialComplex.eq_of_mem_intrinsicInterior hτ hu hx₀_int hxu
    exact hne (Finset.eq_of_subset_of_card_le (hτu ▸ huρ)
      ((hK.faces_card_le hρ).trans hτcard.symm.le)).symm
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp
    (isClosed_biUnion_finset fun ρ _ ↦ ρ.finite_toSet.isClosed_convexHull ℝ).isOpen_compl
    x₀ hx₀_notS
  have hx₀_span : x₀ ∈ affineSpan ℝ (τ : Set (ι → ℝ)) :=
    affineSpan_convexHull (𝕜 := ℝ) (τ : Set (ι → ℝ)) ▸
      subset_affineSpan ℝ _ (τ.centroid_mem_convexHull hτne)
  intro y hy
  by_cases hyx : y = x₀
  · exact hyx ▸ hx₀_span
  · have hnorm : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    let ε : ℝ := min (1 / 2) (δ / (2 * ‖y - x₀‖))
    have hεpos : 0 < ε := lt_min (by norm_num) (div_pos hδpos (by positivity))
    let z : ι → ℝ := AffineMap.lineMap x₀ y ε
    have hzP : z ∈ P := hPconv.lineMap_mem hx₀P hy ⟨hεpos.le, (min_le_left _ _).trans (by norm_num)⟩
    have hz_ball : z ∈ Metric.ball x₀ δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      dsimp only [z]
      rw [AffineMap.lineMap_apply, vadd_eq_add, add_sub_cancel_right, vsub_eq_sub, norm_smul,
        Real.norm_of_nonneg hεpos.le]
      calc
        ε * ‖y - x₀‖ ≤ (δ / (2 * ‖y - x₀‖)) * ‖y - x₀‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ = δ / 2 := by field_simp [hnorm.ne']
        _ < δ := half_lt_self hδpos
    rw [← hspace, Geometry.SimplicialComplex.mem_space_iff] at hzP
    rcases hzP with ⟨ρ, hρ, hzρ⟩
    have hρeq : ρ = τ := by
      by_contra hne
      exact hball hz_ball (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne, hfin.mem_toFinset.mpr hρ⟩)
        hzρ)
    have hz_span : z ∈ affineSpan ℝ (τ : Set (ι → ℝ)) :=
      affineSpan_convexHull (𝕜 := ℝ) (τ : Set (ι → ℝ)) ▸ subset_affineSpan ℝ _ (hρeq ▸ hzρ)
    have hy_eq : AffineMap.lineMap x₀ z ε⁻¹ = y := by
      simp [z, AffineMap.lineMap_apply, smul_smul, inv_mul_cancel₀ hεpos.ne']
    exact hy_eq ▸ AffineMap.lineMap_mem ε⁻¹ hx₀_span hz_span

private lemma IsUnimodularTriangulation.affineSpan_eq_of_card_eq {ι : Type*} [Finite ι]
    {K : Geometry.SimplicialComplex ℝ (ι → ℝ)} {P : Set (ι → ℝ)} {d : ℕ}
    (hPconv : Convex ℝ P) (hK : IsUnimodularTriangulation K P d)
    {τ : Finset (ι → ℝ)} (hτ : τ ∈ K.faces) (hτcard : τ.card = d + 1) :
    affineSpan ℝ P = affineSpan ℝ (τ : Set (ι → ℝ)) :=
  le_antisymm (affineSpan_le.mpr (hK.subset_affineSpan_of_card_eq hPconv hτ hτcard))
    (affineSpan_mono ℝ ((isUnimodularTriangulation_iff.mp hK).2.2.1 ▸ K.subset_space hτ))

/-- For any nonempty convex set $P \subseteq \mathbb{R}^\iota$ ($\iota$ finite) admitting a
$d$-dimensional unimodular triangulation, the affine dimension of $P$ equals $d$. -/
theorem IsUnimodularTriangulation.affineDim_eq {ι : Type*} [Finite ι]
    {K : Geometry.SimplicialComplex ℝ (ι → ℝ)} {P : Set (ι → ℝ)} {d : ℕ}
    (hPne : P.Nonempty) (hPconv : Convex ℝ P) (hK : IsUnimodularTriangulation K P d) :
    affineDim P = d := by
  obtain ⟨τ, hτ, hτcard⟩ := hK.exists_facet hPne
  rw [affineDim_def, ← direction_affineSpan, hK.affineSpan_eq_of_card_eq hPconv hτ hτcard,
    direction_affineSpan,
    show (τ : Set (ι → ℝ)) = Set.range ((↑) : τ → (ι → ℝ)) from Subtype.range_coe.symm]
  exact (K.indep hτ).finrank_vectorSpan (by rw [Fintype.card_coe, hτcard])

private lemma finrank_vectorSpan_face_lt {ι : Type*}
    {K : Geometry.SimplicialComplex ℝ (ι → ℝ)} {d : ℕ} (hd : 1 ≤ d)
    {ρ : Finset (ι → ℝ)} (hρ : ρ ∈ K.faces) (hρcard : ρ.card ≤ d) :
    Module.finrank ℝ (vectorSpan ℝ (ρ : Set (ι → ℝ))) < d := by
  have hcard : Fintype.card ↥ρ = (ρ.card - 1) + 1 := by
    rw [Fintype.card_coe, Nat.sub_add_cancel (K.nonempty_of_mem_faces hρ).card_pos]
  rw [show (ρ : Set (ι → ℝ)) = Set.range ((↑) : ρ → (ι → ℝ)) from Subtype.range_coe.symm,
    (K.indep hρ).finrank_vectorSpan hcard]
  omega

private lemma exists_generic_intrinsicInterior_point {ι : Type*} [Finite ι]
    {K : Geometry.SimplicialComplex ℝ (ι → ℝ)} {P : Set (ι → ℝ)} {d : ℕ}
    (hPconv : Convex ℝ P) (hK : IsUnimodularTriangulation K P d) (hd : 1 ≤ d)
    {σ₀ : Finset (ι → ℝ)} (hσ₀ : σ₀ ∈ K.faces) (hσ₀card : σ₀.card = d + 1) :
    ∃ q₀ ∈ intrinsicInterior ℝ (convexHull ℝ (σ₀ : Set (ι → ℝ))),
      ∀ ρ ∈ K.faces, ρ.card ≤ d → q₀ ∉ affineSpan ℝ (ρ : Set (ι → ℝ)) := by
  have := Fintype.ofFinite ι
  rcases isUnimodularTriangulation_iff.mp hK with ⟨hfin, -, hspace, -⟩
  let v : Fin (d + 1) ≃ σ₀ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hσ₀card])).symm
  let pts : Fin (d + 1) → (ι → ℝ) := fun j ↦ (v j).1
  have hpts_ind : AffineIndependent ℝ pts := (K.indep hσ₀).comp_embedding v.toEmbedding
  let w (t : ℝ) : Fin (d + 1) → ℝ := Fin.cons
    (1 - ∑ i : Fin d, t ^ (i.1 + 1) / ((d + 1 : ℕ) : ℝ))
    (fun i : Fin d ↦ t ^ (i.1 + 1) / ((d + 1 : ℕ) : ℝ))
  have hw_sum (t : ℝ) : ∑ j : Fin (d + 1), w t j = 1 := by rw [Fin.sum_univ_succ]; simp [w]
  have hw_pos (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (j : Fin (d + 1)) : 0 < w t j := by
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · simp only [w, Fin.cons_zero]
      have hterm : ∀ i : Fin d, t ^ (i.1 + 1) / ((d + 1 : ℕ) : ℝ) < 1 / ((d + 1 : ℕ) : ℝ) :=
        fun i ↦ div_lt_div_of_pos_right (pow_lt_one₀ ht.1.le ht.2 (Nat.succ_ne_zero _))
          (by positivity)
      have hsum_lt : ∑ i : Fin d, t ^ (i.1 + 1) / ((d + 1 : ℕ) : ℝ) <
          (d : ℝ) / ((d + 1 : ℕ) : ℝ) :=
        (Finset.sum_lt_sum (fun i _ ↦ (hterm i).le)
          ⟨⟨0, hd⟩, Finset.mem_univ _, hterm ⟨0, hd⟩⟩).trans_eq <| by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
      have hd_lt : (d : ℝ) / ((d + 1 : ℕ) : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]; push_cast; linarith
      linarith
    · simp only [w, Fin.cons_succ]; exact div_pos (pow_pos ht.1 _) (by positivity)
  let γ (t : ℝ) : ι → ℝ := Finset.univ.affineCombination ℝ pts (w t)
  have hγ_int (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      γ t ∈ intrinsicInterior ℝ (convexHull ℝ (σ₀ : Set (ι → ℝ))) := by
    have hrange : (σ₀ : Set (ι → ℝ)) = Set.range pts := by
      ext x; simp only [pts, Finset.mem_coe, Set.mem_range]
      exact ⟨fun hx ↦ ⟨v.symm ⟨x, hx⟩, by simp⟩, fun ⟨j, hj⟩ ↦ hj ▸ (v j).2⟩
    rw [hrange, hpts_ind.mem_intrinsicInterior_convexHull_iff]
    exact ⟨w t, hw_pos t ht, hw_sum t, rfl⟩
  have hbad : ∀ ρ : Finset (ι → ℝ), ρ ∈ K.faces → ρ.card ≤ d →
      ∃ B : Finset ℝ, ∀ t : ℝ, γ t ∈ affineSpan ℝ (ρ : Set (ι → ℝ)) → t ∈ B := by
    intro ρ hρ hρcard
    let H := affineSpan ℝ (ρ : Set (ι → ℝ))
    have hnot_sub : ¬ (σ₀ : Set (ι → ℝ)) ⊆ H := by
      intro hsub
      have hle := Submodule.finrank_mono
        (direction_affineSpan (k := ℝ) (s := (σ₀ : Set (ι → ℝ))) ▸
          AffineSubspace.direction_le (affineSpan_le.mpr hsub))
      rw [← direction_affineSpan, ← hK.affineSpan_eq_of_card_eq hPconv hσ₀ hσ₀card,
        direction_affineSpan, direction_affineSpan] at hle
      have hfin_σ := hK.affineDim_eq ⟨(K.nonempty_of_mem_faces hσ₀).choose,
        hspace ▸ K.subset_space hσ₀ (K.nonempty_of_mem_faces hσ₀).choose_spec⟩ hPconv
      rw [affineDim_def] at hfin_σ
      have hlt := finrank_vectorSpan_face_lt (K := K) hd hρ hρcard
      omega
    obtain ⟨u, huσ, huH⟩ := Set.not_subset.mp hnot_sub
    obtain ⟨p₀, hp₀⟩ := K.nonempty_of_mem_faces hρ
    have hp₀H : p₀ ∈ H := subset_affineSpan ℝ _ hp₀
    have hq_ne : H.direction.mkQ (u - p₀) ≠ 0 := fun h0 ↦ huH <| by
      have := AffineSubspace.vadd_mem_of_mem_direction
        ((Submodule.Quotient.mk_eq_zero H.direction).mp h0) hp₀H
      simpa [vadd_eq_add] using this
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero ℝ hq_ne
    let L : (ι → ℝ) →ₗ[ℝ] ℝ := ψ.comp H.direction.mkQ
    let φ : (ι → ℝ) →ᵃ[ℝ] ℝ :=
      { toFun := fun x ↦ L (x - p₀), linear := L
        map_vadd' := fun x y ↦ by
          simp only [vadd_eq_add]; rw [show y + x - p₀ = (x - p₀) + y by abel, map_add, add_comm] }
    have hφ_H : ∀ y ∈ H, φ y = 0 := fun y hy ↦ by
      have hy_dir : y - p₀ ∈ H.direction := by
        simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hy hp₀H
      change ψ (H.direction.mkQ (y - p₀)) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero H.direction).mpr hy_dir, map_zero]
    let poly : Polynomial ℝ :=
      Polynomial.C (φ (pts 0)) +
        ∑ i : Fin d, Polynomial.C ((φ (pts i.succ) - φ (pts 0)) / ((d + 1 : ℕ) : ℝ)) *
          Polynomial.X ^ (i.1 + 1)
    have hpoly_eval (t : ℝ) : poly.eval t = φ (γ t) := by
      rw [show φ (γ t) = Finset.univ.affineCombination ℝ (φ ∘ pts) (w t) from
        Finset.map_affineCombination Finset.univ pts (w t) (hw_sum t) φ,
        Finset.affineCombination_eq_linear_combination _ _ _ (hw_sum t), Fin.sum_univ_succ]
      simp only [poly, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, w, Fin.cons_zero,
        Fin.cons_succ, Function.comp_apply, smul_eq_mul]
      rw [sub_mul, one_mul, Finset.sum_mul, sub_eq_add_neg, add_assoc, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hpoly_ne : poly ≠ 0 := by
      intro hp0
      have h0 : φ (pts 0) = 0 := by
        have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) hp0
        simp only [poly, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff,
          Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
        rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right (Nat.zero_ne_add_one i.1), add_zero] at hc
        exact hc
      have hall : ∀ j : Fin (d + 1), φ (pts j) = 0 := fun j ↦ by
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
        · exact h0
        · have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff (i.1 + 1)) hp0
          simp only [poly, Polynomial.coeff_add, Polynomial.coeff_C, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, ↓reduceIte, zero_add, Polynomial.finsetSum_coeff,
            Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
          rw [Finset.sum_eq_single i] at hc
          · simp only [↓reduceIte] at hc
            have hden : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            rcases div_eq_zero_iff.mp hc with hnum | hden0
            · linarith
            · exact absurd hden0 hden
          · intro k _ hki; exact ite_eq_right fun heq ↦ hki (Fin.ext (by omega))
          · exact fun hi ↦ absurd (Finset.mem_univ i) hi
      exact hψ (show φ u = 0 by simpa [pts] using hall (v.symm ⟨u, huσ⟩))
    refine ⟨poly.roots.toFinset, fun t ht ↦ ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot, hpoly_eval,
      hφ_H (γ t) ht]
  let smallFaces := hfin.toFinset.filter fun ρ ↦ ρ.card ≤ d
  choose B hB using fun ρ : smallFaces ↦
    hbad ρ.1 (hfin.mem_toFinset.mp (Finset.mem_filter.mp ρ.2).1) (Finset.mem_filter.mp ρ.2).2
  obtain ⟨t, htIoo, htnot⟩ :=
    ((Set.Ioo_infinite zero_lt_one).sdiff (Finset.univ.biUnion B).finite_toSet).nonempty
  refine ⟨γ t, hγ_int t htIoo, fun ρ hρ hρcard hmem ↦ ?_⟩
  have hρmem : ρ ∈ smallFaces := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hρ, hρcard⟩
  exact htnot (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
    ⟨⟨ρ, hρmem⟩, Finset.mem_univ _, hB ⟨ρ, hρmem⟩ t hmem⟩))

private lemma IsUnimodularTriangulation.eulerChar_eq_one_of_zero {ι : Type*} [Finite ι]
    {K : Geometry.SimplicialComplex ℝ (ι → ℝ)} {P : Set (ι → ℝ)}
    (hPne : P.Nonempty) (hPconv : Convex ℝ P) (hK : IsUnimodularTriangulation K P 0) :
    K.toPreAbstractSimplicialComplex.eulerChar = 1 := by
  classical
  rcases isUnimodularTriangulation_iff.mp hK with ⟨hfin, -, hspace, -⟩
  obtain ⟨τ₀, hτ₀, hτ₀card⟩ := hK.exists_facet hPne
  obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hτ₀card
  have hsub := hK.subset_affineSpan_of_card_eq hPconv hτ₀ hτ₀card
  rw [hv₀, Finset.coe_singleton] at hsub
  have hfaces : hfin.toFinset = {{v₀}} := by
    ext σ; simp only [Set.Finite.mem_toFinset, Finset.mem_singleton]
    refine ⟨fun hσ ↦ ?_, fun h ↦ h ▸ hv₀ ▸ hτ₀⟩
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp
      (le_antisymm (hK.faces_card_le hσ) (K.nonempty_of_mem_faces hσ).card_pos)
    have hvP : v ∈ P := hspace ▸ K.subset_space hσ (hv ▸ Finset.mem_singleton_self v)
    rw [hv, (AffineSubspace.mem_affineSpan_singleton ℝ (ι → ℝ)).mp (hsub hvP)]
  rw [PreAbstractSimplicialComplex.eulerChar_eq_sum_toFinset hfin, hfaces, Finset.sum_singleton]
  simp

private lemma sum_powerset_neg_one_pow {α : Type*} {s : Finset α} (hs : s.Nonempty) :
    ∑ ρ ∈ s.powerset, (-1 : ℤ) ^ ρ.card = 0 := by
  classical
  obtain ⟨a, ha⟩ := hs
  let t := s.erase a
  have hat : a ∉ t := Finset.notMem_erase a s
  have hdisj : Disjoint t.powerset (t.powerset.image (insert a)) :=
    Finset.disjoint_left.mpr fun ρ hρt hρimg ↦ by
      rcases Finset.mem_image.mp hρimg with ⟨ρ', _, rfl⟩
      exact hat (Finset.mem_powerset.mp hρt (Finset.mem_insert_self a ρ'))
  have hsum_img : ∑ ρ ∈ t.powerset.image (insert a), (-1 : ℤ) ^ ρ.card =
      -∑ ρ ∈ t.powerset, (-1 : ℤ) ^ ρ.card := by
    rw [Finset.sum_image, ← Finset.sum_neg_distrib]
    · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      rw [Finset.card_insert_of_notMem (fun h ↦ hat (Finset.mem_powerset.mp hρ h)), pow_succ,
        mul_neg_one]
    · intro ρ₁ hρ₁ ρ₂ hρ₂ hEq
      have ha₁ : a ∉ ρ₁ := fun h ↦ hat (Finset.mem_powerset.mp hρ₁ h)
      have ha₂ : a ∉ ρ₂ := fun h ↦ hat (Finset.mem_powerset.mp hρ₂ h)
      have := congrArg (fun u ↦ u.erase a) hEq
      rwa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] at this
  rw [← Finset.insert_erase ha, Finset.powerset_insert, Finset.sum_union hdisj, hsum_img,
    add_neg_cancel]

private lemma sum_powerset_neg_one_pow_succ {α : Type*} {s : Finset α} (hs : s.Nonempty) :
    ∑ ρ ∈ s.powerset, (-1 : ℤ) ^ (ρ.card + 1) = 0 := by
  have h0 : ∑ ρ ∈ s.powerset, (-1 : ℤ) ^ (ρ.card + 1) =
      (-1 : ℤ) * ∑ ρ ∈ s.powerset, (-1 : ℤ) ^ ρ.card := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ pow_succ' _ _
  rw [h0, sum_powerset_neg_one_pow hs, mul_zero]

private lemma exists_barycentric_coords_of_facet {ι : Type*} [Finite ι]
    {K : Geometry.SimplicialComplex ℝ (ι → ℝ)} {P : Set (ι → ℝ)} {d : ℕ}
    (hPconv : Convex ℝ P) (hK : IsUnimodularTriangulation K P d)
    {τ : Finset (ι → ℝ)} (hτ : τ ∈ K.faces) (hτcard : τ.card = d + 1)
    {q₀ : ι → ℝ} (hq₀ : q₀ ∈ P) :
    ∃ c : (ι → ℝ) → ℝ, ∑ v ∈ τ, c v = 1 ∧ ∑ v ∈ τ, c v • v = q₀ := by
  have hspan : q₀ ∈ affineSpan ℝ (τ : Set (ι → ℝ)) :=
    hK.subset_affineSpan_of_card_eq hPconv hτ hτcard hq₀
  rw [show (τ : Set (ι → ℝ)) = Set.range ((↑) : τ → (ι → ℝ)) from Subtype.range_coe.symm] at hspan
  obtain ⟨w, hwsum, hwcomb⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hspan
  classical
  refine ⟨fun v ↦ if hv : v ∈ τ then w ⟨v, hv⟩ else 0, ?_, ?_⟩
  · rw [← Finset.sum_coe_sort τ]; simpa using hwsum
  · rw [← Finset.sum_coe_sort τ (fun v ↦ (if hv : v ∈ τ then w ⟨v, hv⟩ else 0) • v),
      hwcomb, Finset.affineCombination_eq_linear_combination _ _ _ hwsum]
    exact Finset.sum_congr rfl fun v _ ↦ by simp [v.2]

private lemma eq_barycentric_coords_of_mem {ι : Type*}
    {K : Geometry.SimplicialComplex ℝ (ι → ℝ)} {τ : Finset (ι → ℝ)} (hτ : τ ∈ K.faces)
    {c₁ c₂ : (ι → ℝ) → ℝ} (hs₁ : ∑ v ∈ τ, c₁ v = 1) (hs₂ : ∑ v ∈ τ, c₂ v = 1)
    (hc : ∑ v ∈ τ, c₁ v • v = ∑ v ∈ τ, c₂ v • v) :
    ∀ v ∈ τ, c₁ v = c₂ v := by
  have hs₁' : ∑ v : τ, c₁ v.1 = 1 := by rwa [Finset.sum_coe_sort τ c₁]
  have hs₂' : ∑ v : τ, c₂ v.1 = 1 := by rwa [Finset.sum_coe_sort τ c₂]
  have hcomb : Finset.univ.affineCombination ℝ ((↑) : τ → (ι → ℝ)) (fun v ↦ c₁ v.1) =
      Finset.univ.affineCombination ℝ ((↑) : τ → (ι → ℝ)) (fun v ↦ c₂ v.1) := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hs₁',
      Finset.affineCombination_eq_linear_combination _ _ _ hs₂',
      Finset.sum_coe_sort τ (fun v ↦ c₁ v • v), Finset.sum_coe_sort τ (fun v ↦ c₂ v • v), hc]
  exact fun v hv ↦ ((K.indep hτ).affineCombination_eq_iff_eq hs₁' hs₂').mp hcomb
    ⟨v, hv⟩ (Finset.mem_univ _)

private lemma IsUnimodularTriangulation.eulerChar_eq_one_of_pos {ι : Type*} [Finite ι]
    {K : Geometry.SimplicialComplex ℝ (ι → ℝ)} {P : Set (ι → ℝ)} {d : ℕ}
    (hPne : P.Nonempty) (hPconv : Convex ℝ P) (hK : IsUnimodularTriangulation K P d)
    (hd : 1 ≤ d) :
    K.toPreAbstractSimplicialComplex.eulerChar = 1 := by
  classical
  have := Fintype.ofFinite ι
  rcases isUnimodularTriangulation_iff.mp hK with ⟨hfin, hpure, hspace, -⟩
  obtain ⟨σ₀, hσ₀, hσ₀card⟩ := hK.exists_facet hPne
  obtain ⟨q₀, hq₀_int, hq₀_avoid⟩ :=
    exists_generic_intrinsicInterior_point hPconv hK hd hσ₀ hσ₀card
  have hq₀P : q₀ ∈ P := hspace ▸ K.convexHull_subset_space hσ₀ (intrinsicInterior_subset hq₀_int)
  let facets : Finset (Finset (ι → ℝ)) := hfin.toFinset.filter fun τ ↦ τ.card = d + 1
  have hfacets_mem : ∀ {τ}, τ ∈ facets ↔ τ ∈ K.faces ∧ τ.card = d + 1 := fun {τ} ↦ by
    simp [facets, Set.Finite.mem_toFinset]
  choose c hcsum hccomb using fun τ : facets ↦
    exists_barycentric_coords_of_facet hPconv hK (hfacets_mem.mp τ.2).1
      (hfacets_mem.mp τ.2).2 hq₀P
  have hc_ne_zero : ∀ (τ : facets) (v : ι → ℝ), v ∈ τ.1 → c τ v ≠ 0 := by
    intro τ v hv hcv0
    have hτ := (hfacets_mem.mp τ.2).1
    have hτcard := (hfacets_mem.mp τ.2).2
    let ρ := τ.1.erase v
    have hρne : ρ.Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv, hτcard]; omega)
    have hρ : ρ ∈ K.faces := K.down_closed hτ (Finset.erase_subset v τ.1) hρne
    have hρcard : ρ.card ≤ d := by rw [Finset.card_erase_of_mem hv, hτcard]; omega
    have hsumρ : ∑ u ∈ ρ, c τ u = 1 := by
      rw [← hcsum τ, ← Finset.add_sum_erase τ.1 (c τ) hv, hcv0, zero_add]
    have hcombρ : ∑ u ∈ ρ, c τ u • u = q₀ := by
      rw [← hccomb τ, ← Finset.add_sum_erase τ.1 (fun u ↦ c τ u • u) hv, hcv0, zero_smul, zero_add]
    have hq₀_mem : q₀ ∈ affineSpan ℝ (ρ : Set (ι → ℝ)) := by
      rw [← hcombρ, show (ρ : Set (ι → ℝ)) = Set.range ((↑) : ρ → (ι → ℝ)) from
        Subtype.range_coe.symm]
      have hsumρ' : ∑ u : ρ, c τ u.1 = 1 := by rwa [Finset.sum_coe_sort ρ (c τ)]
      rw [← Finset.sum_coe_sort ρ (fun u ↦ c τ u • u),
        ← Finset.affineCombination_eq_linear_combination _ _ _ hsumρ']
      exact affineCombination_mem_affineSpan hsumρ' ((↑) : ρ → (ι → ℝ))
    exact hq₀_avoid ρ hρ hρcard hq₀_mem
  let vis (τ : facets) : Finset (ι → ℝ) := τ.1.filter fun v ↦ c τ v < 0
  have hvis_sub (τ : facets) : vis τ ⊆ τ.1 := Finset.filter_subset _ _
  have hvis_ssub (τ : facets) : vis τ ⊂ τ.1 :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hvis_sub τ, fun heq ↦ by
      have hsum_neg : ∑ v ∈ τ.1, c τ v ≤ 0 :=
        Finset.sum_nonpos fun v hv ↦ (Finset.mem_filter.mp (heq ▸ hv)).2.le
      linarith [hcsum τ]⟩
  have hσ₀_facets : σ₀ ∈ facets := hfacets_mem.mpr ⟨hσ₀, hσ₀card⟩
  have hvis_empty_iff : ∀ τ : facets, vis τ = ∅ ↔ τ.1 = σ₀ := by
    intro τ
    constructor
    · intro hempty
      have hτ := (hfacets_mem.mp τ.2).1
      have hpos : ∀ v ∈ τ.1, 0 < c τ v := fun v hv ↦ lt_of_le_of_ne
        (not_lt.mp fun hlt ↦ Finset.notMem_empty v (hempty ▸ Finset.mem_filter.mpr ⟨hv, hlt⟩))
        (hc_ne_zero τ v hv).symm
      have hq₀_τ : q₀ ∈ intrinsicInterior ℝ (convexHull ℝ (τ.1 : Set (ι → ℝ))) := by
        rw [show (τ.1 : Set (ι → ℝ)) = Set.range ((↑) : τ.1 → (ι → ℝ)) from
          Subtype.range_coe.symm, (K.indep hτ).mem_intrinsicInterior_convexHull_iff]
        have hs' : ∑ v : τ.1, c τ v.1 = 1 := by rw [Finset.sum_coe_sort τ.1 (c τ)]; exact hcsum τ
        refine ⟨fun v ↦ c τ v.1, fun v ↦ hpos v.1 v.2, hs', ?_⟩
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hs',
          Finset.sum_coe_sort τ.1 (fun v ↦ c τ v • v), hccomb τ]
      exact Geometry.SimplicialComplex.eq_of_mem_intrinsicInterior hτ hσ₀ hq₀_τ hq₀_int
    · intro heq
      have hq₀_copy := hq₀_int
      rw [show (σ₀ : Set (ι → ℝ)) = Set.range ((↑) : σ₀ → (ι → ℝ)) from Subtype.range_coe.symm,
        (K.indep hσ₀).mem_intrinsicInterior_convexHull_iff] at hq₀_copy
      rcases hq₀_copy with ⟨w, hwpos, hwsum, hwcomb⟩
      let wext : (ι → ℝ) → ℝ := fun v ↦ if hv : v ∈ σ₀ then w ⟨v, hv⟩ else 0
      have hwext_sum : ∑ v ∈ σ₀, wext v = 1 := by
        rw [← Finset.sum_coe_sort σ₀]; simpa [wext] using hwsum
      have hwext_comb : ∑ v ∈ σ₀, wext v • v = q₀ := by
        rw [← Finset.sum_coe_sort σ₀ (fun v ↦ wext v • v), ← hwcomb,
          Finset.affineCombination_eq_linear_combination _ _ _ hwsum]
        exact Finset.sum_congr rfl fun v _ ↦ by simp [wext, v.2]
      have hceq := eq_barycentric_coords_of_mem hσ₀ (heq ▸ hcsum τ) hwext_sum
        ((heq ▸ hccomb τ).trans hwext_comb.symm)
      refine Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
      rw [Finset.mem_filter] at hv
      have hvσ : v ∈ σ₀ := heq ▸ hv.1
      have hposv : 0 < c τ v := by rw [hceq v hvσ]; simpa [wext, hvσ] using hwpos ⟨v, hvσ⟩
      linarith [hv.2]
  have hmem_hull_small : ∀ {σ : Finset (ι → ℝ)} (hσ : σ ∈ K.faces) (τ : facets),
      vis τ ⊆ σ → σ ⊆ τ.1 →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        AffineMap.lineMap (σ.centroid ℝ id) q₀ ε ∈ convexHull ℝ (τ.1 : Set (ι → ℝ)) := by
    intro σ hσ τ hvis hστ
    have hσne : σ.Nonempty := K.nonempty_of_mem_faces hσ
    let M : ℝ := 1 + ∑ v ∈ τ.1, |c τ v|
    have hM : 1 ≤ M := by
      have : 0 ≤ ∑ v ∈ τ.1, |c τ v| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    let ε₀ : ℝ := min (1 / 2) (1 / (2 * (σ.card : ℝ) * M))
    have hσcard_pos : (0 : ℝ) < (σ.card : ℝ) := Nat.cast_pos.mpr hσne.card_pos
    refine ⟨ε₀, lt_min (by norm_num) (by positivity), fun ε hε0 hεlt ↦ ?_⟩
    have hε1 : ε < 1 / 2 := hεlt.trans_le (min_le_left _ _)
    have hε2 : ε < 1 / (2 * (σ.card : ℝ) * M) := hεlt.trans_le (min_le_right _ _)
    let wσ : (ι → ℝ) → ℝ := fun v ↦ if v ∈ σ then ((σ.card : ℝ))⁻¹ else 0
    have hwσ_sum : ∑ v ∈ τ.1, wσ v = 1 := (sum_indicator_inv_card hσne hστ).1
    have hwσ_comb : ∑ v ∈ τ.1, wσ v • v = σ.centroid ℝ id := (sum_indicator_inv_card hσne hστ).2
    let α : (ι → ℝ) → ℝ := fun v ↦ (1 - ε) * wσ v + ε * c τ v
    rw [Finset.mem_convexHull']
    refine ⟨α, fun v hvτ ↦ ?_, ?_, ?_⟩
    · by_cases hvσ : v ∈ σ
      · have hcv : |c τ v| ≤ M := by
          have hle := Finset.single_le_sum (f := fun u ↦ |c τ u|) (fun _ _ ↦ abs_nonneg _) hvτ
          linarith
        have hcv_ge : -M ≤ c τ v := neg_le.mp ((neg_le_abs (c τ v)).trans (by linarith))
        have h1ε : (1 / 2 : ℝ) ≤ 1 - ε := by linarith
        have hwv : wσ v = ((σ.card : ℝ))⁻¹ := ite_eq_left hvσ
        have hterm1 : 1 / (2 * (σ.card : ℝ)) ≤ (1 - ε) * wσ v := by
          rw [hwv, show 1 / (2 * (σ.card : ℝ)) = (1 / 2) * (σ.card : ℝ)⁻¹ by ring]
          exact mul_le_mul_of_nonneg_right h1ε (by positivity)
        have hterm2 : -(1 / (2 * (σ.card : ℝ))) ≤ ε * c τ v := by
          have hεM : ε * M ≤ 1 / (2 * (σ.card : ℝ)) :=
            (mul_le_mul_of_nonneg_right hε2.le (by linarith)).trans_eq <| by
              have hMpos : M ≠ 0 := by linarith
              field_simp [hσcard_pos.ne', hMpos]
          nlinarith [mul_le_mul_of_nonneg_left hcv_ge hε0.le]
        dsimp only [α]; linarith
      · have hcv_nonneg : 0 ≤ c τ v := by
          by_contra hlt; exact hvσ (hvis (Finset.mem_filter.mpr ⟨hvτ, not_le.mp hlt⟩))
        have hw0 : wσ v = 0 := ite_eq_right hvσ
        dsimp only [α]
        rw [hw0, mul_zero, zero_add]
        exact mul_nonneg hε0.le hcv_nonneg
    · simp only [α, Finset.sum_add_distrib, ← Finset.mul_sum, hwσ_sum, hcsum τ]; ring
    · simp only [α, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
        hwσ_comb, hccomb τ, AffineMap.lineMap_apply_module, add_comm]
  have hunique_owner : ∀ {σ : Finset (ι → ℝ)} (hσ : σ ∈ K.faces),
      ∃! τ : facets, vis τ ⊆ σ ∧ σ ⊆ τ.1 := by
    intro σ hσ
    have hσne : σ.Nonempty := K.nonempty_of_mem_faces hσ
    let xσ := σ.centroid ℝ id
    have hxσ_int : xσ ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set (ι → ℝ))) := by
      have := Finset.nonempty_coe_sort.mpr hσne
      rw [show xσ = Finset.univ.centroid ℝ ((↑) : σ → (ι → ℝ)) from centroid_eq_coe_centroid σ hσne,
        show (σ : Set (ι → ℝ)) = Set.range ((↑) : σ → (ι → ℝ)) from Subtype.range_coe.symm]
      exact (K.indep hσ).centroid_mem_intrinsicInterior_convexHull
    have hxσP : xσ ∈ P := hspace ▸ K.convexHull_subset_space hσ (σ.centroid_mem_convexHull hσne)
    let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
    have hε_Icc (n : ℕ) : ε n ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
    have hchoose : ∀ n : ℕ, ∃ τ : facets,
        AffineMap.lineMap xσ q₀ (ε n) ∈ convexHull ℝ (τ.1 : Set (ι → ℝ)) := fun n ↦ by
      have hzP : AffineMap.lineMap xσ q₀ (ε n) ∈ P := hPconv.lineMap_mem hxσP hq₀P (hε_Icc n)
      rw [← hspace, Geometry.SimplicialComplex.mem_space_iff] at hzP
      rcases hzP with ⟨ρ, hρ, hzρ⟩
      obtain ⟨τ, hτ, hρτ, hτcard⟩ := hpure.exists_coface hρ
      exact ⟨⟨τ, hfacets_mem.mpr ⟨hτ, hτcard⟩⟩, convexHull_mono (Finset.coe_subset.mpr hρτ) hzρ⟩
    choose f hf using hchoose
    have : Finite facets := Finset.finite_toSet facets
    obtain ⟨τ, hτ_inf⟩ := Finite.exists_infinite_fiber f
    have hτ_set_inf : (f ⁻¹' {τ}).Infinite := Set.infinite_coe_iff.mp hτ_inf
    have hxσ_mem : xσ ∈ convexHull ℝ (τ.1 : Set (ι → ℝ)) := by
      by_contra hnot
      obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp
        (τ.1.finite_toSet.isClosed_convexHull ℝ).isOpen_compl xσ hnot
      let D : ℝ := ‖q₀ - xσ‖ + 1
      obtain ⟨N, hN⟩ := exists_nat_gt (D / δ)
      obtain ⟨n, hn_eq, hn_not_lt⟩ := (hτ_set_inf.sdiff (Set.finite_lt_nat N)).nonempty
      have hn_ge : N ≤ n := not_lt.mp hn_not_lt
      have hmem_hull : AffineMap.lineMap xσ q₀ (ε n) ∈ convexHull ℝ (τ.1 : Set (ι → ℝ)) := by
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hn_eq; exact hn_eq ▸ hf n
      have hdist : dist (AffineMap.lineMap xσ q₀ (ε n)) xσ < δ := by
        rw [dist_eq_norm, AffineMap.lineMap_apply, vadd_eq_add, add_sub_cancel_right, vsub_eq_sub,
          norm_smul, Real.norm_of_nonneg (by positivity)]
        have hε_lt : ε n < δ / D := by
          have hN' : D / δ < (n : ℝ) + 2 :=
            lt_of_lt_of_le hN (by exact_mod_cast (show N ≤ n + 2 by omega))
          rw [div_lt_iff₀ hδpos] at hN'
          rw [lt_div_iff₀ (by positivity : 0 < D)]
          calc
            ε n * D = D / ((n : ℝ) + 2) := by simp [ε, mul_comm, div_eq_mul_inv]
            _ < δ := (div_lt_iff₀ (by positivity)).mpr (by linarith)
        exact (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hε_lt (by simp [D]) (by positivity)
          (by positivity)).trans_eq (div_mul_cancel₀ δ (by positivity))
      exact hball hdist hmem_hull
    have hστ : σ ⊆ τ.1 := by
      have hinter := K.inter_subset_convexHull hσ (hfacets_mem.mp τ.2).1
        ⟨σ.centroid_mem_convexHull hσne, hxσ_mem⟩
      rw [← Finset.coe_inter] at hinter
      rw [show (σ : Set (ι → ℝ)) = Set.range ((↑) : σ → (ι → ℝ)) from Subtype.range_coe.symm]
        at hxσ_int
      have huniv := (K.indep hσ).eq_univ_of_mem_intrinsicInterior_convexHull hxσ_int
        (s := {v : σ | v.1 ∈ τ.1}) (by
          convert hinter using 2; ext x
          simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Finset.mem_coe,
            Finset.mem_inter]
          exact ⟨fun ⟨a, ha, haτ, hax⟩ ↦ hax ▸ ⟨ha, haτ⟩, fun ⟨hxσ, hxτ⟩ ↦ ⟨x, hxσ, hxτ, rfl⟩⟩)
      intro v hv
      have : (⟨v, hv⟩ : σ) ∈ {v : σ | v.1 ∈ τ.1} := huniv ▸ Set.mem_univ _
      simpa using this
    have hvis : vis τ ⊆ σ := by
      obtain ⟨n, hn⟩ := hτ_set_inf.nonempty
      have hmem_hull : AffineMap.lineMap xσ q₀ (ε n) ∈ convexHull ℝ (τ.1 : Set (ι → ℝ)) := by
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hn; exact hn ▸ hf n
      rcases Finset.mem_convexHull'.mp hmem_hull with ⟨α, hαnn, hαsum, hαcomb⟩
      let wσ : (ι → ℝ) → ℝ := fun v ↦ if v ∈ σ then ((σ.card : ℝ))⁻¹ else 0
      have hwσ_sum : ∑ v ∈ τ.1, wσ v = 1 := (sum_indicator_inv_card hσne hστ).1
      have hwσ_comb : ∑ v ∈ τ.1, wσ v • v = xσ := (sum_indicator_inv_card hσne hστ).2
      let β : (ι → ℝ) → ℝ := fun v ↦ (1 - ε n) * wσ v + ε n * c τ v
      have hβsum : ∑ v ∈ τ.1, β v = 1 := by
        simp only [β, Finset.sum_add_distrib, ← Finset.mul_sum, hwσ_sum, hcsum τ]; ring
      have hβcomb : ∑ v ∈ τ.1, β v • v = ∑ v ∈ τ.1, α v • v := by
        simp only [β, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hwσ_comb,
          hccomb τ, hαcomb, AffineMap.lineMap_apply_module, add_comm]
      have hbeq := eq_barycentric_coords_of_mem (hfacets_mem.mp τ.2).1 hβsum hαsum hβcomb
      intro v hv
      by_contra hvσ
      rw [Finset.mem_filter] at hv
      have hw0 : wσ v = 0 := ite_eq_right hvσ
      have hnonneg : 0 ≤ ε n * c τ v := by
        have := hbeq v hv.1; dsimp only [β] at this
        rw [hw0, mul_zero, zero_add] at this; exact this ▸ hαnn v hv.1
      linarith [mul_neg_of_pos_of_neg (by positivity : 0 < ε n) hv.2]
    refine ⟨τ, ⟨hvis, hστ⟩, fun τ' ⟨hvis', hστ'⟩ ↦ ?_⟩
    by_contra hne
    obtain ⟨ε₁, hε₁pos, hmem₁⟩ := hmem_hull_small hσ τ hvis hστ
    obtain ⟨ε₂, hε₂pos, hmem₂⟩ := hmem_hull_small hσ τ' hvis' hστ'
    let ε₀ := min ε₁ ε₂
    have hε₀pos : 0 < ε₀ := lt_min hε₁pos hε₂pos
    have hε₀le₁ : ε₀ ≤ ε₁ := min_le_left _ _
    have hε₀le₂ : ε₀ ≤ ε₂ := min_le_right _ _
    let t₁ := ε₀ / 2
    let t₂ := ε₀ / 3
    let ρ := τ.1 ∩ τ'.1
    have hτ := (hfacets_mem.mp τ.2).1
    have hτ' := (hfacets_mem.mp τ'.2).1
    have hρ : ρ ∈ K.faces := K.down_closed hτ Finset.inter_subset_left
      (hσne.mono (Finset.subset_inter hστ hστ'))
    have hρcard : ρ.card ≤ d := by
      have hlt : ρ.card < τ.1.card := Finset.card_lt_card <|
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq ↦ by
          have hsub : τ.1 ⊆ τ'.1 := heq ▸ Finset.inter_subset_right
          have hcardeq : τ'.1.card ≤ τ.1.card := by
            rw [(hfacets_mem.mp τ'.2).2, (hfacets_mem.mp τ.2).2]
          exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcardeq).symm)⟩
      have hτcard := (hfacets_mem.mp τ.2).2; omega
    have hspan_of : ∀ {t : ℝ}, 0 < t → t < ε₀ →
        AffineMap.lineMap xσ q₀ t ∈ affineSpan ℝ (ρ : Set (ι → ℝ)) := fun ht0 htlt ↦ by
      rw [← affineSpan_convexHull (𝕜 := ℝ) (ρ : Set (ι → ℝ))]
      have h := K.inter_subset_convexHull hτ hτ'
        ⟨hmem₁ _ ht0 (htlt.trans_le hε₀le₁), hmem₂ _ ht0 (htlt.trans_le hε₀le₂)⟩
      rw [← Finset.coe_inter] at h; exact subset_affineSpan ℝ _ h
    have hq₀_eq :
        AffineMap.lineMap (AffineMap.lineMap xσ q₀ t₂) (AffineMap.lineMap xσ q₀ t₁)
          ((1 - t₂) / (t₁ - t₂)) = q₀ := by
      have hdiff : t₁ - t₂ ≠ 0 := by dsimp [t₁, t₂]; linarith
      funext i
      simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hdiff]; ring
    exact hq₀_avoid ρ hρ hρcard (hq₀_eq ▸ AffineMap.lineMap_mem ((1 - t₂) / (t₁ - t₂))
      (hspan_of (by positivity) (by dsimp [t₂]; linarith))
      (hspan_of (by positivity) (by dsimp [t₁]; linarith)))
  let owner (σ : Finset (ι → ℝ)) : facets :=
    if hσ : σ ∈ K.faces then (hunique_owner hσ).choose else ⟨σ₀, hσ₀_facets⟩
  have howner_spec : ∀ {σ : Finset (ι → ℝ)} (hσ : σ ∈ K.faces),
      vis (owner σ) ⊆ σ ∧ σ ⊆ (owner σ).1 := fun hσ ↦ by
    simp only [owner, hσ, ↓reduceDIte]; exact (hunique_owner hσ).choose_spec.1
  have howner_eq : ∀ {σ : Finset (ι → ℝ)} (hσ : σ ∈ K.faces) (τ : facets),
      vis τ ⊆ σ → σ ⊆ τ.1 → owner σ = τ := fun hσ τ hvis hστ ↦ by
    simp only [owner, hσ, ↓reduceDIte]; exact ((hunique_owner hσ).choose_spec.2 τ ⟨hvis, hστ⟩).symm
  rw [PreAbstractSimplicialComplex.eulerChar_eq_sum_toFinset hfin,
    ← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset facets)) (g := owner)
      (fun _ _ ↦ Finset.mem_univ _)]
  have hterm : ∀ τ : facets,
      ∑ σ ∈ hfin.toFinset.filter (fun σ ↦ owner σ = τ), (-1 : ℤ) ^ (σ.card + 1) =
        if τ = ⟨σ₀, hσ₀_facets⟩ then 1 else 0 := by
    intro τ
    by_cases hτeq : τ = ⟨σ₀, hσ₀_facets⟩
    · rw [ite_eq_left hτeq]
      have hτval : τ.1 = σ₀ := congrArg Subtype.val hτeq
      have hset : hfin.toFinset.filter (fun σ ↦ owner σ = τ) = σ₀.powerset.erase ∅ := by
        ext σ
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_erase,
          Finset.mem_powerset]
        refine ⟨fun ⟨hσ, hown⟩ ↦
          ⟨(K.nonempty_of_mem_faces hσ).ne_empty, hτval ▸ hown ▸ (howner_spec hσ).2⟩,
          fun ⟨hne, hσσ₀⟩ ↦ ?_⟩
        have hσ : σ ∈ K.faces := K.down_closed hσ₀ hσσ₀ (Finset.nonempty_iff_ne_empty.mpr hne)
        exact ⟨hσ, howner_eq hσ τ (((hvis_empty_iff τ).mpr hτval).symm ▸ Finset.empty_subset σ)
          (hτval ▸ hσσ₀)⟩
      rw [hset]
      have hsum := sum_powerset_neg_one_pow_succ (K.nonempty_of_mem_faces hσ₀)
      rw [← Finset.add_sum_erase σ₀.powerset (fun σ ↦ (-1 : ℤ) ^ (σ.card + 1))
        (Finset.mem_powerset.mpr (Finset.empty_subset σ₀))] at hsum
      simp only [Finset.card_empty, zero_add, pow_one] at hsum; linarith
    · rw [ite_eq_right hτeq]
      have hτval : τ.1 ≠ σ₀ := fun h ↦ hτeq (Subtype.ext h)
      have hvis_ne : (vis τ).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
        hτval ((hvis_empty_iff τ).mp hemp)
      have hsdiff_ne : (τ.1 \ vis τ).Nonempty :=
        Finset.sdiff_nonempty.mpr (hvis_ssub τ).not_subset
      have hbij :
          ∑ ρ ∈ (τ.1 \ vis τ).powerset, (-1 : ℤ) ^ ((vis τ).card + 1) * (-1 : ℤ) ^ ρ.card =
            ∑ σ ∈ hfin.toFinset.filter (fun σ ↦ owner σ = τ), (-1 : ℤ) ^ (σ.card + 1) := by
        refine Finset.sum_bij (fun ρ _ ↦ vis τ ∪ ρ) ?_ ?_ ?_ ?_
        · intro ρ hρ
          have hsub : vis τ ∪ ρ ⊆ τ.1 := Finset.union_subset (hvis_sub τ)
            ((Finset.mem_powerset.mp hρ).trans Finset.sdiff_subset)
          have hmem : vis τ ∪ ρ ∈ K.faces :=
            K.down_closed (hfacets_mem.mp τ.2).1 hsub (hvis_ne.mono Finset.subset_union_left)
          exact Finset.mem_filter.mpr
            ⟨hfin.mem_toFinset.mpr hmem, howner_eq hmem τ Finset.subset_union_left hsub⟩
        · intro ρ₁ hρ₁ ρ₂ hρ₂ hEq
          have hd₁ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hρ₁)
          have hd₂ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hρ₂)
          have := congrArg (fun u ↦ u \ vis τ) hEq
          rwa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] at this
        · intro σ hσf
          obtain ⟨hσ', hown⟩ := Finset.mem_filter.mp hσf
          obtain ⟨hvisσ, hστ⟩ := hown ▸ howner_spec (hfin.mem_toFinset.mp hσ')
          exact ⟨σ \ vis τ, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hστ subset_rfl),
            Finset.union_sdiff_of_subset hvisσ⟩
        · intro ρ hρ
          have hd := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hρ)
          rw [Finset.card_union_of_disjoint hd, ← pow_add, show (vis τ).card + 1 + ρ.card =
            (vis τ).card + ρ.card + 1 by omega]
      rw [← hbij, ← Finset.mul_sum, sum_powerset_neg_one_pow hsdiff_ne, mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp

/-- For any nonempty convex set $P \subseteq \mathbb{R}^\iota$ ($\iota$ finite) admitting a
$d$-dimensional unimodular triangulation $K$, the Euler characteristic of $K$ equals $1$. -/
theorem IsUnimodularTriangulation.eulerChar_eq_one {ι : Type*} [Finite ι]
    {K : Geometry.SimplicialComplex ℝ (ι → ℝ)} {P : Set (ι → ℝ)} {d : ℕ}
    (hPne : P.Nonempty) (hPconv : Convex ℝ P) (hK : IsUnimodularTriangulation K P d) :
    K.toPreAbstractSimplicialComplex.eulerChar = 1 := by
  rcases d with _ | d'
  · exact hK.eulerChar_eq_one_of_zero hPne hPconv
  · exact hK.eulerChar_eq_one_of_pos hPne hPconv (Nat.succ_pos d')

/-- For any nonempty convex set $P \subseteq \mathbb{R}^\iota$ ($\iota$ finite) admitting a
$d$-dimensional unimodular triangulation $K$, the top $h$-number $h_{d + 1}(K, d + 1)$ vanishes.
-/
theorem IsUnimodularTriangulation.hNumber_succ_eq_zero {ι : Type*} [Finite ι]
    {K : Geometry.SimplicialComplex ℝ (ι → ℝ)} {P : Set (ι → ℝ)} {d : ℕ}
    (hPne : P.Nonempty) (hPconv : Convex ℝ P) (hK : IsUnimodularTriangulation K P d) :
    K.toPreAbstractSimplicialComplex.hNumber (d + 1) (d + 1) = 0 := by
  have hfin := (isUnimodularTriangulation_iff.mp hK).1
  rw [PreAbstractSimplicialComplex.hNumber_self hfin (fun σ hσ ↦ hK.faces_card_le hσ),
    PreAbstractSimplicialComplex.reducedEulerChar_def, hK.eulerChar_eq_one hPne hPconv,
    sub_self, mul_zero]

/-- For any nonempty convex set $P \subseteq \mathbb{R}^\iota$ ($\iota$ finite) admitting a
$d$-dimensional unimodular triangulation $K$, the simplicial $h$-polynomial $H_{K, d + 1}(X)$
has degree at most $d$. -/
theorem IsUnimodularTriangulation.natDegree_hPolynomial_le {ι : Type*} [Finite ι]
    {K : Geometry.SimplicialComplex ℝ (ι → ℝ)} {P : Set (ι → ℝ)} {d : ℕ}
    (hPne : P.Nonempty) (hPconv : Convex ℝ P) (hK : IsUnimodularTriangulation K P d) :
    (K.toPreAbstractSimplicialComplex.hPolynomial (d + 1)).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [PreAbstractSimplicialComplex.coeff_hPolynomial]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hkd | hlt
  · rw [← hkd]; exact hK.hNumber_succ_eq_zero hPne hPconv
  · exact PreAbstractSimplicialComplex.hNumber_eq_zero_of_lt hlt

end DimensionAndEuler

/-! ### Stanley's Ehrhart and $h^*$-polynomial theorem -/

section StanleyTheorem

/-- Stanley's lattice-point enumeration formula: for a $d$-dimensional unimodular triangulation
$K$ of $P \subseteq \mathbb{R}^\iota$ ($\iota$ finite) and every integer $q \ge 1$,
$\mathrm{ehr}_P(q) = \sum_{j = 1}^{d + 1} f_{j - 1}(K) \binom{q - 1}{j - 1}$. -/
theorem IsUnimodularTriangulation.ehrCount_eq_sum_faceCount_choose {ι : Type*} [Finite ι]
    {K : Geometry.SimplicialComplex ℝ (ι → ℝ)} {P : Set (ι → ℝ)} {d : ℕ}
    (hK : IsUnimodularTriangulation K P d) {q : ℕ} (hq : 1 ≤ q) :
    ehrCount P q =
      ∑ j ∈ Finset.Icc 1 (d + 1),
        K.toPreAbstractSimplicialComplex.faceCount (j - 1) * (q - 1).choose (j - 1) := by
  classical
  have := Fintype.ofFinite ι
  rcases isUnimodularTriangulation_iff.mp hK with ⟨hfin, -, hspace, huni⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  let partSet (σ : Finset (ι → ℝ)) : Set (ι → ℤ) :=
    {z | intCast z ∈ (q : ℝ) • intrinsicInterior ℝ (convexHull ℝ (σ : Set (ι → ℝ)))}
  have hlattice : latticeSet P q = ⋃ σ ∈ hfin.toFinset, partSet σ := by
    ext z
    simp only [mem_latticeSet, ← intCast_def, ← hspace, Set.mem_iUnion, Set.Finite.mem_toFinset,
      partSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hxP, hqx⟩
      obtain ⟨σ, ⟨hσK, hxσ⟩, -⟩ := Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior hxP
      exact ⟨σ, hσK, x, hxσ, hqx⟩
    · rintro ⟨σ, hσK, x, hxσ, hqx⟩
      exact ⟨x, K.convexHull_subset_space hσK (intrinsicInterior_subset hxσ), hqx⟩
  have hdisj : (hfin.toFinset : Set (Finset (ι → ℝ))).PairwiseDisjoint partSet := by
    intro σ₁ hσ₁ σ₂ hσ₂ hne
    refine Set.disjoint_left.mpr fun z ⟨x₁, hx₁, hqx₁⟩ ⟨x₂, hx₂, hqx₂⟩ ↦ hne ?_
    have hqx₁' : (q : ℝ) • x₁ = intCast z := hqx₁
    have hqx₂' : (q : ℝ) • x₂ = intCast z := hqx₂
    have hx_eq : x₁ = x₂ := by
      calc
        x₁ = (q : ℝ)⁻¹ • ((q : ℝ) • x₁) := by rw [smul_smul, inv_mul_cancel₀ hqpos.ne', one_smul]
        _ = (q : ℝ)⁻¹ • ((q : ℝ) • x₂) := by rw [hqx₁', hqx₂']
        _ = x₂ := by rw [smul_smul, inv_mul_cancel₀ hqpos.ne', one_smul]
    exact Geometry.SimplicialComplex.eq_of_mem_intrinsicInterior
      (hfin.mem_toFinset.mp hσ₁) (hfin.mem_toFinset.mp hσ₂) hx₁ (hx_eq ▸ hx₂)
  have hPbdd : Bornology.IsBounded P := by
    rw [← hspace]
    have hKeq : K.space = ⋃ s ∈ hfin.toFinset, convexHull ℝ (s : Set (ι → ℝ)) := by
      ext x; simp [Geometry.SimplicialComplex.mem_space_iff]
    rw [hKeq]
    exact (hfin.toFinset.isCompact_biUnion fun s _ ↦
      s.finite_toSet.isCompact_convexHull ℝ).isBounded
  have hpart_fin : ∀ σ ∈ (hfin.toFinset : Set (Finset (ι → ℝ))), (partSet σ).Finite := fun σ hσ ↦
    (finite_latticeSet_of_isBounded hPbdd q).subset <|
      hlattice ▸ Set.subset_biUnion_of_mem (Finset.mem_coe.mp hσ)
  have hbi : (⋃ σ ∈ (hfin.toFinset : Set (Finset (ι → ℝ))), partSet σ).ncard =
      ∑ σ ∈ hfin.toFinset, (partSet σ).ncard :=
    (hfin.toFinset.finite_toSet.ncard_biUnion hpart_fin hdisj).trans
      (finsum_mem_coe_finset _ hfin.toFinset)
  rw [ehrCount_def, hlattice]
  change (⋃ σ ∈ (hfin.toFinset : Set (Finset (ι → ℝ))), partSet σ).ncard = _
  rw [hbi]
  have hterm : ∀ σ ∈ hfin.toFinset, (partSet σ).ncard = (q - 1).choose (σ.card - 1) := fun σ hσ ↦
    (huni σ (hfin.mem_toFinset.mp hσ)).ncard_smul_intrinsicInterior
      (K.nonempty_of_mem_faces (hfin.mem_toFinset.mp hσ)) hq
  rw [Finset.sum_congr rfl hterm,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 (d + 1)) (g := Finset.card)
      (fun σ hσ ↦ Finset.mem_Icc.mpr
        ⟨(K.nonempty_of_mem_faces (hfin.mem_toFinset.mp hσ)).card_pos,
          hK.faces_card_le (hfin.mem_toFinset.mp hσ)⟩)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2], Finset.sum_const,
    smul_eq_mul, PreAbstractSimplicialComplex.faceCount_eq_card_filter hfin (j - 1),
    Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1]

private lemma X_pow_mul_invOneSubPow_coeff (j : ℕ) (hj : 1 ≤ j) (q : ℕ) :
    PowerSeries.coeff q (PowerSeries.X ^ j * (PowerSeries.invOneSubPow ℝ j).val) =
      if q = 0 then 0 else ((q - 1).choose (j - 1) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hq0 : q = 0
  · subst hq0; simp [show ¬ (m + 1 ≤ 0) by omega]
  · rw [ite_eq_right hq0]
    split_ifs with hle
    · rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
        show m + (q - (m + 1)) = q - 1 by omega, show m + 1 - 1 = m by omega]
    · simp [Nat.choose_eq_zero_of_lt (show q - 1 < m by omega)]

/-- Stanley's Ehrhart generating-function identity: for any nonempty subset
$P \subseteq \mathbb{R}^\iota$ ($\iota$ finite) admitting a $d$-dimensional unimodular
triangulation $K$, multiplying $\mathrm{Ehr}_P(X)$ by $(1 - X)^{d + 1}$ yields the real
simplicial $h$-polynomial $H_{K, d + 1}(X)$. -/
theorem IsUnimodularTriangulation.one_sub_X_pow_mul_ehrhartSeries {ι : Type*} [Finite ι]
    {K : Geometry.SimplicialComplex ℝ (ι → ℝ)} {P : Set (ι → ℝ)} {d : ℕ}
    (hPne : P.Nonempty) (hK : IsUnimodularTriangulation K P d) :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) * ehrhartSeries P =
      (((K.toPreAbstractSimplicialComplex.hPolynomial (d + 1)).map (Int.castRingHom ℝ) :
        ℝ[X]) : PowerSeries ℝ) := by
  let K' := K.toPreAbstractSimplicialComplex
  have hehr : ehrhartSeries P =
      1 + ∑ j ∈ Finset.Icc 1 (d + 1),
        PowerSeries.C (K'.faceCount (j - 1) : ℝ) *
          (PowerSeries.X ^ j * (PowerSeries.invOneSubPow ℝ j).val) := by
    ext q
    rw [coeff_ehrhartSeries, map_add, map_sum]
    rcases q with _ | q'
    · rw [ehrCount_zero hPne, Nat.cast_one, PowerSeries.coeff_one, ite_eq_left rfl,
        Finset.sum_eq_zero fun j hj ↦ by
          rw [PowerSeries.coeff_C_mul, X_pow_mul_invOneSubPow_coeff j (Finset.mem_Icc.mp hj).1 0,
            ite_eq_left rfl, mul_zero], add_zero]
    · rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero q'), zero_add,
        hK.ehrCount_eq_sum_faceCount_choose (Nat.succ_pos q')]
      push_cast
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [PowerSeries.coeff_C_mul,
        X_pow_mul_invOneSubPow_coeff j (Finset.mem_Icc.mp hj).1 (q' + 1),
        ite_eq_right (Nat.succ_ne_zero q')]; rfl
  have hrhs :
      (((K'.hPolynomial (d + 1)).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ) =
        (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) +
          ∑ j ∈ Finset.Icc 1 (d + 1),
            PowerSeries.C (K'.faceCount (j - 1) : ℝ) * PowerSeries.X ^ j *
              (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1 - j) := by
    have hpoly : (K'.hPolynomial (d + 1)).map (Int.castRingHom ℝ) =
        ∑ i ∈ Finset.range (d + 2),
          Polynomial.C (K'.augFaceCount i : ℝ) * Polynomial.X ^ i *
            (1 - Polynomial.X) ^ (d + 1 - i) := by
      rw [PreAbstractSimplicialComplex.hPolynomial_def, Polynomial.map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [hpoly, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_range_succ',
      add_comm]
    congr 1
    · simp only [Nat.sub_zero, pow_zero, mul_one, PreAbstractSimplicialComplex.augFaceCount_zero,
        Nat.cast_one, map_one, one_mul, map_pow, map_sub, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X]
    · rw [show Finset.Icc 1 (d + 1) = (Finset.range (d + 1)).map
          ⟨Nat.succ, Nat.succ_injective⟩ by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨i, hi, heq⟩ ↦ by omega⟩,
        Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PreAbstractSimplicialComplex.augFaceCount_succ, Function.Embedding.coeFn_mk,
        Nat.succ_eq_add_one, Nat.add_sub_cancel, map_mul, map_pow, map_sub,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_one, Polynomial.coe_C,
        Polynomial.coe_X]
  rw [hehr, mul_add, mul_one, Finset.mul_sum, hrhs]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hpow : (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) =
      (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1 - j) *
        (1 - PowerSeries.X : PowerSeries ℝ) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel (Finset.mem_Icc.mp hj).2]
  have hinv : (1 - PowerSeries.X : PowerSeries ℝ) ^ j * (PowerSeries.invOneSubPow ℝ j).val = 1 := by
    rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℝ j, Units.inv_val]
  calc
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) *
        (PowerSeries.C (K'.faceCount (j - 1) : ℝ) *
          (PowerSeries.X ^ j * (PowerSeries.invOneSubPow ℝ j).val))
      = PowerSeries.C (K'.faceCount (j - 1) : ℝ) * PowerSeries.X ^ j *
          (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1 - j) *
          ((1 - PowerSeries.X : PowerSeries ℝ) ^ j * (PowerSeries.invOneSubPow ℝ j).val) := by
        rw [hpow]; ring
    _ = PowerSeries.C (K'.faceCount (j - 1) : ℝ) * PowerSeries.X ^ j *
          (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1 - j) := by rw [hinv, mul_one]

/-- Stanley's theorem: for any nonempty convex set $P \subseteq \mathbb{R}^\iota$ ($\iota$ finite)
admitting a $d$-dimensional unimodular triangulation $K$, the intrinsic $h^*$-polynomial
$h^*(P; X)$ equals the real simplicial $h$-polynomial $H_{K, d + 1}(X)$. -/
theorem IsUnimodularTriangulation.hStarPoly_eq_map_hPolynomial {ι : Type*} [Finite ι]
    {K : Geometry.SimplicialComplex ℝ (ι → ℝ)} {P : Set (ι → ℝ)} {d : ℕ}
    (hPne : P.Nonempty) (hPconv : Convex ℝ P) (hK : IsUnimodularTriangulation K P d) :
    hStarPoly P =
      (K.toPreAbstractSimplicialComplex.hPolynomial (d + 1)).map (Int.castRingHom ℝ) :=
  hStarPoly_eq_of_one_sub_X_pow_mul_ehrhartSeries
    (hK.affineDim_eq hPne hPconv)
    (Polynomial.natDegree_map_le.trans (hK.natDegree_hPolynomial_le hPne hPconv))
    (hK.one_sub_X_pow_mul_ehrhartSeries hPne)

/-- For any nonempty convex set $P \subseteq \mathbb{R}^\iota$ ($\iota$ finite) admitting a
$d$-dimensional unimodular triangulation $K$, the $k$-th coefficient of $h^*(P; X)$ equals the
simplicial $h$-number $h_k(K, d + 1)$. -/
theorem IsUnimodularTriangulation.coeff_hStarPoly_eq_hNumber {ι : Type*} [Finite ι]
    {K : Geometry.SimplicialComplex ℝ (ι → ℝ)} {P : Set (ι → ℝ)} {d : ℕ}
    (hPne : P.Nonempty) (hPconv : Convex ℝ P) (hK : IsUnimodularTriangulation K P d) (k : ℕ) :
    (hStarPoly P).coeff k = (K.toPreAbstractSimplicialComplex.hNumber (d + 1) k : ℝ) := by
  rw [hK.hStarPoly_eq_map_hPolynomial hPne hPconv, Polynomial.coeff_map,
    PreAbstractSimplicialComplex.coeff_hPolynomial]; simp

/-- Any nonempty convex set $P \subseteq \mathbb{R}^\iota$ ($\iota$ finite) admitting a
unimodular triangulation has a rational Ehrhart series. -/
theorem IsUnimodularTriangulation.hasEhrhartRationalSeries {ι : Type*} [Finite ι]
    {K : Geometry.SimplicialComplex ℝ (ι → ℝ)} {P : Set (ι → ℝ)} {d : ℕ}
    (hPne : P.Nonempty) (hPconv : Convex ℝ P) (hK : IsUnimodularTriangulation K P d) :
    HasEhrhartRationalSeries P :=
  hasEhrhartRationalSeries_of_one_sub_X_pow_mul_ehrhartSeries
    (hK.affineDim_eq hPne hPconv)
    (Polynomial.natDegree_map_le.trans (hK.natDegree_hPolynomial_le hPne hPconv))
    (hK.one_sub_X_pow_mul_ehrhartSeries hPne)

end StanleyTheorem

/-! ### Standard $d$-simplex witness -/

section StandardSimplex

/-- The vertex set $\{0, e_0, \dots, e_{d - 1}\} \subseteq \mathbb{R}^d$ of the standard
$d$-simplex. -/
noncomputable def standardSimplexVertices (d : ℕ) : Finset (Fin d → ℝ) :=
  insert 0 (Finset.univ.image fun i : Fin d ↦ Pi.single i (1 : ℝ))

/-- Definitional characterization of `LatticePolytope.standardSimplexVertices`. -/
theorem standardSimplexVertices_def (d : ℕ) :
    standardSimplexVertices d =
      insert 0 (Finset.univ.image fun i : Fin d ↦ Pi.single i (1 : ℝ)) := by rfl

/-- Membership characterization for `LatticePolytope.standardSimplexVertices`. -/
@[simp, grind =]
lemma mem_standardSimplexVertices {d : ℕ} {v : Fin d → ℝ} :
    v ∈ standardSimplexVertices d ↔ v = 0 ∨ ∃ i : Fin d, Pi.single i (1 : ℝ) = v := by
  simp [standardSimplexVertices_def]

/-- The standard $d$-simplex $\Delta_d = \{x \in \mathbb{R}^d : x_i \ge 0,\; \sum_i x_i \le 1\}$.
-/
def standardSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- Definitional characterization of `LatticePolytope.standardSimplex`. -/
theorem standardSimplex_def (d : ℕ) :
    standardSimplex d = {x : Fin d → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := by rfl

/-- Membership characterization for `LatticePolytope.standardSimplex`. -/
@[simp, grind =]
lemma mem_standardSimplex {d : ℕ} {x : Fin d → ℝ} :
    x ∈ standardSimplex d ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := Iff.rfl

private lemma standardSimplexVertices_card (d : ℕ) :
    (standardSimplexVertices d).card = d + 1 := by
  have hnot : (0 : Fin d → ℝ) ∉ Finset.univ.image (fun i : Fin d ↦ Pi.single i (1 : ℝ)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi; have h0 := congrFun hi i; simp at h0
  have hinj : Function.Injective (fun i : Fin d ↦ Pi.single i (1 : ℝ)) := fun i j hij ↦ by
    by_contra hne; have hi := congrFun hij i; simp [hne] at hi
  rw [standardSimplexVertices_def, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma affineIndependent_standardSimplexVertices (d : ℕ) :
    AffineIndependent ℝ ((↑) : ↥(standardSimplexVertices d) → (Fin d → ℝ)) := by
  let pts : Option (Fin d) → (Fin d → ℝ) := Option.elim' 0 (fun i ↦ Pi.single i (1 : ℝ))
  have hpts_ind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ pts none]
    let e : Fin d ≃ {o : Option (Fin d) // o ≠ none} :=
      { toFun := fun i ↦ ⟨some i, Option.some_ne_none i⟩
        invFun := fun o ↦ Option.get o.1 (Option.isSome_iff_ne_none.mpr o.2)
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨o, ho⟩ ↦ by cases o with | none => exact absurd rfl ho | some i => rfl }
    rw [← linearIndependent_equiv e]
    have hcomp : ((fun i : {o : Option (Fin d) // o ≠ none} ↦ pts i.1 -ᵥ pts none) ∘ e) =
        ⇑(Pi.basisFun ℝ (Fin d)) := by ext i j; simp [pts, e, Pi.basisFun_apply]
    rw [hcomp]; exact (Pi.basisFun ℝ (Fin d)).linearIndependent
  have hrange : (standardSimplexVertices d : Set (Fin d → ℝ)) = Set.range pts := by
    ext v; simp only [Set.mem_range, Finset.mem_coe, mem_standardSimplexVertices]
    exact ⟨fun h ↦ h.elim (fun hv ↦ ⟨none, hv.symm⟩) (fun ⟨i, hi⟩ ↦ ⟨some i, hi⟩),
      fun ⟨o, ho⟩ ↦ by cases o with | none => exact Or.inl ho.symm | some i => exact Or.inr ⟨i, ho⟩⟩
  have hind := hpts_ind.range; rwa [← hrange] at hind

/-- The convex hull of `LatticePolytope.standardSimplexVertices d` equals
`LatticePolytope.standardSimplex d`. -/
theorem convexHull_standardSimplexVertices (d : ℕ) :
    convexHull ℝ (standardSimplexVertices d : Set (Fin d → ℝ)) = standardSimplex d := by
  refine le_antisymm ?_ ?_
  · refine convexHull_min ?_ (fun x hx y hy a b ha hb hab ↦ ⟨fun i ↦ ?_, ?_⟩)
    · intro v hv
      rcases mem_standardSimplexVertices.mp hv with rfl | ⟨i, rfl⟩
      · exact ⟨fun _ ↦ le_rfl, by simp⟩
      · exact ⟨fun j ↦ by by_cases hij : j = i <;> simp [hij], by simp⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]; nlinarith [hx.2, hy.2]
  · intro x hx
    rw [mem_standardSimplex] at hx
    let pts : Option (Fin d) → (Fin d → ℝ) := Option.elim' 0 (fun i ↦ Pi.single i (1 : ℝ))
    let w : Option (Fin d) → ℝ := Option.elim' (1 - ∑ i, x i) x
    refine mem_convexHull_of_exists_fintype w pts ?_ ?_ ?_ ?_
    · rintro (_ | i)
      · simp only [w, Option.elim'_none]; linarith [hx.2]
      · exact hx.1 i
    · rw [Fintype.sum_option]; simp [w]
    · rintro (_ | i) <;> simp [pts]
    · rw [Fintype.sum_option]
      simp only [w, pts, Option.elim'_none, Option.elim'_some, smul_zero, zero_add]
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The geometric simplicial complex of the standard $d$-simplex in $\mathbb{R}^d$, consisting
of all nonempty faces of `LatticePolytope.standardSimplexVertices d`. -/
noncomputable def standardSimplexComplex (d : ℕ) : Geometry.SimplicialComplex ℝ (Fin d → ℝ) where
  toPreAbstractSimplicialComplex := PreAbstractSimplicialComplex.simplex (standardSimplexVertices d)
  indep {_} hs := (affineIndependent_standardSimplexVertices d).mono
    (Finset.coe_subset.mpr (PreAbstractSimplicialComplex.mem_simplex.mp hs).2)
  inter_subset_convexHull {_ _} hs ht := subset_of_eq <|
    ((affineIndependent_standardSimplexVertices d).convexHull_inter
      (PreAbstractSimplicialComplex.mem_simplex.mp hs).2
      (PreAbstractSimplicialComplex.mem_simplex.mp ht).2).symm

/-- The underlying pre-abstract simplicial complex of `LatticePolytope.standardSimplexComplex d`
is `PreAbstractSimplicialComplex.simplex (standardSimplexVertices d)`. -/
theorem standardSimplexComplex_toPreAbstractSimplicialComplex (d : ℕ) :
    (standardSimplexComplex d).toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.simplex (standardSimplexVertices d) := by rfl

/-- Face membership in `LatticePolytope.standardSimplexComplex d`. -/
@[simp, grind =]
lemma mem_standardSimplexComplex_faces {d : ℕ} {σ : Finset (Fin d → ℝ)} :
    σ ∈ (standardSimplexComplex d).faces ↔ σ.Nonempty ∧ σ ⊆ standardSimplexVertices d :=
  PreAbstractSimplicialComplex.mem_simplex

/-- `LatticePolytope.standardSimplexComplex d` is a $d$-dimensional unimodular triangulation
of `LatticePolytope.standardSimplex d`. -/
theorem standardSimplexComplex_isUnimodularTriangulation (d : ℕ) :
    IsUnimodularTriangulation (standardSimplexComplex d) (standardSimplex d) d := by
  rw [isUnimodularTriangulation_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (standardSimplexVertices d).powerset.finite_toSet.subset fun σ hσ ↦
      Finset.mem_coe.mpr (Finset.mem_powerset.mpr (mem_standardSimplexComplex_faces.mp hσ).2)
  · exact PreAbstractSimplicialComplex.isPure_simplex (standardSimplexVertices_card d)
  · rw [← convexHull_standardSimplexVertices d]
    ext x; rw [Geometry.SimplicialComplex.mem_space_iff]
    exact ⟨fun ⟨σ, hσ, hx⟩ ↦
        convexHull_mono (Finset.coe_subset.mpr (mem_standardSimplexComplex_faces.mp hσ).2) hx,
      fun hx ↦ ⟨standardSimplexVertices d,
        mem_standardSimplexComplex_faces.mpr ⟨Finset.insert_nonempty _ _, subset_rfl⟩, hx⟩⟩
  · intro σ hσ
    rw [isUnimodularLatticeSimplex_iff]
    have hσsub := (mem_standardSimplexComplex_faces.mp hσ).2
    refine ⟨(standardSimplexComplex d).indep hσ, fun v hv ↦ ?_, fun z q c hsum hcomb v hv ↦ ?_⟩
    · rcases mem_standardSimplexVertices.mp (hσsub hv) with rfl | ⟨i, rfl⟩
      · exact ⟨0, by simp⟩
      · exact ⟨Pi.single i 1, by funext j; by_cases hij : j = i <;> simp [intCast_apply, hij]⟩
    · have hsingle : ∀ i : Fin d, Pi.single i (1 : ℝ) ∈ σ →
          c (Pi.single i (1 : ℝ)) = (z i : ℝ) := fun i hi ↦ by
        have hzi := congrFun hcomb i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, intCast_apply] at hzi
        rw [Finset.sum_eq_single (Pi.single i (1 : ℝ))] at hzi
        · simpa using hzi
        · intro u hu hne
          rcases mem_standardSimplexVertices.mp (hσsub hu) with rfl | ⟨j, rfl⟩
          · simp
          · simp [show i ≠ j from fun h ↦ hne (h ▸ rfl)]
        · exact fun hmem ↦ absurd hi hmem
      rcases mem_standardSimplexVertices.mp (hσsub hv) with rfl | ⟨i, rfl⟩
      · have hrest : ∀ u ∈ σ.erase 0, ∃ a : ℤ, (a : ℝ) = c u := fun u hu ↦ by
          rcases mem_standardSimplexVertices.mp (hσsub (Finset.mem_of_mem_erase hu)) with
            h0 | ⟨i, rfl⟩
          · exact absurd h0 (Finset.ne_of_mem_erase hu)
          · exact ⟨z i, (hsingle i (Finset.mem_of_mem_erase hu)).symm⟩
        choose a ha using fun u : σ.erase 0 ↦ hrest u.1 u.2
        refine ⟨q - ∑ u : σ.erase 0, a u, ?_⟩
        have hsplit : c 0 + ∑ u ∈ σ.erase 0, c u = (q : ℝ) := by rwa [Finset.add_sum_erase σ c hv]
        push_cast
        have hsum_eq : ∑ u : σ.erase 0, ((a u : ℤ) : ℝ) = ∑ u ∈ σ.erase 0, c u := by
          rw [← Finset.sum_coe_sort (σ.erase 0)]; exact Finset.sum_congr rfl fun u _ ↦ ha u
        linarith
      · exact ⟨z i, (hsingle i hv).symm⟩

/-- The intrinsic $h^*$-polynomial of the standard $d$-simplex equals $1$. -/
theorem hStarPoly_standardSimplex (d : ℕ) : hStarPoly (standardSimplex d) = 1 := by
  have hPne : (standardSimplex d).Nonempty := ⟨0, fun _ ↦ le_rfl, by simp⟩
  have hPconv : Convex ℝ (standardSimplex d) := fun x hx y hy a b ha hb hab ↦ by
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hx.2, hy.2]
  rw [(standardSimplexComplex_isUnimodularTriangulation d).hStarPoly_eq_map_hPolynomial hPne hPconv,
    standardSimplexComplex_toPreAbstractSimplicialComplex]
  have hpoly : (PreAbstractSimplicialComplex.simplex (standardSimplexVertices d)).hPolynomial
      (d + 1) = 1 := by
    rw [PreAbstractSimplicialComplex.hPolynomial_def]
    have haug : ∀ i ∈ Finset.range (d + 2),
        ((PreAbstractSimplicialComplex.simplex (standardSimplexVertices d)).augFaceCount i : ℤ) =
          ((d + 1).choose i : ℤ) := fun i _ ↦ by
      cases i with
      | zero => simp
      | succ k =>
        rw [PreAbstractSimplicialComplex.augFaceCount_succ,
          PreAbstractSimplicialComplex.faceCount_simplex, standardSimplexVertices_card]
    calc
      ∑ i ∈ Finset.range (d + 2),
          Polynomial.C ((PreAbstractSimplicialComplex.simplex
            (standardSimplexVertices d)).augFaceCount i : ℤ) *
            Polynomial.X ^ i * (1 - Polynomial.X) ^ (d + 1 - i)
        = ∑ i ∈ Finset.range (d + 2), Polynomial.X ^ i * (1 - Polynomial.X) ^ (d + 1 - i) *
            (((d + 1).choose i : ℕ) : Polynomial ℤ) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [haug i hi, Polynomial.C_eq_natCast]; ring
      _ = (Polynomial.X + (1 - Polynomial.X) : Polynomial ℤ) ^ (d + 1) :=
          ((Commute.all (Polynomial.X : Polynomial ℤ) (1 - Polynomial.X)).add_pow (d + 1)).symm
      _ = 1 := by ring
  rw [hpoly, Polynomial.map_one]

end StandardSimplex

end LatticePolytope
