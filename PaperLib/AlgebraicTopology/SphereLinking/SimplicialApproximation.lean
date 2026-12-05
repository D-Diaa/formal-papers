module

public import PaperLib.AlgebraicTopology.SphereLinking.LinkingNumber
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Homeomorph

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Approximation

/-!
# Finite Linear Subdivisions, General Position, and Generic PL Approximation

This module develops finite linear simplicial subdivisions (`SimplicialSubdivision`), generic
piecewise-linear immersions (`IsGenericPLImmersion`) into `EuclideanSpace ℝ (Fin (2 * n))`,
Euclidean general-position vertex perturbations (`IsInGeneralPosition`,
`exists_isInGeneralPosition_near`), and uniform generic PL approximation
(`exists_isGenericPLImmersion_near`) via edgewise subdivision.

## Main declarations

- `AlgebraicTopology.SimplicialSubdivision`, `AlgebraicTopology.SimplicialSubdivision.trivial`,
  `AlgebraicTopology.SimplicialSubdivision.edgewise`,
  `AlgebraicTopology.SimplicialSubdivision.affineMap`:
  finite linear subdivisions of an abstract simplicial complex and continuous simplex-wise affine
  maps on its geometric realization.
- `AlgebraicTopology.IsGenericPLImmersion`, `AlgebraicTopology.isGenericPLImmersion_def`,
  `AlgebraicTopology.isGenericPLImmersion_iff`,
  `AlgebraicTopology.IsGenericPLImmersion.continuous`,
  `AlgebraicTopology.isGenericPLImmersion_of_affine`:
  generic piecewise-linear immersions in complementary codimension `2 * n`.
- `AlgebraicTopology.IsInGeneralPosition`, `AlgebraicTopology.isInGeneralPosition_def`,
  `AlgebraicTopology.isInGeneralPosition_iff`, `AlgebraicTopology.exists_isInGeneralPosition_near`,
  `AlgebraicTopology.isGenericPLImmersion_affineMap_of_generalPosition`,
  `AlgebraicTopology.exists_isGenericPLImmersion_near`:
  general-position vertex perturbations avoiding `(2 * n + 1)`-dependencies and triple
  `n`-simplex intersections, and uniform generic PL approximation of continuous maps.
-/

public section

noncomputable section

open AbstractSimplicialComplex Filter Metric Module Set Topology

namespace AlgebraicTopology

universe u v

/-! ### 1. Finite linear simplicial subdivisions and simplex-wise affine maps -/

section Subdivisions

/-- A finite linear subdivision of an abstract simplicial complex `K` consists of a finite
simplicial complex `complex` together with vertex positions `vertexPos : Vertex → K.Realization`
mapping every simplex of `complex` into a single simplex of `K` and inducing a simplex-wise affine
homeomorphism `homeomorph : complex.Realization ≃ₜ K.Realization`. -/
structure SimplicialSubdivision {ι : Type u} (K : AbstractSimplicialComplex ι) where
  /-- The vertex type of the subdividing simplicial complex. -/
  Vertex : Type v
  /-- Finiteness of the subdividing vertex set. -/
  [fintypeVertex : Fintype Vertex]
  /-- Decidable equality on subdividing vertices. -/
  [decidableEqVertex : DecidableEq Vertex]
  /-- The abstract simplicial complex of the subdivision. -/
  complex : AbstractSimplicialComplex Vertex
  /-- Geometric realization of each subdividing vertex in `K.Realization`. -/
  vertexPos : Vertex → K.Realization
  /-- Every simplex of `complex` has all vertex supports contained in a single simplex of `K`. -/
  face_subset : ∀ τ ∈ complex, ∃ σ ∈ K, ∀ a ∈ τ, (vertexPos a).1.support ⊆ σ
  /-- Homeomorphism between the geometric realizations of `complex` and `K`. -/
  homeomorph : complex.Realization ≃ₜ K.Realization
  /-- Linearity of `homeomorph` on every simplex of `complex`. -/
  homeomorph_val : ∀ x : complex.Realization,
    (homeomorph x).1 = ∑ a ∈ x.1.support, x.1 a • (vertexPos a).1

attribute [instance] SimplicialSubdivision.fintypeVertex SimplicialSubdivision.decidableEqVertex

namespace SimplicialSubdivision

private def barycentricPoint {V : Type*} (C : AbstractSimplicialComplex V)
    {τ : Finset V} (hτ : τ ∈ C) (c : τ → ℝ) (hc : ∀ a, 0 ≤ c a) (hsum : ∑ a : τ, c a = 1) :
    C.Realization := by
  classical
  let f : V →₀ ℝ := ∑ a : τ, Finsupp.single a.1 (c a)
  have hf_apply : ∀ b : V, f b =
      @dite _ (b ∈ τ) (Classical.propDecidable _) (fun hb ↦ c ⟨b, hb⟩) (fun _ ↦ 0) := fun b ↦ by
    dsimp [f]
    rw [Finset.sum_apply']
    by_cases hb : b ∈ τ
    · rw [dite_eq_left hb, Finset.sum_eq_single ⟨b, hb⟩]
      · simp
      · intro a _ hab
        have hne : a.1 ≠ b := fun h ↦ hab (Subtype.ext h)
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [dite_eq_right hb]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : a.1 ≠ b := fun h ↦ hb (h ▸ a.2)
      simp [hne]
  have hf_mem : f ∈ (standardGeometricComplex C).space := by
    rw [mem_realization_iff]
    refine ⟨τ, hτ, ?_⟩
    rw [Finset.coe_image, mem_standardSimplex_iff]
    refine ⟨fun b ↦ ?_, ?_, fun b hb ↦ ?_⟩
    · rw [hf_apply]; split_ifs with h
      · exact hc ⟨b, h⟩
      · exact le_rfl
    · change ∑ b ∈ f.support, f b = 1
      have hsupp : f.support ⊆ τ := fun b hb ↦ by
        rw [Finsupp.mem_support_iff, hf_apply] at hb
        by_contra hnb
        simp [hnb] at hb
      have hsum_eq : (∑ b ∈ f.support, f b) = ∑ a : τ, c a := by
        rw [Finset.sum_subset hsupp fun b _ hb ↦ Finsupp.notMem_support_iff.mp hb,
          ← Finset.sum_coe_sort τ]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hf_apply, dite_eq_left a.2]
      exact hsum_eq.trans hsum
    · rw [Finsupp.mem_support_iff, hf_apply] at hb
      by_contra hnb
      simp [hnb] at hb
  exact ⟨f, hf_mem⟩

private lemma barycentricPoint_apply {V : Type*} (C : AbstractSimplicialComplex V)
    {τ : Finset V} (hτ : τ ∈ C) (c : τ → ℝ) (hc : ∀ a, 0 ≤ c a) (hsum : ∑ a : τ, c a = 1)
    (b : V) :
    (barycentricPoint C hτ c hc hsum).1 b =
      @dite _ (b ∈ τ) (Classical.propDecidable _) (fun hb ↦ c ⟨b, hb⟩) (fun _ ↦ 0) := by
  classical
  change (∑ a : τ, Finsupp.single a.1 (c a)) b = _
  rw [Finset.sum_apply']
  by_cases hb : b ∈ τ
  · rw [dite_eq_left hb, Finset.sum_eq_single ⟨b, hb⟩]
    · simp
    · intro a _ hab
      have hne : a.1 ≠ b := fun h ↦ hab (Subtype.ext h)
      simp [hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [dite_eq_right hb]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hne : a.1 ≠ b := fun h ↦ hb (h ▸ a.2)
    simp [hne]

private lemma barycentricPoint_support_of_pos {V : Type*} (C : AbstractSimplicialComplex V)
    {τ : Finset V} (hτ : τ ∈ C) (c : τ → ℝ) (hc : ∀ a, 0 < c a) (hsum : ∑ a : τ, c a = 1) :
    (barycentricPoint C hτ c (fun a ↦ (hc a).le) hsum).1.support = τ := by
  classical
  ext b
  rw [Finsupp.mem_support_iff, barycentricPoint_apply]
  by_cases hb : b ∈ τ
  · rw [dite_eq_left hb]; exact iff_of_true (hc ⟨b, hb⟩).ne' hb
  · rw [dite_eq_right hb]; exact iff_of_false (not_not.mpr rfl) hb

/-- `S.homeomorph` sends each subdivision vertex `a` to `S.vertexPos a`. -/
@[simp]
theorem homeomorph_vertex {ι : Type u} {K : AbstractSimplicialComplex ι}
    (S : SimplicialSubdivision.{u, v} K) (a : S.Vertex) :
    S.homeomorph (S.complex.vertex a) = S.vertexPos a := by
  apply Subtype.ext
  rw [S.homeomorph_val, support_vertex, Finset.sum_singleton, vertex_val, Finsupp.single_eq_same,
    one_smul]

/-- The support of `S.homeomorph x` in `K` is the union of the vertex supports
`(S.vertexPos a).1.support` over `a ∈ x.1.support`. -/
theorem support_homeomorph {ι : Type u} [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    (S : SimplicialSubdivision.{u, v} K) (x : S.complex.Realization) :
    (S.homeomorph x).1.support = x.1.support.biUnion fun a ↦ (S.vertexPos a).1.support := by
  ext i
  rw [Finsupp.mem_support_iff, S.homeomorph_val, Finset.sum_apply', Finset.mem_biUnion]
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.mem_support_iff]
  constructor
  · intro hsum
    by_contra hnone
    push Not at hnone
    apply hsum
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [hnone a (Finsupp.mem_support_iff.mp ha), mul_zero]
  · rintro ⟨a, ha, hai⟩
    have hpos : 0 < x.1 a * (S.vertexPos a).1 i :=
      mul_pos (Realization.pos_of_mem_support _ x (Finsupp.mem_support_iff.mpr ha))
        (Realization.pos_of_mem_support _ (S.vertexPos a) (Finsupp.mem_support_iff.mpr hai))
    have hge : x.1 a * (S.vertexPos a).1 i ≤ ∑ b ∈ x.1.support, x.1 b * (S.vertexPos b).1 i :=
      Finset.single_le_sum (fun b _ ↦ mul_nonneg (Realization.nonneg _ x b)
        (Realization.nonneg _ (S.vertexPos b) i)) (Finsupp.mem_support_iff.mpr ha)
    exact (hpos.trans_le hge).ne'

private lemma affineIndependent_vertexPos {ι : Type u} {K : AbstractSimplicialComplex ι}
    (S : SimplicialSubdivision.{u, v} K) {τ : Finset S.Vertex} (hτ : τ ∈ S.complex) :
    AffineIndependent ℝ (fun a : τ ↦ (S.vertexPos a.1).1) := by
  classical
  rw [affineIndependent_iff_of_fintype]
  intro w hw hcomb
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw (0 : ι →₀ ℝ)] at hcomb
  simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero] at hcomb
  have hτ_ne : τ.Nonempty := S.complex.isRelLowerSet_faces.prop_of_mem hτ
  have hτ_pos : (0 : ℝ) < τ.card := Nat.cast_pos.mpr hτ_ne.card_pos
  let M : ℝ := 2 * (τ.card : ℝ) * (∑ a : τ, |w a| + 1)
  have hM_pos : 0 < M := by positivity
  let c₁ : τ → ℝ := fun _ ↦ (τ.card : ℝ)⁻¹
  let c₂ : τ → ℝ := fun a ↦ (τ.card : ℝ)⁻¹ + M⁻¹ * w a
  have hc₁_pos : ∀ a, 0 < c₁ a := fun _ ↦ inv_pos.mpr hτ_pos
  have hc₂_pos : ∀ a, 0 < c₂ a := fun a ↦ by
    have hwa : |w a| < ∑ b : τ, |w b| + 1 := by
      have hle : |w a| ≤ ∑ b : τ, |w b| :=
        Finset.single_le_sum (fun b _ ↦ abs_nonneg (w b)) (Finset.mem_univ a)
      linarith
    have habs : |M⁻¹ * w a| < (τ.card : ℝ)⁻¹ := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
      calc M⁻¹ * |w a| < M⁻¹ * (∑ b : τ, |w b| + 1) :=
            mul_lt_mul_of_pos_left hwa (inv_pos.mpr hM_pos)
        _ = (2 * (τ.card : ℝ))⁻¹ := by
            dsimp [M]; rw [mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
        _ < (τ.card : ℝ)⁻¹ := inv_strictAnti₀ hτ_pos (by linarith)
    linarith [(abs_lt.mp habs).1]
  have hsum1 : ∑ a : τ, c₁ a = 1 := by
    simp [c₁, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hτ_pos.ne']
  have hsum2 : ∑ a : τ, c₂ a = 1 := by
    simp only [c₂, Finset.sum_add_distrib, ← Finset.mul_sum, hw, mul_zero, add_zero]
    exact hsum1
  let x₁ := barycentricPoint S.complex hτ c₁ (fun a ↦ (hc₁_pos a).le) hsum1
  let x₂ := barycentricPoint S.complex hτ c₂ (fun a ↦ (hc₂_pos a).le) hsum2
  have hx_val : ∀ (c : τ → ℝ) (hc : ∀ a, 0 < c a) (hs : ∑ a : τ, c a = 1),
      (S.homeomorph (barycentricPoint S.complex hτ c (fun a ↦ (hc a).le) hs)).1 =
        ∑ a : τ, c a • (S.vertexPos a.1).1 := by
    intro c hc hs
    rw [S.homeomorph_val, barycentricPoint_support_of_pos S.complex hτ c hc hs,
      ← Finset.sum_coe_sort τ]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [barycentricPoint_apply, dite_eq_left a.2]
  have heq : S.homeomorph x₁ = S.homeomorph x₂ := by
    apply Subtype.ext
    rw [hx_val c₁ hc₁_pos hsum1, hx_val c₂ hc₂_pos hsum2]
    simp only [c₂, add_smul, Finset.sum_add_distrib]
    have hM_comb : ∑ a : τ, (M⁻¹ * w a) • (S.vertexPos a.1).1 = 0 := by
      calc ∑ a : τ, (M⁻¹ * w a) • (S.vertexPos a.1).1
          = ∑ a : τ, M⁻¹ • (w a • (S.vertexPos a.1).1) :=
            Finset.sum_congr rfl fun _ _ ↦ mul_smul _ _ _
        _ = M⁻¹ • ∑ a : τ, w a • (S.vertexPos a.1).1 := (Finset.smul_sum).symm
        _ = 0 := by rw [hcomb, smul_zero]
    rw [hM_comb, add_zero]
  have hx_eq : x₁ = x₂ := S.homeomorph.injective heq
  intro a
  have hcoord := congrArg (fun x : S.complex.Realization ↦ x.1 a.1) hx_eq
  dsimp [x₁, x₂] at hcoord
  rw [barycentricPoint_apply, barycentricPoint_apply, dite_eq_left a.2, dite_eq_left a.2] at hcoord
  dsimp [c₁, c₂] at hcoord
  have hz : M⁻¹ * w a = 0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hM_pos.ne')

/-- The support of a subdivision point `x` has cardinality at most the support cardinality of
`S.homeomorph x`. -/
theorem card_support_le_homeomorph {ι : Type u} {K : AbstractSimplicialComplex ι}
    (S : SimplicialSubdivision.{u, v} K) (x : S.complex.Realization) :
    x.1.support.card ≤ (S.homeomorph x).1.support.card := by
  classical
  set y := S.homeomorph x
  set s_face := y.1.support
  have hs_ne : s_face.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    have hsum := Realization.sum_eq_one K y
    rw [h0] at hsum
    simp at hsum
  have hx_supp : x.1.support ∈ S.complex := support_mem S.complex x
  have haff := S.affineIndependent_vertexPos hx_supp
  have hsub : ∀ a ∈ x.1.support, (S.vertexPos a).1.support ⊆ s_face := fun a ha ↦ by
    rw [show s_face = (S.homeomorph x).1.support from rfl, S.support_homeomorph]
    exact Finset.subset_biUnion_of_mem (fun b : S.Vertex ↦ (S.vertexPos b).1.support) ha
  let V : Set (ι →₀ ℝ) := (s_face.image (fun v : ι ↦ Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ))
  have hrange_sub : Set.range (fun a : x.1.support ↦ (S.vertexPos a.1).1) ⊆
      (affineSpan ℝ V : Set (ι →₀ ℝ)) := by
    rintro _ ⟨a, rfl⟩
    apply convexHull_subset_affineSpan (𝕜 := ℝ) V
    rw [show V = (fun v : ι ↦ Finsupp.single v (1 : ℝ)) '' (s_face : Set ι) by
      ext z; simp [V]]
    rw [mem_standardSimplex_iff]
    exact ⟨Realization.nonneg K (S.vertexPos a.1), Realization.sum_eq_one K (S.vertexPos a.1),
      hsub a.1 a.2⟩
  have hvec_le : vectorSpan ℝ (Set.range fun a : x.1.support ↦ (S.vertexPos a.1).1) ≤
      vectorSpan ℝ V := by
    rw [← direction_affineSpan ℝ (Set.range fun a : x.1.support ↦ (S.vertexPos a.1).1),
      ← direction_affineSpan ℝ V]
    exact AffineSubspace.direction_le (affineSpan_le.mpr hrange_sub)
  have hfin : FiniteDimensional ℝ (vectorSpan ℝ V) :=
    finiteDimensional_vectorSpan_of_finite ℝ (Finset.finite_toSet _)
  have hdim_V : Module.finrank ℝ (vectorSpan ℝ V) ≤ s_face.card - 1 := by
    have hc : s_face.card = (s_face.card - 1) + 1 := (Nat.sub_add_cancel hs_ne.card_pos).symm
    exact finrank_vectorSpan_image_finset_le ℝ (fun v : ι ↦ Finsupp.single v (1 : ℝ)) s_face hc
  have hx_ne : x.1.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    have hsum := Realization.sum_eq_one S.complex x
    rw [h0] at hsum
    simp at hsum
  have hdim_x : Module.finrank ℝ
      (vectorSpan ℝ (Set.range fun a : x.1.support ↦ (S.vertexPos a.1).1)) + 1 =
      x.1.support.card := by
    have : Nonempty x.1.support := ⟨⟨hx_ne.choose, hx_ne.choose_spec⟩⟩
    have h := haff.finrank_vectorSpan_add_one
    rwa [Fintype.card_coe] at h
  have hle := (Submodule.finrank_mono hvec_le).trans hdim_V
  have hpos_s : 1 ≤ s_face.card := hs_ne.card_pos
  omega

/-- Equivalent inverse form of `SimplicialSubdivision.card_support_le_homeomorph`:
`(S.homeomorph.symm y).1.support.card ≤ y.1.support.card`. -/
theorem card_support_symm_le {ι : Type u} {K : AbstractSimplicialComplex ι}
    (S : SimplicialSubdivision.{u, v} K) (y : K.Realization) :
    (S.homeomorph.symm y).1.support.card ≤ y.1.support.card := by
  simpa using S.card_support_le_homeomorph (S.homeomorph.symm y)

/-- The trivial subdivision of a finite abstract simplicial complex `K`, with vertex set `ι` and
identity realization homeomorphism. -/
@[expose] def trivial {ι : Type u} [Fintype ι] [DecidableEq ι] (K : AbstractSimplicialComplex ι) :
    SimplicialSubdivision.{u, u} K where
  Vertex := ι
  complex := K
  vertexPos := K.vertex
  face_subset := fun τ hτ ↦ ⟨τ, hτ, fun a ha ↦ by
    rw [support_vertex]; exact Finset.singleton_subset_iff.mpr ha⟩
  homeomorph := Homeomorph.refl _
  homeomorph_val := fun x ↦ by
    ext b
    change x.1 b = (∑ a ∈ x.1.support, x.1 a • (K.vertex a).1) b
    rw [Finset.sum_apply']
    simp [vertex_val, Finsupp.single_apply]

/-- The `k`-th edgewise subdivision (`k ≠ 0`) of a finite linearly ordered abstract simplicial
complex `K` as a `SimplicialSubdivision`. -/
@[expose] def edgewise {ι : Type u} [Fintype ι] [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    {k : ℕ} (hk : k ≠ 0) : SimplicialSubdivision.{u, u} K where
  Vertex := K.toPreAbstractSimplicialComplex.EdgewiseVertex k
  fintypeVertex := Fintype.ofFinite _
  decidableEqVertex := inferInstance
  complex := K.toPreAbstractSimplicialComplex.edgewiseSubdivision k
  vertexPos := fun u ↦
    edgewiseSubdivisionRealizationMap K k (vertex _ u)
  face_subset := fun τ hτ ↦
    ⟨τ.biUnion (fun u ↦ Finset.univ.image u.1),
      PreAbstractSimplicialComplex.biUnion_image_mem_of_mem_edgewiseSubdivision hτ,
      fun u hu ↦ by
        have hval : (edgewiseSubdivisionRealizationMap K k (vertex _ u)).1 =
            TauCeti.edgewisePoint u.1 := edgewiseSubdivisionRealizationMap_vertex u
        rw [hval, TauCeti.support_edgewisePoint]
        exact Finset.subset_biUnion_of_mem
          (fun w : K.toPreAbstractSimplicialComplex.EdgewiseVertex k ↦ Finset.univ.image w.1) hu⟩
  homeomorph := K.edgewiseSubdivisionRealizationHomeomorph hk
  homeomorph_val := fun x ↦ by
    rw [edgewiseSubdivisionRealizationHomeomorph_apply, edgewiseSubdivisionRealizationMap_val,
      Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [edgewiseSubdivisionRealizationMap_vertex]

/-- The vertex positions of `SimplicialSubdivision.edgewise K hk` are given by
`TauCeti.edgewisePoint`. -/
@[simp]
theorem edgewise_vertexPos_val {ι : Type u} [Fintype ι] [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {k : ℕ} (hk : k ≠ 0)
    (u : K.toPreAbstractSimplicialComplex.EdgewiseVertex k) :
    ((edgewise K hk).vertexPos u).1 = TauCeti.edgewisePoint u.1 :=
  edgewiseSubdivisionRealizationMap_vertex u

/-- The simplex-wise affine map `K.Realization → E` induced by vertex values `p : S.Vertex → E`
along a subdivision `S`, sending `S.homeomorph x` to `∑ a ∈ x.1.support, x.1 a • p a`. -/
def affineMap {ι : Type u} {K : AbstractSimplicialComplex ι}
    (S : SimplicialSubdivision.{u, v} K) {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (p : S.Vertex → E) (x : K.Realization) : E :=
  let y := S.homeomorph.symm x
  ∑ a ∈ y.1.support, y.1 a • p a

/-- Definitional unfolding of `AlgebraicTopology.SimplicialSubdivision.affineMap`. -/
theorem affineMap_def {ι : Type u} {K : AbstractSimplicialComplex ι}
    (S : SimplicialSubdivision.{u, v} K) {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (p : S.Vertex → E) (x : K.Realization) :
    S.affineMap p x =
      let y := S.homeomorph.symm x
      ∑ a ∈ y.1.support, y.1 a • p a := by
  rfl

/-- Evaluation of `S.affineMap p` on `S.homeomorph x`. -/
@[simp]
theorem affineMap_homeomorph {ι : Type u} {K : AbstractSimplicialComplex ι}
    (S : SimplicialSubdivision.{u, v} K) {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (p : S.Vertex → E) (x : S.complex.Realization) :
    S.affineMap p (S.homeomorph x) = ∑ a ∈ x.1.support, x.1 a • p a := by
  simp [affineMap]

/-- Evaluation of `S.affineMap p` at a subdividing vertex position `S.vertexPos a`. -/
@[simp]
theorem affineMap_vertexPos {ι : Type u} {K : AbstractSimplicialComplex ι}
    (S : SimplicialSubdivision.{u, v} K) {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (p : S.Vertex → E) (a : S.Vertex) :
    S.affineMap p (S.vertexPos a) = p a := by
  rw [← S.homeomorph_vertex a, S.affineMap_homeomorph, support_vertex, Finset.sum_singleton,
    vertex_val, Finsupp.single_eq_same, one_smul]

/-- Continuity of `S.affineMap p` into any topological `ℝ`-module `E`. -/
theorem continuous_affineMap {ι : Type u} {K : AbstractSimplicialComplex ι}
    (S : SimplicialSubdivision.{u, v} K) {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (p : S.Vertex → E) : Continuous (S.affineMap p) := by
  have heq : S.affineMap p =
      (fun y : S.complex.Realization ↦ ∑ a : S.Vertex, y.1 a • p a) ∘ S.homeomorph.symm := by
    ext x
    simp only [affineMap, Function.comp_apply]
    exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ by
      simp [Finsupp.notMem_support_iff.mp ha]
  rw [heq]
  refine Continuous.comp ?_ S.homeomorph.symm.continuous
  exact continuous_finsetSum Finset.univ fun a _ ↦
    ((continuous_apply a).comp (continuous_realization_coe S.complex)).smul continuous_const

end SimplicialSubdivision

end Subdivisions

/-! ### 2. Generic piecewise-linear immersions -/

section GenericPLImmersionCore

/-- A map `φ : K.Realization → EuclideanSpace ℝ (Fin (2 * n))` is a *generic PL immersion* if
`1 ≤ n` and there exists a finite linear subdivision `S` of `K` such that `φ` is affine on every
simplex of `S`, nondegenerate (`AffineIndependent`) on each simplex of `S`, locally injective on
`K.Realization`, and all self-intersections `φ x = φ y` (`x ≠ y`) are isolated double points lying
in the open interiors of `n`-simplices of `S` and `K` whose images are linearly transverse. -/
def IsGenericPLImmersion {ι : Type u} (n : ℕ) (K : AbstractSimplicialComplex ι)
    (φ : K.Realization → EuclideanSpace ℝ (Fin (2 * n))) : Prop :=
  1 ≤ n ∧ ∃ S : SimplicialSubdivision.{u, u} K,
    (∀ x : S.complex.Realization,
      φ (S.homeomorph x) = ∑ a ∈ x.1.support, x.1 a • φ (S.vertexPos a)) ∧
    (∀ τ ∈ S.complex, AffineIndependent ℝ (fun a : τ ↦ φ (S.vertexPos a.1))) ∧
    (∀ x : K.Realization, ∃ U ∈ 𝓝 x, Set.InjOn φ U) ∧
    (∀ x y : K.Realization, x ≠ y → φ x = φ y →
      (S.homeomorph.symm x).1.support.card = n + 1 ∧
      (S.homeomorph.symm y).1.support.card = n + 1 ∧
      x.1.support.card = n + 1 ∧
      y.1.support.card = n + 1 ∧
      (∀ z, φ z = φ x → z = x ∨ z = y) ∧
      vectorSpan ℝ (Set.range fun a : (S.homeomorph.symm x).1.support ↦ φ (S.vertexPos a.1)) ⊔
        vectorSpan ℝ (Set.range fun b : (S.homeomorph.symm y).1.support ↦ φ (S.vertexPos b.1)) =
          ⊤)

/-- Definitional unfolding of `AlgebraicTopology.IsGenericPLImmersion`. -/
theorem isGenericPLImmersion_def {ι : Type u} (n : ℕ) (K : AbstractSimplicialComplex ι)
    (φ : K.Realization → EuclideanSpace ℝ (Fin (2 * n))) :
    IsGenericPLImmersion n K φ =
      (1 ≤ n ∧ ∃ S : SimplicialSubdivision.{u, u} K,
        (∀ x : S.complex.Realization,
          φ (S.homeomorph x) = ∑ a ∈ x.1.support, x.1 a • φ (S.vertexPos a)) ∧
        (∀ τ ∈ S.complex, AffineIndependent ℝ (fun a : τ ↦ φ (S.vertexPos a.1))) ∧
        (∀ x : K.Realization, ∃ U ∈ 𝓝 x, Set.InjOn φ U) ∧
        (∀ x y : K.Realization, x ≠ y → φ x = φ y →
          (S.homeomorph.symm x).1.support.card = n + 1 ∧
          (S.homeomorph.symm y).1.support.card = n + 1 ∧
          x.1.support.card = n + 1 ∧
          y.1.support.card = n + 1 ∧
          (∀ z, φ z = φ x → z = x ∨ z = y) ∧
          vectorSpan ℝ (Set.range fun a : (S.homeomorph.symm x).1.support ↦ φ (S.vertexPos a.1)) ⊔
            vectorSpan ℝ (Set.range fun b : (S.homeomorph.symm y).1.support ↦ φ (S.vertexPos b.1)) =
              ⊤)) := by
  rfl

/-- Equivalence characterization of `AlgebraicTopology.IsGenericPLImmersion`. -/
@[grind =]
theorem isGenericPLImmersion_iff {ι : Type u} {n : ℕ} {K : AbstractSimplicialComplex ι}
    {φ : K.Realization → EuclideanSpace ℝ (Fin (2 * n))} :
    IsGenericPLImmersion n K φ ↔
      1 ≤ n ∧ ∃ S : SimplicialSubdivision.{u, u} K,
        (∀ x : S.complex.Realization,
          φ (S.homeomorph x) = ∑ a ∈ x.1.support, x.1 a • φ (S.vertexPos a)) ∧
        (∀ τ ∈ S.complex, AffineIndependent ℝ (fun a : τ ↦ φ (S.vertexPos a.1))) ∧
        (∀ x : K.Realization, ∃ U ∈ 𝓝 x, Set.InjOn φ U) ∧
        (∀ x y : K.Realization, x ≠ y → φ x = φ y →
          (S.homeomorph.symm x).1.support.card = n + 1 ∧
          (S.homeomorph.symm y).1.support.card = n + 1 ∧
          x.1.support.card = n + 1 ∧
          y.1.support.card = n + 1 ∧
          (∀ z, φ z = φ x → z = x ∨ z = y) ∧
          vectorSpan ℝ (Set.range fun a : (S.homeomorph.symm x).1.support ↦ φ (S.vertexPos a.1)) ⊔
            vectorSpan ℝ (Set.range fun b : (S.homeomorph.symm y).1.support ↦ φ (S.vertexPos b.1)) =
              ⊤) := Iff.rfl

/-- Every generic PL immersion is continuous. -/
theorem IsGenericPLImmersion.continuous {ι : Type u} {n : ℕ} {K : AbstractSimplicialComplex ι}
    {φ : K.Realization → EuclideanSpace ℝ (Fin (2 * n))} (hφ : IsGenericPLImmersion n K φ) :
    Continuous φ := by
  rcases hφ with ⟨_, S, haff, -⟩
  have heq : φ = S.affineMap (fun a ↦ φ (S.vertexPos a)) := by
    ext x
    obtain ⟨y, rfl⟩ := S.homeomorph.surjective x
    rw [haff y, S.affineMap_homeomorph]
  rw [heq]
  exact S.continuous_affineMap _

/-- Constructor certifying that an unsubdivided simplex-wise affine map `φ : K.Realization → ℝ^{2n}`
is a generic PL immersion (witnessed by `SimplicialSubdivision.trivial K`). -/
theorem isGenericPLImmersion_of_affine {ι : Type u} [Finite ι]
    {n : ℕ} (hn : 1 ≤ n) {K : AbstractSimplicialComplex ι}
    {φ : K.Realization → EuclideanSpace ℝ (Fin (2 * n))}
    (haff : ∀ x : K.Realization, φ x = ∑ a ∈ x.1.support, x.1 a • φ (K.vertex a))
    (hind : ∀ τ ∈ K, AffineIndependent ℝ (fun a : τ ↦ φ (K.vertex a.1)))
    (hloc : ∀ x : K.Realization, ∃ U ∈ 𝓝 x, Set.InjOn φ U)
    (hdouble : ∀ x y : K.Realization, x ≠ y → φ x = φ y →
      x.1.support.card = n + 1 ∧ y.1.support.card = n + 1 ∧
      (∀ z, φ z = φ x → z = x ∨ z = y) ∧
      vectorSpan ℝ (Set.range fun a : x.1.support ↦ φ (K.vertex a.1)) ⊔
        vectorSpan ℝ (Set.range fun b : y.1.support ↦ φ (K.vertex b.1)) = ⊤) :
    IsGenericPLImmersion n K φ := by
  classical
  cases nonempty_fintype ι
  exact ⟨hn, SimplicialSubdivision.trivial K,
    fun x ↦ haff x,
    fun τ hτ ↦ hind τ hτ,
    hloc,
    fun x y hne heq ↦
      let h := hdouble x y hne heq
      ⟨h.1, h.2.1, h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

end GenericPLImmersionCore

/-! ### 3. General-position vertex perturbations and uniform generic PL approximation -/

section GeneralPositionApproximation

/-- A vertex map `q : α → EuclideanSpace ℝ (Fin (2 * n))` is in *general position* for generic
`n`-dimensional PL immersions into `ℝ^{2n}` if every subset of at most `2 * n + 1` vertices is
affinely independent and no three pairwise disjoint `(n + 1)`-element vertex subsets have affine
spans meeting at a common point. -/
def IsInGeneralPosition (n : ℕ) {α : Type*} (q : α → EuclideanSpace ℝ (Fin (2 * n))) : Prop :=
  (∀ T : Finset α, T.card ≤ 2 * n + 1 → AffineIndependent ℝ (fun a : T ↦ q a.1)) ∧
  (∀ T₁ T₂ T₃ : Finset α, T₁.card = n + 1 → T₂.card = n + 1 → T₃.card = n + 1 →
    Disjoint T₁ T₂ → Disjoint T₁ T₃ → Disjoint T₂ T₃ →
    (affineSpan ℝ (q '' (T₁ : Set α)) : Set (EuclideanSpace ℝ (Fin (2 * n)))) ∩
      affineSpan ℝ (q '' (T₂ : Set α)) ∩ affineSpan ℝ (q '' (T₃ : Set α)) = ∅)

/-- Definitional unfolding of `AlgebraicTopology.IsInGeneralPosition`. -/
theorem isInGeneralPosition_def (n : ℕ) {α : Type*}
    (q : α → EuclideanSpace ℝ (Fin (2 * n))) :
    IsInGeneralPosition n q =
      ((∀ T : Finset α, T.card ≤ 2 * n + 1 → AffineIndependent ℝ (fun a : T ↦ q a.1)) ∧
      (∀ T₁ T₂ T₃ : Finset α, T₁.card = n + 1 → T₂.card = n + 1 → T₃.card = n + 1 →
        Disjoint T₁ T₂ → Disjoint T₁ T₃ → Disjoint T₂ T₃ →
        (affineSpan ℝ (q '' (T₁ : Set α)) : Set (EuclideanSpace ℝ (Fin (2 * n)))) ∩
          affineSpan ℝ (q '' (T₂ : Set α)) ∩ affineSpan ℝ (q '' (T₃ : Set α)) = ∅)) := by
  rfl

/-- Equivalence characterization of `AlgebraicTopology.IsInGeneralPosition`. -/
@[grind =]
theorem isInGeneralPosition_iff {n : ℕ} {α : Type*}
    {q : α → EuclideanSpace ℝ (Fin (2 * n))} :
    IsInGeneralPosition n q ↔
      (∀ T : Finset α, T.card ≤ 2 * n + 1 → AffineIndependent ℝ (fun a : T ↦ q a.1)) ∧
      (∀ T₁ T₂ T₃ : Finset α, T₁.card = n + 1 → T₂.card = n + 1 → T₃.card = n + 1 →
        Disjoint T₁ T₂ → Disjoint T₁ T₃ → Disjoint T₂ T₃ →
        (affineSpan ℝ (q '' (T₁ : Set α)) : Set (EuclideanSpace ℝ (Fin (2 * n)))) ∩
          affineSpan ℝ (q '' (T₂ : Set α)) ∩ affineSpan ℝ (q '' (T₃ : Set α)) = ∅) :=
  Iff.rfl

private def StrongGeneralPosition (n : ℕ) {α : Type*}
    (q : α → EuclideanSpace ℝ (Fin (2 * n))) : Prop :=
  (∀ T : Finset α, T.card ≤ 2 * n + 1 → AffineIndependent ℝ (fun a : T ↦ q a.1)) ∧
  (∀ T₁ T₂ : Finset α, T₁.card ≤ n + 1 → T₂.card ≤ n + 1 → Disjoint T₁ T₂ →
    (affineSpan ℝ (q '' (T₁ : Set α))).direction ⊓
      (affineSpan ℝ (q '' (T₂ : Set α))).direction = ⊥) ∧
  (∀ T₁ T₂ T₃ : Finset α, T₁.card ≤ n + 1 → T₂.card ≤ n + 1 → T₃.card ≤ n + 1 →
    Disjoint T₁ T₂ → Disjoint T₁ T₃ → Disjoint T₂ T₃ →
    (affineSpan ℝ (q '' (T₁ : Set α)) : Set (EuclideanSpace ℝ (Fin (2 * n)))) ∩
      affineSpan ℝ (q '' (T₂ : Set α)) ∩ affineSpan ℝ (q '' (T₃ : Set α)) = ∅)

private lemma strongGeneralPosition_to_isInGeneralPosition {n : ℕ} {α : Type*}
    {q : α → EuclideanSpace ℝ (Fin (2 * n))} (hq : StrongGeneralPosition n q) :
    IsInGeneralPosition n q :=
  ⟨hq.1, fun T₁ T₂ T₃ h1 h2 h3 d12 d13 d23 ↦ hq.2.2 T₁ T₂ T₃ h1.le h2.le h3.le d12 d13 d23⟩

private lemma isInGeneralPosition_comp_equiv {n : ℕ} {α β : Type*} (e : β ≃ α)
    {q : α → EuclideanSpace ℝ (Fin (2 * n))} (hq : IsInGeneralPosition n q) :
    IsInGeneralPosition n (q ∘ e) := by
  classical
  refine ⟨fun T hT ↦ ?_, fun T₁ T₂ T₃ h1 h2 h3 d12 d13 d23 ↦ ?_⟩
  · let T' := T.map e.toEmbedding
    have hT' : T'.card ≤ 2 * n + 1 := by simpa [T'] using hT
    let f : T ≃ T' :=
      { toFun := fun a ↦ ⟨e a.1, Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩
        invFun := fun b ↦ ⟨e.symm b.1, by
          obtain ⟨a, ha, hab⟩ := Finset.mem_map.mp b.2
          have : a = e.symm b.1 := by rw [← hab]; simp
          exact this ▸ ha⟩
        left_inv := fun a ↦ Subtype.ext (e.symm_apply_apply a.1)
        right_inv := fun b ↦ Subtype.ext (e.apply_symm_apply b.1) }
    rw [show (fun a : T ↦ (q ∘ e) a.1) = (fun b : T' ↦ q b.1) ∘ f from rfl,
      affineIndependent_equiv f]
    exact hq.1 T' hT'
  · have him : ∀ S : Finset β,
        (q ∘ e) '' (S : Set β) = q '' ((S.map e.toEmbedding : Finset α) : Set α) := fun S ↦ by
      rw [Finset.coe_map, Set.image_image]; rfl
    rw [him T₁, him T₂, him T₃]
    exact hq.2 (T₁.map e.toEmbedding) (T₂.map e.toEmbedding) (T₃.map e.toEmbedding)
      (by simpa using h1) (by simpa using h2) (by simpa using h3)
      (Finset.disjoint_map e.toEmbedding |>.mpr d12)
      (Finset.disjoint_map e.toEmbedding |>.mpr d13)
      (Finset.disjoint_map e.toEmbedding |>.mpr d23)

private lemma dense_compl_properAffine {d : ℕ}
    (s : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hs : Module.finrank ℝ s.direction < d) :
    Dense ((s : Set (EuclideanSpace ℝ (Fin d)))ᶜ) := by
  rw [← interior_eq_empty_iff_dense_compl]
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hxs : x ∈ s := interior_subset hx
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have htop : s.direction = ⊤ := by
    rw [eq_top_iff]
    intro v _
    by_cases hv : v = 0
    · simp [hv]
    · have hc : 0 < r / (2 * ‖v‖) := by positivity
      let t : ℝ := r / (2 * ‖v‖)
      have hmem : t • v +ᵥ x ∈ (s : Set (EuclideanSpace ℝ (Fin d))) := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, vadd_eq_add, add_sub_cancel_right, norm_smul,
          Real.norm_eq_abs, abs_of_pos hc]
        have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
        have hdiv : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp
        rw [hdiv]
        linarith
      have htv : t • v ∈ s.direction := by simpa using AffineSubspace.vsub_mem_direction hmem hxs
      have hv_mem : t⁻¹ • (t • v) ∈ s.direction := Submodule.smul_mem _ t⁻¹ htv
      rwa [inv_smul_smul₀ hc.ne'] at hv_mem
  have hfin : Module.finrank ℝ s.direction = d := by
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  omega

private lemma vectorSpan_insert_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {w₀ : E} (hw₀ : w₀ ∈ S) (y : E) :
    vectorSpan ℝ (insert y S) = vectorSpan ℝ S ⊔ (ℝ ∙ (y -ᵥ w₀)) := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ hw₀,
    vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert_of_mem y hw₀)]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    rcases Set.mem_insert_iff.mp hz with rfl | hzS
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨z, hzS, rfl⟩)
  · refine sup_le (Submodule.span_mono (Set.image_mono (Set.subset_insert y S))) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨y, Set.mem_insert y S, rfl⟩

private lemma finrank_vectorSpan_image_le_pred {d : ℕ} {α : Type*}
    (q : α → EuclideanSpace ℝ (Fin d)) (T : Finset α) {k : ℕ} (hk : T.card ≤ k + 1) :
    Module.finrank ℝ (vectorSpan ℝ (q '' (T : Set α))) ≤ k := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.coe_empty, Set.image_empty, vectorSpan_empty, Submodule.finrank_eq_zero.mpr rfl]
    exact Nat.zero_le _
  · rw [← Finset.coe_image]
    have hcard : T.card = (T.card - 1) + 1 := (Nat.sub_add_cancel hne.card_pos).symm
    exact (finrank_vectorSpan_image_finset_le ℝ q T hcard).trans (by omega)

private lemma snoc_strongGeneralPosition_cond1 {d m : ℕ}
    {q₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hq₀ : ∀ T : Finset (Fin m), T.card ≤ d + 1 → AffineIndependent ℝ (fun a : T ↦ q₀ a.1))
    {y : EuclideanSpace ℝ (Fin d)}
    (hy : ∀ T₀ : Finset (Fin m), T₀.card ≤ d →
      y ∉ (affineSpan ℝ (q₀ '' (T₀ : Set (Fin m))) : Set _)) :
    ∀ T : Finset (Fin (m + 1)), T.card ≤ d + 1 →
      AffineIndependent ℝ (fun a : T ↦ (Fin.snoc q₀ y : Fin (m + 1) → _) a.1) := by
  classical
  let q : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := Fin.snoc q₀ y
  intro T hT
  let T₀ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ T
  have hmem_T₀ : ∀ i : Fin m, i ∈ T₀ ↔ i.castSucc ∈ T := fun i ↦ Finset.mem_filter_univ i
  by_cases hlast : Fin.last m ∈ T
  · have hT_eq : T = insert (Fin.last m) (T₀.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩) := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [hlast, hmem_T₀]
    have hT₀_card : T₀.card ≤ d := by
      have : T.card = T₀.card + 1 := by
        rw [hT_eq, Finset.card_insert_of_notMem (by simp), Finset.card_map]
      omega
    let f_sub : {x : T // x ≠ ⟨Fin.last m, hlast⟩} ≃ T₀ :=
      { toFun := fun x ↦ ⟨x.1.1.castPred (fun h ↦ x.2 (Subtype.ext h)), by
          rw [hmem_T₀, Fin.castSucc_castPred]; exact x.1.2⟩
        invFun := fun i ↦ ⟨⟨i.1.castSucc, (hmem_T₀ i.1).mp i.2⟩,
          fun h ↦ Fin.castSucc_ne_last i.1 (Subtype.mk.inj h)⟩
        left_inv := fun x ↦ Subtype.ext (Subtype.ext (Fin.castSucc_castPred x.1.1
          (fun h ↦ x.2 (Subtype.ext h))))
        right_inv := fun _ ↦ Subtype.ext Fin.castPred_castSucc }
    have hcomp : (fun x : {x : T // x ≠ ⟨Fin.last m, hlast⟩} ↦ q x.1.1) =
        (fun i : T₀ ↦ q₀ i.1) ∘ f_sub := by
      funext x
      conv_lhs => rw [← Fin.castSucc_castPred x.1.1 (fun h ↦ x.2 (Subtype.ext h))]
      simp only [q, Function.comp_apply, f_sub, Equiv.coe_fn_mk, Fin.snoc_castSucc]
    have hsub_aff : AffineIndependent ℝ (fun x : {x : T // x ≠ ⟨Fin.last m, hlast⟩} ↦ q x.1.1) := by
      rw [hcomp, affineIndependent_equiv f_sub]
      exact hq₀ T₀ (hT₀_card.trans (Nat.le_succ d))
    have himg_eq : (fun i : T ↦ q i.1) '' {x : T | x ≠ ⟨Fin.last m, hlast⟩} =
        q₀ '' (T₀ : Set (Fin m)) := by
      ext z
      simp only [mem_image, mem_ofPred_eq]
      refine ⟨?_, fun ⟨i, hi, hiz⟩ ↦ ⟨(f_sub.symm ⟨i, hi⟩).1, (f_sub.symm ⟨i, hi⟩).2, by
        simp only [q, f_sub, Equiv.coe_fn_symm_mk, Fin.snoc_castSucc, hiz]⟩⟩
      rintro ⟨x, hx, rfl⟩
      refine ⟨(f_sub ⟨x, hx⟩).1, (f_sub ⟨x, hx⟩).2, ?_⟩
      conv_rhs => rw [← Fin.castSucc_castPred x.1 (fun h ↦ hx (Subtype.ext h))]
      simp only [q, f_sub, Equiv.coe_fn_mk, Fin.snoc_castSucc]
    refine AffineIndependent.affineIndependent_of_notMem_span hsub_aff ?_
    rw [himg_eq]
    simpa [q] using hy T₀ hT₀_card
  · have hsub : T₀.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ = T := by
      ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [hlast, hmem_T₀]
    have hT₀_card : T₀.card ≤ d + 1 := by rwa [← hsub, Finset.card_map] at hT
    let emb : T ↪ T₀ :=
      ⟨fun j ↦ ⟨j.1.castPred (fun h ↦ hlast (h ▸ j.2)), by
        rw [hmem_T₀, Fin.castSucc_castPred]; exact j.2⟩,
        fun _ _ h ↦ Subtype.ext (Fin.castPred_inj.mp (Subtype.mk.inj h))⟩
    have hcomp : ((fun i : T₀ ↦ q₀ i.1) ∘ emb) = fun j : T ↦ q j.1 := by
      funext j
      change q₀ (j.1.castPred (fun h ↦ hlast (h ▸ j.2))) = q j.1
      conv_rhs => rw [← Fin.castSucc_castPred j.1 (fun h ↦ hlast (h ▸ j.2))]
      simp only [q, Fin.snoc_castSucc]
    rw [← hcomp]
    exact (hq₀ T₀ hT₀_card).comp_embedding emb

private lemma snoc_image_of_notMem {E : Type*} {m : ℕ} (q₀ : Fin m → E) (y : E)
    {T : Finset (Fin (m + 1))} (hlast : Fin.last m ∉ T) :
    Fin.snoc q₀ y '' (T : Set (Fin (m + 1))) =
      q₀ '' ((Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ T : Finset (Fin m)) :
        Set (Fin m)) := by
  ext z
  simp only [mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj_ne : j ≠ Fin.last m := fun h ↦ hlast (h ▸ hj)
    refine ⟨j.castPred hj_ne, by rwa [Fin.castSucc_castPred], ?_⟩
    conv_rhs => rw [← Fin.castSucc_castPred j hj_ne]
    simp only [Fin.snoc_castSucc]
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.castSucc, hi, by simp only [Fin.snoc_castSucc]⟩

private lemma snoc_image_of_mem {E : Type*} {m : ℕ} (q₀ : Fin m → E) (y : E)
    {T : Finset (Fin (m + 1))} (hlast : Fin.last m ∈ T) :
    Fin.snoc q₀ y '' (T : Set (Fin (m + 1))) =
      insert y (q₀ '' ((Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ T : Finset (Fin m)) :
        Set (Fin m))) := by
  ext z
  simp only [mem_image, Finset.mem_coe, mem_insert_iff, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases hjm : j = Fin.last m
    · left; subst hjm; simp
    · right; refine ⟨j.castPred hjm, by rwa [Fin.castSucc_castPred], ?_⟩
      conv_rhs => rw [← Fin.castSucc_castPred j hjm]
      simp only [Fin.snoc_castSucc]
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨Fin.last m, hlast, by simp⟩
    · exact ⟨i.castSucc, hi, by simp only [Fin.snoc_castSucc]⟩

private lemma filter_castSucc_card_lt {m : ℕ} {T : Finset (Fin (m + 1))}
    (hlast : Fin.last m ∈ T) :
    (Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ T).card + 1 = T.card := by
  have heq : T = insert (Fin.last m)
      ((Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ T).map
        ⟨Fin.castSucc, Fin.castSucc_injective m⟩) := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [hlast]
  conv_rhs => rw [heq]
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]

private lemma filter_castSucc_card_eq {m : ℕ} {T : Finset (Fin (m + 1))}
    (hlast : Fin.last m ∉ T) :
    (Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ T).card = T.card := by
  have heq : T = (Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ T).map
      ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [hlast]
  conv_rhs => rw [heq]
  rw [Finset.card_map]

private lemma filter_castSucc_disjoint {m : ℕ} {T₁ T₂ : Finset (Fin (m + 1))}
    (hdisj : Disjoint T₁ T₂) :
    Disjoint (Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ T₁)
      (Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ T₂) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
  exact Finset.disjoint_left.mp hdisj hi₁ hi₂

private lemma exists_strongGeneralPosition_fin_dist_lt {n m : ℕ} (hn : 1 ≤ n)
    (p₀ : Fin m → EuclideanSpace ℝ (Fin (2 * n))) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Fin m → EuclideanSpace ℝ (Fin (2 * n)),
      StrongGeneralPosition n q ∧ ∀ i : Fin m, dist (q i) (p₀ i) < ε := by
  classical
  induction m with
  | zero =>
    refine ⟨Fin.elim0, ⟨fun T _ ↦ ?_, fun T₁ T₂ _ _ _ ↦ ?_, fun T₁ T₂ T₃ _ _ _ _ _ _ ↦ ?_⟩,
      fun i ↦ Fin.elim0 i⟩
    · have : Subsingleton T := ⟨fun a _ ↦ Fin.elim0 a.1⟩
      exact affineIndependent_of_subsingleton ℝ _
    · have h1 : T₁ = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x
      simp [h1]
    · have h1 : T₁ = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x
      simp [h1]
  | succ m ih =>
    obtain ⟨q₀, hq₀, hq₀_dist⟩ := ih (fun i : Fin m ↦ p₀ i.castSucc)
    let E := EuclideanSpace ℝ (Fin (2 * n))
    let S₁ : Finset (Finset (Fin m)) := Finset.univ.filter fun T₀ ↦ T₀.card ≤ 2 * n
    let A₁ : Finset (Fin m) → AffineSubspace ℝ E := fun T₀ ↦ affineSpan ℝ (q₀ '' (T₀ : Set (Fin m)))
    let S₂ : Finset (Finset (Fin m) × Finset (Fin m)) :=
      Finset.univ.filter fun p ↦ p.1.card ≤ n + 1 ∧ p.2.card ≤ n ∧ p.2.Nonempty ∧ Disjoint p.1 p.2
    let A₂ : Finset (Fin m) × Finset (Fin m) → AffineSubspace ℝ E := fun p ↦
      if hne : p.2.Nonempty then
        AffineSubspace.mk' (q₀ hne.choose) ((affineSpan ℝ (q₀ '' (p.1 : Set (Fin m)))).direction ⊔
          (affineSpan ℝ (q₀ '' (p.2 : Set (Fin m)))).direction)
      else ⊥
    let S₃ : Finset (Finset (Fin m) × Finset (Fin m) × Finset (Fin m)) :=
      Finset.univ.filter fun t ↦ t.1.card ≤ n + 1 ∧ t.2.1.card ≤ n + 1 ∧ t.2.2.card ≤ n ∧
        Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2 ∧ Disjoint t.2.1 t.2.2 ∧
        ((affineSpan ℝ (q₀ '' (t.1 : Set (Fin m))) : Set E) ∩
          affineSpan ℝ (q₀ '' (t.2.1 : Set (Fin m)))).Nonempty
    let A₃ : Finset (Fin m) × Finset (Fin m) × Finset (Fin m) → AffineSubspace ℝ E := fun t ↦
      if hne : ((affineSpan ℝ (q₀ '' (t.1 : Set (Fin m))) : Set E) ∩
          affineSpan ℝ (q₀ '' (t.2.1 : Set (Fin m)))).Nonempty then
        affineSpan ℝ (insert hne.choose (q₀ '' (t.2.2 : Set (Fin m))))
      else ⊥
    have hD₁ : ∀ T₀ ∈ S₁, Dense ((A₁ T₀ : Set E)ᶜ) := fun T₀ hT₀ ↦ by
      have hcard : T₀.card ≤ 2 * n := (Finset.mem_filter.mp hT₀).2
      refine dense_compl_properAffine _ ?_
      rw [direction_affineSpan]
      have hle : Module.finrank ℝ (vectorSpan ℝ (q₀ '' (T₀ : Set (Fin m)))) ≤ 2 * n - 1 :=
        finrank_vectorSpan_image_le_pred q₀ T₀ (by omega)
      omega
    have hD₂ : ∀ p ∈ S₂, Dense ((A₂ p : Set E)ᶜ) := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨_, h1, h2, hne, _⟩
      refine dense_compl_properAffine _ ?_
      have hA₂ : A₂ p = AffineSubspace.mk' (q₀ hne.choose)
          ((affineSpan ℝ (q₀ '' (p.1 : Set (Fin m)))).direction ⊔
            (affineSpan ℝ (q₀ '' (p.2 : Set (Fin m)))).direction) := by
        dsimp only [A₂]; rw [dite_eq_left hne]
      rw [hA₂, AffineSubspace.direction_mk', direction_affineSpan, direction_affineSpan]
      have hle₁ := finrank_vectorSpan_image_le_pred q₀ p.1 h1
      have hle₂ : Module.finrank ℝ (vectorSpan ℝ (q₀ '' (p.2 : Set (Fin m)))) ≤ n - 1 :=
        finrank_vectorSpan_image_le_pred q₀ p.2 (by omega)
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq
        (vectorSpan ℝ (q₀ '' (p.1 : Set (Fin m)))) (vectorSpan ℝ (q₀ '' (p.2 : Set (Fin m))))
      omega
    have hD₃ : ∀ t ∈ S₃, Dense ((A₃ t : Set E)ᶜ) := fun t ht ↦ by
      rcases Finset.mem_filter.mp ht with ⟨_, _, _, h3, _, _, _, hne⟩
      refine dense_compl_properAffine _ ?_
      have hA₃ : A₃ t = affineSpan ℝ (insert hne.choose (q₀ '' (t.2.2 : Set (Fin m)))) := by
        dsimp only [A₃]; rw [dite_eq_left hne]
      rw [hA₃, direction_affineSpan]
      let f : Option t.2.2 → E := Option.elim' hne.choose (fun a ↦ q₀ a.1)
      have himg : insert hne.choose (q₀ '' (t.2.2 : Set (Fin m))) =
          (Finset.univ.image f : Set E) := by
        ext z
        simp only [mem_insert_iff, mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_univ,
          true_and, Option.exists, f, Option.elim']
        refine ⟨?_, ?_⟩
        · rintro (rfl | ⟨a, ha, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨a, ha⟩, rfl⟩
        · rintro (rfl | ⟨a, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨a.1, a.2, rfl⟩
      rw [himg]
      have hle : Module.finrank ℝ (vectorSpan ℝ (Finset.univ.image f : Set E)) ≤ n := by
        have hc : (Finset.univ : Finset (Option t.2.2)).card = t.2.2.card + 1 := by simp
        exact (finrank_vectorSpan_image_finset_le ℝ f Finset.univ hc).trans h3
      exact lt_of_le_of_lt hle (by omega)
    have hO₁ : ∀ T₀ ∈ S₁, IsOpen ((A₁ T₀ : Set E)ᶜ) := fun T₀ _ ↦
      (A₁ T₀).isClosed_of_finiteDimensional.isOpen_compl
    have hO₂ : ∀ p ∈ S₂, IsOpen ((A₂ p : Set E)ᶜ) := fun p _ ↦
      (A₂ p).isClosed_of_finiteDimensional.isOpen_compl
    have hO₃ : ∀ t ∈ S₃, IsOpen ((A₃ t : Set E)ᶜ) := fun t _ ↦
      (A₃ t).isClosed_of_finiteDimensional.isOpen_compl
    have hdense : Dense ((⋂ T₀ ∈ S₁, (A₁ T₀ : Set E)ᶜ) ∩
        (⋂ p ∈ S₂, (A₂ p : Set E)ᶜ) ∩ (⋂ t ∈ S₃, (A₃ t : Set E)ᶜ)) := by
      have h1 : Dense (⋂ T₀ ∈ S₁, (A₁ T₀ : Set E)ᶜ) :=
        dense_biInter_of_isOpen hO₁ S₁.finite_toSet.countable hD₁
      have h2 : Dense (⋂ p ∈ S₂, (A₂ p : Set E)ᶜ) :=
        dense_biInter_of_isOpen hO₂ S₂.finite_toSet.countable hD₂
      have h3 : Dense (⋂ t ∈ S₃, (A₃ t : Set E)ᶜ) :=
        dense_biInter_of_isOpen hO₃ S₃.finite_toSet.countable hD₃
      have h1_open : IsOpen (⋂ T₀ ∈ S₁, (A₁ T₀ : Set E)ᶜ) := isOpen_biInter_finset hO₁
      have h2_open : IsOpen (⋂ p ∈ S₂, (A₂ p : Set E)ᶜ) := isOpen_biInter_finset hO₂
      exact (h1.inter_of_isOpen_left h2 h1_open).inter_of_isOpen_left
        h3 (h1_open.inter h2_open)
    obtain ⟨y, hy_ball, hy_mem⟩ :=
      hdense.inter_open_nonempty (Metric.ball (p₀ (Fin.last m)) ε) Metric.isOpen_ball
        (Metric.nonempty_ball.mpr hε)
    rcases hy_mem with ⟨⟨hy₁, hy₂⟩, hy₃⟩
    refine ⟨Fin.snoc q₀ y, ⟨?_, ?_, ?_⟩, fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j⟩
    · refine snoc_strongGeneralPosition_cond1 hq₀.1 fun T₀ hT₀ ↦ ?_
      exact mem_iInter₂.mp hy₁ T₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₀⟩)
    · have hhalf : ∀ T₁ T₂ : Finset (Fin (m + 1)), T₁.card ≤ n + 1 → T₂.card ≤ n + 1 →
          Disjoint T₁ T₂ → Fin.last m ∉ T₁ →
          (affineSpan ℝ (Fin.snoc q₀ y '' (T₁ : Set (Fin (m + 1))))).direction ⊓
            (affineSpan ℝ (Fin.snoc q₀ y '' (T₂ : Set (Fin (m + 1))))).direction = ⊥ := by
        intro T₁ T₂ h1 h2 hd hnot₁
        rw [snoc_image_of_notMem q₀ y hnot₁]
        set T₁' := Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ T₁
        set T₂' := Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ T₂
        have h1' : T₁'.card ≤ n + 1 := (filter_castSucc_card_eq hnot₁).symm ▸ h1
        have hd' : Disjoint T₁' T₂' := filter_castSucc_disjoint hd
        by_cases hmem₂ : Fin.last m ∈ T₂
        · rw [snoc_image_of_mem q₀ y hmem₂]
          have h2' : T₂'.card ≤ n := by
            have hlt := filter_castSucc_card_lt hmem₂
            change T₂'.card + 1 = T₂.card at hlt
            omega
          by_cases hT₂'_ne : T₂'.Nonempty
          · have hyA₂ : y ∉ (A₂ (T₁', T₂') : Set E) := mem_iInter₂.mp hy₂ (T₁', T₂')
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1', h2', hT₂'_ne, hd'⟩)
            set a₂ := hT₂'_ne.choose
            have ha₂ : a₂ ∈ T₂' := hT₂'_ne.choose_spec
            have hy_vsub : y -ᵥ q₀ a₂ ∉
                (affineSpan ℝ (q₀ '' (T₁' : Set (Fin m)))).direction ⊔
                  (affineSpan ℝ (q₀ '' (T₂' : Set (Fin m)))).direction := by
              simpa [A₂, dite_eq_left hT₂'_ne, a₂] using hyA₂
            rw [direction_affineSpan, direction_affineSpan,
              vectorSpan_insert_eq (⟨a₂, ha₂, rfl⟩ : q₀ a₂ ∈ q₀ '' (T₂' : Set (Fin m))),
              ← direction_affineSpan, ← direction_affineSpan]
            have hbase : (affineSpan ℝ (q₀ '' (T₁' : Set (Fin m)))).direction ⊓
                (affineSpan ℝ (q₀ '' (T₂' : Set (Fin m)))).direction = ⊥ :=
              hq₀.2.1 T₁' T₂' h1' (h2'.trans (Nat.le_succ n)) hd'
            rw [eq_bot_iff]
            rintro v ⟨hv₁, hv₂⟩
            have hv₂_dir : v ∈ (affineSpan ℝ (q₀ '' (T₂' : Set (Fin m)))).direction ⊔
                (ℝ ∙ (y -ᵥ q₀ a₂)) := by
              simpa [direction_affineSpan, T₂'] using hv₂
            rcases Submodule.mem_sup.mp hv₂_dir with ⟨w₂, hw₂, u, hu, rfl⟩
            rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
            by_cases hc : c = 0
            · subst hc
              simp only [zero_smul, add_zero] at hv₁ ⊢
              exact hbase ▸ Submodule.mem_inf.mpr ⟨hv₁, hw₂⟩
            · exfalso
              apply hy_vsub
              have hdiff : y -ᵥ q₀ a₂ = c⁻¹ • ((w₂ + c • (y -ᵥ q₀ a₂)) - w₂) := by
                rw [add_sub_cancel_left, inv_smul_smul₀ hc]
              rw [hdiff]
              exact Submodule.smul_mem _ _ (Submodule.sub_mem _
                (Submodule.mem_sup_left hv₁) (Submodule.mem_sup_right hw₂))
          · have hT₂'_emp : T₂' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT₂'_ne
            have hT₂'_set : (T₂' : Set (Fin m)) = ∅ := by exact_mod_cast hT₂'_emp
            rw [hT₂'_set]
            simp [direction_affineSpan]
        · rw [snoc_image_of_notMem q₀ y hmem₂]
          have h2' : T₂'.card ≤ n + 1 := (filter_castSucc_card_eq hmem₂).symm ▸ h2
          exact hq₀.2.1 T₁' T₂' h1' h2' hd'
      intro T₁ T₂ h1 h2 hd
      by_cases hnot₁ : Fin.last m ∉ T₁
      · exact hhalf T₁ T₂ h1 h2 hd hnot₁
      · push Not at hnot₁
        have hnot₂ : Fin.last m ∉ T₂ := fun h2' ↦ Finset.disjoint_left.mp hd hnot₁ h2'
        rw [inf_comm]
        exact hhalf T₂ T₁ h2 h1 hd.symm hnot₂
    · have hhalf3 : ∀ T₁ T₂ T₃ : Finset (Fin (m + 1)), T₁.card ≤ n + 1 → T₂.card ≤ n + 1 →
          T₃.card ≤ n + 1 → Disjoint T₁ T₂ → Disjoint T₁ T₃ → Disjoint T₂ T₃ →
          Fin.last m ∉ T₁ → Fin.last m ∉ T₂ →
          (affineSpan ℝ (Fin.snoc q₀ y '' (T₁ : Set (Fin (m + 1)))) : Set E) ∩
            affineSpan ℝ (Fin.snoc q₀ y '' (T₂ : Set (Fin (m + 1)))) ∩
            affineSpan ℝ (Fin.snoc q₀ y '' (T₃ : Set (Fin (m + 1)))) = ∅ := by
        intro T₁ T₂ T₃ h1 h2 h3 d12 d13 d23 hn1 hn2
        rw [snoc_image_of_notMem q₀ y hn1, snoc_image_of_notMem q₀ y hn2]
        set T₁' := Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ T₁
        set T₂' := Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ T₂
        set T₃' := Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ T₃
        have h1' : T₁'.card ≤ n + 1 := (filter_castSucc_card_eq hn1).symm ▸ h1
        have h2' : T₂'.card ≤ n + 1 := (filter_castSucc_card_eq hn2).symm ▸ h2
        have hd12' := filter_castSucc_disjoint d12
        have hd13' := filter_castSucc_disjoint d13
        have hd23' := filter_castSucc_disjoint d23
        by_cases hm3 : Fin.last m ∈ T₃
        · rw [snoc_image_of_mem q₀ y hm3]
          have h3' : T₃'.card ≤ n := by
            have hlt := filter_castSucc_card_lt hm3
            change T₃'.card + 1 = T₃.card at hlt
            omega
          by_cases hne12 : ((affineSpan ℝ (q₀ '' (T₁' : Set (Fin m))) : Set E) ∩
              affineSpan ℝ (q₀ '' (T₂' : Set (Fin m)))).Nonempty
          · set z₀ := hne12.choose
            have hz₀_mem : z₀ ∈ (affineSpan ℝ (q₀ '' (T₁' : Set (Fin m))) : Set E) ∩
                affineSpan ℝ (q₀ '' (T₂' : Set (Fin m))) := hne12.choose_spec
            have hyA₃ : y ∉ (A₃ (T₁', T₂', T₃') : Set E) := mem_iInter₂.mp hy₃ (T₁', T₂', T₃')
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1', h2', h3', hd12', hd13', hd23', hne12⟩)
            have hyF : y ∉ (affineSpan ℝ (insert z₀ (q₀ '' (T₃' : Set (Fin m)))) : Set E) := by
              simpa [A₃, dite_eq_left hne12, z₀] using hyA₃
            have hdir12 : (affineSpan ℝ (q₀ '' (T₁' : Set (Fin m)))).direction ⊓
                (affineSpan ℝ (q₀ '' (T₂' : Set (Fin m)))).direction = ⊥ :=
              hq₀.2.1 T₁' T₂' h1' h2' hd12'
            have hz₀_not3 : z₀ ∉ (affineSpan ℝ (q₀ '' (T₃' : Set (Fin m))) : Set E) := by
              intro hz3
              have := hq₀.2.2 T₁' T₂' T₃' h1' h2' (h3'.trans (Nat.le_succ n)) hd12' hd13' hd23'
              have hmem : z₀ ∈ (∅ : Set E) := this ▸ ⟨hz₀_mem, hz3⟩
              exact hmem
            rw [Set.eq_empty_iff_forall_notMem]
            rintro z ⟨⟨hz1, hz2⟩, hz3⟩
            have hz_eq : z = z₀ := by
              have hsub : z -ᵥ z₀ ∈ (affineSpan ℝ (q₀ '' (T₁' : Set (Fin m)))).direction ⊓
                  (affineSpan ℝ (q₀ '' (T₂' : Set (Fin m)))).direction :=
                ⟨AffineSubspace.vsub_mem_direction hz1 hz₀_mem.1,
                  AffineSubspace.vsub_mem_direction hz2 hz₀_mem.2⟩
              rw [hdir12, Submodule.mem_bot] at hsub
              exact eq_of_vsub_eq_zero hsub
            rw [hz_eq] at hz3
            rcases T₃'.eq_empty_or_nonempty with hT₃'_emp | ⟨w₀, hw₀⟩
            · have hT₃'_set : (T₃' : Set (Fin m)) = ∅ := by exact_mod_cast hT₃'_emp
              rw [hT₃'_set, image_empty, insert_empty_eq] at hz3 hyF
              have hz_dir : z₀ -ᵥ y ∈ (affineSpan ℝ ({y} : Set E)).direction :=
                AffineSubspace.vsub_mem_direction hz3 (subset_affineSpan ℝ _ rfl)
              rw [direction_affineSpan, vectorSpan_singleton, Submodule.mem_bot] at hz_dir
              exact hyF (eq_of_vsub_eq_zero hz_dir ▸ subset_affineSpan ℝ _ rfl)
            · have hvsub : z₀ -ᵥ q₀ w₀ ∈
                  vectorSpan ℝ (q₀ '' (T₃' : Set (Fin m))) ⊔ (ℝ ∙ (y -ᵥ q₀ w₀)) := by
                rw [← vectorSpan_insert_eq (⟨w₀, hw₀, rfl⟩ : q₀ w₀ ∈ q₀ '' (T₃' : Set (Fin m))),
                  ← direction_affineSpan]
                exact AffineSubspace.vsub_mem_direction hz3
                  (subset_affineSpan ℝ _ (mem_insert_of_mem y ⟨w₀, hw₀, rfl⟩))
              rw [Submodule.mem_sup] at hvsub
              rcases hvsub with ⟨v, hv, u, hu, hsum⟩
              rw [Submodule.mem_span_singleton] at hu
              rcases hu with ⟨c, rfl⟩
              by_cases hc : c = 0
              · apply hz₀_not3
                have hv' : z₀ -ᵥ q₀ w₀ ∈ (affineSpan ℝ (q₀ '' (T₃' : Set (Fin m)))).direction := by
                  rw [direction_affineSpan, ← hsum, hc, zero_smul, add_zero]; exact hv
                have := AffineSubspace.vadd_mem_of_mem_direction hv'
                  (subset_affineSpan ℝ _ ⟨w₀, hw₀, rfl⟩)
                simpa using this
              · apply hyF
                have hy_dir : y -ᵥ q₀ w₀ ∈
                    (affineSpan ℝ (insert z₀ (q₀ '' (T₃' : Set (Fin m))))).direction := by
                  rw [direction_affineSpan,
                    vectorSpan_insert_eq (⟨w₀, hw₀, rfl⟩ : q₀ w₀ ∈ q₀ '' (T₃' : Set (Fin m)))]
                  have hrew : y -ᵥ q₀ w₀ = c⁻¹ • (-v) + c⁻¹ • (z₀ -ᵥ q₀ w₀) := by
                    rw [← hsum, smul_add, smul_neg, inv_smul_smul₀ hc]; abel
                  rw [hrew]
                  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _
                      (Submodule.neg_mem _ hv)))
                    (Submodule.mem_sup_right (Submodule.smul_mem _ _
                      (Submodule.mem_span_singleton_self _)))
                have := AffineSubspace.vadd_mem_of_mem_direction hy_dir
                  (subset_affineSpan ℝ _ (mem_insert_of_mem z₀ ⟨w₀, hw₀, rfl⟩))
                simpa using this
          · rw [Set.not_nonempty_iff_eq_empty.mp hne12, Set.empty_inter]
        · rw [snoc_image_of_notMem q₀ y hm3]
          have h3' : T₃'.card ≤ n + 1 := (filter_castSucc_card_eq hm3).symm ▸ h3
          exact hq₀.2.2 T₁' T₂' T₃' h1' h2' h3' hd12' hd13' hd23'
      intro T₁ T₂ T₃ h1 h2 h3 d12 d13 d23
      by_cases hm1 : Fin.last m ∈ T₁
      · have hn2 : Fin.last m ∉ T₂ := fun h ↦ Finset.disjoint_left.mp d12 hm1 h
        have hn3 : Fin.last m ∉ T₃ := fun h ↦ Finset.disjoint_left.mp d13 hm1 h
        have hperm : (affineSpan ℝ (Fin.snoc q₀ y '' (T₁ : Set _)) : Set E) ∩
            affineSpan ℝ (Fin.snoc q₀ y '' (T₂ : Set _)) ∩
            affineSpan ℝ (Fin.snoc q₀ y '' (T₃ : Set _)) =
            (affineSpan ℝ (Fin.snoc q₀ y '' (T₂ : Set _)) : Set E) ∩
            affineSpan ℝ (Fin.snoc q₀ y '' (T₃ : Set _)) ∩
            affineSpan ℝ (Fin.snoc q₀ y '' (T₁ : Set _)) := by
          ext x; exact ⟨fun ⟨⟨a, b⟩, c⟩ ↦ ⟨⟨b, c⟩, a⟩, fun ⟨⟨b, c⟩, a⟩ ↦ ⟨⟨a, b⟩, c⟩⟩
        rw [hperm]
        exact hhalf3 T₂ T₃ T₁ h2 h3 h1 d23 d12.symm d13.symm hn2 hn3
      · by_cases hm2 : Fin.last m ∈ T₂
        · have hn3 : Fin.last m ∉ T₃ := fun h ↦ Finset.disjoint_left.mp d23 hm2 h
          have hperm : (affineSpan ℝ (Fin.snoc q₀ y '' (T₁ : Set _)) : Set E) ∩
              affineSpan ℝ (Fin.snoc q₀ y '' (T₂ : Set _)) ∩
              affineSpan ℝ (Fin.snoc q₀ y '' (T₃ : Set _)) =
              (affineSpan ℝ (Fin.snoc q₀ y '' (T₁ : Set _)) : Set E) ∩
              affineSpan ℝ (Fin.snoc q₀ y '' (T₃ : Set _)) ∩
              affineSpan ℝ (Fin.snoc q₀ y '' (T₂ : Set _)) := by
            ext x; exact ⟨fun ⟨⟨a, b⟩, c⟩ ↦ ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ ↦ ⟨⟨a, b⟩, c⟩⟩
          rw [hperm]
          exact hhalf3 T₁ T₃ T₂ h1 h3 h2 d13 d12 d23.symm hm1 hn3
        · exact hhalf3 T₁ T₂ T₃ h1 h2 h3 d12 d13 d23 hm1 hm2
    · simpa [Metric.mem_ball] using hy_ball
    · simpa using hq₀_dist i

/-- Every finite point configuration `p : α → EuclideanSpace ℝ (Fin (2 * n))` (`1 ≤ n`) can be
perturbed within any radius `ε > 0` to a configuration `q` satisfying `IsInGeneralPosition n q`. -/
theorem exists_isInGeneralPosition_near {n : ℕ} (hn : 1 ≤ n) {α : Type*} [Finite α]
    (p : α → EuclideanSpace ℝ (Fin (2 * n))) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : α → EuclideanSpace ℝ (Fin (2 * n)),
      IsInGeneralPosition n q ∧ ∀ a : α, ‖q a - p a‖ < ε := by
  classical
  cases nonempty_fintype α
  let e := Fintype.equivFin α
  obtain ⟨q₀, hq₀, hq₀_dist⟩ := exists_strongGeneralPosition_fin_dist_lt hn (p ∘ e.symm) hε
  refine ⟨q₀ ∘ e, ?_, fun a ↦ ?_⟩
  · exact isInGeneralPosition_comp_equiv e (strongGeneralPosition_to_isInGeneralPosition hq₀)
  · simpa [dist_eq_norm] using hq₀_dist (e a)

private lemma linearCombination_mem_affineSpan_finset {E : Type*} [AddCommGroup E] [Module ℝ E]
    {α : Type*} (q : α → E) (τ : Finset α) (w : α → ℝ) (hsum : ∑ a ∈ τ, w a = 1) :
    ∑ a ∈ τ, w a • q a ∈ affineSpan ℝ (q '' (τ : Set α)) := by
  have hsum' : ∑ a : τ, w a.1 = 1 := by rwa [Finset.sum_coe_sort τ]
  have hcomb := affineCombination_mem_affineSpan hsum' (fun a : τ ↦ q a.1)
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum'] at hcomb
  rw [← Finset.sum_coe_sort τ]
  have hrng : Set.range (fun a : τ ↦ q a.1) = q '' (τ : Set α) := by
    ext z; simp
  rwa [hrng] at hcomb

/-- An edgewise-subdivision affine map `S.affineMap q` with vertices `q` in general position on a
complex of dimension at most `n` (`1 ≤ n`) is a generic PL immersion. -/
theorem isGenericPLImmersion_affineMap_of_generalPosition {ι : Type u} [Fintype ι] [LinearOrder ι]
    {n : ℕ} (hn : 1 ≤ n) {K : AbstractSimplicialComplex ι}
    (hdim : ∀ s_face ∈ K, s_face.card ≤ n + 1) {k : ℕ} (hk : k ≠ 0)
    (q : (SimplicialSubdivision.edgewise K hk).Vertex → EuclideanSpace ℝ (Fin (2 * n)))
    (hq : IsInGeneralPosition n q) :
    IsGenericPLImmersion n K ((SimplicialSubdivision.edgewise K hk).affineMap q) := by
  classical
  let S := SimplicialSubdivision.edgewise K hk
  let φ := S.affineMap q
  have hS_dim : ∀ τ ∈ S.complex, τ.card ≤ n + 1 := fun τ hτ ↦ by
    obtain ⟨s_face, hs_face, hsub⟩ := S.face_subset τ hτ
    have hτ_ne : τ.Nonempty := S.complex.isRelLowerSet_faces.prop_of_mem hτ
    have hτ_pos : (0 : ℝ) < τ.card := Nat.cast_pos.mpr hτ_ne.card_pos
    let x := SimplicialSubdivision.barycentricPoint S.complex hτ (fun _ : τ ↦ (τ.card : ℝ)⁻¹)
      (fun _ ↦ by positivity)
      (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hτ_pos.ne'])
    have hx_supp : x.1.support = τ :=
      SimplicialSubdivision.barycentricPoint_support_of_pos S.complex hτ _
        (fun _ ↦ inv_pos.mpr hτ_pos) _
    have hy_supp : (S.homeomorph x).1.support ⊆ s_face := by
      rw [S.support_homeomorph, Finset.biUnion_subset_iff_forall_subset]
      intro a ha; exact hsub a (hx_supp ▸ ha)
    have hle := S.card_support_le_homeomorph x
    rw [hx_supp] at hle
    exact hle.trans ((Finset.card_le_card hy_supp).trans (hdim s_face hs_face))
  have hφ_eq_sum : ∀ x : S.complex.Realization,
      φ (S.homeomorph x) = ∑ a ∈ x.1.support, x.1 a • φ (S.vertexPos a) := fun x ↦ by
    simp only [φ, S.affineMap_homeomorph, S.affineMap_vertexPos]
  have hind : ∀ τ ∈ S.complex, AffineIndependent ℝ (fun a : τ ↦ φ (S.vertexPos a.1)) := by
    intro τ hτ
    simp_rw [φ, S.affineMap_vertexPos]
    exact hq.1 τ ((hS_dim τ hτ).trans (by omega))
  have hsum_one : ∀ y : S.complex.Realization, ∑ a ∈ y.1.support, y.1 a = 1 := fun y ↦
    Realization.sum_eq_one S.complex y
  have heq_of_union_le : ∀ {y₁ y₂ : S.complex.Realization},
      (y₁.1.support ∪ y₂.1.support).card ≤ 2 * n + 1 →
      φ (S.homeomorph y₁) = φ (S.homeomorph y₂) → y₁ = y₂ := by
    intro y₁ y₂ hcard heq
    let U := y₁.1.support ∪ y₂.1.support
    have hindU := hq.1 U hcard
    have hw₁ : ∑ a : U, y₁.1 a.1 = 1 := by
      rw [Finset.sum_coe_sort U,
        ← Finset.sum_subset Finset.subset_union_left fun a _ ha ↦ Finsupp.notMem_support_iff.mp ha]
      exact hsum_one y₁
    have hw₂ : ∑ a : U, y₂.1 a.1 = 1 := by
      rw [Finset.sum_coe_sort U,
        ← Finset.sum_subset Finset.subset_union_right fun a _ ha ↦ Finsupp.notMem_support_iff.mp ha]
      exact hsum_one y₂
    have hcomb₁ : ∑ a : U, y₁.1 a.1 • q a.1 = φ (S.homeomorph y₁) := by
      simp only [φ, S.affineMap_homeomorph]
      rw [Finset.sum_coe_sort U (fun a ↦ y₁.1 a • q a)]
      exact (Finset.sum_subset Finset.subset_union_left fun a _ ha ↦ by
        simp [Finsupp.notMem_support_iff.mp ha]).symm
    have hcomb₂ : ∑ a : U, y₂.1 a.1 • q a.1 = φ (S.homeomorph y₂) := by
      simp only [φ, S.affineMap_homeomorph]
      rw [Finset.sum_coe_sort U (fun a ↦ y₂.1 a • q a)]
      exact (Finset.sum_subset Finset.subset_union_right fun a _ ha ↦ by
        simp [Finsupp.notMem_support_iff.mp ha]).symm
    have hw_eq := hindU.eq_of_sum_eq_sum (s := Finset.univ) (hw₁.trans hw₂.symm)
      (hcomb₁.trans (heq.trans hcomb₂.symm))
    apply Subtype.ext
    ext a
    by_cases ha : a ∈ U
    · exact hw_eq ⟨a, ha⟩ (Finset.mem_univ _)
    · have ha₁ : a ∉ y₁.1.support := fun h ↦ ha (Finset.mem_union_left _ h)
      have ha₂ : a ∉ y₂.1.support := fun h ↦ ha (Finset.mem_union_right _ h)
      rw [Finsupp.notMem_support_iff.mp ha₁, Finsupp.notMem_support_iff.mp ha₂]
  have hloc : ∀ x : K.Realization, ∃ U ∈ 𝓝 x, Set.InjOn φ U := fun x ↦ by
    set x' := S.homeomorph.symm x
    let U : Set K.Realization := ⋂ a ∈ x'.1.support, S.homeomorph '' S.complex.openStarRealization a
    have hU_open : IsOpen U := isOpen_biInter_finset fun a _ ↦ by
      rw [S.homeomorph.image_eq_preimage_symm]
      exact (S.complex.isOpen_openStarRealization a).preimage S.homeomorph.symm.continuous
    have hx_U : x ∈ U := mem_iInter₂.mpr fun a ha ↦
      ⟨x', (S.complex.mem_openStarRealization_iff_mem_support).mpr ha,
        S.homeomorph.apply_symm_apply _⟩
    refine ⟨U, hU_open.mem_nhds hx_U, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_⟩
    set y₁ := S.homeomorph.symm z₁
    set y₂ := S.homeomorph.symm z₂
    have hy₁_card : y₁.1.support.card ≤ n + 1 := hS_dim _ (support_mem S.complex y₁)
    have hy₂_card : y₂.1.support.card ≤ n + 1 := hS_dim _ (support_mem S.complex y₂)
    have hx'_ne : x'.1.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro h0; have := Realization.sum_eq_one S.complex x'; rw [h0] at this; simp at this
    obtain ⟨a₀, ha₀⟩ := hx'_ne
    have ha₀_1 : a₀ ∈ y₁.1.support := by
      obtain ⟨w, hw, hwz⟩ := mem_iInter₂.mp hz₁ a₀ ha₀
      have hwz' : w = y₁ := by
        have := congrArg S.homeomorph.symm hwz
        simpa [y₁] using this
      exact hwz' ▸ (S.complex.mem_openStarRealization_iff_mem_support).mp hw
    have ha₀_2 : a₀ ∈ y₂.1.support := by
      obtain ⟨w, hw, hwz⟩ := mem_iInter₂.mp hz₂ a₀ ha₀
      have hwz' : w = y₂ := by
        have := congrArg S.homeomorph.symm hwz
        simpa [y₂] using this
      exact hwz' ▸ (S.complex.mem_openStarRealization_iff_mem_support).mp hw
    have hinter_pos : 1 ≤ (y₁.1.support ∩ y₂.1.support).card :=
      Finset.card_pos.mpr ⟨a₀, Finset.mem_inter.mpr ⟨ha₀_1, ha₀_2⟩⟩
    have hunion_card : (y₁.1.support ∪ y₂.1.support).card ≤ 2 * n + 1 := by
      have := Finset.card_union_add_card_inter y₁.1.support y₂.1.support
      omega
    have hy_eq : y₁ = y₂ := heq_of_union_le hunion_card (by
      simpa [y₁, y₂, S.homeomorph.apply_symm_apply] using heq)
    exact S.homeomorph.symm.injective hy_eq
  refine ⟨hn, S, hφ_eq_sum, hind, hloc, fun x y hne heq ↦ ?_⟩
  set x' := S.homeomorph.symm x
  set y' := S.homeomorph.symm y
  set τ₁ := x'.1.support
  set τ₂ := y'.1.support
  have hxy_info : ∀ {u v : K.Realization}, u ≠ v → φ u = φ v →
      (S.homeomorph.symm u).1.support.card = n + 1 ∧
      (S.homeomorph.symm v).1.support.card = n + 1 ∧
      Disjoint (S.homeomorph.symm u).1.support (S.homeomorph.symm v).1.support := by
    intro u v huv hequv
    set u' := S.homeomorph.symm u
    set v' := S.homeomorph.symm v
    have hcu : u'.1.support.card ≤ n + 1 := hS_dim _ (support_mem S.complex u')
    have hcv : v'.1.support.card ≤ n + 1 := hS_dim _ (support_mem S.complex v')
    by_contra hbad
    have hunion : (u'.1.support ∪ v'.1.support).card ≤ 2 * n + 1 := by
      by_cases hdisj : Disjoint u'.1.support v'.1.support
      · rw [Finset.card_union_of_disjoint hdisj]
        by_contra hgt; apply hbad; refine ⟨by omega, by omega, hdisj⟩
      · rw [Finset.not_disjoint_iff] at hdisj
        obtain ⟨a, ha₁, ha₂⟩ := hdisj
        have hi : 1 ≤ (u'.1.support ∩ v'.1.support).card :=
          Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨ha₁, ha₂⟩⟩
        have := Finset.card_union_add_card_inter u'.1.support v'.1.support
        omega
    have heq' : u' = v' := heq_of_union_le hunion (by
      simpa [u', v', S.homeomorph.apply_symm_apply] using hequv)
    exact huv (S.homeomorph.symm.injective heq')
  obtain ⟨hc1, hc2, hdisj12⟩ := hxy_info hne heq
  have hcx : x.1.support.card = n + 1 := by
    have hle1 : τ₁.card ≤ x.1.support.card := S.card_support_symm_le x
    have hle2 : x.1.support.card ≤ n + 1 := hdim _ (support_mem K x)
    have hτ₁c : τ₁.card = n + 1 := hc1
    omega
  have hcy : y.1.support.card = n + 1 := by
    have hle1 : τ₂.card ≤ y.1.support.card := S.card_support_symm_le y
    have hle2 : y.1.support.card ≤ n + 1 := hdim _ (support_mem K y)
    have hτ₂c : τ₂.card = n + 1 := hc2
    omega
  refine ⟨hc1, hc2, hcx, hcy, fun z hz ↦ ?_, ?_⟩
  · by_contra hnor
    push Not at hnor
    obtain ⟨hzx, hzy⟩ := hnor
    set z' := S.homeomorph.symm z
    set τ₃ := z'.1.support
    obtain ⟨hc3, _, hdisj31⟩ := hxy_info hzx hz
    obtain ⟨_, _, hdisj32⟩ := hxy_info hzy (hz.trans heq)
    have hmem1 : φ x ∈ affineSpan ℝ (q '' (τ₁ : Set S.Vertex)) := by
      have hx_eq := hφ_eq_sum x'
      rw [S.homeomorph.apply_symm_apply] at hx_eq
      simp only [φ, S.affineMap_vertexPos] at hx_eq
      change φ x = ∑ a ∈ x'.1.support, x'.1 a • q a at hx_eq
      rw [hx_eq]
      exact linearCombination_mem_affineSpan_finset q τ₁ x'.1 (hsum_one x')
    have hmem2 : φ x ∈ affineSpan ℝ (q '' (τ₂ : Set S.Vertex)) := by
      have hy_eq := hφ_eq_sum y'
      rw [S.homeomorph.apply_symm_apply] at hy_eq
      simp only [φ, S.affineMap_vertexPos] at hy_eq
      change φ y = ∑ a ∈ y'.1.support, y'.1 a • q a at hy_eq
      change φ x = φ y at heq
      rw [heq, hy_eq]
      exact linearCombination_mem_affineSpan_finset q τ₂ y'.1 (hsum_one y')
    have hmem3 : φ x ∈ affineSpan ℝ (q '' (τ₃ : Set S.Vertex)) := by
      have hz_eq := hφ_eq_sum z'
      rw [S.homeomorph.apply_symm_apply] at hz_eq
      simp only [φ, S.affineMap_vertexPos] at hz_eq
      change φ z = ∑ a ∈ z'.1.support, z'.1 a • q a at hz_eq
      change φ z = φ x at hz
      rw [← hz, hz_eq]
      exact linearCombination_mem_affineSpan_finset q τ₃ z'.1 (hsum_one z')
    have hemp := hq.2 τ₁ τ₂ τ₃ hc1 hc2 hc3 hdisj12 hdisj31.symm hdisj32.symm
    have : φ x ∈ (∅ : Set (EuclideanSpace ℝ (Fin (2 * n)))) := hemp ▸ ⟨⟨hmem1, hmem2⟩, hmem3⟩
    exact this
  · let V₁ := vectorSpan ℝ (Set.range fun a : τ₁ ↦ q a.1)
    let V₂ := vectorSpan ℝ (Set.range fun b : τ₂ ↦ q b.1)
    have hmem1 : φ x ∈ affineSpan ℝ (q '' (τ₁ : Set S.Vertex)) := by
      have hx_eq := hφ_eq_sum x'; rw [S.homeomorph.apply_symm_apply] at hx_eq
      simp only [φ, S.affineMap_vertexPos] at hx_eq
      change φ x = ∑ a ∈ x'.1.support, x'.1 a • q a at hx_eq; rw [hx_eq]
      exact linearCombination_mem_affineSpan_finset q τ₁ x'.1 (hsum_one x')
    have hmem2 : φ x ∈ affineSpan ℝ (q '' (τ₂ : Set S.Vertex)) := by
      have hy_eq := hφ_eq_sum y'; rw [S.homeomorph.apply_symm_apply] at hy_eq
      simp only [φ, S.affineMap_vertexPos] at hy_eq
      change φ y = ∑ a ∈ y'.1.support, y'.1 a • q a at hy_eq
      change φ x = φ y at heq; rw [heq, hy_eq]
      exact linearCombination_mem_affineSpan_finset q τ₂ y'.1 (hsum_one y')
    change τ₁.card = n + 1 at hc1
    change τ₂.card = n + 1 at hc2
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < τ₁.card)
    obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < τ₂.card)
    let U := (τ₁ ∪ τ₂).erase b₀
    have hU_card : U.card = 2 * n + 1 := by
      have hu : (τ₁ ∪ τ₂).card = 2 * n + 2 := by
        rw [Finset.card_union_of_disjoint hdisj12, hc1, hc2]; omega
      rw [Finset.card_erase_of_mem (Finset.mem_union_right _ hb₀), hu]
      omega
    have hU_ne : Nonempty U := ⟨⟨a₀, Finset.mem_erase.mpr
      ⟨fun h ↦ Finset.disjoint_left.mp hdisj12 ha₀ (h ▸ hb₀), Finset.mem_union_left _ ha₀⟩⟩⟩
    have hU_dim : Module.finrank ℝ (vectorSpan ℝ (Set.range fun a : U ↦ q a.1)) = 2 * n := by
      have h : Module.finrank ℝ (vectorSpan ℝ (Set.range fun a : U ↦ q a.1)) + 1 = U.card := by
        convert (hq.1 U (le_of_eq hU_card)).finrank_vectorSpan_add_one
        exact (Fintype.card_coe U).symm
      omega
    have hU_sub : vectorSpan ℝ (Set.range fun a : U ↦ q a.1) ≤ V₁ ⊔ V₂ := by
      have hV₁_dir : V₁ = (affineSpan ℝ (q '' (τ₁ : Set S.Vertex))).direction := by
        rw [direction_affineSpan, Set.image_eq_range]; rfl
      have hV₂_dir : V₂ = (affineSpan ℝ (q '' (τ₂ : Set S.Vertex))).direction := by
        rw [direction_affineSpan, Set.image_eq_range]; rfl
      rw [hV₁_dir, hV₂_dir, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      have hpt : ∀ c ∈ τ₁ ∪ τ₂, q c -ᵥ φ x ∈
          (affineSpan ℝ (q '' (τ₁ : Set S.Vertex))).direction ⊔
            (affineSpan ℝ (q '' (τ₂ : Set S.Vertex))).direction := fun c hc ↦ by
        rcases Finset.mem_union.mp hc with hc1' | hc2'
        · exact Submodule.mem_sup_left (AffineSubspace.vsub_mem_direction
            (subset_affineSpan ℝ _ ⟨c, hc1', rfl⟩) hmem1)
        · exact Submodule.mem_sup_right (AffineSubspace.vsub_mem_direction
            (subset_affineSpan ℝ _ ⟨c, hc2', rfl⟩) hmem2)
      have hdiff : (q a.1 - φ x) - (q b.1 - φ x) ∈
          (affineSpan ℝ (q '' (τ₁ : Set S.Vertex))).direction ⊔
            (affineSpan ℝ (q '' (τ₂ : Set S.Vertex))).direction := by
        simpa only [vsub_eq_sub] using Submodule.sub_mem _
          (hpt a.1 (Finset.erase_subset _ _ a.2)) (hpt b.1 (Finset.erase_subset _ _ b.2))
      rwa [sub_sub_sub_cancel_right] at hdiff
    have hdim_top :
        Module.finrank ℝ (V₁ ⊔ V₂ : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * n)))) = 2 * n := by
      have hle : 2 * n ≤
          Module.finrank ℝ (V₁ ⊔ V₂ : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * n)))) := by
        have hm := Submodule.finrank_mono hU_sub; omega
      have hge :
          Module.finrank ℝ (V₁ ⊔ V₂ : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * n)))) ≤ 2 * n :=
        (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
      omega
    have htop : (V₁ ⊔ V₂ : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * n)))) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (hdim_top.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 * n)).symm)
    have hq_eq : ∀ u : S.Vertex,
        (SimplicialSubdivision.edgewise K hk).affineMap q (S.vertexPos u) = q u :=
      SimplicialSubdivision.affineMap_vertexPos S q
    dsimp only [V₁, V₂] at htop; simpa only [hq_eq] using htop

private lemma mem_standardSimplex_of_finset {ι : Type*} {_ : DecidableEq (ι →₀ ℝ)}
    {s : Finset ι} {x : ι →₀ ℝ} (hnneg : ∀ v, 0 ≤ x v)
    (hsum : x.sum (fun _ r ↦ r) = 1) (hsupp : ∀ v, x v ≠ 0 → v ∈ s) :
    x ∈ convexHull ℝ (↑(s.image fun v ↦ Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) := by
  classical
  rw [Finset.coe_image, mem_standardSimplex_iff]
  exact ⟨hnneg, hsum, fun v hv ↦ hsupp v (Finsupp.mem_support_iff.mp hv)⟩

/-- Every continuous map `g : K.Realization → EuclideanSpace ℝ (Fin (2 * n))` (`1 ≤ n`) on a
finite simplicial complex `K` of dimension at most `n` can be uniformly approximated within `ε > 0`
by a generic PL immersion `φ`. -/
theorem exists_isGenericPLImmersion_near {ι : Type u} [Finite ι] [LinearOrder ι]
    {n : ℕ} (hn : 1 ≤ n) {K : AbstractSimplicialComplex ι}
    (hdim : ∀ s_face ∈ K, s_face.card ≤ n + 1)
    {g : K.Realization → EuclideanSpace ℝ (Fin (2 * n))} (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : K.Realization → EuclideanSpace ℝ (Fin (2 * n)),
      IsGenericPLImmersion n K φ ∧ ∀ x : K.Realization, ‖φ x - g x‖ < ε := by
  cases nonempty_fintype ι
  have hface_ev : ∀ s_face : TauCeti.SetLike.Face K, ∀ᶠ k in atTop,
      ∀ ρ ∈ K.toPreAbstractSimplicialComplex.edgewiseSubdivision k,
        ∀ p : ρ → StandardSimplex s_face.1,
          (∀ a, (p a : ι →₀ ℝ) = TauCeti.edgewisePoint a.1.1) →
          ∀ (x : StandardSimplex ρ) (q_pt : StandardSimplex s_face.1),
            (∀ i : s_face.1, q_pt.1 i = ∑ a : ρ, x.1 a • (p a).1 i) →
            ‖(∑ a : ρ, x.1 a • g (faceInclusion K s_face (p a))) -
              g (faceInclusion K s_face q_pt)‖ < ε / 2 := by
    intro s_face
    have hg_face : Continuous (g ∘ faceInclusion K s_face) :=
      hg.comp (continuous_faceInclusion K s_face)
    exact hg_face.eventually_norm_sum_smul_sub_lt_edgewiseSubdivision
      K.toPreAbstractSimplicialComplex (half_pos hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr hface_ev)
  let k : ℕ := max N 1; have hk : k ≠ 0 := by dsimp [k]; omega
  let S := SimplicialSubdivision.edgewise K hk
  have hpos_val : ∀ u : S.Vertex, (S.vertexPos u).1 = TauCeti.edgewisePoint u.1 :=
    SimplicialSubdivision.edgewise_vertexPos_val K hk
  obtain ⟨q, hq_gp, hq_dist⟩ := exists_isInGeneralPosition_near hn
    (fun a : S.Vertex ↦ g (S.vertexPos a)) (half_pos hε)
  refine ⟨S.affineMap q, isGenericPLImmersion_affineMap_of_generalPosition hn hdim hk q hq_gp,
    fun x ↦ ?_⟩
  set y := S.homeomorph.symm x
  set ρ := y.1.support
  have hρ_mem : ρ ∈ K.toPreAbstractSimplicialComplex.edgewiseSubdivision k :=
    support_mem S.complex y
  let s_face : TauCeti.SetLike.Face K := ⟨ρ.biUnion (fun u ↦ Finset.univ.image u.1),
    PreAbstractSimplicialComplex.biUnion_image_mem_of_mem_edgewiseSubdivision hρ_mem⟩
  let p_fun : ρ → StandardSimplex s_face.1 := fun a ↦
    ⟨TauCeti.edgewisePoint a.1.1, by
      have hsupp : (TauCeti.edgewisePoint a.1.1).support ⊆ s_face.1 := by
        rw [TauCeti.support_edgewisePoint]
        exact Finset.subset_biUnion_of_mem
          (fun u : K.toPreAbstractSimplicialComplex.EdgewiseVertex k ↦ Finset.univ.image u.1) a.2
      have hreal := edgewiseSubdivisionRealizationMap_vertex (K := K) (k := k) a.1
      exact mem_standardSimplex_of_finset
        (fun i ↦ by rw [← hreal]; exact Realization.nonneg K _ i)
        (by rw [← hreal]; exact Realization.sum_eq_one K _)
        (fun _ hv ↦ hsupp (Finsupp.mem_support_iff.mpr hv))⟩
  let y_simp : StandardSimplex ρ := ⟨y.1,
    mem_standardSimplex_of_finset (Realization.nonneg S.complex y)
      (Realization.sum_eq_one S.complex y) (fun _ hv ↦ Finsupp.mem_support_iff.mpr hv)⟩
  let x_simp : StandardSimplex s_face.1 := ⟨x.1, by
    have hsupp_x : x.1.support ⊆ s_face.1 := by
      have hsupp_eq : x.1.support = ρ.biUnion fun a ↦ (S.vertexPos a).1.support := by
        have hx_eq : x = S.homeomorph y := (S.homeomorph.apply_symm_apply x).symm
        conv_lhs => rw [hx_eq]; exact S.support_homeomorph y
      rw [hsupp_eq, Finset.biUnion_subset_iff_forall_subset]
      intro a ha
      rw [hpos_val a, TauCeti.support_edgewisePoint]
      exact Finset.subset_biUnion_of_mem
        (fun u : K.toPreAbstractSimplicialComplex.EdgewiseVertex k ↦ Finset.univ.image u.1) ha
    exact mem_standardSimplex_of_finset (Realization.nonneg K x) (Realization.sum_eq_one K x)
      (fun _ hv ↦ hsupp_x (Finsupp.mem_support_iff.mpr hv))⟩
  have hx_sum : ∀ i : s_face.1, x_simp.1 i = ∑ a : ρ, y_simp.1 a • (p_fun a).1 i := fun i ↦ by
    have hx_eq : x.1 = (S.homeomorph y).1 :=
      congrArg Subtype.val (S.homeomorph.apply_symm_apply x).symm
    rw [S.homeomorph_val] at hx_eq
    change x.1 i.1 = ∑ a : ρ, y.1 a.1 • (TauCeti.edgewisePoint a.1.1) i.1
    rw [hx_eq, Finset.sum_apply', ← Finset.sum_coe_sort ρ]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, Finsupp.ext_iff.mp (hpos_val a.1) i.1]
  have hface_eq : faceInclusion K s_face x_simp = x := Subtype.ext (faceInclusion_val _ _ _)
  have hp_eq : ∀ a : ρ, faceInclusion K s_face (p_fun a) = S.vertexPos a.1 := fun a ↦
    Subtype.ext ((faceInclusion_val _ _ _).trans (hpos_val a.1).symm)
  have hsecant : ‖(∑ a : ρ, y_simp.1 a • g (S.vertexPos a.1)) - g x‖ < ε / 2 := by
    have h := hN k (le_max_left N 1) s_face ρ hρ_mem p_fun (fun _ ↦ rfl) y_simp x_simp hx_sum
    have hp_eq' : (∑ a : ρ, y_simp.1 a • g (faceInclusion K s_face (p_fun a))) =
        ∑ a : ρ, y_simp.1 a • g (S.vertexPos a.1) :=
      Finset.sum_congr rfl fun a _ ↦ by rw [hp_eq a]
    rwa [← hp_eq', ← hface_eq]
  have hφ_eq : S.affineMap q x = ∑ a : ρ, y.1 a.1 • q a.1 := by
    conv_lhs => rw [(S.homeomorph.apply_symm_apply x).symm, S.affineMap_homeomorph,
      ← Finset.sum_coe_sort ρ]
  have hdiff_vert : ‖S.affineMap q x - ∑ a : ρ, y.1 a.1 • g (S.vertexPos a.1)‖ < ε / 2 := by
    rw [hφ_eq, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm]
    obtain ⟨a₀, ha₀⟩ : ρ.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦ by
      have := Realization.sum_eq_one S.complex y; rw [h0] at this; simp at this
    have hsum_y : ∑ a : ρ, y.1 a.1 = 1 :=
      (Finset.sum_coe_sort ρ _).trans (Realization.sum_eq_one S.complex y)
    calc ‖∑ a : ρ, y.1 a.1 • (q a.1 - g (S.vertexPos a.1))‖
        ≤ ∑ a : ρ, ‖y.1 a.1 • (q a.1 - g (S.vertexPos a.1))‖ := norm_sum_le _ _
      _ = ∑ a : ρ, y.1 a.1 * ‖q a.1 - g (S.vertexPos a.1)‖ := Finset.sum_congr rfl fun a _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (Realization.nonneg _ y a.1)]
      _ < ∑ a : ρ, y.1 a.1 * (ε / 2) := Finset.sum_lt_sum
          (fun a _ ↦ mul_le_mul_of_nonneg_left (hq_dist a.1).le (Realization.nonneg _ y a.1))
          ⟨⟨a₀, ha₀⟩, Finset.mem_univ _,
            mul_lt_mul_of_pos_left (hq_dist a₀) (Realization.pos_of_mem_support _ y ha₀)⟩
      _ = ε / 2 := by rw [← Finset.sum_mul, hsum_y, one_mul]
  calc ‖S.affineMap q x - g x‖
    _ ≤ ‖S.affineMap q x - ∑ a : ρ, y.1 a.1 • g (S.vertexPos a.1)‖ +
          ‖(∑ a : ρ, y.1 a.1 • g (S.vertexPos a.1)) - g x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff_vert (by simpa [y_simp] using hsecant)
    _ = ε := add_halves ε
end GeneralPositionApproximation
end AlgebraicTopology
end
