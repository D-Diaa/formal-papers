module

public import PaperLib.Geometry.Convex.Polytope.NormalCone

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Normed.Affine.AddTorsor.Bases

/-!
# Half-Open Simplices and Polytope Triangulations

Reusable triangulation and half-open decomposition theory for convex polytopes:
half-open simplices (`Convex.halfOpenSimplex`), inductive facet-cone triangulation of
full-dimensional polytopes (`Convex.exists_simplex_triangulation_of_nonempty_interior`),
affine-span reduction for general nonempty polytopes (`Convex.exists_simplex_triangulation`),
hyperplane-avoiding half-open decomposition (`Convex.exists_halfOpenSimplex_decomp`), and
explicit unit-square witnesses on `[0, 1]^2 ⊆ EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Convex.halfOpenSimplex`, `Convex.halfOpenSimplex_def`, `Convex.mem_halfOpenSimplex_iff`,
  `Convex.halfOpenSimplex_subset_closedSimplex`, `Convex.halfOpenSimplex_empty`,
  `Convex.halfOpenSimplex_univ_of_affineIndependent`, `Convex.halfOpenSimplex_nonempty_of_ne_univ`,
  `Convex.halfOpenSimplex_nonempty_univ`, `Convex.image_halfOpenSimplex`.
- `Convex.exists_simplex_triangulation_of_nonempty_interior`,
  `Convex.exists_simplex_triangulation`, `Convex.exists_halfOpenSimplex_decomp`.
- `Convex.unitSquare_halfOpenSimplex_decomp_witness`,
  `Convex.unitSquare_not_covered_by_one_simplex`,
  `Convex.unitSquare_invalid_strict_witnesses`.
-/

public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. Half-open simplices -/

section HalfOpenSimplex

/-- A **half-open simplex** spanned by `s : Fin (d + 1) → E` with strict-positivity index set
`strict : Finset (Fin (d + 1))`. -/
def halfOpenSimplex {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Fin (d + 1) → E) (strict : Finset (Fin (d + 1))) : Set E :=
  {x | ∃ w : Fin (d + 1) → ℝ, (∑ i, w i = 1) ∧
    (∀ i, if i ∈ strict then 0 < w i else 0 ≤ w i) ∧ Finset.univ.affineCombination ℝ s w = x}

/-- Definitional unfolding of `Convex.halfOpenSimplex`. -/
theorem halfOpenSimplex_def {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Fin (d + 1) → E) (strict : Finset (Fin (d + 1))) :
    halfOpenSimplex s strict = {x | ∃ w : Fin (d + 1) → ℝ, (∑ i, w i = 1) ∧
      (∀ i, if i ∈ strict then 0 < w i else 0 ≤ w i) ∧
      Finset.univ.affineCombination ℝ s w = x} := by rfl

/-- Membership characterization for `Convex.halfOpenSimplex`. -/
@[simp, grind =]
theorem mem_halfOpenSimplex_iff {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Fin (d + 1) → E} {strict : Finset (Fin (d + 1))} {x : E} :
    x ∈ halfOpenSimplex s strict ↔ ∃ w : Fin (d + 1) → ℝ, (∑ i, w i = 1) ∧
      (∀ i, if i ∈ strict then 0 < w i else 0 ≤ w i) ∧
      Finset.univ.affineCombination ℝ s w = x := by rfl

/-- Every half-open simplex is contained in the closed simplex spanned by its vertices. -/
theorem halfOpenSimplex_subset_closedSimplex {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Fin (d + 1) → E) (strict : Finset (Fin (d + 1))) :
    halfOpenSimplex s strict ⊆ convexHull ℝ (Set.range s) := by
  rintro x ⟨w, hw1, hwpos, rfl⟩; refine affineCombination_mem_convexHull (fun i _ ↦ ?_) hw1
  by_cases hi : i ∈ strict
  · exact (by simpa [hi] using hwpos i : 0 < w i).le
  · simpa [hi] using hwpos i

/-- With `strict = ∅`, `halfOpenSimplex s ∅` equals `convexHull ℝ (Set.range s)`. -/
@[simp]
theorem halfOpenSimplex_empty {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Fin (d + 1) → E) : halfOpenSimplex s ∅ = convexHull ℝ (Set.range s) := by
  classical
  refine Subset.antisymm (halfOpenSimplex_subset_closedSimplex s ∅) fun x hx ↦ ?_
  rw [convexHull_range_eq_exists_affineCombination] at hx; obtain ⟨t, w, hw0, hw1, rfl⟩ := hx
  let w' : Fin (d + 1) → ℝ := fun i ↦ if i ∈ t then w i else 0
  have hw'1 : ∑ i, w' i = 1 := by simpa [w', Finset.sum_ite_mem, Finset.univ_inter] using hw1
  refine ⟨w', hw'1, fun i ↦ ?_, ?_⟩
  · simp only [Finset.notMem_empty, ↓reduceIte, w']
    split_ifs with hi <;> [exact hw0 i hi; exact le_rfl]
  · rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw'1,
      t.affineCombination_eq_linear_combination _ _ hw1]
    simp only [w', ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]

/-- For affinely independent `s`, `halfOpenSimplex s Finset.univ` is its intrinsic interior. -/
theorem halfOpenSimplex_univ_of_affineIndependent {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Fin (d + 1) → E} (hs : AffineIndependent ℝ s) :
    halfOpenSimplex s Finset.univ = intrinsicInterior ℝ (convexHull ℝ (Set.range s)) := by
  ext x; rw [mem_halfOpenSimplex_iff, hs.mem_intrinsicInterior_convexHull_iff]
  exact ⟨fun ⟨w, hw1, hwpos, hwx⟩ ↦ ⟨w, fun i ↦ by simpa using hwpos i, hw1, hwx⟩,
    fun ⟨w, hwpos, hw1, hwx⟩ ↦ ⟨w, hw1, fun i ↦ by simpa using hwpos i, hwx⟩⟩

/-- When `strict ≠ Finset.univ`, `halfOpenSimplex s strict` is nonempty. -/
theorem halfOpenSimplex_nonempty_of_ne_univ {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Fin (d + 1) → E) {strict : Finset (Fin (d + 1))} (hstrict : strict ≠ Finset.univ) :
    (halfOpenSimplex s strict).Nonempty := by
  classical
  have hex : ∃ i₀ : Fin (d + 1), i₀ ∉ strict := by
    by_contra h; push Not at h; exact hstrict (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨i₀, hi₀⟩ := hex; let T : Finset (Fin (d + 1)) := insert i₀ strict
  have hTpos : (0 : ℝ) < T.card := Nat.cast_pos.mpr (Finset.insert_nonempty i₀ strict).card_pos
  let w : Fin (d + 1) → ℝ := fun i ↦ if i ∈ T then (T.card : ℝ)⁻¹ else 0
  refine ⟨Finset.univ.affineCombination ℝ s w, w, ?_, fun i ↦ ?_, rfl⟩
  · simp only [w, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hTpos.ne'
  · by_cases hi : i ∈ strict
    · have hiT : i ∈ T := Finset.mem_insert_of_mem hi
      dsimp only [w]; simp only [hi, hiT, ↓reduceIte]; exact inv_pos.mpr hTpos
    · by_cases hiT : i ∈ T <;> dsimp only [w] <;> simp only [hi, hiT, ↓reduceIte]
      · exact inv_nonneg.mpr hTpos.le
      · exact le_rfl

/-- The open simplex `halfOpenSimplex s Finset.univ` is always nonempty. -/
theorem halfOpenSimplex_nonempty_univ {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Fin (d + 1) → E) : (halfOpenSimplex s Finset.univ).Nonempty := by
  have hpos : (0 : ℝ) < (d + 1 : ℕ) := by positivity
  let w : Fin (d + 1) → ℝ := fun _ ↦ ((d + 1 : ℕ) : ℝ)⁻¹
  refine ⟨Finset.univ.affineCombination ℝ s w, w, ?_, fun i ↦ ?_, rfl⟩
  · simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hpos.ne'
  · simp only [Finset.mem_univ, ↓reduceIte, w]; exact inv_pos.mpr hpos

/-- Affine maps push forward half-open simplices to the half-open simplices of image vertices. -/
theorem image_halfOpenSimplex {d : ℕ} {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ᵃ[ℝ] F) (s : Fin (d + 1) → E)
    (strict : Finset (Fin (d + 1))) :
    f '' halfOpenSimplex s strict = halfOpenSimplex (f ∘ s) strict := by
  ext y; simp only [mem_image, mem_halfOpenSimplex_iff]
  exact ⟨fun ⟨_, ⟨w, hw1, hwpos, hwx⟩, hfy⟩ ↦
      ⟨w, hw1, hwpos, by rw [← hfy, ← hwx, Finset.univ.map_affineCombination s w hw1 f]⟩,
    fun ⟨w, hw1, hwpos, hwy⟩ ↦
      ⟨_, ⟨w, hw1, hwpos, rfl⟩, by rw [← hwy, Finset.univ.map_affineCombination s w hw1 f]⟩⟩

end HalfOpenSimplex

/-! ### 2. Inductive facet-cone triangulation of full-dimensional polytopes -/

section SharedHelpers

private def liftAffine {E : Type*} [AddCommGroup E] [Module ℝ E] (V : Submodule ℝ E)
    (p : E) : V →ᵃ[ℝ] E where
  toFun v := p + (v : E); linear := V.subtype
  map_vadd' _ _ := by simp only [vadd_eq_add, Submodule.coe_add, Submodule.coe_subtype]; abel

private lemma liftAffine_injective {E : Type*} [AddCommGroup E] [Module ℝ E] (V : Submodule ℝ E)
    (p : E) : Function.Injective (liftAffine V p) := fun _ _ h ↦ Subtype.ext (add_left_cancel h)

private lemma liftAffine_image_preimage_vadd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) {S : Set E} {p : E} (hp : p ∈ S) (hV : vectorSpan ℝ S ≤ V) :
    liftAffine V p '' (V.subtype ⁻¹' ((-p) +ᵥ S)) = S := by
  ext x; simp only [mem_image, mem_preimage, mem_vadd_set, vadd_eq_add]
  refine ⟨fun ⟨w, ⟨z, hz, hwz⟩, hwx⟩ ↦ ?_, fun hx ↦ ⟨⟨x - p, hV (vsub_mem_vectorSpan ℝ hx hp)⟩,
    ⟨x, hx, by simp [add_comm, sub_eq_add_neg]⟩, by simp [liftAffine]⟩⟩
  have hzw : z = p + (w : E) := by
    have := congrArg (p + ·) hwz; simpa [add_comm, add_assoc] using this
  rw [← hwx]; change p + (w : E) ∈ S; rw [← hzw]; exact hz

private lemma isPolytope_preimage_vadd {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : IsPolytope S) (V : Submodule ℝ E) {p : E} (hp : p ∈ S)
    (hV : vectorSpan ℝ S ≤ V) : IsPolytope (V.subtype ⁻¹' ((-p) +ᵥ S)) := by
  classical
  obtain ⟨F, hF⟩ := isPolytope_iff.mp hS
  have hmem (x : F) : x.1 ∈ S := hF ▸ subset_convexHull ℝ _ x.2
  let T : Finset V := F.attach.image (fun x ↦ ⟨x.1 - p, hV (vsub_mem_vectorSpan ℝ (hmem x) hp)⟩)
  have himg : liftAffine V p '' (T : Set V) = (F : Set E) := by
    ext z; refine ⟨?_, fun hz ↦ ⟨⟨z - p, hV (vsub_mem_vectorSpan ℝ (hmem ⟨z, hz⟩) hp)⟩,
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩),
      by simp [liftAffine]⟩⟩
    rintro ⟨_, hwT, rfl⟩; obtain ⟨⟨a, ha⟩, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hwT)
    simpa [liftAffine] using ha
  refine isPolytope_iff.mpr ⟨T, Set.image_injective.mpr (liftAffine_injective V p) ?_⟩
  rw [AffineMap.image_convexHull, himg, hF, liftAffine_image_preimage_vadd V hp hV]

private lemma interior_eq_intrinsicInterior_of_affineSpan_eq_top {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} (hs : affineSpan ℝ s = ⊤) :
    interior s = intrinsicInterior ℝ s := by
  ext x; rw [TauCeti.mem_intrinsicInterior_iff_eventually, mem_interior_iff_mem_nhds]; simp [hs]

private lemma affineMap_image_extremePoints_of_injective {E F : Type*} [AddCommGroup E]
    [Module ℝ E] [AddCommGroup F] [Module ℝ F] {f : E →ᵃ[ℝ] F} (hf : Function.Injective f)
    (s : Set E) : f '' s.extremePoints ℝ = (f '' s).extremePoints ℝ := by
  ext y; constructor
  · rintro ⟨x, ⟨hx, hseg⟩, rfl⟩; refine ⟨⟨x, hx, rfl⟩, fun _ ⟨a, ha, ha'⟩ _ ⟨b, hb, hb'⟩ ho ↦ ?_⟩
    rw [← ha', ← hb', ← image_openSegment ℝ f a b] at ho
    obtain ⟨z, hz, hfz⟩ := ho; rw [← ha', hseg ha hb (hf hfz ▸ hz)]
  · rintro ⟨⟨x, hx, rfl⟩, hseg⟩; refine ⟨x, ⟨hx, fun a ha b hb ho ↦ ?_⟩, rfl⟩
    exact hf (hseg ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      (by rw [← image_openSegment ℝ f a b]; exact ⟨x, ho, rfl⟩))

private lemma extremePoints_nonempty_of_isPolytope {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Set E} (hP : IsPolytope P) (hPne : P.Nonempty) :
    (P.extremePoints ℝ).Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
  have hPeq := hP.convexHull_extremePoints; rw [h, convexHull_empty] at hPeq
  exact hPne.ne_empty hPeq

private lemma notMem_extremePoints_of_mem_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {P : Set E} {p : E} (hp : p ∈ interior P) :
    p ∉ P.extremePoints ℝ := by
  intro hpext; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  obtain ⟨v, hv⟩ := exists_ne (0 : E); let t : ℝ := r / (2 * ‖v‖)
  have htpos : 0 < t := div_pos hr (by positivity)
  have hnorm : ‖t • v‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg htpos.le]
    have hmul : t * ‖v‖ = r / 2 := by dsimp [t]; have := norm_pos_iff.mpr hv; field_simp
    linarith
  have hplus : p + t • v ∈ P := interior_subset <| hball <| by
    simpa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hnorm
  have hminus : p - t • v ∈ P := interior_subset <| hball <| by
    simpa [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg] using hnorm
  have heq := hpext.2 hplus hminus ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
    simp only [smul_add, smul_sub, smul_smul]; match_scalars <;> norm_num⟩
  have htv : t • v = 0 := by simpa [add_sub_cancel_left] using sub_eq_zero.mpr heq
  exact hv ((smul_eq_zero.mp htv).resolve_left htpos.ne')

private lemma finiteDimensional_vectorSpan_of_isPolytope {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Set E} (hP : IsPolytope P) : FiniteDimensional ℝ (vectorSpan ℝ P) := by
  obtain ⟨S, rfl⟩ := isPolytope_iff.mp hP
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan, vectorSpan_def]
  exact FiniteDimensional.span_of_finite ℝ (S.finite_toSet.vsub S.finite_toSet)

private lemma polytope_vectorSpan_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsPolytope P) (hPne : P.Nonempty) :
    ∃ (p₀ : E), p₀ ∈ P ∧
      let V := vectorSpan ℝ P; let P₀ : Set V := V.subtype ⁻¹' ((-p₀) +ᵥ P)
      IsPolytope P₀ ∧ (interior P₀).Nonempty ∧ (liftAffine V p₀ '' P₀ = P) ∧
        (∃ q, q ∈ intrinsicInterior ℝ P) := by
  have _ : FiniteDimensional ℝ (vectorSpan ℝ P) := finiteDimensional_vectorSpan_of_isPolytope hP
  obtain ⟨p₀, hp₀P⟩ := hPne; let V := vectorSpan ℝ P; let P₀ : Set V := V.subtype ⁻¹' ((-p₀) +ᵥ P)
  have himg : liftAffine V p₀ '' P₀ = P := liftAffine_image_preimage_vadd V hp₀P le_rfl
  have hP₀_span : affineSpan ℝ P₀ = ⊤ := by
    have hdir : vectorSpan ℝ P₀ = ⊤ := by
      rw [eq_top_iff]; intro v _
      have himg_sub : V.subtype '' P₀ = (-p₀) +ᵥ P := by
        ext z; simp only [mem_image, mem_preimage, mem_vadd_set, vadd_eq_add, P₀]
        refine ⟨fun ⟨w, ⟨y, hyP, hyw⟩, hwz⟩ ↦ ⟨y, hyP, hwz ▸ hyw⟩, fun ⟨y, hyP, hyz⟩ ↦
          ⟨⟨z, by rw [← hyz, neg_add_eq_sub]; exact vsub_mem_vectorSpan ℝ hyP hp₀P⟩,
            ⟨y, hyP, hyz⟩, rfl⟩⟩
      have hsub_map : (vectorSpan ℝ P₀).map V.subtype = vectorSpan ℝ ((-p₀) +ᵥ P) := by
        rw [← himg_sub, ← direction_affineSpan, ← direction_affineSpan]
        exact (AffineSubspace.map_direction V.subtype.toAffineMap (affineSpan ℝ P₀)).symm.trans
          (congrArg AffineSubspace.direction (AffineSubspace.map_span _ _))
      obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.mp (hsub_map ▸ (by simp :
        V.subtype v ∈ vectorSpan ℝ ((-p₀) +ᵥ P)))
      exact Subtype.coe_injective hwv ▸ hw
    exact (AffineSubspace.direction_eq_top_iff_of_nonempty
      ⟨0, subset_affineSpan ℝ P₀ ⟨p₀, hp₀P, by simp⟩⟩).mp (direction_affineSpan ℝ P₀ ▸ hdir)
  obtain ⟨q₀, hq₀int⟩ := ((hP.convex.vadd (-p₀)).linear_preimage
    V.subtype).interior_nonempty_iff_affineSpan_eq_top.mpr hP₀_span
  let q : E := liftAffine V p₀ q₀; have hqP : q ∈ P := himg ▸ ⟨q₀, interior_subset hq₀int, rfl⟩
  have hq_int : q ∈ intrinsicInterior ℝ P := by
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]; refine ⟨subset_affineSpan ℝ P hqP, ?_⟩
    let g : affineSpan ℝ P → V := fun y ↦ ⟨(y : E) - p₀, by
      dsimp [V]; rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction y.2 (subset_affineSpan ℝ P hp₀P)⟩
    have hgq : g ⟨q, subset_affineSpan ℝ P hqP⟩ = q₀ := Subtype.ext (by simp [g, q, liftAffine])
    have hcont : ContinuousAt g ⟨q, subset_affineSpan ℝ P hqP⟩ :=
      ((continuous_subtype_val.sub continuous_const).subtype_mk _).continuousAt
    have hU := hcont.preimage_mem_nhds (by rw [hgq]; exact isOpen_interior.mem_nhds hq₀int)
    rw [mem_nhds_subtype] at hU; obtain ⟨U, hUq, hUsub⟩ := hU
    refine Filter.mem_of_superset hUq fun y hyU hyA ↦ ?_
    have hyP₀ : g ⟨y, hyA⟩ ∈ P₀ := interior_subset (hUsub hyU)
    simp only [P₀, mem_preimage, Submodule.coe_subtype, mem_vadd_set, vadd_eq_add, g] at hyP₀
    obtain ⟨z, hzP, hzy⟩ := hyP₀
    have hyz : z = y := by have := congrArg (p₀ + ·) hzy; simpa [add_comm, add_assoc] using this
    exact hyz ▸ hzP
  exact ⟨p₀, hp₀P, isPolytope_preimage_vadd hP V hp₀P le_rfl, ⟨q₀, hq₀int⟩, himg, q, hq_int⟩

private lemma finrank_vectorSpan_eq_of_nonempty_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Set E} (hPint : (interior P).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ E := by
  rw [← direction_affineSpan]
  have htop : affineSpan ℝ P = ⊤ := top_unique
    ((isOpen_interior.affineSpan_eq_top hPint).symm.le.trans (affineSpan_mono ℝ interior_subset))
  rw [htop, AffineSubspace.direction_top, finrank_top]

end SharedHelpers

section FullDimTriangulation

private lemma ray_hit_facet_of_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Set E} (hP : IsPolytope P)
    {u : {F : Set E // IsFacet P F} → E} {c : {F : Set E // IsFacet P F} → ℝ}
    (hfac : ∀ F, ‖u F‖ = 1 ∧ u F ∈ normalCone P F.1 ∧ F.1 = supportFaceSet P (u F) ∧
      ∀ x ∈ F.1, ⟪x, u F⟫ = c F)
    (hinter : P = ⋂ F : {F : Set E // IsFacet P F}, {x : E | ⟪x, u F⟫ ≤ c F})
    {v₀ x : E} (hx : x ∈ P) (hxne : x ≠ v₀) :
    ∃ (F : {F : Set E // IsFacet P F}) (T : ℝ),
      v₀ ∉ F.1 ∧ 1 ≤ T ∧ AffineMap.lineMap v₀ x T ∈ F.1 := by
  let _ : Finite {F : Set E // IsFacet P F} := hP.finite_facets.to_subtype
  let f : ℝ → E := fun t ↦ AffineMap.lineMap v₀ x t
  have hf_cont : Continuous f := by change Continuous fun t : ℝ ↦ t • (x - v₀) + v₀; fun_prop
  have hf_closed : Topology.IsClosedEmbedding f := by
    rw [show f = (· + v₀) ∘ fun t : ℝ ↦ t • (x - v₀) from by
      ext t; simp [f, AffineMap.lineMap_apply]]
    exact (Homeomorph.addRight v₀).isClosedEmbedding.comp
      (isClosedEmbedding_smul_left (sub_ne_zero.mpr hxne))
  obtain ⟨T, ⟨hqP, hT1⟩, hTmax⟩ := ((hf_closed.isCompact_preimage hP.isCompact).inter_right
    isClosed_Ici).exists_isGreatest ⟨1, by simpa [f] using hx, le_rfl⟩
  let q : E := f T; have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hnot_all : ¬ ∀ F : {F : Set E // IsFacet P F}, ⟪q, u F⟫ = c F → v₀ ∈ F.1 := by
    intro hall
    have hev : ∀ᶠ t in 𝓝 T, ∀ F : {F : Set E // IsFacet P F}, ⟪f t, u F⟫ ≤ c F := by
      refine Filter.eventually_all.mpr fun F ↦ ?_
      have hqle : ⟪q, u F⟫ ≤ c F := by
        have h := hqP; rw [mem_preimage, hinter, mem_iInter] at h; exact h F
      rcases eq_or_lt_of_le hqle with hqeq | hqlt
      · have hv₀eq : ⟪v₀, u F⟫ = c F := (hfac F).2.2.2 v₀ (hall F hqeq)
        have hline (t : ℝ) : ⟪f t, u F⟫ = ⟪v₀, u F⟫ + t * ⟪x - v₀, u F⟫ := by
          simp only [f, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
            inner_add_left, real_inner_smul_left]; ring
        have hdir : ⟪x - v₀, u F⟫ = 0 :=
          (mul_eq_zero.mp (by linarith [hline T])).resolve_left hTpos.ne'
        exact Filter.Eventually.of_forall fun t ↦ by rw [hline t, hdir, hv₀eq, mul_zero, add_zero]
      · exact (((hf_cont.inner continuous_const).continuousAt (x := T)).eventually_lt
          continuousAt_const hqlt).mono fun _ ht ↦ ht.le
    obtain ⟨t, htgt, htP⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi T))
      (hev.filter_mono nhdsWithin_le_nhds)).exists
    exact (mem_Ioi.mp htgt).not_ge (hTmax ⟨by rw [mem_preimage, hinter, mem_iInter]; exact htP,
      le_trans hT1 (mem_Ioi.mp htgt).le⟩)
  push Not at hnot_all; obtain ⟨F, hqeq, hv₀not⟩ := hnot_all; obtain ⟨y, hyF⟩ := F.2.nonempty
  have hy_supp : y ∈ supportFaceSet P (u F) := (hfac F).2.2.1 ▸ hyF
  refine ⟨F, T, hv₀not, hT1, ?_⟩; rw [(hfac F).2.2.1, mem_supportFaceSet_iff]
  exact ⟨hqP, fun z hzP ↦ by rw [hqeq, ← (hfac F).2.2.2 y hyF]; exact hy_supp.2 z hzP⟩

private lemma facet_lift_triangulation {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Set E} [FiniteDimensional ℝ (vectorSpan ℝ F)] (yF : E)
    (himg : liftAffine (vectorSpan ℝ F) yF '' ((vectorSpan ℝ F).subtype ⁻¹' ((-yF) +ᵥ F)) = F)
    (hdim : Module.finrank ℝ (vectorSpan ℝ F) = n) {mF : ℕ}
    (tF : Fin mF → Fin (n + 1) → vectorSpan ℝ F) (htind : ∀ i, AffineIndependent ℝ (tF i))
    (htext : ∀ i, Set.range (tF i) ⊆ ((vectorSpan ℝ F).subtype ⁻¹' ((-yF) +ᵥ F)).extremePoints ℝ)
    (htcov : ((vectorSpan ℝ F).subtype ⁻¹' ((-yF) +ᵥ F)) = ⋃ i, convexHull ℝ (Set.range (tF i)))
    (htdisj : Set.Pairwise Set.univ (fun i j ↦ Disjoint (interior (convexHull ℝ (Set.range (tF i))))
      (interior (convexHull ℝ (Set.range (tF j)))))) :
    let bF : Fin mF → Fin (n + 1) → E := fun i ↦ liftAffine (vectorSpan ℝ F) yF ∘ tF i
    (∀ i, AffineIndependent ℝ (bF i)) ∧ (∀ i, Set.range (bF i) ⊆ F.extremePoints ℝ) ∧
    F = ⋃ i, convexHull ℝ (Set.range (bF i)) ∧ Set.Pairwise Set.univ (fun i j ↦
      Disjoint (intrinsicInterior ℝ (convexHull ℝ (Set.range (bF i))))
        (intrinsicInterior ℝ (convexHull ℝ (Set.range (bF j))))) := by
  let liftF := liftAffine (vectorSpan ℝ F) yF
  have hinj : Function.Injective liftF := liftAffine_injective (vectorSpan ℝ F) yF
  have hext := affineMap_image_extremePoints_of_injective hinj
    ((vectorSpan ℝ F).subtype ⁻¹' ((-yF) +ᵥ F))
  rw [himg] at hext
  refine ⟨fun i ↦ (htind i).map' liftF hinj, fun i ↦ ?_, ?_, fun i _ j _ hij ↦ ?_⟩
  · rw [Set.range_comp, ← hext]; exact Set.image_mono (htext i)
  · calc F = liftF '' ((vectorSpan ℝ F).subtype ⁻¹' ((-yF) +ᵥ F)) := himg.symm
      _ = liftF '' (⋃ i, convexHull ℝ (Set.range (tF i))) := by rw [htcov]
      _ = ⋃ i, convexHull ℝ (Set.range (liftF ∘ tF i)) := by
        rw [Set.image_iUnion]
        exact iUnion_congr fun i ↦ by rw [liftF.image_convexHull, Set.range_comp]
  · have himg_int (k : Fin mF) : intrinsicInterior ℝ (convexHull ℝ (Set.range (liftF ∘ tF k))) =
        liftF '' interior (convexHull ℝ (Set.range (tF k))) := by
      have hspan : affineSpan ℝ (Set.range (tF k)) = ⊤ :=
        (htind k).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by rw [Fintype.card_fin, hdim])
      rw [interior_eq_intrinsicInterior_of_affineSpan_eq_top
          (by rw [affineSpan_convexHull]; exact hspan),
        ← halfOpenSimplex_univ_of_affineIndependent (htind k),
        ← halfOpenSimplex_univ_of_affineIndependent ((htind k).map' liftF hinj),
        image_halfOpenSimplex]
    dsimp only; rw [himg_int i, himg_int j, Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact Set.disjoint_left.mp (htdisj (mem_univ i) (mem_univ j) hij) ha (hinj hab ▸ hb)

private lemma cone_simplex_disjoint {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = n + 1)
    {P : Set E} (hP : IsPolytope P) (hPdim : Module.finrank ℝ (vectorSpan ℝ P) = n + 1)
    {v₀ : E} (hv₀ : v₀ ∈ P.extremePoints ℝ)
    {u : {F : Set E // IsFacet P F} → E} {c : {F : Set E // IsFacet P F} → ℝ}
    (hfac : ∀ F, ‖u F‖ = 1 ∧ u F ∈ normalCone P F.1 ∧ F.1 = supportFaceSet P (u F) ∧
      ∀ x ∈ F.1, ⟪x, u F⟫ = c F)
    (hinter : P = ⋂ F : {F : Set E // IsFacet P F}, {x : E | ⟪x, u F⟫ ≤ c F})
    {mF : {F : {F : Set E // IsFacet P F} // v₀ ∉ F.1} → ℕ}
    {bF : (F : {F : {F : Set E // IsFacet P F} // v₀ ∉ F.1}) → Fin (mF F) → Fin (n + 1) → E}
    (hbFind : ∀ F i, AffineIndependent ℝ (bF F i))
    (hbFext : ∀ F i, Set.range (bF F i) ⊆ F.1.1.extremePoints ℝ)
    (hbFdisj : ∀ F, Set.Pairwise Set.univ (fun i j ↦
      Disjoint (intrinsicInterior ℝ (convexHull ℝ (Set.range (bF F i))))
        (intrinsicInterior ℝ (convexHull ℝ (Set.range (bF F j))))))
    {F₁ F₂ : {F : {F : Set E // IsFacet P F} // v₀ ∉ F.1}}
    {i₁ : Fin (mF F₁)} {i₂ : Fin (mF F₂)}
    (hs₁ : AffineIndependent ℝ (Fin.cons v₀ (bF F₁ i₁)))
    (hs₂ : AffineIndependent ℝ (Fin.cons v₀ (bF F₂ i₂)))
    (hne : (⟨F₁, i₁⟩ : (F : _) × Fin (mF F)) ≠ ⟨F₂, i₂⟩) :
    Disjoint (interior (convexHull ℝ (Set.range (Fin.cons v₀ (bF F₁ i₁)))))
      (interior (convexHull ℝ (Set.range (Fin.cons v₀ (bF F₂ i₂))))) := by
  rw [Set.disjoint_left]; intro x hx1 hx2
  rw [interior_eq_intrinsicInterior_of_affineSpan_eq_top (by
    rw [affineSpan_convexHull]
    exact hs₁.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by rw [Fintype.card_fin, hdim])),
    hs₁.mem_intrinsicInterior_convexHull_iff] at hx1
  rw [interior_eq_intrinsicInterior_of_affineSpan_eq_top (by
    rw [affineSpan_convexHull]
    exact hs₂.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by rw [Fintype.card_fin, hdim])),
    hs₂.mem_intrinsicInterior_convexHull_iff] at hx2
  obtain ⟨w₁, hw₁pos, hw₁sum, hw₁x⟩ := hx1; obtain ⟨w₂, hw₂pos, hw₂sum, hw₂x⟩ := hx2
  have hray {F} {i : Fin (mF F)} {w : Fin (n + 2) → ℝ} (hwpos : ∀ k, 0 < w k) (hwsum : ∑ k, w k = 1)
      (hwx : Finset.univ.affineCombination ℝ (Fin.cons v₀ (bF F i)) w = x) :
      ∃ (r : ℝ) (q : E), 0 < r ∧ q ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range (bF F i))) ∧
        x = (1 - r) • v₀ + r • q := by
    let r : ℝ := ∑ j : Fin (n + 1), w j.succ
    have hr_eq : r = 1 - w 0 := by have := hwsum; rw [Fin.sum_univ_succ] at this; linarith
    have hr_pos : 0 < r := Finset.sum_pos (fun j _ ↦ hwpos j.succ) Finset.univ_nonempty
    let v : Fin (n + 1) → ℝ := fun j ↦ w j.succ / r
    have hv_sum : ∑ j, v j = 1 := by simp only [v, ← Finset.sum_div]; exact div_self hr_pos.ne'
    refine ⟨r, Finset.univ.affineCombination ℝ (bF F i) v, hr_pos,
      (hbFind F i).mem_intrinsicInterior_convexHull_iff.mpr
        ⟨v, fun j ↦ div_pos (hwpos j.succ) hr_pos, hv_sum, rfl⟩, ?_⟩
    rw [← hwx, Finset.univ.affineCombination_eq_linear_combination _ _ hwsum, Fin.sum_univ_succ,
      Finset.univ.affineCombination_eq_linear_combination _ _ hv_sum, Finset.smul_sum]
    simp only [Fin.cons_zero, Fin.cons_succ, hr_eq, sub_sub_cancel, v, smul_smul,
      mul_div_cancel₀ _ (hr_eq ▸ hr_pos.ne')]
  obtain ⟨r₁, q₁, hr₁pos, hq₁int, hxq₁⟩ := hray hw₁pos hw₁sum hw₁x
  obtain ⟨r₂, q₂, hr₂pos, hq₂int, hxq₂⟩ := hray hw₂pos hw₂sum hw₂x
  have hqF {F} {i : Fin (mF F)} {q : E}
      (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range (bF F i)))) : q ∈ F.1.1 :=
    convexHull_min ((hbFext F i).trans extremePoints_subset) (F.1.2.isFace.convex hP.convex)
      (intrinsicInterior_subset hq)
  have hle_r (F_a : {F : Set E // IsFacet P F}) (hFa : v₀ ∉ F_a.1) {ra rb : ℝ} {qa qb : E}
      (hra : 0 < ra) (hrb : 0 < rb) (hqaF : qa ∈ F_a.1) (hqbP : qb ∈ P)
      (hxa : x = (1 - ra) • v₀ + ra • qa) (hxb : x = (1 - rb) • v₀ + rb • qb) : ra ≤ rb := by
    have hv₀_lt : ⟪v₀, u F_a⟫ < c F_a := by
      refine lt_of_le_of_ne (by have h := hv₀.1; rw [hinter, mem_iInter] at h; exact h F_a)
        fun heq ↦ hFa ?_
      obtain ⟨y, hyF⟩ := F_a.2.nonempty
      rw [(hfac F_a).2.2.1, mem_supportFaceSet_iff]
      refine ⟨hv₀.1, fun z hzP ↦ ?_⟩
      rw [heq, ← (hfac F_a).2.2.2 y hyF]
      exact ((hfac F_a).2.2.1 ▸ hyF).2 z hzP
    have hdiff : ra • (qa - v₀) = rb • (qb - v₀) :=
      (by rw [hxa]; module : x - v₀ = ra • (qa - v₀)).symm.trans (by rw [hxb]; module)
    have hinner := congrArg (fun z : E ↦ ⟪z, u F_a⟫) hdiff
    simp only [real_inner_smul_left, inner_sub_left, (hfac F_a).2.2.2 qa hqaF] at hinner
    have hqb_le : ⟪qb, u F_a⟫ ≤ c F_a := by rw [hinter, mem_iInter] at hqbP; exact hqbP F_a
    have hpos : 0 < c F_a - ⟪v₀, u F_a⟫ := sub_pos.mpr hv₀_lt; nlinarith
  have hr₁₂ : r₁ = r₂ := le_antisymm
    (hle_r F₁.1 F₁.2 hr₁pos hr₂pos (hqF hq₁int) (F₂.1.2.isFace.subset (hqF hq₂int)) hxq₁ hxq₂)
    (hle_r F₂.1 F₂.2 hr₂pos hr₁pos (hqF hq₂int) (F₁.1.2.isFace.subset (hqF hq₁int)) hxq₂ hxq₁)
  have hq₁₂ : q₁ = q₂ := smul_right_injective E hr₁pos.ne' (by
    have := hxq₁.symm.trans hxq₂; rw [← hr₁₂] at this; exact add_left_cancel this)
  have hF_sub {F_a F_b : {F : {F : Set E // IsFacet P F} // v₀ ∉ F.1}} {i_a : Fin (mF F_a)}
      {q : E} (hq_int : q ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range (bF F_a i_a))))
      (hq_Fb : q ∈ F_b.1.1) : F_a.1.1 ⊆ F_b.1.1 := by
    have hspan_b : affineSpan ℝ (Set.range (bF F_a i_a)) = affineSpan ℝ F_a.1.1 := by
      refine (hbFind F_a i_a).affineSpan_eq_of_le_of_card_eq_finrank_add_one
        (affineSpan_mono ℝ ((hbFext F_a i_a).trans extremePoints_subset)) ?_
      rw [Fintype.card_fin, direction_affineSpan]; have := F_a.1.2.finrank_vectorSpan; omega
    have hq_intF : q ∈ intrinsicInterior ℝ F_a.1.1 :=
      TauCeti.intrinsicInterior_mono_of_affineSpan_eq
        (convexHull_min ((hbFext F_a i_a).trans extremePoints_subset)
          (F_a.1.2.isFace.convex hP.convex))
        (by rw [affineSpan_convexHull]; exact hspan_b) hq_int
    let g : E →ᵃ[ℝ] ℝ := (ContinuousAffineMap.const ℝ E (c F_b.1) -
      (innerSL ℝ (u F_b.1)).toContinuousAffineMap).toAffineMap
    have hg_nn : ∀ w ∈ F_a.1.1, 0 ≤ g w := fun w hw ↦ by
      have hwP : w ∈ P := F_a.1.2.isFace.subset hw; rw [hinter, mem_iInter] at hwP
      simpa [g, real_inner_comm] using sub_nonneg.mpr (hwP F_b.1)
    have hg_q : g q = 0 := by
      simpa [g, real_inner_comm] using sub_eq_zero.mpr ((hfac F_b.1).2.2.2 q hq_Fb).symm
    intro z hz
    have hgz := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hg_nn hq_intF hg_q hz
    have hz_eq : ⟪z, u F_b.1⟫ = c F_b.1 :=
      (sub_eq_zero.mp (by simpa [g, real_inner_comm] using hgz)).symm
    obtain ⟨y, hyF⟩ := F_b.1.2.nonempty; rw [(hfac F_b.1).2.2.1, mem_supportFaceSet_iff]
    exact ⟨F_a.1.2.isFace.subset hz, fun w hwP ↦ by
      rw [hz_eq, ← (hfac F_b.1).2.2.2 y hyF]; exact ((hfac F_b.1).2.2.1 ▸ hyF).2 w hwP⟩
  have hF_eq : F₁ = F₂ := Subtype.ext (Subtype.ext (Subset.antisymm
    (hF_sub hq₁int (hq₁₂ ▸ hqF hq₂int)) (hF_sub hq₂int (hq₁₂.symm ▸ hqF hq₁int))))
  subst hF_eq
  exact Set.disjoint_left.mp (hbFdisj F₁ (mem_univ i₁) (mem_univ i₂)
    fun hi ↦ hne (by subst hi; rfl)) hq₁int (hq₁₂ ▸ hq₂int)

private lemma exists_simplex_triangulation_of_nonempty_interior_aux :
    ∀ (n : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = n → ∀ {P : Set E}, IsPolytope P → (interior P).Nonempty →
      ∃ (m : ℕ) (s : Fin m → (Fin (n + 1) → E)), 0 < m ∧ (∀ i, AffineIndependent ℝ (s i)) ∧
        (∀ i, Set.range (s i) ⊆ P.extremePoints ℝ) ∧ P = ⋃ i, convexHull ℝ (Set.range (s i)) ∧
        Set.Pairwise Set.univ (fun i j ↦ Disjoint (interior (convexHull ℝ (Set.range (s i))))
          (interior (convexHull ℝ (Set.range (s j)))))
  | 0, E, _, _, _, hdim, P, hP, hPint => by
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hdim
    obtain ⟨p₀, hp₀int⟩ := hPint
    obtain ⟨v₀, hv₀⟩ := extremePoints_nonempty_of_isPolytope hP ⟨p₀, interior_subset hp₀int⟩
    have _ : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    refine ⟨1, fun _ _ ↦ v₀, Nat.one_pos, fun _ ↦ affineIndependent_of_subsingleton ℝ _,
      fun _ ↦ by simpa using hv₀, ?_, fun _ _ _ _ h ↦ False.elim (h (Subsingleton.elim _ _))⟩
    ext x; simp only [Set.range_const, convexHull_singleton, iUnion_const, mem_singleton_iff]
    exact ⟨fun _ ↦ Subsingleton.elim x v₀, fun hx ↦ hx ▸ hv₀.1⟩
  | n + 1, E, _, _, _, hdim, P, hP, hPint => by
    classical
    have _ : Nontrivial E := Module.finrank_pos_iff.mp (by rw [hdim]; exact Nat.succ_pos n)
    obtain ⟨p₀, hp₀int⟩ := hPint; have hp₀P : p₀ ∈ P := interior_subset hp₀int
    obtain ⟨v₀, hv₀⟩ := extremePoints_nonempty_of_isPolytope hP ⟨p₀, hp₀P⟩
    obtain ⟨u, c, hfac, hinter⟩ := hP.eq_iInter_facet_halfspace ⟨p₀, hp₀int⟩
    let ℱ' := {F : {F : Set E // IsFacet P F} // v₀ ∉ F.1}
    have _ : Finite ℱ' := @Subtype.finite _ hP.finite_facets.to_subtype (fun F ↦ v₀ ∉ F.1)
    have hPdim : Module.finrank ℝ (vectorSpan ℝ P) = n + 1 :=
      (finrank_vectorSpan_eq_of_nonempty_interior ⟨p₀, hp₀int⟩).trans hdim
    have hstep : ∀ F : ℱ', ∃ (mF : ℕ) (bF : Fin mF → (Fin (n + 1) → E)),
        0 < mF ∧ (∀ i, AffineIndependent ℝ (bF i)) ∧
        (∀ i, Set.range (bF i) ⊆ F.1.1.extremePoints ℝ) ∧
        F.1.1 = ⋃ i, convexHull ℝ (Set.range (bF i)) ∧ Set.Pairwise Set.univ (fun i j ↦ Disjoint
          (intrinsicInterior ℝ (convexHull ℝ (Set.range (bF i))))
          (intrinsicInterior ℝ (convexHull ℝ (Set.range (bF j))))) := by
      intro F
      have _ : FiniteDimensional ℝ (vectorSpan ℝ F.1.1) :=
        finiteDimensional_vectorSpan_of_isPolytope (hP.of_isFace F.1.2.isFace)
      have hVF_dim : Module.finrank ℝ (vectorSpan ℝ F.1.1) = n := by
        have := F.1.2.finrank_vectorSpan; omega
      obtain ⟨yF, -, hF₀_poly, hF₀_int, hF₀_img, -⟩ :=
        polytope_vectorSpan_shift (hP.of_isFace F.1.2.isFace) F.1.2.nonempty
      obtain ⟨mF, tF, hmFpos, htind, htext, htcov, htdisj⟩ :=
        exists_simplex_triangulation_of_nonempty_interior_aux n hVF_dim hF₀_poly hF₀_int
      exact ⟨mF, _, hmFpos, facet_lift_triangulation yF hF₀_img hVF_dim tF htind htext htcov htdisj⟩
    choose mF bF hmFpos hbFind hbFext hbFcov hbFdisj using hstep
    let TriIdx := (F : ℱ') × Fin (mF F); have _ : Finite TriIdx := inferInstance
    let eIdx : Fin (Nat.card TriIdx) ≃ TriIdx := (Finite.equivFin TriIdx).symm
    let m : ℕ := Nat.card TriIdx
    let s : Fin m → (Fin (n + 2) → E) := fun idx ↦ Fin.cons v₀ (bF (eIdx idx).1 (eIdx idx).2)
    obtain ⟨F₀_hit, -, hF₀_not, -, -⟩ := ray_hit_facet_of_ne hP hfac hinter hp₀P
      (fun heq ↦ notMem_extremePoints_of_mem_interior hp₀int (heq ▸ hv₀))
    have _ : Nonempty TriIdx := ⟨⟨⟨F₀_hit, hF₀_not⟩, ⟨0, hmFpos ⟨F₀_hit, hF₀_not⟩⟩⟩⟩
    have hsind : ∀ idx, AffineIndependent ℝ (s idx) := fun idx ↦ by
      let F := (eIdx idx).1; let i := (eIdx idx).2
      have hb_ind : AffineIndependent ℝ (fun x : {y : Fin (n + 2) // y ≠ 0} ↦ s idx x) := by
        rw [← affineIndependent_equiv (finSuccAboveEquiv (0 : Fin (n + 2)))]
        convert hbFind F i using 1; ext k; dsimp [s, F, i, finSuccAboveEquiv]; rfl
      refine hb_ind.affineIndependent_of_notMem_span ?_
      have hrange : s idx '' {x : Fin (n + 2) | x ≠ 0} = Set.range (bF F i) := by
        ext z; constructor
        · rintro ⟨k, hk0, hkz⟩; cases k using Fin.cases with
          | zero => exact False.elim (hk0 rfl)
          | succ j => exact ⟨j, by simpa [s, F, i] using hkz⟩
        · rintro ⟨j, hj⟩; exact ⟨j.succ, Fin.succ_ne_zero j, by simpa [s, F, i] using hj⟩
      rw [hrange]; intro hv₀span
      have hconst : (Set.range (bF F i)).EqOn (innerSL ℝ (u F.1)).toAffineMap
          (ContinuousAffineMap.const ℝ E (c F.1)).toAffineMap := fun z hz ↦ by
        simpa [real_inner_comm] using (hfac F.1).2.2.2 z (hbFext F i hz).1
      have h := AffineMap.eqOn_affineSpan hconst hv₀span; change ⟪u F.1, v₀⟫ = c F.1 at h
      have hv₀eq : ⟪v₀, u F.1⟫ = c F.1 := by rwa [real_inner_comm] at h
      refine F.2 ((hfac F.1).2.2.1 ▸ (mem_supportFaceSet_iff.mpr ⟨hv₀.1, fun z hzP ↦ ?_⟩))
      rw [hv₀eq]; rw [hinter, mem_iInter] at hzP; exact hzP F.1
    have hsext : ∀ idx, Set.range (s idx) ⊆ P.extremePoints ℝ := fun idx z ⟨k, hkz⟩ ↦ by
      rw [← hkz]; cases k using Fin.cases with
      | zero => exact hv₀
      | succ j =>
        have hj := hbFext (eIdx idx).1 (eIdx idx).2 (mem_range_self j)
        rw [(eIdx idx).1.1.2.isFace.extremePoints_eq] at hj; exact hj.1
    have hcov : P = ⋃ idx, convexHull ℝ (Set.range (s idx)) := by
      refine Subset.antisymm (fun x hxP ↦ ?_) (iUnion_subset fun idx ↦
        convexHull_min (fun z hz ↦ (hsext idx hz).1) hP.convex)
      by_cases hxv₀ : x = v₀
      · subst hxv₀
        exact mem_iUnion.mpr ⟨eIdx.symm ⟨⟨F₀_hit, hF₀_not⟩, ⟨0, hmFpos ⟨F₀_hit, hF₀_not⟩⟩⟩,
          subset_convexHull ℝ _ ⟨0, rfl⟩⟩
      · obtain ⟨F, T, hFnot, hT1, hqF⟩ := ray_hit_facet_of_ne hP hfac hinter hxP hxv₀
        let F' : ℱ' := ⟨F, hFnot⟩; obtain ⟨i, hqi⟩ := mem_iUnion.mp (hbFcov F' ▸ hqF)
        let idx : Fin m := eIdx.symm ⟨F', i⟩; have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
        have hsub : convexHull ℝ (Set.range (bF F' i)) ⊆ convexHull ℝ (Set.range (s idx)) := by
          refine convexHull_mono fun z ⟨j, hj⟩ ↦ ⟨j.succ, ?_⟩
          dsimp only [s]; rw [Fin.cons_succ,
            congrArg (fun p : TriIdx ↦ bF p.1 p.2 j) (eIdx.apply_symm_apply ⟨F', i⟩), hj]
        have hx_combo : x = (1 - T⁻¹) • v₀ + T⁻¹ • AffineMap.lineMap v₀ x T := by
          rw [AffineMap.lineMap_apply_module, smul_add, smul_smul, smul_smul,
            inv_mul_cancel₀ hTpos.ne', one_smul, ← add_assoc, ← add_smul,
            show 1 - T⁻¹ + T⁻¹ * (1 - T) = 0 by field_simp; ring, zero_smul, zero_add]
        refine mem_iUnion.mpr ⟨idx, hx_combo ▸ (convex_convexHull ℝ (Set.range (s idx)))
          (subset_convexHull ℝ _ ⟨0, rfl⟩) (hsub hqi) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hT1))
          (inv_nonneg.mpr hTpos.le) (sub_add_cancel 1 T⁻¹)⟩
    refine ⟨m, s, Nat.card_pos, hsind, hsext, hcov, fun idx₁ _ idx₂ _ hne ↦ ?_⟩
    exact cone_simplex_disjoint hdim hP hPdim hv₀ hfac hinter hbFind hbFext hbFdisj
      (hsind idx₁) (hsind idx₂) fun h ↦ hne (eIdx.injective (by simpa using h))

/-- **Triangulation of a full-dimensional convex polytope**: every convex polytope `P` with
nonempty interior in a finite-dimensional real inner product space admits a finite triangulation
by affinely independent full-dimensional simplices with vertices in `P.extremePoints ℝ` and
pairwise disjoint interiors. -/
theorem exists_simplex_triangulation_of_nonempty_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E} (hP : IsPolytope P)
    (hPint : (interior P).Nonempty) :
    ∃ (m : ℕ) (s : Fin m → (Fin (Module.finrank ℝ E + 1) → E)),
      0 < m ∧ (∀ i, AffineIndependent ℝ (s i)) ∧
      (∀ i, Set.range (s i) ⊆ P.extremePoints ℝ) ∧ P = ⋃ i, convexHull ℝ (Set.range (s i)) ∧
      Set.Pairwise Set.univ (fun i j ↦ Disjoint (interior (convexHull ℝ (Set.range (s i))))
        (interior (convexHull ℝ (Set.range (s j))))) :=
  exists_simplex_triangulation_of_nonempty_interior_aux (Module.finrank ℝ E) rfl hP hPint

end FullDimTriangulation

/-! ### 3. General polytope triangulations -/

section GeneralTriangulation

/-- **Triangulation of a general convex polytope**: every nonempty convex polytope `P` in a real
normed space admits a finite triangulation into affinely independent simplices of dimension
`Module.finrank ℝ (vectorSpan ℝ P)` whose vertices are extreme points of `P` and pairwise disjoint
intrinsic interiors. -/
theorem exists_simplex_triangulation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsPolytope P) (hPne : P.Nonempty) :
    ∃ (m : ℕ) (s : Fin m → (Fin (Module.finrank ℝ (vectorSpan ℝ P) + 1) → E)),
      0 < m ∧ (∀ i, AffineIndependent ℝ (s i)) ∧
      (∀ i, Set.range (s i) ⊆ P.extremePoints ℝ) ∧ P = ⋃ i, convexHull ℝ (Set.range (s i)) ∧
      Set.Pairwise Set.univ (fun i j ↦
        Disjoint (intrinsicInterior ℝ (convexHull ℝ (Set.range (s i))))
          (intrinsicInterior ℝ (convexHull ℝ (Set.range (s j))))) := by
  classical
  have _ : FiniteDimensional ℝ (vectorSpan ℝ P) := finiteDimensional_vectorSpan_of_isPolytope hP
  obtain ⟨p₀, -, hP₀_poly, hP₀_int, himg, -⟩ := polytope_vectorSpan_shift hP hPne
  let V := vectorSpan ℝ P; let d : ℕ := Module.finrank ℝ V
  let P₀ : Set V := V.subtype ⁻¹' ((-p₀) +ᵥ P)
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let φ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] E := (liftAffine V p₀).comp e.symm.toLinearMap.toAffineMap
  have hφ_inj : Function.Injective φ := fun _ _ hxy ↦
    e.symm.injective (liftAffine_injective V p₀ hxy)
  let Q : Set (EuclideanSpace ℝ (Fin d)) := e '' P₀
  have hφQ : φ '' Q = P := by
    rw [← himg]; ext x; constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, by dsimp [φ, V]; simp⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨e w, ⟨w, hw, rfl⟩, by dsimp [φ, V]; simp⟩
  have hQ_poly : IsPolytope Q := by
    obtain ⟨S, hS⟩ := isPolytope_iff.mp hP₀_poly; refine isPolytope_iff.mpr ⟨S.image e, ?_⟩
    have he : (e : V → EuclideanSpace ℝ (Fin d)) '' (S : Set V) =
        e.toLinearMap '' (S : Set V) := rfl
    rw [Finset.coe_image, he, ← LinearMap.image_convexHull, hS]; rfl
  have hQ_int : (interior Q).Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hP₀_int; refine ⟨e z₀, ?_⟩
    dsimp only [Q]; rw [← ContinuousLinearEquiv.coe_toHomeomorph, ← e.toHomeomorph.image_interior]
    exact ⟨z₀, hz₀, rfl⟩
  obtain ⟨m, t, hmpos, htind, htext, htcov, htdisj⟩ :=
    exists_simplex_triangulation_of_nonempty_interior hQ_poly hQ_int
  have hdim_eucl : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  let t' : Fin m → (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :=
    fun i k ↦ t i (Fin.cast (congrArg (· + 1) hdim_eucl.symm) k)
  let s : Fin m → (Fin (d + 1) → E) := fun i ↦ φ ∘ t' i
  have ht'_ind (i : Fin m) : AffineIndependent ℝ (t' i) :=
    (htind i).comp_embedding (finCongr (congrArg (· + 1) hdim_eucl.symm)).toEmbedding
  have ht'_range (i : Fin m) : Set.range (t' i) = Set.range (t i) := by
    ext x; simp only [Set.mem_range, t']; exact ⟨fun ⟨k, hk⟩ ↦ ⟨_, hk⟩, fun ⟨k, hk⟩ ↦
      ⟨Fin.cast (congrArg (· + 1) hdim_eucl) k, by simpa using hk⟩⟩
  refine ⟨m, s, hmpos, fun i ↦ (ht'_ind i).map' φ hφ_inj, fun i ↦ ?_, ?_, ?_⟩
  · have hext := affineMap_image_extremePoints_of_injective hφ_inj Q
    rw [hφQ] at hext; rw [Set.range_comp, ht'_range i, ← hext]; exact Set.image_mono (htext i)
  · calc P = φ '' Q := hφQ.symm
      _ = φ '' (⋃ i, convexHull ℝ (Set.range (t i))) := by rw [htcov]
      _ = ⋃ i, convexHull ℝ (Set.range (s i)) := by
        rw [Set.image_iUnion]
        exact iUnion_congr fun i ↦ by rw [← ht'_range i, φ.image_convexHull, Set.range_comp]
  · intro i _ j _ hij
    have himg_int (k : Fin m) : intrinsicInterior ℝ (convexHull ℝ (Set.range (s k))) =
        φ '' interior (convexHull ℝ (Set.range (t k))) := by
      have hspan : affineSpan ℝ (Set.range (t k)) = ⊤ :=
        (htind k).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by rw [Fintype.card_fin])
      rw [interior_eq_intrinsicInterior_of_affineSpan_eq_top
          (by rw [affineSpan_convexHull]; exact hspan),
        ← ht'_range k, ← halfOpenSimplex_univ_of_affineIndependent (ht'_ind k),
        ← halfOpenSimplex_univ_of_affineIndependent ((ht'_ind k).map' φ hφ_inj),
        image_halfOpenSimplex]
    rw [himg_int i, himg_int j, Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact Set.disjoint_left.mp (htdisj (mem_univ i) (mem_univ j) hij) ha (hφ_inj hab ▸ hb)

end GeneralTriangulation

/-! ### 4. Half-open simplicial decomposition -/

section HalfOpenDecomp

private lemma exists_mem_intrinsicInterior_avoiding_hyperplanes {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Set E} (hP : Convex ℝ P) (hPint : (intrinsicInterior ℝ P).Nonempty)
    {ι : Type*} (S : Finset ι) (f : ι → (E →ᴬ[ℝ] ℝ)) (p : ι → E)
    (hpP : ∀ k, p k ∈ P) (hfp : ∀ k, f k (p k) = 1) :
    ∃ q ∈ intrinsicInterior ℝ P, ∀ k ∈ S, f k q ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨q, hq⟩ := hPint; exact ⟨q, hq, fun _ hk ↦ False.elim (Finset.notMem_empty _ hk)⟩
  | @insert k S hk ih =>
    obtain ⟨q, hq, hqS⟩ := ih
    by_cases hfq : f k q ≠ 0
    · exact ⟨q, hq, fun j hj ↦ (Finset.mem_insert.mp hj).elim (· ▸ hfq) (hqS j)⟩
    · push Not at hfq
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j ∈ S, f j (AffineMap.lineMap q (p k) t) ≠ 0 :=
        (Filter.eventually_all_finset S).mpr fun j hj ↦
          (((f j).continuous.comp AffineMap.lineMap_continuous).continuousAt
            (x := (0 : ℝ))).eventually_ne (by simpa using hqS j hj)
      obtain ⟨t, ⟨ht0, ht1⟩, htS⟩ := (Filter.Eventually.and (Filter.Eventually.and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)))
        (hev.filter_mono nhdsWithin_le_nhds)).exists
      refine ⟨AffineMap.lineMap q (p k) t,
        hP.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hq
          (subset_intrinsicClosure (hpP k)) ⟨1 - t, t, sub_pos.mpr ht1, ht0,
            sub_add_cancel 1 t, (AffineMap.lineMap_apply_module q (p k) t).symm⟩, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · rw [ContinuousAffineMap.apply_lineMap, hfq, hfp j, AffineMap.lineMap_apply_ring']
        simpa using (mem_Ioi.mp ht0).ne'
      · exact htS j hjS

private lemma exists_simplex_mem_near_lineMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} (hm : 0 < m) (K : Fin m → Set E) (hKconv : ∀ i, Convex ℝ (K i))
    {x q : E} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hnear : ∀ t ∈ Ioo (0 : ℝ) δ₀, ∃ i, AffineMap.lineMap x q t ∈ K i) :
    ∃ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), AffineMap.lineMap x q t ∈ K i := by
  by_contra hnone; push Not at hnone
  have havoid : ∀ i : Fin m, ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, AffineMap.lineMap x q t ∉ K i := by
    intro i; by_contra hnot; push Not at hnot; obtain ⟨t₀, ht₀, ht₀mem⟩ := hnot 1 zero_lt_one
    have hall : ∀ t ∈ Ioo (0 : ℝ) t₀, AffineMap.lineMap x q t ∈ K i := by
      intro t ⟨htpos, htlt⟩; obtain ⟨t₁, ⟨ht₁pos, ht₁lt⟩, ht₁mem⟩ := hnot t htpos
      have hd : 0 < t₀ - t₁ := by linarith
      refine (hKconv i).segment_subset ht₁mem ht₀mem ⟨(t₀ - t) / (t₀ - t₁), (t - t₁) / (t₀ - t₁),
        div_nonneg (by linarith) hd.le, div_nonneg (by linarith) hd.le, by field_simp; ring, ?_⟩
      simp only [AffineMap.lineMap_apply_module, smul_add, smul_smul]
      rw [add_add_add_comm, ← add_smul, ← add_smul,
        show (t₀ - t) / (t₀ - t₁) * (1 - t₁) + (t - t₁) / (t₀ - t₁) * (1 - t₀) = 1 - t by
          field_simp; ring,
        show (t₀ - t) / (t₀ - t₁) * t₁ + (t - t₁) / (t₀ - t₁) * t₀ = t by field_simp; ring]
    exact hnone i (eventually_nhdsWithin_iff.mpr
      (Filter.mem_of_superset (Iio_mem_nhds ht₀.1) fun t ht hgt ↦ not_not.mpr (hall t ⟨hgt, ht⟩)))
  choose δ hδpos hδavoid using havoid; have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let δmin : ℝ := min δ₀ (Finset.univ.inf' Finset.univ_nonempty δ)
  have hδmin : 0 < δmin :=
    lt_min hδ₀ ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδpos i)
  have ht_lt : δmin / 2 < δ₀ := by
    linarith [min_le_left δ₀ (Finset.univ.inf' Finset.univ_nonempty δ)]
  obtain ⟨i, hi⟩ := hnear (δmin / 2) ⟨half_pos hδmin, ht_lt⟩
  have hti : δmin / 2 < δ i := by
    have h1 : δmin ≤ Finset.univ.inf' Finset.univ_nonempty δ := min_le_right _ _
    have h2 : Finset.univ.inf' Finset.univ_nonempty δ ≤ δ i := Finset.inf'_le δ (Finset.mem_univ i)
    linarith
  exact hδavoid i (δmin / 2) ⟨half_pos hδmin, hti⟩ hi

private lemma halfOpen_ray_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {m d : ℕ} {s : Fin m → Fin (d + 1) → E}
    (hsind : ∀ i, AffineIndependent ℝ (s i))
    {f : Fin m → Fin (d + 1) → E →ᴬ[ℝ] ℝ} {q : E} (hqP : q ∈ P)
    (hmem_iff : ∀ i T {x : E}, x ∈ affineSpan ℝ P →
      (x ∈ halfOpenSimplex (s i) T ↔ ∀ a, if a ∈ T then 0 < f i a x else 0 ≤ f i a x))
    (hcov : P = ⋃ i, convexHull ℝ (Set.range (s i)))
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {i : Fin m} {T : Finset (Fin (d + 1))}
    (hT : ∀ a, a ∉ T ↔ 0 < -(σ * f i a q)) {x : E} (hx : x ∈ halfOpenSimplex (s i) T) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), AffineMap.lineMap x q (-(σ * t)) ∈
      intrinsicInterior ℝ (convexHull ℝ (Set.range (s i))) := by
  have hxP : x ∈ P := hcov ▸ mem_iUnion.mpr ⟨i, halfOpenSimplex_subset_closedSimplex (s i) T hx⟩
  have hfx := (hmem_iff i T (subset_affineSpan ℝ P hxP)).mp hx
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a, 0 < f i a (AffineMap.lineMap x q (-(σ * t))) := by
    refine Filter.eventually_all.mpr fun a ↦ ?_
    simp_rw [ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply_ring']
    by_cases ha : a ∈ T
    · have hax : 0 < f i a x := by simpa [ha] using hfx a
      exact nhdsWithin_le_nhds (((show Continuous fun t : ℝ ↦
        -(σ * t) * (f i a q - f i a x) + f i a x by fun_prop).continuousAt
          (x := (0 : ℝ))).tendsto.eventually (Ioi_mem_nhds (by simpa using hax)))
    · have haq : 0 < -(σ * f i a q) := (hT a).mp ha
      have hax : 0 ≤ f i a x := by simpa [ha] using hfx a
      exact (Filter.Eventually.and self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))).mono fun t ⟨ht0, ht1⟩ ↦ by
          have h1 : 0 ≤ (1 + σ * t) * f i a x :=
            mul_nonneg (by rcases hσ with rfl | rfl <;> linarith) hax
          have h2 : 0 < t * (-(σ * f i a q)) := mul_pos ht0 haq
          linarith
  refine hev.mono fun t ht ↦ ?_
  rw [← halfOpenSimplex_univ_of_affineIndependent (hsind i),
    hmem_iff i Finset.univ (AffineMap.lineMap_mem (-(σ * t)) (subset_affineSpan ℝ P hxP)
      (subset_affineSpan ℝ P hqP))]
  intro a; simpa using ht a

private lemma halfOpen_ray_conv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {m d : ℕ} {s : Fin m → Fin (d + 1) → E}
    {f : Fin m → Fin (d + 1) → E →ᴬ[ℝ] ℝ} {q : E} (hqP : q ∈ P)
    (hmem_iff : ∀ i T {x : E}, x ∈ affineSpan ℝ P →
      (x ∈ halfOpenSimplex (s i) T ↔ ∀ a, if a ∈ T then 0 < f i a x else 0 ≤ f i a x))
    {σ : ℝ} {i : Fin m} {T : Finset (Fin (d + 1))}
    (hT : ∀ a, a ∈ T → -(σ * f i a q) < 0) {x : E} (hx : x ∈ affineSpan ℝ P)
    (hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      AffineMap.lineMap x q (-(σ * t)) ∈ convexHull ℝ (Set.range (s i))) :
    x ∈ halfOpenSimplex (s i) T := by
  have hclosed := (Set.finite_range (s i)).isCompact_convexHull ℝ |>.isClosed
  have hcont : Continuous (fun t : ℝ ↦ AffineMap.lineMap x q (-(σ * t))) :=
    AffineMap.lineMap_continuous.comp (continuous_neg.comp (continuous_const.mul continuous_id))
  have hxK : x ∈ convexHull ℝ (Set.range (s i)) := hclosed.mem_of_tendsto
    (by simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds) hev
  rw [← halfOpenSimplex_empty] at hxK; have hfx0 := (hmem_iff i ∅ hx).mp hxK
  rw [hmem_iff i T hx]; intro a
  by_cases ha : a ∈ T
  · simp only [ha, ↓reduceIte]; have haq : -(σ * f i a q) < 0 := hT a ha
    refine (by simpa using hfx0 a : 0 ≤ f i a x).lt_of_ne fun h0 ↦ ?_
    obtain ⟨t, htK, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
    rw [← halfOpenSimplex_empty] at htK
    have ht_ge := (hmem_iff i ∅ (AffineMap.lineMap_mem (-(σ * t)) hx
      (subset_affineSpan ℝ P hqP))).mp htK a
    simp only [Finset.notMem_empty, ↓reduceIte, ContinuousAffineMap.apply_lineMap,
      AffineMap.lineMap_apply_ring'] at ht_ge
    rw [← h0, sub_zero, add_zero, show -(σ * t) * f i a q = t * (-(σ * f i a q)) by ring]
      at ht_ge
    nlinarith [mem_Ioi.mp ht0]
  · simpa [ha] using hfx0 a

/-- **Half-open simplicial decomposition of a convex polytope**: for every nonempty convex polytope
`P` in a real normed space, letting `d = Module.finrank ℝ (vectorSpan ℝ P)`, there exist `m > 0`,
affinely independent `d`-simplices `s i` with vertices in `P.extremePoints ℝ`, and strict index
sets `strict i ≠ Finset.univ` (with unique `strict i₀ = ∅`) partitioning `P` via `strict i` and
`intrinsicInterior ℝ P` via `(strict i)ᶜ`. -/
theorem exists_halfOpenSimplex_decomp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsPolytope P) (hPne : P.Nonempty) :
    ∃ (m : ℕ) (s : Fin m → (Fin (Module.finrank ℝ (vectorSpan ℝ P) + 1) → E))
      (strict : Fin m → Finset (Fin (Module.finrank ℝ (vectorSpan ℝ P) + 1))),
      0 < m ∧ (∀ i, AffineIndependent ℝ (s i)) ∧ (∀ i, Set.range (s i) ⊆ P.extremePoints ℝ) ∧
      (∀ i, strict i ≠ Finset.univ) ∧ (∃! i₀, strict i₀ = ∅) ∧
      P = ⋃ i, halfOpenSimplex (s i) (strict i) ∧
      Set.Pairwise Set.univ (fun i j ↦ Disjoint (halfOpenSimplex (s i) (strict i))
        (halfOpenSimplex (s j) (strict j))) ∧
      intrinsicInterior ℝ P = ⋃ i, halfOpenSimplex (s i) (strict i)ᶜ ∧
      Set.Pairwise Set.univ (fun i j ↦ Disjoint (halfOpenSimplex (s i) (strict i)ᶜ)
        (halfOpenSimplex (s j) (strict j)ᶜ)) := by
  classical
  have hfinV : FiniteDimensional ℝ (vectorSpan ℝ P) := finiteDimensional_vectorSpan_of_isPolytope hP
  have _ : FiniteDimensional ℝ (affineSpan ℝ P).direction := direction_affineSpan ℝ P ▸ hfinV
  obtain ⟨m, s, hmpos, hsind, hsext, hcov, hdisj⟩ := exists_simplex_triangulation hP hPne
  choose f hf_comb hf_self _ using fun i ↦
    (hsind i).exists_continuousAffineMap_apply_affineCombination
  obtain ⟨-, -, -, -, -, q₀, hq₀int⟩ := polytope_vectorSpan_shift hP hPne
  obtain ⟨q, hqint, hqne⟩ := exists_mem_intrinsicInterior_avoiding_hyperplanes hP.convex
    ⟨q₀, hq₀int⟩ (Finset.univ : Finset (Fin m × Fin (Module.finrank ℝ (vectorSpan ℝ P) + 1)))
    (fun p ↦ f p.1 p.2) (fun p ↦ s p.1 p.2)
    (fun p ↦ (hsext p.1 (mem_range_self p.2)).1) (fun p ↦ hf_self p.1 p.2)
  have hqP : q ∈ P := intrinsicInterior_subset hqint
  have hq_ne' : ∀ i a, f i a q ≠ 0 := fun i a ↦ hqne (i, a) (Finset.mem_univ (i, a))
  let strict : Fin m → Finset (Fin (Module.finrank ℝ (vectorSpan ℝ P) + 1)) :=
    fun i ↦ Finset.univ.filter (fun a ↦ f i a q < 0)
  have hspan_s (i : Fin m) : affineSpan ℝ (Set.range (s i)) = affineSpan ℝ P :=
    (hsind i).affineSpan_eq_of_le_of_card_eq_finrank_add_one
      (affineSpan_mono ℝ ((hsext i).trans extremePoints_subset))
      (by rw [Fintype.card_fin, direction_affineSpan])
  have hf_sum_eq_one (i : Fin m) {x : E} (hx : x ∈ affineSpan ℝ P) : ∑ a, f i a x = 1 := by
    rw [← hspan_s i] at hx
    obtain ⟨w, hw1, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx
    simpa [hf_comb i w hw1] using hw1
  have hmem_iff (i : Fin m) (T : Finset (Fin (Module.finrank ℝ (vectorSpan ℝ P) + 1)))
      {x : E} (hx : x ∈ affineSpan ℝ P) :
      x ∈ halfOpenSimplex (s i) T ↔ ∀ a, if a ∈ T then 0 < f i a x else 0 ≤ f i a x := by
    rw [mem_halfOpenSimplex_iff]
    refine ⟨fun ⟨w, hw1, hwpos, hwx⟩ a ↦ by rw [← hwx, hf_comb i w hw1 a]; exact hwpos a,
      fun hcond ↦ ⟨fun a ↦ f i a x, hf_sum_eq_one i hx, hcond, ?_⟩⟩
    rw [← hspan_s i] at hx
    obtain ⟨w, hw1, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx
    congr 1; ext a; exact hf_comb i w hw1 a
  have hstrict_ne : ∀ i, strict i ≠ Finset.univ := fun i heq ↦ by
    have hlt : ∑ a, f i a q < 0 := Finset.sum_neg (fun a _ ↦
      (Finset.mem_filter.mp (heq.symm ▸ Finset.mem_univ a : a ∈ strict i)).2) Finset.univ_nonempty
    linarith [hf_sum_eq_one i (subset_affineSpan ℝ P hqP)]
  have huniq : ∃! i₀, strict i₀ = ∅ := by
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcov ▸ hqP); rw [← halfOpenSimplex_empty] at hi₀
    have hi₀_empty : strict i₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
      have hge : 0 ≤ f i₀ a q := by
        simpa using ((hmem_iff i₀ ∅ (subset_affineSpan ℝ P hqP)).mp hi₀) a
      linarith [(Finset.mem_filter.mp ha).2]
    have hmem_int (j : Fin m) (hj : strict j = ∅) :
        q ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range (s j))) := by
      rw [← halfOpenSimplex_univ_of_affineIndependent (hsind j),
        hmem_iff j Finset.univ (subset_affineSpan ℝ P hqP)]
      intro a; simp only [Finset.mem_univ, ↓reduceIte]
      have hnot : a ∉ strict j := by rw [hj]; exact Finset.notMem_empty a
      exact (not_lt.mp fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩)).lt_of_ne
        (hq_ne' j a).symm
    refine ⟨i₀, hi₀_empty, fun j hj ↦ ?_⟩; by_contra hij
    exact Set.disjoint_left.mp (hdisj (mem_univ j) (mem_univ i₀) hij)
      (hmem_int j hj) (hmem_int i₀ hi₀_empty)
  have hT_pos (i : Fin m) : ∀ a, a ∉ strict i ↔ 0 < -((-1 : ℝ) * f i a q) := fun a ↦ by
    simp only [neg_mul, one_mul, neg_neg, strict, Finset.mem_filter, Finset.mem_univ, true_and,
      not_lt]; exact ⟨fun h ↦ h.lt_of_ne (hq_ne' i a).symm, fun h ↦ h.le⟩
  have hT_neg (i : Fin m) : ∀ a, a ∉ (strict i)ᶜ ↔ 0 < -((1 : ℝ) * f i a q) := fun a ↦ by
    simp [strict]
  refine ⟨m, s, strict, hmpos, hsind, hsext, hstrict_ne, huniq, ?_, ?_, ?_, ?_⟩
  · refine Subset.antisymm (fun x hxP ↦ ?_) (iUnion_subset fun i ↦
      (halfOpenSimplex_subset_closedSimplex (s i) (strict i)).trans
        (convexHull_min (fun _ hz ↦ (hsext i hz).1) hP.convex))
    obtain ⟨i, hi⟩ := exists_simplex_mem_near_lineMap hmpos
      (fun i ↦ convexHull ℝ (Set.range (s i))) (fun _ ↦ convex_convexHull ℝ _) zero_lt_one
      fun t ⟨ht0, ht1⟩ ↦ mem_iUnion.mp (hcov ▸ (AffineMap.lineMap_apply_module x q t ▸
        hP.convex hxP hqP (sub_pos.mpr ht1).le ht0.le (sub_add_cancel 1 t)))
    exact mem_iUnion.mpr ⟨i, halfOpen_ray_conv (σ := -1) hqP hmem_iff
      (fun a ha ↦ by simpa [strict] using (Finset.mem_filter.mp ha).2)
      (subset_affineSpan ℝ P hxP) (hi.mono fun t ht ↦ by simpa using ht)⟩
  · intro i _ j _ hij; rw [Set.disjoint_left]; intro x hxi hxj
    obtain ⟨t, ht1, ht2⟩ := ((halfOpen_ray_mem hsind hqP hmem_iff hcov (Or.inr rfl) (hT_pos i)
      hxi).and (halfOpen_ray_mem hsind hqP hmem_iff hcov (Or.inr rfl) (hT_pos j) hxj)).exists
    exact Set.disjoint_left.mp (hdisj (mem_univ i) (mem_univ j) hij) ht1 ht2
  · refine Subset.antisymm (fun x hxint ↦ ?_) (iUnion_subset fun i x hxi ↦ ?_)
    · have hv : x - q ∈ (affineSpan ℝ P).direction := by
        rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hxint) hqP
      obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp
        (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hxint hv)
      have hline_eq (t : ℝ) : AffineMap.lineMap x (x + (x - q)) t = AffineMap.lineMap x q (-t) := by
        simp only [AffineMap.lineMap_apply_module]; module
      obtain ⟨i, hi⟩ := exists_simplex_mem_near_lineMap hmpos
        (fun i ↦ convexHull ℝ (Set.range (s i))) (fun _ ↦ convex_convexHull ℝ _) hδ₀pos
        fun t ⟨ht0, htδ⟩ ↦ by
          have hmemP : x + t • (x - q) ∈ P := hδ₀ (by simpa [Real.norm_of_nonneg ht0.le] using htδ)
          have hline_add : AffineMap.lineMap x (x + (x - q)) t = x + t • (x - q) := by
            simp only [AffineMap.lineMap_apply_module]; module
          rw [hline_add]; exact mem_iUnion.mp (hcov ▸ hmemP)
      refine mem_iUnion.mpr ⟨i, halfOpen_ray_conv (σ := 1) hqP hmem_iff (fun a ha ↦ ?_)
        (subset_affineSpan ℝ P (intrinsicInterior_subset hxint))
        (hi.mono fun t ht ↦ by simpa [hline_eq t] using ht)⟩
      have hge : 0 ≤ f i a q := not_lt.mp fun hlt ↦ Finset.mem_compl.mp ha
        (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩)
      simpa using hge.lt_of_ne (hq_ne' i a).symm
    · obtain ⟨t, htK, ht0⟩ :=
        ((halfOpen_ray_mem hsind hqP hmem_iff hcov (Or.inl rfl) (hT_neg i) hxi).and
          self_mem_nhdsWithin).exists
      have htpos : 0 < t := mem_Ioi.mp ht0
      have hyP : AffineMap.lineMap x q (-(1 * t)) ∈ P :=
        hcov ▸ mem_iUnion.mpr ⟨i, intrinsicInterior_subset htK⟩
      refine hP.convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
        hqint (subset_intrinsicClosure hyP) ⟨t / (1 + t), 1 / (1 + t), by positivity, by positivity,
          by field_simp; ring, ?_⟩
      simp only [AffineMap.lineMap_apply_module, one_mul, smul_add, smul_smul]
      rw [show 1 / (1 + t) * (1 - -t) = 1 by field_simp; ring, one_smul, add_comm x,
        ← add_assoc, ← add_smul, show t / (1 + t) + 1 / (1 + t) * -t = 0 by field_simp; ring,
        zero_smul, zero_add]
  · intro i _ j _ hij; rw [Set.disjoint_left]; intro x hxi hxj
    obtain ⟨t, ht1, ht2⟩ := ((halfOpen_ray_mem hsind hqP hmem_iff hcov (Or.inl rfl) (hT_neg i)
      hxi).and (halfOpen_ray_mem hsind hqP hmem_iff hcov (Or.inl rfl) (hT_neg j) hxj)).exists
    exact Set.disjoint_left.mp (hdisj (mem_univ i) (mem_univ j) hij) ht1 ht2

end HalfOpenDecomp

/-! ### 5. Concrete unit-square witnesses -/

section Witnesses

private lemma mem_unitSquare_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ({y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, y i ∈ Icc (0 : ℝ) 1} :
      Set (EuclideanSpace ℝ (Fin 2))) ↔ (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1) :=
  Fin.forall_fin_two

private lemma isPolytope_unitSquare :
    IsPolytope ({x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Icc (0 : ℝ) 1} :
      Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let v00 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let v10 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v01 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let v11 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  refine isPolytope_iff.mpr ⟨{v00, v10, v01, v11}, Subset.antisymm (convexHull_min ?_ ?_) ?_⟩
  · intro z hz; simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> rw [mem_unitSquare_iff] <;>
      exact ⟨⟨by norm_num [v00, v10, v01, v11], by norm_num [v00, v10, v01, v11]⟩,
        ⟨by norm_num [v00, v10, v01, v11], by norm_num [v00, v10, v01, v11]⟩⟩
  · intro x hx y hy a b ha hb hab; rw [mem_unitSquare_iff] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨⟨add_nonneg (mul_nonneg ha hx.1.1) (mul_nonneg hb hy.1.1), by nlinarith⟩,
      ⟨add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), by nlinarith⟩⟩
  · intro x hx; rw [mem_unitSquare_iff] at hx
    let S : Finset (EuclideanSpace ℝ (Fin 2)) := {v00, v10, v01, v11}
    have hconv := convex_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
    let x0 : ℝ := x 0; let x1 : ℝ := x 1
    have hbot : (1 - x0) • v00 + x0 • v10 ∈ convexHull ℝ (S : Set _) := hconv
      (subset_convexHull ℝ _ (by simp [S])) (subset_convexHull ℝ _ (by simp [S]))
      (by linarith [hx.1.2]) hx.1.1 (by ring)
    have htop : (1 - x0) • v01 + x0 • v11 ∈ convexHull ℝ (S : Set _) := hconv
      (subset_convexHull ℝ _ (by simp [S])) (subset_convexHull ℝ _ (by simp [S]))
      (by linarith [hx.1.2]) hx.1.1 (by ring)
    have hmix : (1 - x1) • ((1 - x0) • v00 + x0 • v10) +
        x1 • ((1 - x0) • v01 + x0 • v11) ∈ convexHull ℝ (S : Set _) :=
      hconv hbot htop (by linarith [hx.2.2]) hx.2.1 (by ring)
    have heq : (1 - x1) • ((1 - x0) • v00 + x0 • v10) +
        x1 • ((1 - x0) • v01 + x0 • v11) = x := by
      ext i; fin_cases i <;> simp [x0, x1, v00, v10, v01, v11] <;> ring
    exact heq ▸ hmix

private lemma corner_mem_extremePoints (a b : ℝ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) ∈
      ({x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Icc (0 : ℝ) 1} :
        Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ := by
  refine ⟨mem_unitSquare_iff.mpr ⟨⟨by rcases ha with rfl | rfl <;> norm_num,
      by rcases ha with rfl | rfl <;> norm_num⟩,
    ⟨by rcases hb with rfl | rfl <;> norm_num, by rcases hb with rfl | rfl <;> norm_num⟩⟩,
    fun x hx y hy ⟨u, v, hu, hv, huv, hmix⟩ ↦ ?_⟩
  rw [mem_unitSquare_iff] at hx hy
  have h0 : u * x 0 + v * y 0 = a := by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hmix
  have h1 : u * x 1 + v * y 1 = b := by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hmix
  have hx0 : x 0 = a := by rcases ha with rfl | rfl <;> nlinarith
  have hx1 : x 1 = b := by rcases hb with rfl | rfl <;> nlinarith
  ext i; fin_cases i <;> simp [hx0, hx1]

private lemma mem_halfOpen_sq0_iff {x : EuclideanSpace ℝ (Fin 2)} (T : Finset (Fin 3)) :
    x ∈ halfOpenSimplex ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1]] T ↔
      (if (0 : Fin 3) ∈ T then 0 < 1 - x 0 else 0 ≤ 1 - x 0) ∧
      (if (1 : Fin 3) ∈ T then 0 < x 0 - x 1 else 0 ≤ x 0 - x 1) ∧
      (if (2 : Fin 3) ∈ T then 0 < x 1 else 0 ≤ x 1) := by
  let s₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1]]
  rw [mem_halfOpenSimplex_iff]; constructor
  · rintro ⟨w, hw1, hp, rfl⟩
    have hx0 : Finset.univ.affineCombination ℝ s₀ w 0 = w 1 + w 2 := by
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw1, Fin.sum_univ_three]
      simp [s₀]
    have hx1 : Finset.univ.affineCombination ℝ s₀ w 1 = w 2 := by
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw1, Fin.sum_univ_three]
      simp [s₀]
    have hw0' : w 0 = 1 - (w 1 + w 2) := by rw [Fin.sum_univ_three] at hw1; linarith
    refine ⟨by rw [hx0, ← hw0']; exact hp 0, by rw [hx0, hx1, add_sub_cancel_right]; exact hp 1,
      by rw [hx1]; exact hp 2⟩
  · rintro ⟨h0, h1, h2⟩; let w : Fin 3 → ℝ := ![1 - x 0, x 0 - x 1, x 1]
    have hw1 : ∑ k, w k = 1 := by simp [w, Fin.sum_univ_three]
    refine ⟨w, hw1, fun k ↦ by fin_cases k <;> [exact h0; exact h1; exact h2], ?_⟩
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw1, Fin.sum_univ_three]
    ext j; fin_cases j <;> simp [w]

private lemma mem_halfOpen_sq1_iff {x : EuclideanSpace ℝ (Fin 2)} (T : Finset (Fin 3)) :
    x ∈ halfOpenSimplex ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]] T ↔
      (if (0 : Fin 3) ∈ T then 0 < 1 - x 1 else 0 ≤ 1 - x 1) ∧
      (if (1 : Fin 3) ∈ T then 0 < x 1 - x 0 else 0 ≤ x 1 - x 0) ∧
      (if (2 : Fin 3) ∈ T then 0 < x 0 else 0 ≤ x 0) := by
  let s₁ : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]]
  rw [mem_halfOpenSimplex_iff]; constructor
  · rintro ⟨w, hw1, hp, rfl⟩
    have hx0 : Finset.univ.affineCombination ℝ s₁ w 0 = w 2 := by
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw1, Fin.sum_univ_three]
      simp [s₁]
    have hx1 : Finset.univ.affineCombination ℝ s₁ w 1 = w 1 + w 2 := by
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw1, Fin.sum_univ_three]
      simp [s₁]
    have hw0' : w 0 = 1 - (w 1 + w 2) := by rw [Fin.sum_univ_three] at hw1; linarith
    refine ⟨by rw [hx1, ← hw0']; exact hp 0, by rw [hx1, hx0, add_sub_cancel_right]; exact hp 1,
      by rw [hx0]; exact hp 2⟩
  · rintro ⟨h0, h1, h2⟩; let w : Fin 3 → ℝ := ![1 - x 1, x 1 - x 0, x 0]
    have hw1 : ∑ k, w k = 1 := by simp [w, Fin.sum_univ_three]
    refine ⟨w, hw1, fun k ↦ by fin_cases k <;> [exact h0; exact h1; exact h2], ?_⟩
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw1, Fin.sum_univ_three]
    ext j; fin_cases j <;> simp [w]

private lemma interior_unitSquare :
    interior ({x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Icc (0 : ℝ) 1} :
        Set (EuclideanSpace ℝ (Fin 2))) =
      {x | (0 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1)} := by
  let P : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x i ∈ Icc (0 : ℝ) 1}
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph
  have hpre : P = e ⁻¹' (Set.pi Set.univ fun _ : Fin 2 ↦ Icc (0 : ℝ) 1) := by
    ext x; simp only [P, mem_ofPred_eq, mem_preimage, Set.mem_pi, e,
      ContinuousLinearEquiv.coe_toHomeomorph]
    exact ⟨fun h i _ ↦ h i, fun h i ↦ h i (mem_univ i)⟩
  change interior P = _; rw [hpre, ← e.preimage_interior, interior_pi_set Set.finite_univ]
  ext x; simp [e, interior_Icc, Fin.forall_fin_two]

/-- Positive concrete witness on `[0, 1]^2 ⊆ EuclideanSpace ℝ (Fin 2)`: explicit two-triangle
half-open simplicial decomposition and triangulation with `strict = ![∅, {1}]`. -/
theorem unitSquare_halfOpenSimplex_decomp_witness :
    let P : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x i ∈ Icc (0 : ℝ) 1}
    ∃ (s : Fin 2 → (Fin 3 → EuclideanSpace ℝ (Fin 2))) (strict : Fin 2 → Finset (Fin 3)),
      IsPolytope P ∧ P.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ P) = 2 ∧
      (∀ i, AffineIndependent ℝ (s i)) ∧ (∀ i, Set.range (s i) ⊆ P.extremePoints ℝ) ∧
      (∀ i, strict i ≠ Finset.univ) ∧ (∃! i₀, strict i₀ = ∅) ∧
      P = ⋃ i, halfOpenSimplex (s i) (strict i) ∧
      Set.Pairwise Set.univ (fun i j ↦ Disjoint (halfOpenSimplex (s i) (strict i))
        (halfOpenSimplex (s j) (strict j))) ∧
      intrinsicInterior ℝ P = ⋃ i, halfOpenSimplex (s i) (strict i)ᶜ ∧
      Set.Pairwise Set.univ (fun i j ↦ Disjoint (halfOpenSimplex (s i) (strict i)ᶜ)
        (halfOpenSimplex (s j) (strict j)ᶜ)) := by
  classical
  let P : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x i ∈ Icc (0 : ℝ) 1}
  let s : Fin 2 → (Fin 3 → EuclideanSpace ℝ (Fin 2)) :=
    ![![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1]],
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]]]
  let strict : Fin 2 → Finset (Fin 3) := ![∅, {1}]
  have hhalf : (WithLp.toLp 2 ![1 / 2, 1 / 2] : EuclideanSpace ℝ (Fin 2)) ∈ interior P := by
    dsimp [P]; rw [interior_unitSquare]; norm_num
  have hdim : Module.finrank ℝ (vectorSpan ℝ P) = 2 := by
    rw [finrank_vectorSpan_eq_of_nonempty_interior ⟨_, hhalf⟩, finrank_euclideanSpace_fin]
  have hind (i : Fin 2) : AffineIndependent ℝ (s i) := by
    rw [affineIndependent_iff_linearIndependent_sub_zero, Fintype.linearIndependent_iff]
    intro g hg k
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hg
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hg
    fin_cases i <;> dsimp [s] at h0 h1 <;>
      simp only [Fin.sum_univ_two, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 <;>
      norm_num at h0 h1 <;> fin_cases k <;> dsimp <;> linarith
  have hext (i : Fin 2) : Set.range (s i) ⊆ P.extremePoints ℝ := by
    rintro _ ⟨k, rfl⟩; fin_cases i <;> fin_cases k <;>
      exact corner_mem_extremePoints _ _ (by simp) (by simp)
  have hint_P : intrinsicInterior ℝ P =
      {x : EuclideanSpace ℝ (Fin 2) | (0 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1)} := by
    have hspanP : affineSpan ℝ P = ⊤ := top_unique
      ((isOpen_interior.affineSpan_eq_top ⟨_, hhalf⟩).symm.le.trans
        (affineSpan_mono ℝ interior_subset))
    rw [← interior_eq_intrinsicInterior_of_affineSpan_eq_top hspanP]; exact interior_unitSquare
  refine ⟨s, strict, isPolytope_unitSquare, ⟨_, interior_subset hhalf⟩, hdim, hind, hext, ?_,
    ⟨0, rfl, fun i hi ↦ ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i heq; fin_cases i
    · have : (0 : Fin 3) ∈ strict 0 := heq.symm ▸ Finset.mem_univ 0; simp [strict] at this
    · have : (0 : Fin 3) ∈ strict 1 := heq.symm ▸ Finset.mem_univ 0; simp [strict] at this
  · fin_cases i
    · rfl
    · have : (1 : Fin 3) ∈ (∅ : Finset (Fin 3)) := hi ▸ Finset.mem_singleton_self 1; simp at this
  · ext x; simp only [mem_iUnion, Fin.exists_fin_two, s, strict, Matrix.cons_val_zero,
      Matrix.cons_val_one, mem_halfOpen_sq0_iff, mem_halfOpen_sq1_iff, mem_unitSquare_iff,
      Finset.notMem_empty, ↓reduceIte, Finset.mem_singleton, Fin.reduceEq]
    refine ⟨fun hx ↦ (le_or_gt (x 1) (x 0)).elim (fun h ↦ Or.inl ⟨by linarith, by linarith, hx.2.1⟩)
        (fun h ↦ Or.inr ⟨by linarith, by linarith, hx.1.1⟩), ?_⟩
    rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩) <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro i _ j _ hij; rw [Set.disjoint_left]; intro x hxi hxj
    fin_cases i <;> fin_cases j <;> dsimp [s, strict] at hxi hxj
    · exact hij rfl
    · rw [mem_halfOpen_sq0_iff] at hxi; rw [mem_halfOpen_sq1_iff] at hxj; simp at hxi hxj; linarith
    · rw [mem_halfOpen_sq1_iff] at hxi; rw [mem_halfOpen_sq0_iff] at hxj; simp at hxi hxj; linarith
    · exact hij rfl
  · rw [hint_P]; ext x; simp only [mem_ofPred_eq, mem_iUnion, Fin.exists_fin_two, s, strict,
      Matrix.cons_val_zero, Matrix.cons_val_one, mem_halfOpen_sq0_iff, mem_halfOpen_sq1_iff,
      Finset.compl_empty, Finset.mem_univ, ↓reduceIte, Finset.mem_compl, Finset.mem_singleton,
      Fin.reduceEq, not_false_eq_true, not_true_eq_false]
    refine ⟨fun hx ↦ (lt_or_ge (x 1) (x 0)).elim (fun h ↦ Or.inl ⟨by linarith, by linarith, hx.2.1⟩)
        (fun h ↦ Or.inr ⟨by linarith, by linarith, hx.1.1⟩), ?_⟩
    rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩) <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro i _ j _ hij; rw [Set.disjoint_left]; intro x hxi hxj
    fin_cases i <;> fin_cases j <;> dsimp [s, strict] at hxi hxj
    · exact hij rfl
    · rw [mem_halfOpen_sq0_iff] at hxi; rw [mem_halfOpen_sq1_iff] at hxj; simp at hxi hxj; linarith
    · rw [mem_halfOpen_sq1_iff] at hxi; rw [mem_halfOpen_sq0_iff] at hxj; simp at hxi hxj; linarith
    · exact hij rfl

/-- Non-tautological exclusion on `[0, 1]^2`: no single 2-simplex can cover the unit square. -/
theorem unitSquare_not_covered_by_one_simplex (s : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    convexHull ℝ (Set.range s) ≠
      ({x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Icc (0 : ℝ) 1} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  intro heq
  let C : Finset (EuclideanSpace ℝ (Fin 2)) :=
    {WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]}
  have hsub : (C : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Set.range s := fun v hv ↦ by
    have hv_ext : v ∈ ({x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Icc (0 : ℝ) 1} :
        Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ := by
      simp only [C, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl <;>
        exact corner_mem_extremePoints _ _ (by simp) (by simp)
    rw [← heq] at hv_ext; exact extremePoints_convexHull_subset hv_ext
  have hcardC : C.card = 4 := by
    refine Finset.card_eq_four.mpr ⟨_, _, _, _, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    all_goals
      intro h; have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
      first | (norm_num at h0; done) | norm_num at h1
  have hncard := Set.ncard_le_ncard hsub (Set.finite_range s)
  have hle3 : (Set.range s).ncard ≤ 3 := by
    have := Set.ncard_le_ncard (Set.range_subset_iff.mpr fun i ↦ Finset.mem_coe.mpr
      (Finset.mem_image_of_mem s (Finset.mem_univ i))) (Finset.univ.image s).finite_toSet
    rw [Set.ncard_coe_finset] at this; exact this.trans (Finset.card_image_le.trans (by simp))
  rw [Set.ncard_coe_finset, hcardC] at hncard; omega

/-- Non-tautological exclusion on `[0, 1]^2`: using two closed simplices violates disjointness
along the diagonal, while making the second simplex overly strict `{0, 1}` misses `(1/2, 1)`. -/
theorem unitSquare_invalid_strict_witnesses :
    let P : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x i ∈ Icc (0 : ℝ) 1}
    let s₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1]]
    let s₁ : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]]
    ¬ Disjoint (halfOpenSimplex s₀ ∅) (halfOpenSimplex s₁ ∅) ∧
      P ≠ halfOpenSimplex s₀ ∅ ∪ halfOpenSimplex s₁ {0, 1} := by
  intro P s₀ s₁; refine ⟨?_, ?_⟩
  · rw [Set.not_disjoint_iff]; refine ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], ?_, ?_⟩
    · rw [mem_halfOpen_sq0_iff]; norm_num
    · rw [mem_halfOpen_sq1_iff]; norm_num
  · intro heq; have hmem : WithLp.toLp 2 ![1 / 2, 1] ∈ P :=
      mem_unitSquare_iff.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    rw [heq] at hmem; rcases hmem with h0 | h1
    · rw [mem_halfOpen_sq0_iff] at h0; norm_num at h0
    · rw [mem_halfOpen_sq1_iff] at h1; norm_num at h1

end Witnesses

end Convex
