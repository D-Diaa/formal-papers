module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SimplexTriangulation.General
public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Intrinsic Characterization of Simplex Triangulations and 2D Bridges

Any finite geometric simplicial complex $K$ in $\mathbb{R}^{d + 1}$ with `K.space = stdSimplex d`
is a weak $d$-pseudomanifold and recursively boundary triangulated on every coordinate facet
`{x_c = 0}`, hence defines a `Geometry.SimplexTriangulation d` (`SimplexTriangulation.ofSpaceEq`).
In dimension $2$, this yields `Geometry.simplexTriangulation2DEquiv` and mutually inverse
simplicial maps `coordDrop 1 c` / `coordLift 1 c` between `Geometry.edgeSubcomplex` and
`Geometry.facetBoundaryComplex`.

## Main declarations

- `Geometry.SimplexTriangulation.exists_mem_stdSimplex_dist_lt_ne_zero`: hyperplane avoidance.
- `Geometry.SimplexTriangulation.isWeakPseudomanifold_of_space_eq_stdSimplex`,
  `Geometry.SimplexTriangulation.isBoundaryTriangulated_of_space_eq_stdSimplex`,
  `Geometry.SimplexTriangulation.ofSpaceEq`,
  `Geometry.SimplexTriangulation.exists_toSimplexTriangulation_iff`: structure of $\Delta^d$.
- `Geometry.SimplexTriangulation2D.toSimplexTriangulation`,
  `Geometry.SimplexTriangulation.toSimplexTriangulation2D`, `Geometry.simplexTriangulation2DEquiv`,
  `Geometry.SimplexTriangulation2D.elementaryTriangles_eq_elementarySimplices`,
  `Geometry.SimplexTriangulation2D.isSpernerLabelling_toSimplexTriangulation_iff`,
  `Geometry.edgeSubcomplexToFacetBoundary`, `Geometry.facetBoundaryToEdgeSubcomplex`: 2D bridges.
-/

public section

namespace Geometry

namespace SimplexTriangulation

section ProperHyperplaneAvoidance

/-- **Proper-hyperplane avoidance on $\Delta^d$**: given `b ∈ stdSimplex d`, `r > 0`, and finitely
many affine functionals `φ i` not vanishing on all `simplexVertex d k`, find `x ∈ stdSimplex d`
with `dist x b < r` and `∀ i, φ i x ≠ 0`. -/
theorem exists_mem_stdSimplex_dist_lt_ne_zero {d : ℕ} {ι : Type*} [Finite ι]
    {b : Fin (d + 1) → ℝ} (hb : b ∈ stdSimplex d) {r : ℝ} (hr : 0 < r)
    (φ : ι → (Fin (d + 1) → ℝ) →ᵃ[ℝ] ℝ)
    (hproper : ∀ i : ι, ∃ k : Fin (d + 1), φ i (simplexVertex d k) ≠ 0) :
    ∃ x ∈ stdSimplex d, dist x b < r ∧ ∀ i : ι, φ i x ≠ 0 := by
  classical
  let _ := Fintype.ofFinite ι
  let γ : ℝ → (Fin (d + 1) → ℝ) := fun t ↦
    (1 - ∑ k : Fin (d + 1), t ^ (k.1 + 1)) • b +
      ∑ k : Fin (d + 1), t ^ (k.1 + 1) • simplexVertex d k
  have hγ_mem : ∀ {t : ℝ}, 0 ≤ t → t < 1 / 2 → γ t ∈ stdSimplex d := fun {t} ht0 ht12 ↦ by
    have hsum_lt_one : ∑ k : Fin (d + 1), t ^ (k.1 + 1) < 1 := by
      have hgeo : ∑ k : Fin (d + 1), (1 / 2 : ℝ) ^ (k.1 + 1) = 1 - (1 / 2 : ℝ) ^ (d + 1) := by
        simp_rw [pow_succ', ← Finset.mul_sum, Fin.sum_univ_eq_sum_range,
          geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]; ring
      have hstrict : ∑ k : Fin (d + 1), t ^ (k.1 + 1) <
          ∑ k : Fin (d + 1), (1 / 2 : ℝ) ^ (k.1 + 1) :=
        Finset.sum_lt_sum (fun k _ ↦ pow_le_pow_left₀ ht0 ht12.le (k.1 + 1))
          ⟨0, Finset.mem_univ 0, by simp [show t < 2⁻¹ by linarith]⟩
      linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (d + 1) by positivity]
    rw [mem_stdSimplex_iff]; refine ⟨fun c ↦ ?_, ?_⟩
    · simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hsum_lt_one.le) ((mem_stdSimplex_iff.mp hb).1 c))
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg ht0 _)
          ((mem_stdSimplex_iff.mp (simplexVertex_mem_stdSimplex d k)).1 c))
    · simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        Finset.sum_add_distrib]
      rw [← Finset.mul_sum, (mem_stdSimplex_iff.mp hb).2, mul_one, Finset.sum_comm]
      simp only [← Finset.mul_sum,
        fun k ↦ (mem_stdSimplex_iff.mp (simplexVertex_mem_stdSimplex d k)).2, mul_one]
      ring
  let P : ι → Polynomial ℝ := fun i ↦ Polynomial.C (φ i b) +
    ∑ k : Fin (d + 1), Polynomial.C (φ i (simplexVertex d k) - φ i b) * Polynomial.X ^ (k.1 + 1)
  have hP_eval : ∀ (i : ι) (t : ℝ), (P i).eval t = φ i (γ t) := fun i t ↦ by
    have hγ_aff : γ t = (∑ k : Fin (d + 1), t ^ (k.1 + 1) • (simplexVertex d k -ᵥ b)) +ᵥ b := by
      simp only [γ, vadd_eq_add, vsub_eq_sub, smul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_smul, sub_smul, one_smul]; abel
    rw [hγ_aff, AffineMap.map_vadd, vadd_eq_add, add_comm, map_sum (φ i).linear]
    simp only [P, Polynomial.eval_add, Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, AffineMap.linear_apply_vsub, vsub_eq_sub, mul_comm]; simp
  have hP_ne : ∀ i : ι, P i ≠ 0 := fun i h0 ↦ by
    have hφb : φ i b = 0 := by simpa [hP_eval i 0, γ] using congrArg (Polynomial.eval 0) h0
    obtain ⟨k, hk⟩ := hproper i
    have hck : (Polynomial.lcoeff ℝ (k.1 + 1)) (P i) = 0 := by rw [h0, map_zero]
    simp only [P, map_add, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_of_ne_zero
      (Nat.succ_ne_zero k.1), zero_add, Polynomial.coeff_C_mul_X_pow] at hck
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (Fin.ext (by omega)) hjk) (fun hk' ↦ absurd (Finset.mem_univ k) hk')] at hck
    simp only [↓reduceIte, hφb, sub_zero] at hck; exact hk hck
  let roots : Finset ℝ := Finset.univ.biUnion fun i ↦ (P i).roots.toFinset.filter (0 < ·)
  obtain ⟨t₀, ht₀_pos, ht₀_le⟩ : ∃ t₀ > 0, ∀ r ∈ roots, t₀ ≤ r := by
    by_cases h : roots.Nonempty
    · obtain ⟨_, -, hmem⟩ := Finset.mem_biUnion.mp (roots.min'_mem h)
      exact ⟨roots.min' h, (Finset.mem_filter.mp hmem).2, fun r hr ↦ roots.min'_le r hr⟩
    · exact ⟨1, one_pos, fun r hr ↦ absurd ⟨r, hr⟩ h⟩
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuous_iff.mp (by fun_prop : Continuous γ) 0 r hr
  let t : ℝ := min (1 / 4) (min (t₀ / 2) (δ / 2))
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (half_pos ht₀_pos) (half_pos hδ_pos))
  refine ⟨γ t, hγ_mem ht_pos.le ((min_le_left _ _).trans_lt (by norm_num)), ?_, fun i heq ↦ ?_⟩
  · rw [← show γ 0 = b by simp [γ]]; refine hδ_ball t ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_pos))
  · have hmem : t ∈ roots := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hP_ne i)).mpr
        (by simpa [hP_eval i t] using heq)), ht_pos⟩⟩
    linarith [ht₀_le t hmem, half_lt_self ht₀_pos,
      show t ≤ t₀ / 2 from (min_le_right _ _).trans (min_le_left _ _)]

end ProperHyperplaneAvoidance

section IntrinsicStructure

private noncomputable def sumLin (d : ℕ) : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ c : Fin (d + 1), LinearMap.proj c

private lemma sumLin_apply (d : ℕ) (x : Fin (d + 1) → ℝ) : sumLin d x = ∑ c, x c := by
  simp [sumLin]

private lemma sumLin_mem_stdSimplex {d : ℕ} {x : Fin (d + 1) → ℝ} (hx : x ∈ stdSimplex d) :
    sumLin d x = 1 := by rw [sumLin_apply]; exact (mem_stdSimplex_iff.mp hx).2

private lemma linearIndependent_of_affineIndependent_sum_eq_one {d : ℕ}
    {σ : Finset (Fin (d + 1) → ℝ)} (hind : AffineIndependent ℝ ((↑) : σ → (Fin (d + 1) → ℝ)))
    (hsum : ∀ v ∈ σ, sumLin d v = 1) : LinearIndependent ℝ ((↑) : σ → (Fin (d + 1) → ℝ)) := by
  refine linearIndependent_iff'.mpr fun t c hc i hi ↦ ?_
  have hsum_c : ∑ j ∈ t, c j = 0 := by
    have h0 := congrArg (sumLin d) hc
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h0
    simpa [fun j : σ ↦ hsum j.1 j.2] using h0
  exact (affineIndependent_iff.mp hind) t c hsum_c hc i hi

private lemma card_le_of_affineIndependent_sum_eq_one {d : ℕ} {σ : Finset (Fin (d + 1) → ℝ)}
    (hind : AffineIndependent ℝ ((↑) : σ → (Fin (d + 1) → ℝ)))
    (hsum : ∀ v ∈ σ, sumLin d v = 1) : σ.card ≤ d + 1 := by
  have hle := (linearIndependent_of_affineIndependent_sum_eq_one hind hsum).fintype_card_le_finrank
  rwa [Fintype.card_coe, Module.finrank_fin_fun] at hle

private lemma exists_ne_zero_linearMap_of_card_le {d : ℕ} {σ : Finset (Fin (d + 1) → ℝ)}
    (hcard : σ.card ≤ d) : ∃ f : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∀ v ∈ σ, f v = 0 := by
  classical
  let V : Submodule ℝ (Fin (d + 1) → ℝ) := Submodule.span ℝ (σ : Set (Fin (d + 1) → ℝ))
  have hlt : Module.finrank ℝ V < Module.finrank ℝ (Fin (d + 1) → ℝ) := by
    have h1 : Module.finrank ℝ V ≤ σ.card := by
      simpa [V] using finrank_span_le_card (R := ℝ) (σ : Set (Fin (d + 1) → ℝ))
    rw [Module.finrank_fin_fun]; omega
  have hne_top : V ≠ ⊤ := fun h ↦ by rw [h, finrank_top] at hlt; exact lt_irrefl _ hlt
  have : Nontrivial ((Fin (d + 1) → ℝ) ⧸ V) := Submodule.Quotient.nontrivial_iff.mpr hne_top
  let b := Module.Basis.ofVectorSpace ℝ ((Fin (d + 1) → ℝ) ⧸ V)
  obtain ⟨i⟩ : Nonempty (Module.Basis.ofVectorSpaceIndex ℝ ((Fin (d + 1) → ℝ) ⧸ V)) := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have : Subsingleton ((Fin (d + 1) → ℝ) ⧸ V) :=
      ⟨fun x y ↦ by rw [← b.sum_repr x, ← b.sum_repr y]; simp⟩
    exact false_of_nontrivial_of_subsingleton ((Fin (d + 1) → ℝ) ⧸ V)
  refine ⟨(b.coord i).comp V.mkQ, fun hf0 ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨x, hx⟩ := V.mkQ_surjective (b i)
    have h1 := congrArg (fun g : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ ↦ g x) hf0
    simp only [LinearMap.comp_apply, hx, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, LinearMap.zero_apply] at h1; norm_num at h1
  · simp [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero V).mpr (Submodule.subset_span hv)]

private lemma exists_simplexVertex_ne_zero_of_ne_zero {d : ℕ}
    {f : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    ∃ k : Fin (d + 1), f (simplexVertex d k) ≠ 0 := by
  by_contra h; push Not at h; refine hf (LinearMap.ext fun x ↦ ?_)
  have hx : x = ∑ k : Fin (d + 1), x k • simplexVertex d k := by
    ext j; simp [Finset.sum_apply, simplexVertex_apply]
  rw [hx, map_sum]; simp [h]

private lemma affineMap_eq_zero_of_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E →ᵃ[ℝ] ℝ) {s : Set E} (hs : ∀ v ∈ s, φ v = 0) {x : E} (hx : x ∈ convexHull ℝ s) :
    φ x = 0 :=
  Set.mem_singleton_iff.mp (convexHull_min (fun v hv ↦ Set.mem_preimage.mpr (hs v hv))
    ((convex_singleton (0 : ℝ)).affine_preimage φ) hx)

private lemma linearMap_eq_zero_of_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ₗ[ℝ] ℝ) {s : Set E} (hs : ∀ v ∈ s, f v = 0) {x : E} (hx : x ∈ convexHull ℝ s) :
    f x = 0 := affineMap_eq_zero_of_mem_convexHull f.toAffineMap hs hx

private lemma linearMap_ne_zero_and_span_eq_top {d : ℕ} {ρ : Finset (Fin (d + 1) → ℝ)}
    (hcard : ρ.card = d) {w : Fin (d + 1) → ℝ} (hw_not : w ∉ ρ)
    (hind : AffineIndependent ℝ ((↑) : ↥(insert w ρ) → (Fin (d + 1) → ℝ)))
    (hsum : ∀ v ∈ insert w ρ, sumLin d v = 1)
    {f : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ} (hf : f ≠ 0) (hfρ : ∀ v ∈ ρ, f v = 0) :
    f w ≠ 0 ∧
      Submodule.span ℝ ((insert w ρ : Finset (Fin (d + 1) → ℝ)) : Set (Fin (d + 1) → ℝ)) = ⊤ := by
  classical
  have hspan_top :
      Submodule.span ℝ ((insert w ρ : Finset (Fin (d + 1) → ℝ)) : Set (Fin (d + 1) → ℝ)) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have hli := linearIndependent_of_affineIndependent_sum_eq_one hind hsum
    have hrange : Set.range ((↑) : ↥(insert w ρ) → (Fin (d + 1) → ℝ)) =
        ((insert w ρ : Finset (Fin (d + 1) → ℝ)) : Set (Fin (d + 1) → ℝ)) :=
      Subtype.range_coe_subtype
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe, Finset.card_insert_of_notMem hw_not,
      hcard, Module.finrank_fin_fun]
  refine ⟨fun hfw ↦ hf (LinearMap.ext fun x ↦ ?_), hspan_top⟩
  refine Submodule.span_induction (fun v hv ↦ ?_) (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂])
    (fun r _ _ h ↦ by simp [h]) (by rw [hspan_top]; trivial : x ∈ _)
  exact (Finset.mem_insert.mp (Finset.mem_coe.mp hv)).elim (fun h ↦ h ▸ hfw) (hfρ v)

private noncomputable def barycenter {d : ℕ} (τ : Finset (Fin (d + 1) → ℝ)) :
    Fin (d + 1) → ℝ := (τ.card : ℝ)⁻¹ • ∑ v ∈ τ, v

private lemma barycenter_mem_convexHull {d : ℕ} {τ : Finset (Fin (d + 1) → ℝ)}
    (hτ : τ.Nonempty) : barycenter τ ∈ convexHull ℝ (τ : Set (Fin (d + 1) → ℝ)) := by
  have hcard : (0 : ℝ) < τ.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hτ)
  have hsum : ∑ _ ∈ τ, (τ.card : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
  rw [barycenter, Finset.smul_sum]
  exact (convex_convexHull ℝ (τ : Set (Fin (d + 1) → ℝ))).sum_mem
    (fun _ _ ↦ inv_nonneg.mpr hcard.le) hsum
    fun v hv ↦ subset_convexHull ℝ (τ : Set (Fin (d + 1) → ℝ)) (Finset.mem_coe.mpr hv)

private lemma mem_convexHull_finset_iff_exists_weights {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Finset E} {x : E} : x ∈ convexHull ℝ (s : Set E) ↔
      ∃ w : E → ℝ, (∀ v ∈ s, 0 ≤ w v) ∧ ∑ v ∈ s, w v = 1 ∧ ∑ v ∈ s, w v • v = x := by
  rw [Finset.convexHull_eq]; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨w, h0, h1, h⟩ ↦ ⟨w, fun v hv ↦ h0 v (Finset.mem_coe.mpr hv), h1,
      by simpa [Finset.centerMass_eq_of_sum_1 _ _ h1] using h⟩,
    fun ⟨w, h0, h1, h⟩ ↦ ⟨w, fun v hv ↦ h0 v (Finset.mem_coe.mp hv), h1,
      by simpa [Finset.centerMass_eq_of_sum_1 _ _ h1] using h⟩⟩

private lemma barycenter_mem_convexHull_iff {d : ℕ}
    {K : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ)}
    {τ σ : Finset (Fin (d + 1) → ℝ)} (hτ : τ ∈ K.faces) (hσ : σ ∈ K.faces) :
    barycenter τ ∈ convexHull ℝ (σ : Set (Fin (d + 1) → ℝ)) ↔ τ ⊆ σ := by
  classical
  refine ⟨fun hb ↦ ?_, fun hsub ↦ convexHull_mono (Finset.coe_subset.mpr hsub)
    (barycenter_mem_convexHull (K.nonempty_of_mem_faces hτ))⟩
  have hτne := K.nonempty_of_mem_faces hτ
  have hinter : barycenter τ ∈ convexHull ℝ ((τ ∩ σ : Finset _) : Set (Fin (d + 1) → ℝ)) :=
    Finset.coe_inter τ σ ▸ K.inter_subset_convexHull hτ hσ ⟨barycenter_mem_convexHull hτne, hb⟩
  obtain ⟨w', -, hw'_sum, hw'_eq⟩ := mem_convexHull_finset_iff_exists_weights.mp hinter
  let w₁ : ↥τ → ℝ := fun _ ↦ (τ.card : ℝ)⁻¹
  let w₂ : ↥τ → ℝ := fun v ↦ if v.1 ∈ τ ∩ σ then w' v.1 else 0
  have hcard_pos : (0 : ℝ) < τ.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hτne)
  have hw1_sum : ∑ v : ↥τ, w₁ v = 1 := by
    simp [w₁, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hw1_vec : ∑ v : ↥τ, w₁ v • (v : Fin (d + 1) → ℝ) = barycenter τ := by
    simp only [w₁, barycenter, ← Finset.smul_sum]; congr 1; exact Finset.sum_coe_sort τ id
  have hw2_sum : ∑ v : ↥τ, w₂ v = 1 := by
    rw [Finset.sum_coe_sort τ (fun v ↦ if v ∈ τ ∩ σ then w' v else 0), ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, ← Finset.inter_assoc, Finset.inter_self, hw'_sum]
  have hw2_vec : ∑ v : ↥τ, w₂ v • (v : Fin (d + 1) → ℝ) = barycenter τ := by
    rw [Finset.sum_coe_sort τ (fun v ↦ (if v ∈ τ ∩ σ then w' v else 0) • v)]
    simp only [ite_smul, zero_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      ← Finset.inter_assoc, Finset.inter_self, hw'_eq]
  have heq := (K.indep hτ).eq_of_sum_eq_sum (s := Finset.univ)
    (hw1_sum.trans hw2_sum.symm) (hw1_vec.trans hw2_vec.symm)
  intro v hv; by_contra hvσ
  simpa [w₁, w₂, hv, hvσ, hcard_pos.ne'] using heq ⟨v, hv⟩ (Finset.mem_univ _)

private lemma exists_radius_barycenter_isolation {d : ℕ}
    {K : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ)} (hfin : K.faces.Finite)
    {τ : Finset (Fin (d + 1) → ℝ)} (hτ : τ ∈ K.faces) :
    ∃ r > 0, ∀ σ ∈ K.faces,
      (∃ x ∈ convexHull ℝ (σ : Set (Fin (d + 1) → ℝ)), dist x (barycenter τ) < r) → τ ⊆ σ := by
  classical
  let S := hfin.toFinset.filter fun σ ↦ ¬ τ ⊆ σ
  have hS : ∀ σ : S, ∃ r > 0,
      ∀ x ∈ convexHull ℝ (σ.1 : Set (Fin (d + 1) → ℝ)), r ≤ dist x (barycenter τ) :=
    fun ⟨σ, hσ⟩ ↦ by
      have hnot : barycenter τ ∉ convexHull ℝ (σ : Set (Fin (d + 1) → ℝ)) := fun h ↦
        (Finset.mem_filter.mp hσ).2 ((barycenter_mem_convexHull_iff hτ
          (hfin.mem_toFinset.mp (Finset.mem_filter.mp hσ).1)).mp h)
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
        (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Finset.finite_toSet σ)).isClosed.isOpen_compl
        (barycenter τ) hnot
      exact ⟨r, hr, fun x hx ↦ not_lt.mp fun hlt ↦
        hball (Metric.mem_ball.mpr (dist_comm (barycenter τ) x ▸ hlt)) hx⟩
  choose ρ hρ_pos hρ_le using hS
  by_cases hSne : S.Nonempty
  · let R := Finset.univ.image ρ
    have hRne : R.Nonempty := ⟨ρ ⟨hSne.choose, hSne.choose_spec⟩, by simp [R]⟩
    obtain ⟨s₀, -, hs₀⟩ := Finset.mem_image.mp (R.min'_mem hRne)
    refine ⟨R.min' hRne, hs₀ ▸ hρ_pos s₀, fun σ hσ ⟨x, hx, hdist⟩ ↦ ?_⟩; by_contra hnot
    let s : S := ⟨σ, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hσ, hnot⟩⟩
    linarith [hρ_le s x hx, R.min'_le _ (Finset.mem_image_of_mem ρ (Finset.mem_univ s))]
  · exact ⟨1, one_pos, fun σ hσ _ ↦ by
      by_contra hnot; exact hSne ⟨σ, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hσ, hnot⟩⟩⟩

private lemma isPure_of_space_eq_stdSimplex {d : ℕ}
    {K : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ)}
    (hfin : K.faces.Finite) (hspace : K.space = stdSimplex d) :
    K.toPreAbstractSimplicialComplex.IsPure d := by
  classical
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun τ hτ ↦ ?_
  have hb_mem : barycenter τ ∈ stdSimplex d := hspace ▸
    K.convexHull_subset_space hτ (barycenter_mem_convexHull (K.nonempty_of_mem_faces hτ))
  obtain ⟨r, hr, hr_iso⟩ := exists_radius_barycenter_isolation hfin hτ
  let ι := {σ : Finset (Fin (d + 1) → ℝ) // σ ∈ K.faces ∧ σ.card ≤ d}
  have : Finite ι :=
    (hfin.subset (fun _ h ↦ h.1 : {σ | σ ∈ K.faces ∧ σ.card ≤ d} ⊆ K.faces)).to_subtype
  have hφ : ∀ i : ι, ∃ φ : (Fin (d + 1) → ℝ) →ᵃ[ℝ] ℝ,
      (∀ v ∈ i.1, φ v = 0) ∧ ∃ k : Fin (d + 1), φ (simplexVertex d k) ≠ 0 := fun ⟨σ, _, hc⟩ ↦ by
    obtain ⟨f, hf0, hfσ⟩ := exists_ne_zero_linearMap_of_card_le hc
    obtain ⟨k, hk⟩ := exists_simplexVertex_ne_zero_of_ne_zero hf0
    exact ⟨f.toAffineMap, hfσ, k, hk⟩
  choose φ hφ_zero hφ_proper using hφ
  obtain ⟨x, hx_std, hx_dist, hx_ne⟩ := exists_mem_stdSimplex_dist_lt_ne_zero hb_mem hr φ hφ_proper
  obtain ⟨σ, hσ, hx_conv⟩ := Geometry.SimplicialComplex.mem_space_iff.mp (hspace ▸ hx_std)
  have hσ_gt : ¬ σ.card ≤ d := fun hle ↦ hx_ne ⟨σ, hσ, hle⟩
    (affineMap_eq_zero_of_mem_convexHull (φ ⟨σ, hσ, hle⟩) (hφ_zero ⟨σ, hσ, hle⟩) hx_conv)
  have hσ_le : σ.card ≤ d + 1 := card_le_of_affineIndependent_sum_eq_one (K.indep hσ) fun v hv ↦
    sumLin_mem_stdSimplex (hspace ▸ K.subset_space hσ hv)
  exact ⟨σ, hσ, hr_iso σ hσ ⟨x, hx_conv, hx_dist⟩, by omega⟩

private lemma incidentFacets_opposite_sign {n : ℕ}
    {K : Geometry.SimplicialComplex ℝ (Fin (n + 2) → ℝ)} (hspace : K.space = stdSimplex (n + 1))
    {ρ : Finset (Fin (n + 2) → ℝ)} (hρ : K.toPreAbstractSimplicialComplex.IsRidge (n + 1) ρ)
    {f : (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ} (hf : f ≠ 0) (hfρ : ∀ v ∈ ρ, f v = 0)
    {w₁ w₂ : Fin (n + 2) → ℝ} (hw1_not : w₁ ∉ ρ) (hw2_not : w₂ ∉ ρ) (h12 : w₁ ≠ w₂)
    (hσ1 : insert w₁ ρ ∈ K.faces) (hσ2 : insert w₂ ρ ∈ K.faces) : f w₁ * f w₂ < 0 := by
  classical
  obtain ⟨hρ_mem, hρ_card⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hρ
  have hsum : ∀ {σ}, σ ∈ K.faces → ∀ v ∈ σ, sumLin (n + 1) v = 1 :=
    fun hσ v hv ↦ sumLin_mem_stdSimplex (hspace ▸ K.subset_space hσ hv)
  obtain ⟨hfw1, hspan1⟩ :=
    linearMap_ne_zero_and_span_eq_top hρ_card hw1_not (K.indep hσ1) (hsum hσ1) hf hfρ
  have hfw2 := (linearMap_ne_zero_and_span_eq_top hρ_card hw2_not (K.indep hσ2) (hsum hσ2) hf hfρ).1
  by_contra hnot; push Not at hnot
  have hpos_prod : 0 < f w₁ * f w₂ := lt_of_le_of_ne hnot (mul_ne_zero hfw1 hfw2).symm
  obtain ⟨s, u, hu_span, hw2_eq⟩ := Submodule.mem_span_insert.mp (show w₂ ∈
      Submodule.span ℝ (insert w₁ (ρ : Set (Fin (n + 2) → ℝ))) by
    rw [← Finset.coe_insert, hspan1]; trivial)
  obtain ⟨a, -, rfl⟩ := Submodule.mem_span_finset.mp hu_span
  have hs_eq : f w₂ = s * f w₁ := by
    have h := congrArg f hw2_eq; simp only [map_add, map_smul, map_sum, smul_eq_mul] at h
    rwa [Finset.sum_eq_zero (fun v hv ↦ by simp [hfρ v hv]), add_zero] at h
  have hs_pos : 0 < s := by
    nlinarith [sq_pos_of_ne_zero hfw1, show f w₁ * f w₂ = s * (f w₁) ^ 2 by rw [hs_eq]; ring]
  have ha_sum : s + ∑ v ∈ ρ, a v = 1 := by
    have h := congrArg (sumLin (n + 1)) hw2_eq
    simp only [hsum hσ2 w₂ (Finset.mem_insert_self _ _), hsum hσ1 w₁ (Finset.mem_insert_self _ _),
      map_add, map_smul, map_sum, smul_eq_mul, mul_one] at h
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [hsum hρ_mem v hv, mul_one]] at h; exact h.symm
  let M : ℝ := ∑ v ∈ ρ, |a v|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let ε : ℝ := min (1 / 2) (1 / (2 * ((n : ℝ) + 1) * (M + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le12 : ε ≤ 1 / 2 := min_le_left _ _
  have hε_bound : ε * M < 1 / (2 * ((n : ℝ) + 1)) := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hM_nn).trans_lt ?_
    rw [one_div, mul_comm, ← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  let p : Fin (n + 2) → ℝ := (1 - ε) • barycenter ρ + ε • w₂
  have hp_conv2 : p ∈ convexHull ℝ ((insert w₂ ρ : Finset _) : Set (Fin (n + 2) → ℝ)) :=
    convex_convexHull ℝ _ (convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert w₂ ρ))
        (barycenter_mem_convexHull (Finset.card_pos.mp (by rw [hρ_card]; omega))))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self w₂ ρ)))
      (by linarith) hε_pos.le (sub_add_cancel 1 ε)
  have hp_conv1 : p ∈ convexHull ℝ ((insert w₁ ρ : Finset _) : Set (Fin (n + 2) → ℝ)) := by
    let c : (Fin (n + 2) → ℝ) → ℝ :=
      fun v ↦ if v = w₁ then ε * s else (1 - ε) / ((n : ℝ) + 1) + ε * a v
    have hne : ∀ v ∈ ρ, v ≠ w₁ := fun v hv h ↦ hw1_not (h ▸ hv)
    refine mem_convexHull_finset_iff_exists_weights.mpr ⟨c, fun v hv ↦ ?_, ?_, ?_⟩
    · rcases Finset.mem_insert.mp hv with rfl | hvρ
      · simpa [c] using mul_nonneg hε_pos.le hs_pos.le
      · simp only [c, hne v hvρ, ↓reduceIte]
        have h1 : 1 / (2 * ((n : ℝ) + 1)) ≤ (1 - ε) / ((n : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
        have h2 : |ε * a v| ≤ ε * M := by
          rw [abs_mul, abs_of_pos hε_pos]; exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun u ↦ |a u|) (fun _ _ ↦ abs_nonneg _) hvρ) hε_pos.le
        linarith [neg_abs_le (ε * a v)]
    · have hc_ρ : ∑ v ∈ ρ, c v = ∑ v ∈ ρ, ((1 - ε) / ((n : ℝ) + 1) + ε * a v) :=
        Finset.sum_congr rfl fun v hv ↦ by simp [c, hne v hv]
      rw [Finset.sum_insert hw1_not, show c w₁ = ε * s by simp [c], hc_ρ, Finset.sum_add_distrib,
        Finset.sum_const, hρ_card, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_add, Nat.cast_one,
        mul_div_cancel₀ _ hn_pos.ne']
      linarith [show ε * s + ε * ∑ v ∈ ρ, a v = ε by rw [← mul_add, ha_sum, mul_one]]
    · have hc_ρ : ∑ v ∈ ρ, c v • v =
          ((1 - ε) / ((n : ℝ) + 1)) • ∑ v ∈ ρ, v + ε • ∑ v ∈ ρ, a v • v := by
        simp_rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v hv ↦ by simp [c, hne v hv, add_smul, mul_smul]
      rw [Finset.sum_insert hw1_not, show c w₁ • w₁ = (ε * s) • w₁ by simp [c], hc_ρ,
        show ((1 - ε) / ((n : ℝ) + 1)) • ∑ v ∈ ρ, v = (1 - ε) • barycenter ρ by
          rw [barycenter, smul_smul, hρ_card, Nat.cast_add, Nat.cast_one, div_eq_mul_inv],
        ← smul_smul, add_left_comm, ← smul_add, ← hw2_eq]
  have hinter_eq : insert w₁ ρ ∩ insert w₂ ρ = ρ := by
    ext v; simp only [Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ h2.elim (fun h' ↦ absurd (h.symm.trans h') h12) id) id,
      fun hv ↦ ⟨Or.inr hv, Or.inr hv⟩⟩
  have hfp0 : f p = 0 := linearMap_eq_zero_of_mem_convexHull f hfρ (by
    rw [← hinter_eq, Finset.coe_inter]
    exact K.inter_subset_convexHull hσ1 hσ2 ⟨hp_conv1, hp_conv2⟩)
  simp only [p, map_add, map_smul, smul_eq_mul, linearMap_eq_zero_of_mem_convexHull f hfρ
    (barycenter_mem_convexHull (Finset.card_pos.mp (by rw [hρ_card]; omega))),
    mul_zero, zero_add] at hfp0
  exact (mul_ne_zero hε_pos.ne' hfw2) hfp0

private lemma extract_witness_of_mem_incidentFacets {d : ℕ}
    {K : PreAbstractSimplicialComplex (Fin (d + 1) → ℝ)} {ρ σ : Finset (Fin (d + 1) → ℝ)}
    (hρ : K.IsRidge d ρ) (hσ : σ ∈ K.incidentFacets d ρ) : ∃ w, w ∉ ρ ∧ σ = insert w ρ := by
  classical
  obtain ⟨_, hsub, hcard⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hσ
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (show (σ \ ρ).card = 1 by
    rw [Finset.card_sdiff_of_subset hsub, hcard, (PreAbstractSimplicialComplex.isRidge_iff.mp hρ).2]
    omega)
  have hw_mem : w ∈ σ \ ρ := hw_eq ▸ Finset.mem_singleton_self w
  refine ⟨w, (Finset.mem_sdiff.mp hw_mem).2, Finset.ext fun u ↦ ?_⟩
  simp only [Finset.mem_insert]
  exact ⟨fun hu ↦ if hur : u ∈ ρ then Or.inr hur else
      Or.inl (Finset.mem_singleton.mp (hw_eq ▸ Finset.mem_sdiff.mpr ⟨hu, hur⟩)),
    by rintro (rfl | hu); exacts [(Finset.mem_sdiff.mp hw_mem).1, hsub hu]⟩

/-- Any finite complex with `K.space = stdSimplex d` is a weak $d$-pseudomanifold. -/
theorem isWeakPseudomanifold_of_space_eq_stdSimplex {d : ℕ}
    {K : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ)}
    (hfin : K.faces.Finite) (hspace : K.space = stdSimplex d) :
    K.toPreAbstractSimplicialComplex.IsWeakPseudomanifold d := by
  classical
  refine PreAbstractSimplicialComplex.isWeakPseudomanifold_iff_ncard_of_finite hfin |>.mpr
    ⟨isPure_of_space_eq_stdSimplex hfin hspace, fun ρ hρ ↦ ?_⟩
  cases d with
  | zero => exact absurd hρ (PreAbstractSimplicialComplex.not_isRidge_zero _ _)
  | succ n =>
    obtain ⟨f, hf, hfρ⟩ := exists_ne_zero_linearMap_of_card_le (d := n + 1)
      (le_of_eq (PreAbstractSimplicialComplex.isRidge_iff.mp hρ).2)
    rw [Set.ncard_eq_toFinset_card _
      (PreAbstractSimplicialComplex.finite_incidentFacets_of_finite_faces hfin (n + 1) ρ)]
    by_contra hgt; rw [not_le] at hgt
    obtain ⟨σ₁, hσ₁, σ₂, hσ₂, σ₃, hσ₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
    rw [Set.Finite.mem_toFinset] at hσ₁ hσ₂ hσ₃
    obtain ⟨w₁, hw1, rfl⟩ := extract_witness_of_mem_incidentFacets hρ hσ₁
    obtain ⟨w₂, hw2, rfl⟩ := extract_witness_of_mem_incidentFacets hρ hσ₂
    obtain ⟨w₃, hw3, rfl⟩ := extract_witness_of_mem_incidentFacets hρ hσ₃
    have hmem : ∀ {σ}, σ ∈ K.toPreAbstractSimplicialComplex.incidentFacets (n + 1) ρ →
        σ ∈ K.faces := fun hσ ↦ (PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hσ).1
    have hopp : ∀ {u v}, u ∉ ρ → v ∉ ρ → insert u ρ ≠ insert v ρ →
        insert u ρ ∈ K.faces → insert v ρ ∈ K.faces → f u * f v < 0 :=
      fun hu hv huv ↦ incidentFacets_opposite_sign hspace hρ hf hfρ hu hv (fun h ↦ huv (by rw [h]))
    linarith [sq_nonneg (f w₁ * f w₂ * f w₃), mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (hopp hw1 hw2 h12 (hmem hσ₁) (hmem hσ₂))
        (hopp hw1 hw3 h13 (hmem hσ₁) (hmem hσ₃))) (hopp hw2 hw3 h23 (hmem hσ₂) (hmem hσ₃))]

private lemma isBoundaryRidge_of_forall_coord_zero {n : ℕ}
    {K : Geometry.SimplicialComplex ℝ (Fin (n + 2) → ℝ)}
    (hfin : K.faces.Finite) (hspace : K.space = stdSimplex (n + 1))
    {ρ : Finset (Fin (n + 2) → ℝ)} (hρ_face : ρ ∈ K.faces) (hρ_card : ρ.card = n + 1)
    {c : Fin (n + 2)} (h0 : ∀ v ∈ ρ, v c = 0) :
    K.toPreAbstractSimplicialComplex.IsBoundaryRidge (n + 1) ρ := by
  classical
  have hridge := PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨hρ_face, hρ_card⟩
  obtain ⟨σ₀, hσ₀, hρσ₀, hcard₀⟩ :=
    (isPure_of_space_eq_stdSimplex hfin hspace).exists_coface hρ_face
  have hσ₀_inc := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨hσ₀, hρσ₀, hcard₀⟩
  refine PreAbstractSimplicialComplex.isBoundaryRidge_iff.mpr ⟨hridge, Set.encard_eq_one.mpr
    ⟨σ₀, Set.Subset.antisymm (fun σ hσ ↦ ?_) (Set.singleton_subset_iff.mpr hσ₀_inc)⟩⟩
  rw [Set.mem_singleton_iff]; by_contra hne
  let f : (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj c
  have hf : f ≠ 0 := fun hf0 ↦ by simpa [f] using LinearMap.congr_fun hf0 (simplexVertex (n + 1) c)
  obtain ⟨w, hw_not, rfl⟩ := extract_witness_of_mem_incidentFacets hridge hσ
  obtain ⟨w₀, hw0_not, rfl⟩ := extract_witness_of_mem_incidentFacets hridge hσ₀_inc
  have hσ_face := (PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hσ).1
  have hneg := incidentFacets_opposite_sign hspace hridge hf h0 hw_not hw0_not
    (fun h ↦ hne (by rw [h])) hσ_face hσ₀
  have hw_nn : ∀ {σ u}, σ ∈ K.faces → u ∈ σ → 0 ≤ u c :=
    fun hσ hu ↦ (mem_stdSimplex_iff.mp (hspace ▸ K.subset_space hσ hu)).1 c
  nlinarith [show 0 ≤ f w from hw_nn hσ_face (Finset.mem_insert_self w ρ),
    show 0 ≤ f w₀ from hw_nn hσ₀ (Finset.mem_insert_self w₀ ρ)]

private lemma exists_coord_zero_of_isBoundaryRidge {n : ℕ}
    {K : Geometry.SimplicialComplex ℝ (Fin (n + 2) → ℝ)}
    (hfin : K.faces.Finite) (hspace : K.space = stdSimplex (n + 1))
    {ρ : Finset (Fin (n + 2) → ℝ)}
    (hbdry : K.toPreAbstractSimplicialComplex.IsBoundaryRidge (n + 1) ρ) :
    ∃ c : Fin (n + 2), ∀ v ∈ ρ, v c = 0 := by
  classical
  by_contra hnot; push Not at hnot
  obtain ⟨hridge, hcard1⟩ := PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hbdry
  obtain ⟨hρ_face, hρ_card⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hridge
  have hρne : ρ.Nonempty := Finset.card_pos.mp (by rw [hρ_card]; omega)
  have hb_pos : ∀ c : Fin (n + 2), 0 < barycenter ρ c := fun c ↦ by
    obtain ⟨v₀, hv₀, hv₀c⟩ := hnot c
    have hv_nn : ∀ v ∈ ρ, 0 ≤ v c := fun v hv ↦
      (mem_stdSimplex_iff.mp (hspace ▸ K.subset_space hρ_face hv)).1 c
    simpa [barycenter] using mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hρne)))
      (Finset.sum_pos' hv_nn ⟨v₀, hv₀, lt_of_le_of_ne (hv_nn v₀ hv₀) hv₀c.symm⟩)
  obtain ⟨σ₀, hinc_eq⟩ := Set.encard_eq_one.mp hcard1
  have hσ₀_inc := hinc_eq ▸ Set.mem_singleton σ₀
  obtain ⟨w₀, hw0_not, rfl⟩ := extract_witness_of_mem_incidentFacets hridge hσ₀_inc
  have hσ₀_face := (PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hσ₀_inc).1
  obtain ⟨f, hf, hfρ⟩ := exists_ne_zero_linearMap_of_card_le (d := n + 1) (le_of_eq hρ_card)
  have hsum_ins : ∀ v ∈ insert w₀ ρ, sumLin (n + 1) v = 1 :=
    fun v hv ↦ sumLin_mem_stdSimplex (hspace ▸ K.subset_space hσ₀_face hv)
  have hfw₀ :=
    (linearMap_ne_zero_and_span_eq_top hρ_card hw0_not (K.indep hσ₀_face) hsum_ins hf hfρ).1
  obtain ⟨r, hr, hr_iso⟩ := exists_radius_barycenter_isolation hfin hρ_face
  let y : ℝ → (Fin (n + 2) → ℝ) := fun t ↦ (1 + t) • barycenter ρ - t • w₀
  let U : Set (Fin (n + 2) → ℝ) := (⋂ c : Fin (n + 2), {x | 0 < x c}) ∩ Metric.ball (barycenter ρ) r
  have hU_open : IsOpen U := (isOpen_iInter_of_finite fun c ↦
    isOpen_lt continuous_const (continuous_apply c)).inter Metric.isOpen_ball
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp
    (hU_open.preimage (by fun_prop : Continuous y)) 0
    ⟨Set.mem_iInter.mpr fun c ↦ by simpa [y] using hb_pos c, by simpa [y] using hr⟩
  let t : ℝ := ε / 2
  have ht_pos : 0 < t := half_pos hε_pos
  have ht_U : y t ∈ U := hε_ball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact half_lt_self hε_pos)
  have hyt_std : y t ∈ stdSimplex (n + 1) := by
    rw [mem_stdSimplex_iff]; refine ⟨fun c ↦ (Set.mem_iInter.mp ht_U.1 c).le, ?_⟩
    rw [← sumLin_apply]; simp only [y, map_sub, map_smul, smul_eq_mul,
      sumLin_mem_stdSimplex
        (hspace ▸ K.convexHull_subset_space hρ_face (barycenter_mem_convexHull hρne)),
      hsum_ins w₀ (Finset.mem_insert_self w₀ ρ)]; ring
  obtain ⟨σ', hσ', hyt_conv⟩ := Geometry.SimplicialComplex.mem_space_iff.mp (hspace ▸ hyt_std)
  have hρσ' : ρ ⊆ σ' := hr_iso σ' hσ' ⟨y t, hyt_conv, ht_U.2⟩
  have hf_yt : f (y t) = - (t * f w₀) := by
    simp [y, linearMap_eq_zero_of_mem_convexHull f hfρ (barycenter_mem_convexHull hρne)]
  have hσ'_ne_ρ : σ' ≠ ρ := fun heq ↦ mul_ne_zero ht_pos.ne' hfw₀
    (neg_eq_zero.mp (hf_yt ▸ linearMap_eq_zero_of_mem_convexHull f hfρ (heq ▸ hyt_conv)))
  have hσ'_eq : σ' = insert w₀ ρ := by
    have hgt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hρσ', hσ'_ne_ρ.symm⟩)
    have hle := card_le_of_affineIndependent_sum_eq_one (K.indep hσ')
      fun v hv ↦ sumLin_mem_stdSimplex (hspace ▸ K.subset_space hσ' hv)
    exact Set.mem_singleton_iff.mp (hinc_eq ▸
      PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨hσ', hρσ', by omega⟩)
  obtain ⟨w_wt, hw_nn, -, hw_eq⟩ := mem_convexHull_finset_iff_exists_weights.mp (hσ'_eq ▸ hyt_conv)
  have hf_yt_pos : f (y t) = w_wt w₀ * f w₀ := by
    rw [← hw_eq, map_sum, Finset.sum_insert hw0_not]; simp only [map_smul, smul_eq_mul]
    rw [Finset.sum_eq_zero (fun v hv ↦ by simp [hfρ v hv]), add_zero]
  nlinarith [hw_nn w₀ (Finset.mem_insert_self w₀ ρ), sq_pos_of_ne_zero hfw₀,
    show f (y t) * f w₀ = - (t * (f w₀) ^ 2) by rw [hf_yt]; ring,
    show f (y t) * f w₀ = w_wt w₀ * (f w₀) ^ 2 by rw [hf_yt_pos]; ring]

private noncomputable def coordHyperplaneComplex {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin (n + 2) → ℝ)) (c : Fin (n + 2)) :
    Geometry.SimplicialComplex ℝ (Fin (n + 1) → ℝ) where
  faces := {ω : Finset (Fin (n + 1) → ℝ) |
    ∃ τ ∈ K.faces, (∀ v ∈ τ, v c = 0) ∧ τ.image (coordDrop n c) = ω}
  indep := by rintro ω ⟨τ, hτ, h0, rfl⟩; exact affineIndependent_image_coordDrop h0 (K.indep hτ)
  isRelLowerSet_faces := by
    classical
    rintro ω ⟨τ, hτ, h0, rfl⟩
    refine ⟨Finset.image_nonempty.mpr (K.nonempty_of_mem_faces hτ), fun ω' hω'ω ⟨x, hx⟩ ↦ ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hω'ω hx)
    refine ⟨τ.filter (coordDrop n c · ∈ ω'), K.down_closed hτ (Finset.filter_subset _ _)
      ⟨v, Finset.mem_filter.mpr ⟨hv, hx⟩⟩, fun u hu ↦ h0 u (Finset.filter_subset _ _ hu), ?_⟩
    ext y; simp only [Finset.mem_image, Finset.mem_filter]
    exact ⟨by rintro ⟨u, ⟨_, huy⟩, rfl⟩; exact huy, fun hy ↦ by
      obtain ⟨u, huτ, rfl⟩ := Finset.mem_image.mp (hω'ω hy); exact ⟨u, ⟨huτ, hy⟩, rfl⟩⟩
  inter_subset_convexHull := by
    classical
    rintro ω₁ ω₂ ⟨τ₁, hτ₁, h01, rfl⟩ ⟨τ₂, hτ₂, h02, rfl⟩ x ⟨hx1, hx2⟩
    have hlift : ∀ {τ : Finset (Fin (n + 2) → ℝ)}, (∀ v ∈ τ, v c = 0) →
        x ∈ convexHull ℝ ((τ.image (coordDrop n c) : Finset _) : Set _) →
        coordLift n c x ∈ convexHull ℝ (τ : Set _) := fun {τ} h0 hx ↦ by
      have himg := (coordLiftLinearMap n c).toAffineMap.image_convexHull
        ((τ.image (coordDrop n c) : Finset _) : Set _)
      change coordLift n c '' _ = convexHull ℝ (coordLift n c '' _) at himg
      rw [← Finset.coe_image, image_coordDrop_image_coordLift h0] at himg
      exact himg ▸ Set.mem_image_of_mem _ hx
    have hinter := K.inter_subset_convexHull hτ₁ hτ₂ ⟨hlift h01 hx1, hlift h02 hx2⟩
    rw [← Finset.coe_inter] at hinter
    have hsub : coordDrop n c '' ((τ₁ ∩ τ₂ : Finset _) : Set _) ⊆
        ((τ₁.image (coordDrop n c) ∩ τ₂.image (coordDrop n c) : Finset _) : Set _) := by
      rintro y ⟨v, hv, rfl⟩; obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hv)
      exact Finset.mem_coe.mpr
        (Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hv1, Finset.mem_image_of_mem _ hv2⟩)
    rw [← coordDrop_coordLift n c x, ← Finset.coe_inter]
    refine convexHull_mono hsub ?_
    have himg :=
      (coordDropLinearMap n c).toAffineMap.image_convexHull ((τ₁ ∩ τ₂ : Finset _) : Set _)
    change coordDrop n c '' _ = _ at himg; exact himg ▸ Set.mem_image_of_mem _ hinter

private lemma finite_faces_coordHyperplaneComplex {n : ℕ}
    {K : Geometry.SimplicialComplex ℝ (Fin (n + 2) → ℝ)} (hfin : K.faces.Finite)
    (c : Fin (n + 2)) : (coordHyperplaneComplex K c).faces.Finite :=
  (hfin.image (fun τ : Finset (Fin (n + 2) → ℝ) ↦ τ.image (coordDrop n c))).subset
    (by rintro _ ⟨τ, hτ, -, rfl⟩; exact ⟨τ, hτ, rfl⟩)

private lemma space_coordHyperplaneComplex {n : ℕ}
    {K : Geometry.SimplicialComplex ℝ (Fin (n + 2) → ℝ)}
    (hspace : K.space = stdSimplex (n + 1)) (c : Fin (n + 2)) :
    (coordHyperplaneComplex K c).space = stdSimplex n := by
  classical
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun ω ⟨τ, hτ, h0, hω⟩ ↦ ?_) fun x hx ↦ ?_
  · rw [← hω]; refine convexHull_min (fun x hx ↦ ?_) (convex_stdSimplex n)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact coordDrop_mem_stdSimplex (hspace ▸ K.subset_space hτ hv) (h0 v hv)
  · obtain ⟨σ, hσ, hy_conv⟩ := Geometry.SimplicialComplex.mem_space_iff.mp
      (hspace ▸ coordLift_mem_stdSimplex_iff.mpr hx : coordLift n c x ∈ K.space)
    obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := mem_convexHull_finset_iff_exists_weights.mp hy_conv
    let τ := σ.filter fun v ↦ 0 < w v
    have hw_off : ∀ v ∈ σ, v ∉ τ → w v = 0 := fun v hv hvτ ↦
      le_antisymm (not_lt.mp fun hp ↦ hvτ (Finset.mem_filter.mpr ⟨hv, hp⟩)) (hw_nn v hv)
    have hτ_ne : τ.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      linarith [Finset.sum_eq_zero fun v hv ↦ hw_off v hv (hemp ▸ Finset.notMem_empty v)]
    have hτ_zero : ∀ v ∈ τ, v c = 0 := fun v hv ↦ by
      obtain ⟨hvσ, hpos⟩ := Finset.mem_filter.mp hv
      have hsum0 : ∑ u ∈ σ, w u * u c = 0 := by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordLift_self] using congrFun hw_eq c
      exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦ mul_nonneg (hw_nn u hu)
        (mem_stdSimplex_iff.mp (hspace ▸ K.subset_space hσ hu) |>.1 c)).mp hsum0 v
          hvσ)).resolve_left hpos.ne'
    have hy_τ : coordLift n c x ∈ convexHull ℝ (τ : Set _) :=
      mem_convexHull_finset_iff_exists_weights.mpr ⟨w, fun v hv ↦ (Finset.mem_filter.mp hv).2.le,
        hw_sum ▸ Finset.sum_subset (Finset.filter_subset _ _) hw_off,
        hw_eq ▸ Finset.sum_subset (Finset.filter_subset _ _) fun v hv h ↦ by simp [hw_off v hv h]⟩
    refine Geometry.SimplicialComplex.mem_space_iff.mpr
      ⟨τ.image (coordDrop n c), ⟨τ, K.down_closed hσ (Finset.filter_subset _ _) hτ_ne,
        hτ_zero, rfl⟩, ?_⟩
    have himg := (coordDropLinearMap n c).toAffineMap.image_convexHull (τ : Set _)
    change coordDrop n c '' _ = convexHull ℝ (coordDrop n c '' ↑τ) at himg
    rw [Finset.coe_image, ← himg, ← coordDrop_coordLift n c x]; exact Set.mem_image_of_mem _ hy_τ

private lemma facetBoundaryComplex_eq_coordHyperplaneComplex {n : ℕ}
    {K : Geometry.SimplicialComplex ℝ (Fin (n + 2) → ℝ)}
    (hfin : K.faces.Finite) (hspace : K.space = stdSimplex (n + 1)) (c : Fin (n + 2)) :
    facetBoundaryComplex K c = coordHyperplaneComplex K c := by
  have hpure := isPure_of_space_eq_stdSimplex
    (finite_faces_coordHyperplaneComplex hfin c) (space_coordHyperplaneComplex hspace c)
  ext ω; rw [mem_facetBoundaryComplex_iff]
  refine ⟨by rintro ⟨τ, hτ, -, ⟨ρ, -, h0, hτρ⟩, rfl⟩
             exact ⟨τ, hτ, fun v hv ↦ h0 v (hτρ hv), rfl⟩, ?_⟩
  rintro ⟨τ, hτ, h0, rfl⟩
  obtain ⟨ω', ⟨ρ, hρ_face, h0ρ, rfl⟩, hsub, hcard⟩ := hpure.exists_coface ⟨τ, hτ, h0, rfl⟩
  have hρ_card : ρ.card = n + 1 := by
    rwa [Finset.card_image_iff.mpr ((coordDrop_injOn c).mono fun v hv ↦ h0ρ v hv)] at hcard
  refine ⟨τ, hτ, K.nonempty_of_mem_faces hτ, ⟨ρ,
    isBoundaryRidge_of_forall_coord_zero hfin hspace hρ_face hρ_card h0ρ, h0ρ, fun v hv ↦ ?_⟩, rfl⟩
  obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp (hsub (Finset.mem_image_of_mem _ hv))
  rwa [← (coordDrop_injOn c) (h0ρ u hu) (h0 v hv) huv]

/-- Any finite complex with `K.space = stdSimplex d` is recursively boundary triangulated. -/
theorem isBoundaryTriangulated_of_space_eq_stdSimplex {d : ℕ}
    {K : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ)}
    (hfin : K.faces.Finite) (hspace : K.space = stdSimplex d) : IsBoundaryTriangulated d K := by
  induction d with
  | zero => simp
  | succ n ih =>
    refine isBoundaryTriangulated_succ_iff.mpr
      ⟨fun ρ hρ ↦ exists_coord_zero_of_isBoundaryRidge hfin hspace hρ, fun c ↦ ?_⟩
    have heq := facetBoundaryComplex_eq_coordHyperplaneComplex hfin hspace c
    have hfin_c := heq ▸ finite_faces_coordHyperplaneComplex hfin c
    have hspace_c := heq ▸ space_coordHyperplaneComplex hspace c
    exact ⟨hfin_c, isWeakPseudomanifold_of_space_eq_stdSimplex hfin_c hspace_c, hspace_c,
      ih hfin_c hspace_c⟩

/-- Construct a `SimplexTriangulation d` from a finite complex `K` with `K.space = stdSimplex d`. -/
@[expose]
def ofSpaceEq {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ))
    (hfin : K.faces.Finite) (hspace : K.space = stdSimplex d) : SimplexTriangulation d where
  toSimplicialComplex := K
  finite_faces := hfin
  isWeakPseudomanifold := isWeakPseudomanifold_of_space_eq_stdSimplex hfin hspace
  space_eq := hspace
  boundary_triangulated := isBoundaryTriangulated_of_space_eq_stdSimplex hfin hspace

/-- Definitional equation for `SimplexTriangulation.ofSpaceEq`. -/
@[simp]
theorem toSimplicialComplex_ofSpaceEq {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ))
    (hfin : K.faces.Finite) (hspace : K.space = stdSimplex d) :
    (ofSpaceEq K hfin hspace).toSimplicialComplex = K := rfl

/-- Face set of `SimplexTriangulation.ofSpaceEq`. -/
theorem faces_ofSpaceEq {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ))
    (hfin : K.faces.Finite) (hspace : K.space = stdSimplex d) :
    (ofSpaceEq K hfin hspace).faces = K.faces := rfl

/-- Vertex set of `SimplexTriangulation.ofSpaceEq`. -/
theorem vertices_ofSpaceEq {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ))
    (hfin : K.faces.Finite) (hspace : K.space = stdSimplex d) :
    (ofSpaceEq K hfin hspace).vertices = K.vertices := rfl

/-- `K` arises from a `SimplexTriangulation d` iff `K.faces.Finite ∧ K.space = stdSimplex d`. -/
theorem exists_toSimplexTriangulation_iff {d : ℕ}
    {K : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ)} :
    (∃ T : SimplexTriangulation d, T.toSimplicialComplex = K) ↔
      K.faces.Finite ∧ K.space = stdSimplex d :=
  ⟨fun ⟨T, hT⟩ ↦ ⟨hT ▸ T.finite_faces, hT ▸ T.space_eq⟩,
    fun ⟨hfin, hspace⟩ ↦ ⟨ofSpaceEq K hfin hspace, rfl⟩⟩

end IntrinsicStructure

end SimplexTriangulation

section Bridges2D

private lemma incidentFacets_map_of_injective {ι κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} {f : ι → κ} (hf : Function.Injective f)
    (ρ₀ : Finset ι) : (K.map f).incidentFacets d (ρ₀.image f) =
      (fun σ : Finset ι ↦ σ.image f) '' K.incidentFacets d ρ₀ := by
  ext σ'; simp only [PreAbstractSimplicialComplex.mem_incidentFacets_iff,
    PreAbstractSimplicialComplex.mem_map_iff, Set.mem_image]
  exact ⟨by rintro ⟨⟨σ, hσ, rfl⟩, hsub, hcard⟩
            exact ⟨σ, ⟨hσ, (Finset.image_subset_image_iff hf).mp hsub,
              by rwa [Finset.card_image_of_injective _ hf] at hcard⟩, rfl⟩,
    by rintro ⟨σ, ⟨hσ, hsub, hcard⟩, rfl⟩; exact ⟨⟨σ, hσ, rfl⟩, Finset.image_subset_image hsub,
         by rwa [Finset.card_image_of_injective _ hf]⟩⟩

private lemma isWeakPseudomanifold_map_of_injective {ι κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hK : K.IsWeakPseudomanifold d)
    {f : ι → κ} (hf : Function.Injective f) : (K.map f).IsWeakPseudomanifold d := by
  classical
  obtain ⟨hK_pure, hK_deg⟩ := PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.mp hK
  refine PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.mpr
    ⟨PreAbstractSimplicialComplex.isPure_iff.mpr fun ω hω ↦ ?_, fun ρ hρ ↦ ?_⟩
  · obtain ⟨τ, hτ, rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hω
    obtain ⟨σ, hσ, hτσ, hcard⟩ := hK_pure.exists_coface hτ
    exact ⟨σ.image f, PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨σ, hσ, rfl⟩,
      Finset.image_subset_image hτσ, by rwa [Finset.card_image_of_injective _ hf]⟩
  · obtain ⟨hρ_mem, hρ_card⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hρ
    obtain ⟨ρ₀, hρ₀, rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hρ_mem
    rw [incidentFacets_map_of_injective hf ρ₀]
    exact (Set.encard_image_le _ _).trans (hK_deg (PreAbstractSimplicialComplex.isRidge_iff.mpr
      ⟨hρ₀, by rwa [Finset.card_image_of_injective _ hf] at hρ_card⟩))

private lemma isBoundaryRidge_map_of_injective_iff {ι κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} {f : ι → κ} (hf : Function.Injective f)
    {ω : Finset κ} :
    (K.map f).IsBoundaryRidge d ω ↔ ∃ ρ, K.IsBoundaryRidge d ρ ∧ ρ.image f = ω := by
  classical
  simp only [PreAbstractSimplicialComplex.isBoundaryRidge_iff,
    PreAbstractSimplicialComplex.isRidge_iff]
  refine ⟨by rintro ⟨⟨hω, hωcard⟩, henc⟩
             obtain ⟨ρ, hρ, rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hω
             rw [Finset.card_image_of_injective _ hf] at hωcard
             rw [incidentFacets_map_of_injective hf ρ,
               (Finset.image_injective hf).injOn.encard_image] at henc
             exact ⟨ρ, ⟨⟨hρ, hωcard⟩, henc⟩, rfl⟩,
    by rintro ⟨ρ, ⟨⟨hρ, hρcard⟩, henc⟩, rfl⟩
       refine ⟨⟨PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨ρ, hρ, rfl⟩,
         by rwa [Finset.card_image_of_injective _ hf]⟩, ?_⟩
       rwa [incidentFacets_map_of_injective hf ρ, (Finset.image_injective hf).injOn.encard_image]⟩

/-- `coordDrop 1 c` maps `edgeSubcomplex` onto `(facetBoundaryComplex K c)`. -/
theorem facetBoundaryComplex_eq_map_edgeSubcomplex
    (K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)) (c : Fin 3) :
    (facetBoundaryComplex K c).toPreAbstractSimplicialComplex =
      (edgeSubcomplex K.toPreAbstractSimplicialComplex c).map (coordDrop 1 c) := by
  refine SetLike.ext fun ω ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_map_iff]; change ω ∈ (facetBoundaryComplex K c).faces ↔ _
  rw [mem_facetBoundaryComplex_iff]
  exact ⟨by rintro ⟨τ, -, hτne, ⟨ρ, hρ, h0, hτρ⟩, rfl⟩
            exact ⟨τ, mem_edgeSubcomplex_iff.mpr ⟨hτne, ρ, hρ, h0, hτρ⟩, rfl⟩,
    by rintro ⟨τ, hτ, rfl⟩; obtain ⟨hτne, ρ, hρ, h0, hτρ⟩ := mem_edgeSubcomplex_iff.mp hτ
       exact ⟨τ, edgeSubcomplex_le _ c hτ, hτne, ⟨ρ, hρ, h0, hτρ⟩, rfl⟩⟩

/-- `coordLift 1 c` maps `(facetBoundaryComplex K c)` onto `edgeSubcomplex`. -/
theorem edgeSubcomplex_eq_map_facetBoundaryComplex
    (K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)) (c : Fin 3) :
    edgeSubcomplex K.toPreAbstractSimplicialComplex c =
      (facetBoundaryComplex K c).toPreAbstractSimplicialComplex.map (coordLift 1 c) := by
  have hdrop := facetBoundaryComplex_eq_map_edgeSubcomplex K c
  have h0_of : ∀ {τ}, τ ∈ edgeSubcomplex K.toPreAbstractSimplicialComplex c →
      ∀ v ∈ τ, v c = 0 := fun hτ v hv ↦ by
    obtain ⟨-, ρ, -, h0, hτρ⟩ := mem_edgeSubcomplex_iff.mp hτ; exact h0 v (hτρ hv)
  refine SetLike.ext fun τ ↦ ?_; rw [PreAbstractSimplicialComplex.mem_map_iff]
  exact ⟨fun hτ ↦ ⟨τ.image (coordDrop 1 c),
      hdrop ▸ PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨τ, hτ, rfl⟩,
      image_coordDrop_image_coordLift (h0_of hτ)⟩,
    by rintro ⟨ω, hω, rfl⟩; rw [hdrop, PreAbstractSimplicialComplex.mem_map_iff] at hω
       obtain ⟨τ, hτ, rfl⟩ := hω; rwa [image_coordDrop_image_coordLift (h0_of hτ)]⟩

/-- Simplicial map `coordDrop 1 c` from `edgeSubcomplex` to `facetBoundaryComplex`. -/
@[expose]
def edgeSubcomplexToFacetBoundary (K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)) (c : Fin 3) :
    PreAbstractSimplicialComplex.SimplicialMap (edgeSubcomplex K.toPreAbstractSimplicialComplex c)
      (facetBoundaryComplex K c).toPreAbstractSimplicialComplex where
  toFun := coordDrop 1 c
  map_face' _ hτ := (facetBoundaryComplex_eq_map_edgeSubcomplex K c).symm ▸
    PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨_, hτ, rfl⟩

/-- Coordinate evaluation of `edgeSubcomplexToFacetBoundary`. -/
@[simp] theorem edgeSubcomplexToFacetBoundary_apply (K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (c : Fin 3) (v : Fin 3 → ℝ) : edgeSubcomplexToFacetBoundary K c v = coordDrop 1 c v := rfl

/-- Simplicial map `coordLift 1 c` from `facetBoundaryComplex` to `edgeSubcomplex`. -/
@[expose]
def facetBoundaryToEdgeSubcomplex (K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)) (c : Fin 3) :
    PreAbstractSimplicialComplex.SimplicialMap
      (facetBoundaryComplex K c).toPreAbstractSimplicialComplex
      (edgeSubcomplex K.toPreAbstractSimplicialComplex c) where
  toFun := coordLift 1 c
  map_face' _ hω := (edgeSubcomplex_eq_map_facetBoundaryComplex K c).symm ▸
    PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨_, hω, rfl⟩

/-- Coordinate evaluation of `facetBoundaryToEdgeSubcomplex`. -/
@[simp] theorem facetBoundaryToEdgeSubcomplex_apply (K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (c : Fin 3) (x : Fin 2 → ℝ) : facetBoundaryToEdgeSubcomplex K c x = coordLift 1 c x := rfl

/-- `edgeSubcomplexToFacetBoundary K c` is left inverse to `facetBoundaryToEdgeSubcomplex K c`. -/
@[simp] theorem edgeSubcomplexToFacetBoundary_comp_facetBoundaryToEdgeSubcomplex
    (K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)) (c : Fin 3) :
    (edgeSubcomplexToFacetBoundary K c).comp (facetBoundaryToEdgeSubcomplex K c) =
      PreAbstractSimplicialComplex.SimplicialMap.id _ :=
  DFunLike.ext _ _ fun x ↦ by simp [coordDrop_coordLift]

/-- Left inverse of `edgeSubcomplexToFacetBoundary` on active vertices of `edgeSubcomplex`. -/
theorem facetBoundaryToEdgeSubcomplex_comp_edgeSubcomplexToFacetBoundary_apply
    {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {c : Fin 3} {v : Fin 3 → ℝ}
    (hv : ({v} : Finset (Fin 3 → ℝ)) ∈ edgeSubcomplex K.toPreAbstractSimplicialComplex c) :
    ((facetBoundaryToEdgeSubcomplex K c).comp (edgeSubcomplexToFacetBoundary K c)) v = v := by
  obtain ⟨-, ρ, -, h0, hsub⟩ := mem_edgeSubcomplex_iff.mp hv
  simp [coordLift_coordDrop (h0 v (Finset.singleton_subset_iff.mp hsub))]

/-- Left inverse of `edgeSubcomplexToFacetBoundary` on faces of `edgeSubcomplex`. -/
theorem image_facetBoundaryToEdgeSubcomplex_comp_edgeSubcomplexToFacetBoundary
    {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {c : Fin 3} {τ : Finset (Fin 3 → ℝ)}
    (hτ : τ ∈ edgeSubcomplex K.toPreAbstractSimplicialComplex c) :
    τ.image ((facetBoundaryToEdgeSubcomplex K c).comp (edgeSubcomplexToFacetBoundary K c)) = τ := by
  obtain ⟨-, ρ, -, h0, hsub⟩ := mem_edgeSubcomplex_iff.mp hτ
  rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp]
  change τ.image (coordLift 1 c ∘ coordDrop 1 c) = τ; rw [← Finset.image_image]
  exact image_coordDrop_image_coordLift fun v hv ↦ h0 v (hsub hv)

/-- Every `SimplexTriangulation2D` canonically yields a `SimplexTriangulation 2`. -/
@[expose]
def SimplexTriangulation2D.toSimplexTriangulation (T : SimplexTriangulation2D) :
    SimplexTriangulation 2 where
  toSimplicialComplex := T.toSimplicialComplex
  finite_faces := T.finite_faces
  isWeakPseudomanifold := T.isWeakPseudomanifold
  space_eq := T.space_eq.trans stdSimplex_two_eq_stdSimplex2.symm
  boundary_triangulated := SimplexTriangulation.isBoundaryTriangulated_of_space_eq_stdSimplex
    T.finite_faces (T.space_eq.trans stdSimplex_two_eq_stdSimplex2.symm)

/-- Underlying simplicial complex of `T.toSimplexTriangulation`. -/
@[simp] theorem SimplexTriangulation2D.toSimplicialComplex_toSimplexTriangulation
    (T : SimplexTriangulation2D) :
    T.toSimplexTriangulation.toSimplicialComplex = T.toSimplicialComplex := rfl

private lemma isBoundaryRidge_simplexVertex_one (B : SimplexTriangulation 1) (i : Fin 2) :
    B.toPreAbstractSimplicialComplex.IsBoundaryRidge 1
      {SimplexTriangulation.simplexVertex 1 i} := by
  refine SimplexTriangulation.isBoundaryRidge_of_forall_coord_zero B.finite_faces B.space_eq
    (B.simplexVertex_mem_vertices i) (Finset.card_singleton _) (c := 1 - i) fun v hv ↦ ?_
  rw [Finset.mem_singleton.mp hv]; fin_cases i <;> simp

/-- Every `SimplexTriangulation 2` canonically yields a `SimplexTriangulation2D`. -/
@[expose]
def SimplexTriangulation.toSimplexTriangulation2D (T : SimplexTriangulation 2) :
    SimplexTriangulation2D where
  toSimplicialComplex := T.toSimplicialComplex
  finite_faces := T.finite_faces
  isWeakPseudomanifold := T.isWeakPseudomanifold
  space_eq := T.space_eq.trans stdSimplex_two_eq_stdSimplex2
  boundary_on_edge := T.boundary_triangulated.1
  edge_pseudomanifold := fun c ↦ by
    let B := T.boundaryTriangulation c
    have hEq := edgeSubcomplex_eq_map_facetBoundaryComplex T.toSimplicialComplex c
    have hInj := coordLift_injective 1 c
    refine ⟨hEq ▸ isWeakPseudomanifold_map_of_injective B.isWeakPseudomanifold hInj, fun τ ↦ ?_⟩
    rw [hEq, isBoundaryRidge_map_of_injective_iff hInj]
    have hB : ∀ ω, B.toPreAbstractSimplicialComplex.IsBoundaryRidge 1 ω ↔
        ∃ i : Fin 2, ω = {SimplexTriangulation.simplexVertex 1 i} := fun ω ↦ by
      refine ⟨fun hω ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ isBoundaryRidge_simplexVertex_one B i⟩
      obtain ⟨i, hi⟩ := B.boundary_triangulated.1 ω hω
      obtain ⟨hω_face, hω_card⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp
        (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hω).1
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hω_card
      have hx_std := B.mem_stdSimplex_of_mem_vertices
        (by rw [Geometry.SimplicialComplex.mem_vertices, ← hx_eq]; exact hω_face)
      rw [mem_stdSimplex_iff, Fin.sum_univ_two] at hx_std
      have hx0 := hi x (hx_eq ▸ Finset.mem_singleton_self x)
      refine ⟨1 - i, hx_eq.trans (congrArg singleton ?_)⟩
      ext j; fin_cases i <;> fin_cases j <;> simp at hx0 ⊢ <;> linarith [hx_std.2]
    refine ⟨by rintro ⟨ω, hω, rfl⟩; obtain ⟨i, rfl⟩ := (hB ω).mp hω
               exact ⟨c.succAbove i, Fin.succAbove_ne c i,
                 by simp [coordLift_simplexVertex, SimplexTriangulation.simplexVertex_two_eq]⟩,
      by rintro ⟨c', hc', rfl⟩; obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hc'
         exact ⟨{SimplexTriangulation.simplexVertex 1 i}, (hB _).mpr ⟨i, rfl⟩,
           by simp [coordLift_simplexVertex, SimplexTriangulation.simplexVertex_two_eq]⟩⟩

/-- Underlying simplicial complex of `T.toSimplexTriangulation2D`. -/
@[simp] theorem SimplexTriangulation.toSimplicialComplex_toSimplexTriangulation2D
    (T : SimplexTriangulation 2) :
    T.toSimplexTriangulation2D.toSimplicialComplex = T.toSimplicialComplex := rfl

/-- Canonical equivalence `SimplexTriangulation2D ≃ SimplexTriangulation 2`. -/
@[expose]
def simplexTriangulation2DEquiv : SimplexTriangulation2D ≃ SimplexTriangulation 2 where
  toFun := SimplexTriangulation2D.toSimplexTriangulation
  invFun := SimplexTriangulation.toSimplexTriangulation2D
  left_inv _ := SimplexTriangulation2D.ext rfl
  right_inv _ := SimplexTriangulation.ext rfl

/-- Definitional characterization of `Geometry.simplexTriangulation2DEquiv`. -/
theorem simplexTriangulation2DEquiv_def :
    ⇑simplexTriangulation2DEquiv = SimplexTriangulation2D.toSimplexTriangulation := rfl

/-- Evaluation of `simplexTriangulation2DEquiv`. -/
@[simp] theorem simplexTriangulation2DEquiv_apply (T : SimplexTriangulation2D) :
    simplexTriangulation2DEquiv T = T.toSimplexTriangulation := rfl

/-- Evaluation of `simplexTriangulation2DEquiv.symm`. -/
@[simp] theorem simplexTriangulation2DEquiv_symm_apply (T : SimplexTriangulation 2) :
    simplexTriangulation2DEquiv.symm T = T.toSimplexTriangulation2D := rfl

/-- Round-trip identity for `SimplexTriangulation2D.toSimplexTriangulation`. -/
@[simp] theorem toSimplexTriangulation2D_toSimplexTriangulation (T : SimplexTriangulation2D) :
    T.toSimplexTriangulation.toSimplexTriangulation2D = T := SimplexTriangulation2D.ext rfl

/-- Round-trip identity for `SimplexTriangulation.toSimplexTriangulation2D`. -/
@[simp] theorem toSimplexTriangulation_toSimplexTriangulation2D (T : SimplexTriangulation 2) :
    T.toSimplexTriangulation2D.toSimplexTriangulation = T := SimplexTriangulation.ext rfl

/-- Elementary triangles of `T` match elementary $2$-simplices of `T.toSimplexTriangulation`. -/
theorem SimplexTriangulation2D.elementaryTriangles_eq_elementarySimplices
    (T : SimplexTriangulation2D) :
    T.elementaryTriangles = T.toSimplexTriangulation.elementarySimplices := by
  ext σ; simp [SimplexTriangulation2D.mem_elementaryTriangles_iff,
    SimplexTriangulation.mem_elementarySimplices_iff]

/-- Elementary $2$-simplices of `T` match elementary triangles of `T.toSimplexTriangulation2D`. -/
theorem SimplexTriangulation.elementarySimplices_eq_elementaryTriangles
    (T : SimplexTriangulation 2) :
    T.elementarySimplices = T.toSimplexTriangulation2D.elementaryTriangles := by
  ext σ; simp [SimplexTriangulation2D.mem_elementaryTriangles_iff,
    SimplexTriangulation.mem_elementarySimplices_iff]

/-- `L` is a Sperner labelling on `T.toSimplexTriangulation` iff it is on `T`. -/
theorem SimplexTriangulation2D.isSpernerLabelling_toSimplexTriangulation_iff
    {T : SimplexTriangulation2D} {π : Equiv.Perm (Fin 3)} {L : (Fin 3 → ℝ) → Fin 3} :
    T.toSimplexTriangulation.IsSpernerLabelling π L ↔ T.IsSpernerLabelling π L := by
  rw [SimplexTriangulation.isSpernerLabelling_iff, SimplexTriangulation2D.isSpernerLabelling_iff,
    SimplexTriangulation.simplexVertex_two_eq]; rfl

/-- `L` is a Sperner labelling on `T.toSimplexTriangulation2D` iff it is on `T`. -/
theorem SimplexTriangulation.isSpernerLabelling_toSimplexTriangulation2D_iff
    {T : SimplexTriangulation 2} {π : Equiv.Perm (Fin 3)} {L : (Fin 3 → ℝ) → Fin 3} :
    T.toSimplexTriangulation2D.IsSpernerLabelling π L ↔ T.IsSpernerLabelling π L := by
  rw [SimplexTriangulation2D.isSpernerLabelling_iff, SimplexTriangulation.isSpernerLabelling_iff,
    SimplexTriangulation.simplexVertex_two_eq]; rfl

end Bridges2D

end Geometry
