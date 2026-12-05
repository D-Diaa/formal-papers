/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.Polytope.McMullenUpperBound.VertexPulling
public import PaperLib.Geometry.Convex.Polytope.UpperBound

import Mathlib.Analysis.LocallyConvex.Separation
import PaperLib.Geometry.Convex.Polytope.SimpleApprox

/-!
# McMullen's Asymptotic Upper Bound Theorem for All Faces of Convex Polytopes

This module establishes McMullen's asymptotic Upper Bound Theorem ($O_d(n^{\lfloor d/2 \rfloor})$)
for the total number of faces of all dimensions of compact convex polytopes in finite-dimensional
real inner product spaces, covering both $\mathcal{V}$-polytopes (convex hulls of $n \ge 1$ points)
and bounded $\mathcal{H}$-polytopes (bounded intersections of $m \ge 1$ closed affine half-spaces),
all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Total-face bounds for simplicial, $\mathcal{V}$-, and $\mathcal{H}$-polytopes**
  (`PaperLib.Convex.ncard_isFace_le_of_isSimplicialPolytope`,
  `PaperLib.Convex.mcmullen_upperBound_vPolytope`,
  `PaperLib.Convex.mcmullen_upperBound_hPolytope`,
  `PaperLib.Convex.mcmullen_upperBound_euclidean`):
  via facet containment and Seidel's facet upper bound (`Convex.ncard_isFacet_convexHull_le`) in the
  primal case, and via polar duality (`Convex.dualFaceOrderIsoOfZeroMemInterior`) and the
  one-sided bipolar theorem in the bounded $\mathcal{H}$-polytope case.
- **Concrete witnesses on $\mathbb{R}^2$** (`PaperLib.Convex.symmUnitCube_two_faceCount_bound`,
  `PaperLib.Convex.not_isCompact_halfspace_fin_two`): the symmetric unit square $[-1, 1]^2$
  with $10 \le 18 \cdot 4^{\lfloor 2/2 \rfloor} = 72$ faces, and an unbounded half-space sharpness
  witness.

## Main results

- `PaperLib.Convex.ncard_isFace_le_of_isSimplicialPolytope`
- `PaperLib.Convex.mcmullen_upperBound_vPolytope`
- `PaperLib.Convex.mcmullen_upperBound_hPolytope`
- `PaperLib.Convex.mcmullen_upperBound_euclidean`
- `PaperLib.Convex.symmUnitCube_two_faceCount_bound`,
  `PaperLib.Convex.not_isCompact_halfspace_fin_two`

## References

- P. McMullen, *The maximum numbers of faces of a convex polytope*, Mathematika **17** (1970),
  179–184, `doi:10.1112/S0025579300002850`.
- R. Seidel, *The upper bound theorem for polytopes: an easy proof of its asymptotic version*,
  Computational Geometry **5** (1995), 115–116, `doi:10.1016/0925-7721(95)00013-Y`.
- B. Grünbaum, *Convex Polytopes*, 2nd ed., Graduate Texts in Mathematics **221**, Springer, 2003,
  `doi:10.1007/978-1-4613-0019-9`, ISBN `978-0-387-40409-7`.
- G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics **152**, Springer, 1995,
  `doi:10.1007/978-1-4613-8431-1`, ISBN `0-387-94365-X`.
-/

public section

open Set Filter Topology Convex
open scoped Pointwise RealInnerProductSpace

namespace PaperLib.Convex

section MainTheorems

private lemma faceCount_eq_ncard {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Set E) (j : ℕ) :
    faceCount P j = {F : Set E | IsKFace P j F}.ncard := by
  rw [faceCount_def, Set.ncard_def]
  exact Nat.card_congr ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma mcmullenUpperBoundConst_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    mcmullenUpperBoundConst d₁ ≤ mcmullenUpperBoundConst d₂ := by
  rw [mcmullenUpperBoundConst_def, mcmullenUpperBoundConst_def]; gcongr

private lemma mcmullenUpperBoundConst_pos (d : ℕ) : 2 ≤ mcmullenUpperBoundConst d := by
  rw [mcmullenUpperBoundConst_def]; omega

/-- **Total face count of a simplicial polytope via facets**: in a finite-dimensional real inner
product space of dimension `k ≥ 1`, any full-dimensional simplicial convex polytope `Q` satisfies
`|\mathcal{F}(Q)| ≤ 2 + 2 ^ k * seidelBound k |ext(Q)| ≤ C_UBT k * max 1 |ext(Q)| ^ (k / 2)`. -/
theorem ncard_isFace_le_of_isSimplicialPolytope {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (_hE : 1 ≤ Module.finrank ℝ E)
    {Q : Set E} (hQ : IsSimplicialPolytope Q) (hQint : (interior Q).Nonempty) :
    {F : Set E | IsFace Q F}.ncard ≤
      2 + 2 ^ (Module.finrank ℝ E) *
        Convex.seidelBound (Module.finrank ℝ E) (Q.extremePoints ℝ).ncard ∧
    {F : Set E | IsFace Q F}.ncard ≤
      mcmullenUpperBoundConst (Module.finrank ℝ E) *
        (max 1 (Q.extremePoints ℝ).ncard) ^ (Module.finrank ℝ E / 2) := by
  classical
  let k : ℕ := Module.finrank ℝ E; let V : Finset E := hQ.isPolytope.extremePoints_finite.toFinset
  have hV_coe : (V : Set E) = Q.extremePoints ℝ := hQ.isPolytope.extremePoints_finite.coe_toFinset
  have hQV : Q = convexHull ℝ (V : Set E) :=
    by rw [hV_coe]; exact hQ.isPolytope.convexHull_extremePoints
  have hm_eq : V.card = (Q.extremePoints ℝ).ncard := by rw [← hV_coe, Set.ncard_coe_finset]
  let facetsFin : Finset (Set E) :=
    (hQ.isPolytope.finite_faces.subset (t := {H : Set E | IsFacet Q H}) fun _ h ↦ h.1).toFinset
  have hfacets_coe : (facetsFin : Set (Set E)) = {H : Set E | IsFacet Q H} :=
    by ext H; simp [facetsFin]
  let subFaces : Finset (Set E) := facetsFin.biUnion fun H ↦
    (V.filter fun z ↦ z ∈ H).powerset.image fun S : Finset E ↦ convexHull ℝ (S : Set E)
  have hfaces_sub : {F : Set E | IsFace Q F} ⊆ insert ∅ (insert Q (subFaces : Set (Set E))) := by
    intro F hF
    by_cases h1 : F = ∅; · exact Or.inl h1
    by_cases h2 : F = Q; · exact Or.inr (Or.inl h2)
    obtain ⟨H, hH, hFH⟩ :=
      exists_isFacet_superset hQ.isPolytope hF (Set.nonempty_iff_ne_empty.mpr h1) h2
    refine Or.inr (Or.inr (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨H, by simpa [facetsFin] using hH, Finset.mem_image.mpr ⟨V.filter fun z ↦ z ∈ F,
        Finset.mem_powerset.mpr fun z hz ↦ ?_, ?_⟩⟩)))
    · have hz' := Finset.mem_filter.mp hz; exact Finset.mem_filter.mpr ⟨hz'.1, hFH hz'.2⟩
    · have hcoe : ((V.filter fun z ↦ z ∈ F : Finset E) : Set E) = Q.extremePoints ℝ ∩ F := by
        ext z; simp [← Finset.mem_coe, hV_coe]
      rw [hcoe]; exact (hF.eq_convexHull_extremePoints hQ.isPolytope).symm
  have hQ_dim : affineDim Q = k := by
    rw [affineDim_def, ← direction_affineSpan, Convex.isFullDimensional_iff.mp
      (hQ.isPolytope.convex.interior_nonempty_iff_affineSpan_eq_top.mp hQint),
      AffineSubspace.direction_top, finrank_top]
  have hcard_subFaces : subFaces.card ≤ facetsFin.card * 2 ^ k := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ H ∈ facetsFin, ((V.filter fun z ↦ z ∈ H).powerset.image fun S : Finset E ↦
            convexHull ℝ (S : Set E)).card
        ≤ ∑ H ∈ facetsFin, 2 ^ k := Finset.sum_le_sum fun H hH ↦ ?_
      _ = facetsFin.card * 2 ^ k := by simp
    have hH' : IsFacet Q H := by simpa [facetsFin] using hH
    have hV_H_coe : ((V.filter fun z ↦ z ∈ H : Finset E) : Set E) = H.extremePoints ℝ := by
      rw [hH'.1.extremePoints_eq]; ext z; simp [← Finset.mem_coe, hV_coe]
    have hcard_VH : (V.filter fun z ↦ z ∈ H).card = k := by
      have h1 := hQ.ncard_extremePoints_of_isFacet hH'; have h2 := hH'.2.2.2
      rw [← affineDim_def] at h1; rw [hQ_dim] at h2
      rw [← Set.ncard_coe_finset, hV_H_coe, h1]; omega
    exact Finset.card_image_le.trans (by rw [Finset.card_powerset, hcard_VH])
  have hncard_le_facets : {F : Set E | IsFace Q F}.ncard ≤ 2 + 2 ^ k * facetsFin.card := by
    have h1 := Set.ncard_le_ncard hfaces_sub ((subFaces.finite_toSet.insert Q).insert ∅)
    have h2 :
        (insert (∅ : Set E) (insert Q (subFaces : Set (Set E)))).ncard ≤ 2 + subFaces.card := by
      have ha := Set.ncard_insert_le (∅ : Set E) (insert Q (subFaces : Set (Set E)))
      have hb := Set.ncard_insert_le Q (subFaces : Set (Set E))
      rw [Set.ncard_coe_finset] at hb; omega
    linarith [mul_comm facetsFin.card (2 ^ k)]
  have hfacets_le : facetsFin.card ≤ Convex.seidelBound k (Q.extremePoints ℝ).ncard := by
    rw [← Set.ncard_coe_finset, hfacets_coe, ← hm_eq]
    simpa [hQV] using Convex.ncard_isFacet_convexHull_le V
  have hb1 : {F : Set E | IsFace Q F}.ncard ≤
      2 + 2 ^ k * Convex.seidelBound k (Q.extremePoints ℝ).ncard :=
    hncard_le_facets.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2 ^ k) hfacets_le) 2)
  have hb2 : {F : Set E | IsFace Q F}.ncard ≤
      mcmullenUpperBoundConst k * (max 1 (Q.extremePoints ℝ).ncard) ^ (k / 2) := by
    have hseid := Convex.seidelBound_le_mul_pow k (Q.extremePoints ℝ).ncard
    have hpow_ge : 1 ≤ (max 1 (Q.extremePoints ℝ).ncard) ^ (k / 2) :=
      Nat.one_le_pow _ _ (by positivity)
    calc {F : Set E | IsFace Q F}.ncard
        ≤ 2 + 2 ^ k * Convex.seidelBound k (Q.extremePoints ℝ).ncard := hb1
      _ ≤ 2 * (max 1 (Q.extremePoints ℝ).ncard) ^ (k / 2) +
          2 ^ k * (2 * (k / 2 + 1) * (max 1 (Q.extremePoints ℝ).ncard) ^ (k / 2)) :=
          add_le_add (by nlinarith) (Nat.mul_le_mul_left _ hseid)
      _ = mcmullenUpperBoundConst k * (max 1 (Q.extremePoints ℝ).ncard) ^ (k / 2) := by
          rw [mcmullenUpperBoundConst_def]; ring
  exact ⟨hb1, hb2⟩

private lemma sum_faceCount_le_ncard_isFace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) {P : Set E} (hP : IsPolytope P) :
    ∑ j ∈ Finset.range (d + 1), faceCount P j ≤ {F : Set E | IsFace P F}.ncard := by
  classical
  let allF : Finset (Set E) := hP.finite_faces.toFinset
  have hallF_coe : allF.card = {F : Set E | IsFace P F}.ncard := by
    rw [← Set.ncard_coe_finset]; simp [allF]
  have hle_j (j : ℕ) : faceCount P j = (allF.filter fun F ↦ IsKFace P j F).card := by
    have hcoe : ((allF.filter fun F ↦ IsKFace P j F : Finset (Set E)) : Set (Set E)) =
        {F : Set E | IsKFace P j F} := by ext F; simp [allF, isKFace_iff]
    rw [faceCount_eq_ncard, ← hcoe, Set.ncard_coe_finset]
  have hsum_eq : ∑ j ∈ Finset.range (d + 1), faceCount P j =
      ((Finset.range (d + 1)).biUnion fun j ↦ allF.filter fun F ↦ IsKFace P j F).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun j _ ↦ hle_j j
    · intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro F hF₁ hF₂
      rw [Finset.mem_filter] at hF₁ hF₂; exact hne (hF₁.2.2.2.symm.trans hF₂.2.2.2)
  rw [← hallF_coe, hsum_eq]
  refine Finset.card_le_card fun F hF ↦ ?_
  obtain ⟨j, _, hjF⟩ := Finset.mem_biUnion.mp hF; exact (Finset.mem_filter.mp hjF).1

private lemma ncard_isFace_le_two_of_affineDim_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E} (hPne : P.Nonempty)
    (hk0 : affineDim P = 0) : {F : Set E | IsFace P F}.ncard ≤ 2 := by
  have hsub : P.Subsingleton := affineDim_eq_zero_iff_subsingleton.mp hk0
  obtain ⟨p₀, hp₀⟩ := hPne
  have hP_eq : P = {p₀} :=
    Subset.antisymm (fun x hx ↦ hsub hx hp₀) (Set.singleton_subset_iff.mpr hp₀)
  have hfaces_sub : {F : Set E | IsFace P F} ⊆ {∅, {p₀}} := fun F hF ↦ by
    by_cases hFe : F = ∅; · exact Or.inl hFe
    right; rw [← hP_eq]; exact Subset.antisymm hF.subset fun x hx ↦ by
      obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hFe; rw [hsub hx (hF.subset hy)]; exact hy
  exact (Set.ncard_le_ncard hfaces_sub (by simp)).trans ((Set.ncard_insert_le _ _).trans (by simp))

private lemma not_isBounded_of_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {u : E} (hu : u ≠ 0) (hray : ∀ t : ℝ, 0 < t → t • u ∈ P) :
    ¬ Bornology.IsBounded P := fun hbd ↦ by
  obtain ⟨R, hR⟩ := hbd.exists_norm_le
  have hR_nn : 0 ≤ R := (norm_nonneg _).trans (hR _ (hray 1 zero_lt_one))
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have ht_pos : 0 < (R + 1) / ‖u‖ := div_pos (by linarith) hu_pos
  have hle := hR _ (hray ((R + 1) / ‖u‖) ht_pos)
  rw [norm_smul, Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ _ hu_pos.ne'] at hle; linarith

/-- **McMullen's Asymptotic Upper Bound Theorem for $\mathcal{V}$-Polytopes**: for any
`d : ℕ`, finite-dimensional real inner product space `E` with `Module.finrank ℝ E ≤ d`, and
nonempty finite set `S : Finset E` (`1 ≤ S.card`), the polytope `P = convexHull ℝ ↑S` is compact,
has finitely many faces, and satisfies `|\mathcal{F}(P)| ≤ C_UBT d * S.card ^ (d / 2)` and
`∑ j ≤ d, f_j(P) ≤ C_UBT d * S.card ^ (d / 2)`. -/
theorem mcmullen_upperBound_vPolytope {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E ≤ d)
    {S : Finset E} (hS : 1 ≤ S.card) :
    IsCompact (convexHull ℝ (S : Set E)) ∧
      {F : Set E | IsFace (convexHull ℝ (S : Set E)) F}.Finite ∧
      {F : Set E | IsFace (convexHull ℝ (S : Set E)) F}.ncard ≤
        mcmullenUpperBoundConst d * S.card ^ (d / 2) ∧
      ∑ j ∈ Finset.range (d + 1), faceCount (convexHull ℝ (S : Set E)) j ≤
        mcmullenUpperBoundConst d * S.card ^ (d / 2) := by
  let P : Set E := convexHull ℝ (S : Set E); have hP : IsPolytope P := ⟨S, rfl⟩
  obtain ⟨p₀, hp₀S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hp₀P : p₀ ∈ P := subset_convexHull ℝ (S : Set E) hp₀S
  have hnc_bound : {F : Set E | IsFace P F}.ncard ≤
      mcmullenUpperBoundConst d * S.card ^ (d / 2) := by
    by_cases hk0 : affineDim P = 0
    · have h1 := ncard_isFace_le_two_of_affineDim_eq_zero ⟨p₀, hp₀P⟩ hk0
      have h2 := mcmullenUpperBoundConst_pos d
      have h3 : 1 ≤ S.card ^ (d / 2) := Nat.one_le_pow _ _ (by omega); nlinarith
    · have hk1 : 1 ≤ affineDim P := Nat.pos_of_ne_zero hk0
      obtain ⟨hVdim, hS₀_fin, hS₀_card, hP₀_eq, hP₀_poly, hP₀_int, -, -, hnc_eq, -⟩ :=
        affineSpan_reduction_faces rfl hk1 hp₀P
      let V : Submodule ℝ E := vectorSpan ℝ P; let P₀ : Set V := {v : V | p₀ + (v : E) ∈ P}
      have hk_le_d : Module.finrank ℝ V ≤ d := hVdim ▸ (Submodule.finrank_le V).trans hdim
      have hV_pos : 1 ≤ Module.finrank ℝ V := hVdim ▸ hk1
      obtain ⟨Q, hQ_simp, hQ_int, hQ_ext_card, -, hQ_nc_le⟩ :=
        exists_isSimplicialPolytope_faceCount_ge hV_pos hP₀_poly hP₀_int
      have hQ_bound := (ncard_isFace_le_of_isSimplicialPolytope hV_pos hQ_simp hQ_int).2
      have hP₀_ext_le : (P₀.extremePoints ℝ).ncard ≤ S.card := by
        dsimp [P₀]; rw [← hS₀_card, hP₀_eq]
        exact Set.ncard_le_ncard extremePoints_convexHull_subset hS₀_fin
      have hmax_eq : max 1 (Q.extremePoints ℝ).ncard ≤ S.card :=
        max_le hS (hQ_ext_card ▸ hP₀_ext_le)
      calc {F : Set E | IsFace P F}.ncard = {F₀ : Set V | IsFace P₀ F₀}.ncard := hnc_eq
        _ ≤ {F' : Set V | IsFace Q F'}.ncard := hQ_nc_le
        _ ≤ mcmullenUpperBoundConst (Module.finrank ℝ V) *
              (max 1 (Q.extremePoints ℝ).ncard) ^ (Module.finrank ℝ V / 2) := hQ_bound
        _ ≤ mcmullenUpperBoundConst d * S.card ^ (d / 2) :=
            mul_le_mul (mcmullenUpperBoundConst_mono hk_le_d)
              ((Nat.pow_le_pow_left hmax_eq _).trans
                (Nat.pow_le_pow_right hS (Nat.div_le_div_right hk_le_d)))
              (by positivity) (by positivity)
  exact ⟨hP.isCompact, hP.finite_faces, hnc_bound,
    (sum_faceCount_le_ncard_isFace d hP).trans hnc_bound⟩

/-- **McMullen's Asymptotic Upper Bound Theorem for Bounded $\mathcal{H}$-Polytopes**: for any
`d : ℕ`, finite-dimensional real inner product space `E` with `Module.finrank ℝ E ≤ d`, nonempty
finite index type `ι` (`1 ≤ Fintype.card ι`), and bounded intersection
`P = ⋂ i : ι, {x : E | ⟪a i, x⟫ ≤ b i}`, `P` is a compact convex polytope with finitely many
faces, satisfying `|\mathcal{F}(P)| ≤ C_UBT d * (Fintype.card ι) ^ (d / 2)` and
`∑ j ≤ d, f_j(P) ≤ C_UBT d * (Fintype.card ι) ^ (d / 2)`. -/
theorem mcmullen_upperBound_hPolytope {d : ℕ} {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E ≤ d)
    [Fintype ι] (hι : 1 ≤ Fintype.card ι) (a : ι → E) (b : ι → ℝ)
    (hbd : Bornology.IsBounded (⋂ i : ι, {x : E | ⟪a i, x⟫ ≤ b i})) :
    IsCompact (⋂ i : ι, {x : E | ⟪a i, x⟫ ≤ b i}) ∧
      IsPolytope (⋂ i : ι, {x : E | ⟪a i, x⟫ ≤ b i}) ∧
      {F : Set E | IsFace (⋂ i : ι, {x : E | ⟪a i, x⟫ ≤ b i}) F}.Finite ∧
      {F : Set E | IsFace (⋂ i : ι, {x : E | ⟪a i, x⟫ ≤ b i}) F}.ncard ≤
        mcmullenUpperBoundConst d * (Fintype.card ι) ^ (d / 2) ∧
      ∑ j ∈ Finset.range (d + 1),
        faceCount (⋂ i : ι, {x : E | ⟪a i, x⟫ ≤ b i}) j ≤
          mcmullenUpperBoundConst d * (Fintype.card ι) ^ (d / 2) := by
  classical
  let P : Set E := ⋂ i : ι, {x : E | ⟪a i, x⟫ ≤ b i}
  have hP_comp : IsCompact P := Metric.isCompact_of_isClosed_isBounded
    (isClosed_iInter fun i ↦ isClosed_le (innerSL ℝ (a i)).continuous continuous_const) hbd
  by_cases hPne : P.Nonempty
  · have hP_cp : IsCompactPolyhedron P := by
      rw [isCompactPolyhedron_iff_exists_halfspace]
      refine ⟨hPne, hP_comp, Fintype.card ι, fun k ↦ innerSL ℝ (a ((Fintype.equivFin ι).symm k)),
        fun k ↦ b ((Fintype.equivFin ι).symm k), ?_⟩
      ext x; simp only [P, Set.mem_iInter, Set.mem_ofPred_eq,
        ContinuousLinearMap.supportingHalfspace_def, innerSL_apply_apply]
      exact ⟨fun hx k ↦ hx _, fun hx i ↦ by simpa using hx (Fintype.equivFin ι i)⟩
    have hP_poly : IsPolytope P := (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hP_cp).2
    have hnc_bound : {F : Set E | IsFace P F}.ncard ≤
        mcmullenUpperBoundConst d * (Fintype.card ι) ^ (d / 2) := by
      by_cases hk0 : affineDim P = 0
      · have h1 := ncard_isFace_le_two_of_affineDim_eq_zero hPne hk0
        have h2 := mcmullenUpperBoundConst_pos d
        have h3 : 1 ≤ (Fintype.card ι) ^ (d / 2) := Nat.one_le_pow _ _ (by omega); nlinarith
      · have hk1 : 1 ≤ affineDim P := Nat.pos_of_ne_zero hk0
        obtain ⟨S, hPS⟩ := hP_poly; obtain ⟨p₀, hp₀⟩ := hPne
        obtain ⟨hVdim, -, -, -, hP₀_poly, hP₀_int, -, -, hnc_eq, -⟩ :=
          affineSpan_reduction_faces hPS.symm hk1 hp₀
        let V : Submodule ℝ E := vectorSpan ℝ P; let P₀ : Set V := {v : V | p₀ + (v : E) ∈ P}
        obtain ⟨q₀, hq₀_int⟩ := hP₀_int
        let T : V ≃ᵃ[ℝ] V := AffineEquiv.vaddConst ℝ (-q₀); let P₁ : Set V := T '' P₀
        have hT_coe (y : V) : T y = -q₀ +ᵥ y := by simp [T, vadd_eq_add, add_comm]
        have hP₁_vadd : P₁ = (-q₀) +ᵥ P₀ := by
          ext y; simp only [P₁, Set.mem_image, Set.mem_vadd_set_iff_neg_vadd_mem, hT_coe]
          exact ⟨by rintro ⟨x, hx, rfl⟩; simpa [vadd_eq_add] using hx,
            fun hy ↦ ⟨q₀ + y, by simpa [vadd_eq_add] using hy, by simp [vadd_eq_add]⟩⟩
        have h0_P₁ : (0 : V) ∈ interior P₁ := by
          have himg := (Homeomorph.vadd (-q₀)).image_interior P₀
          change (-q₀) +ᵥ interior P₀ = interior ((-q₀) +ᵥ P₀) at himg
          have hmem : (-q₀) +ᵥ q₀ ∈ (-q₀) +ᵥ interior P₀ := Set.vadd_mem_vadd_set hq₀_int
          rw [vadd_eq_add, neg_add_cancel] at hmem; rw [hP₁_vadd, ← himg]; exact hmem
        have hP₁_poly : IsPolytope P₁ := hP₀_poly.image_affineEquiv T
        have hP₁_nc : {F₀ : Set V | IsFace P₀ F₀}.ncard = {F₁ : Set V | IsFace P₁ F₁}.ncard := by
          have hTT' (F₁ : Set V) : T '' (T.symm '' F₁) = F₁ := by
            rw [← Set.image_comp]; simp only [Function.comp_def, AffineEquiv.apply_symm_apply]
            exact Set.image_id' F₁
          exact Set.BijOn.ncard_eq ⟨fun _ hF₀ ↦ hF₀.image_affineEquiv T,
            fun _ _ _ _ heq ↦ T.injective.image_injective heq,
            fun F₁ hF₁ ↦ ⟨T.symm '' F₁,
              (isFace_image_affineEquiv_iff T P₀ _).mp (by rw [hTT']; exact hF₁), hTT' F₁⟩⟩
        let πV : E →L[ℝ] V := V.starProjection.codRestrict V V.starProjection_apply_mem
        let a' : ι → V := fun i ↦ πV (a i); let b' : ι → ℝ := fun i ↦ b i - ⟪a i, p₀ + (q₀ : E)⟫
        have hπV_inner (z : E) (y : V) : ⟪πV z, y⟫ = ⟪z, (y : E)⟫ := by
          have h0 : ⟪z - V.starProjection z, (y : E)⟫ = 0 := by
            rw [real_inner_comm]
            exact (Submodule.mem_orthogonal V _).mp
              (V.sub_starProjection_mem_orthogonal z) (y : E) y.2
          change ⟪V.starProjection z, (y : E)⟫ = ⟪z, (y : E)⟫
          rw [← sub_eq_zero, ← inner_sub_left, ← neg_sub z (V.starProjection z), inner_neg_left, h0,
            neg_zero]
        have hP₁_eq : P₁ = ⋂ i : ι, {y : V | ⟪a' i, y⟫ ≤ b' i} := by
          rw [hP₁_vadd]; ext y
          simp only [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, P₀, Set.mem_ofPred_eq,
            Set.mem_iInter, P, vadd_eq_add, Submodule.coe_add, ← add_assoc]
          refine forall_congr' fun i ↦ ?_; dsimp [b']
          change ⟪a i, p₀ + ↑q₀ + ↑y⟫ ≤ b i ↔ ⟪a' i, y⟫ ≤ b i - ⟪a i, p₀ + ↑q₀⟫
          rw [inner_add_right, ← hπV_inner (a i) y]; constructor <;> intro <;> linarith
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : V) h0_P₁
        have hb'_nonneg (i : ι) : 0 ≤ b' i := by
          have h0_in : (0 : V) ∈ P₁ := interior_subset h0_P₁
          rw [hP₁_eq, Set.mem_iInter] at h0_in; simpa using h0_in i
        have hb'_pos (i : ι) (hai : a' i ≠ 0) : 0 < b' i := by
          have ha_pos : 0 < ‖a' i‖ := norm_pos_iff.mpr hai
          let y : V := (δ / (2 * ‖a' i‖)) • a' i
          have hy_norm : ‖y‖ = δ / 2 := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp [ha_pos.ne']
          have hy_P₁ : y ∈ P₁ := interior_subset
            (hδ_ball (by rw [Metric.mem_ball, dist_zero_right, hy_norm]; linarith))
          rw [hP₁_eq, Set.mem_iInter] at hy_P₁
          have hle := hy_P₁ i; dsimp [y] at hle
          rw [inner_smul_right, real_inner_self_eq_norm_sq,
            show ‖(a' i : E)‖ = ‖a' i‖ from rfl] at hle
          have hpos : 0 < (δ / (2 * ‖a' i‖)) * ‖a' i‖ ^ 2 := by positivity
          linarith
        let ι' : Finset ι := Finset.univ.filter fun i ↦ a' i ≠ 0
        have hV_nontriv : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hVdim]; omega)
        have hP₁_bdd : Bornology.IsBounded P₁ := hP₁_poly.isCompact.isBounded
        have hι'_ne : ι'.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have ha'_zero (i : ι) : a' i = 0 := by
            by_contra hne; have : i ∈ ι' := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
            rw [hemp] at this; exact Finset.notMem_empty i this
          have hP₁_univ : P₁ = Set.univ := by
            rw [hP₁_eq]; ext y
            simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            intro i; simp [ha'_zero i, hb'_nonneg i]
          obtain ⟨w, hw⟩ := exists_ne (0 : V)
          exact not_isBounded_of_ray hw (fun t _ ↦ hP₁_univ ▸ Set.mem_univ _) hP₁_bdd
        let S' : Finset V := ι'.image fun i ↦ (b' i)⁻¹ • a' i
        have hS'_card : 1 ≤ S'.card := by
          obtain ⟨i₀, hi₀⟩ := hι'_ne
          exact Finset.card_pos.mpr ⟨_, Finset.mem_image.mpr ⟨i₀, hi₀, rfl⟩⟩
        have hS'_le_ι : S'.card ≤ Fintype.card ι :=
          Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
        have hP₁_polar : P₁ = InnerProductSpace.oneSidedPolar (S' : Set V) := by
          rw [hP₁_eq]; ext y
          simp only [Set.mem_iInter, Set.mem_ofPred_eq, InnerProductSpace.mem_oneSidedPolar,
            Finset.mem_coe]
          refine ⟨fun hy z hz ↦ ?_, fun hy i ↦ ?_⟩
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
            rw [inner_smul_left, conj_trivial]
            rw [inv_mul_le_iff₀ (hb'_pos i (Finset.mem_filter.mp hi).2), mul_one]; exact hy i
          · by_cases hai : a' i = 0; · simp [hai, hb'_nonneg i]
            have hle := hy ((b' i)⁻¹ • a' i)
              (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩, rfl⟩)
            rw [inner_smul_left, conj_trivial] at hle
            rwa [inv_mul_le_iff₀ (hb'_pos i hai), mul_one] at hle
        let Q' : Set V := convexHull ℝ (S' : Set V)
        have hQ'_poly : IsPolytope Q' := ⟨S', rfl⟩
        have hQ'_polar : InnerProductSpace.oneSidedPolar Q' = P₁ := by
          rw [hP₁_polar]; exact InnerProductSpace.oneSidedPolar_convexHull (S' : Set V)
        have h0_Q' : (0 : V) ∈ Q' := by
          by_contra h0n
          obtain ⟨f, α, h0_lt, hf_sep⟩ := geometric_hahn_banach_point_closed
            (convex_convexHull ℝ (S' : Set V)) hQ'_poly.isCompact.isClosed h0n
          rw [map_zero] at h0_lt; let u : V := (InnerProductSpace.toDual ℝ V).symm f
          have hu_lt (z : V) (hz : z ∈ S') : ⟪z, -u⟫ < 0 := by
            have hfu : f z = ⟪u, z⟫ := InnerProductSpace.toDual_symm_apply.symm
            rw [inner_neg_right, real_inner_comm]
            linarith [hf_sep z (subset_convexHull ℝ (S' : Set V) hz)]
          have hu_ne : -u ≠ 0 := fun h0 ↦ by
            obtain ⟨z, hz⟩ := Finset.card_pos.mp hS'_card; have := hu_lt z hz; simp [h0] at this
          exact not_isBounded_of_ray hu_ne (fun t ht ↦ by
            rw [hP₁_polar, InnerProductSpace.mem_oneSidedPolar]; intro z hz
            rw [inner_smul_right]; linarith [mul_neg_of_pos_of_neg ht (hu_lt z hz)]) hP₁_bdd
        have hP₁_dual : InnerProductSpace.oneSidedPolar P₁ = Q' := by
          rw [← hQ'_polar]
          exact InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex
            hQ'_poly.isCompact.isClosed (convex_convexHull ℝ _) h0_Q'
        have hP₁_dual_nc :
            {F₁ : Set V | IsFace P₁ F₁}.ncard = {F₂ : Set V | IsFace Q' F₂}.ncard := by
          rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
          refine Nat.card_congr (((dualFaceOrderIsoOfZeroMemInterior hP₁_poly h0_P₁).toEquiv.trans
            (@OrderDual.ofDual _)).trans ?_)
          exact ⟨fun ⟨F, hF⟩ ↦ ⟨F, hP₁_dual ▸ hF⟩, fun ⟨F, hF⟩ ↦ ⟨F, hP₁_dual.symm ▸ hF⟩,
            fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
        have hk_le_d : Module.finrank ℝ V ≤ d := hVdim ▸ (Submodule.finrank_le V).trans hdim
        obtain ⟨-, -, hQ'_nc, -⟩ := mcmullen_upperBound_vPolytope hk_le_d hS'_card
        calc {F : Set E | IsFace P F}.ncard = {F₀ : Set V | IsFace P₀ F₀}.ncard := hnc_eq
          _ = {F₁ : Set V | IsFace P₁ F₁}.ncard := hP₁_nc
          _ = {F₂ : Set V | IsFace Q' F₂}.ncard := hP₁_dual_nc
          _ ≤ mcmullenUpperBoundConst d * S'.card ^ (d / 2) := hQ'_nc
          _ ≤ mcmullenUpperBoundConst d * (Fintype.card ι) ^ (d / 2) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS'_le_ι _)
    exact ⟨hP_comp, hP_poly, hP_poly.finite_faces, hnc_bound,
      (sum_faceCount_le_ncard_isFace d hP_poly).trans hnc_bound⟩
  · have hP_emp : P = ∅ := Set.not_nonempty_iff_eq_empty.mp hPne
    have hP_poly : IsPolytope P := ⟨∅, by simp [hP_emp]⟩
    have hfaces : {F : Set E | IsFace P F} = {∅} := by
      ext F; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hF ↦ Subset.antisymm (hP_emp ▸ hF.subset) (Set.empty_subset F),
        fun hF ↦ hF ▸ isFace_empty P⟩
    have hnc_bound : {F : Set E | IsFace P F}.ncard ≤
        mcmullenUpperBoundConst d * (Fintype.card ι) ^ (d / 2) := by
      rw [hfaces, Set.ncard_singleton]; have h1 := mcmullenUpperBoundConst_pos d
      have h2 : 1 ≤ (Fintype.card ι) ^ (d / 2) := Nat.one_le_pow _ _ (by omega); nlinarith
    exact ⟨hP_comp, hP_poly, hfaces ▸ Set.finite_singleton _, hnc_bound,
      (sum_faceCount_le_ncard_isFace d hP_poly).trans hnc_bound⟩

/-- **McMullen's Asymptotic Upper Bound Theorem on `EuclideanSpace ℝ (Fin d)`**: for every `d ≥ 2`,
the explicit constant `C = mcmullenUpperBoundConst d` bounds both `|{F | IsFace P F}|` and
`∑ j ≤ d, f_j(P)` by `C * n ^ (d / 2)` for `n`-point $\mathcal{V}$-polytopes (`n ≥ 1`) and by
`C * m ^ (d / 2)` for bounded `m`-half-space $\mathcal{H}$-polytopes (`m ≥ 1`). -/
theorem mcmullen_upperBound_euclidean (d : ℕ) (_hd : 2 ≤ d) :
    ∃ C : ℕ, C = mcmullenUpperBoundConst d ∧
      (∀ (S : Finset (EuclideanSpace ℝ (Fin d))), 1 ≤ S.card →
        IsCompact (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) ∧
          {F : Set (EuclideanSpace ℝ (Fin d)) |
            IsFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) F}.Finite ∧
          {F : Set (EuclideanSpace ℝ (Fin d)) |
            IsFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) F}.ncard ≤
              C * S.card ^ (d / 2) ∧
          ∑ j ∈ Finset.range (d + 1),
            faceCount (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) j ≤
              C * S.card ^ (d / 2)) ∧
      (∀ {ι : Type*} [Fintype ι], 1 ≤ Fintype.card ι →
        ∀ (ℓ : ι → StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (b : ι → ℝ),
          Bornology.IsBounded (⋂ i : ι, {x : EuclideanSpace ℝ (Fin d) | ℓ i x ≤ b i}) →
          IsCompact (⋂ i : ι, {x : EuclideanSpace ℝ (Fin d) | ℓ i x ≤ b i}) ∧
            IsPolytope (⋂ i : ι, {x : EuclideanSpace ℝ (Fin d) | ℓ i x ≤ b i}) ∧
            {F : Set (EuclideanSpace ℝ (Fin d)) |
              IsFace (⋂ i : ι, {x : EuclideanSpace ℝ (Fin d) | ℓ i x ≤ b i}) F}.Finite ∧
            {F : Set (EuclideanSpace ℝ (Fin d)) |
              IsFace (⋂ i : ι, {x : EuclideanSpace ℝ (Fin d) | ℓ i x ≤ b i}) F}.ncard ≤
                C * (Fintype.card ι) ^ (d / 2) ∧
            ∑ j ∈ Finset.range (d + 1),
              faceCount (⋂ i : ι, {x : EuclideanSpace ℝ (Fin d) | ℓ i x ≤ b i}) j ≤
                C * (Fintype.card ι) ^ (d / 2)) := by
  refine ⟨mcmullenUpperBoundConst d, rfl, fun S hS ↦ mcmullen_upperBound_vPolytope (by simp) hS,
    fun {ι} _ hι ℓ b hbd ↦ ?_⟩
  let a : ι → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (ℓ i)
  have hP_eq : (⋂ i : ι, {x : EuclideanSpace ℝ (Fin d) | ℓ i x ≤ b i}) =
      ⋂ i : ι, {x : EuclideanSpace ℝ (Fin d) | ⟪a i, x⟫ ≤ b i} := by
    ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    refine forall_congr' fun i ↦ ?_
    rw [show ⟪a i, x⟫ = ℓ i x from InnerProductSpace.toDual_symm_apply]
  rw [hP_eq]; exact mcmullen_upperBound_hPolytope (by simp) hι a b (hP_eq ▸ hbd)

end MainTheorems

/-! ### 4. Concrete witnesses -/

section Witnesses

/-- **Planar square witness**: in `EuclideanSpace ℝ (Fin 2)`, `mcmullenUpperBoundConst 2 = 18`
and the symmetric unit square `symmUnitCube 2 = [-1, 1]^2` (`4` vertices, `4` edges, `1` full
face, `1` empty face) has `10 ≤ 18 * 4 ^ (2 / 2) = 72` total faces. -/
theorem symmUnitCube_two_faceCount_bound :
    mcmullenUpperBoundConst 2 = 18 ∧ faceCount (symmUnitCube 2) 0 = 4 ∧
      faceCount (symmUnitCube 2) 1 = 4 ∧ faceCount (symmUnitCube 2) 2 = 1 ∧
      {F : Set (EuclideanSpace ℝ (Fin 2)) | IsFace (symmUnitCube 2) F}.ncard = 10 ∧
      {F : Set (EuclideanSpace ℝ (Fin 2)) | IsFace (symmUnitCube 2) F}.ncard ≤
        mcmullenUpperBoundConst 2 * 4 ^ (2 / 2) := by
  classical
  have hC : mcmullenUpperBoundConst 2 = 18 := by norm_num [mcmullenUpperBoundConst_def]
  let P : Set (EuclideanSpace ℝ (Fin 2)) := symmUnitCube 2
  have hP : IsPolytope P := isSimplePolytope_symmUnitCube_two.isPolytope
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior P :=
    mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall.trans
      (closedBall_subset_symmUnitCube 2), Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
  have hdim_P : affineDim P = 2 := by
    have htop := hP.convex.interior_nonempty_iff_affineSpan_eq_top.mp ⟨0, h0_int⟩
    rw [affineDim_def, ← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top]
    simp
  have hf0 : faceCount P 0 = 4 := by
    rw [faceCount_zero_eq_card_extremePoints hP, Nat.card_coe_set_eq]
    exact ncard_extremePoints_symmUnitCube_two
  have hf1 : faceCount P 1 = 4 := by
    have heq_set : {F : Set (EuclideanSpace ℝ (Fin 2)) | IsKFace P 1 F} =
        {F : Set (EuclideanSpace ℝ (Fin 2)) | IsFacet P F} := by
      ext F; simp only [Set.mem_ofPred_eq, isKFace_iff, isFacet_iff, hdim_P]
      refine ⟨fun ⟨hF, hFne, hFdim⟩ ↦ ?_, fun ⟨hF, hFne, _, hFdim⟩ ↦ ⟨hF, hFne, by omega⟩⟩
      have hne : F ≠ P := fun heq ↦ by rw [heq, hdim_P] at hFdim; omega
      exact ⟨hF, hFne, hne, by omega⟩
    rw [faceCount_eq_ncard, heq_set]; exact ncard_isFacet_symmUnitCube_two
  have hf2 : faceCount P 2 = 1 := by
    rw [show faceCount P 2 = faceCount P (affineDim P) by rw [hdim_P]]
    exact faceCount_affineDim_eq_one hP.convex ⟨0, interior_subset h0_int⟩
  have htot : {F : Set (EuclideanSpace ℝ (Fin 2)) | IsFace P F}.ncard = 10 := by
    let allF : Finset (Set (EuclideanSpace ℝ (Fin 2))) := hP.finite_faces.toFinset
    have hallF_card : allF.card = {F : Set (EuclideanSpace ℝ (Fin 2)) | IsFace P F}.ncard := by
      rw [← Set.ncard_coe_finset]; simp [allF]
    have hpart : allF = insert ∅ ((Finset.range 3).biUnion fun j ↦
        allF.filter fun F ↦ F.Nonempty ∧ affineDim F = j) := by
      ext F; simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, allF]
      refine ⟨fun hF ↦ ?_, fun h ↦ ?_⟩
      · by_cases hFe : F = ∅; · exact Or.inl hFe
        have hdim_le : affineDim F ≤ affineDim P := by
          rw [affineDim_def, affineDim_def]
          exact Submodule.finrank_mono (vectorSpan_mono ℝ hF.subset)
        exact Or.inr ⟨affineDim F, by omega, hF, Set.nonempty_iff_ne_empty.mpr hFe, rfl⟩
      · rcases h with rfl | ⟨_, _, hF, -, -⟩; · exact isFace_empty P
        exact hF
    have hne_mem : (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∉
        (Finset.range 3).biUnion fun j ↦ allF.filter fun F ↦ F.Nonempty ∧ affineDim F = j := by
      intro hmem; obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hmem; simp at hj
    have hcard_j (j : ℕ) :
        (allF.filter fun F ↦ F.Nonempty ∧ affineDim F = j).card = faceCount P j := by
      rw [faceCount_eq_ncard, ← Set.ncard_coe_finset]
      congr 1; ext F; simp [allF, isKFace_iff]
    rw [← hallF_card, hpart, Finset.card_insert_of_notMem hne_mem, Finset.card_biUnion]
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hcard_j,
        hf0, hf1, hf2]
    · intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro F hF₁ hF₂
      rw [Finset.mem_filter] at hF₁ hF₂; exact hne (hF₁.2.2.symm.trans hF₂.2.2)
  refine ⟨hC, hf0, hf1, hf2, htot, ?_⟩; rw [htot, hC]; norm_num

/-- **Unbounded half-space witness**: `{x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 1}` is unbounded,
not compact, and not a convex polytope. -/
theorem not_isCompact_halfspace_fin_two :
    ¬ Bornology.IsBounded {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 1} ∧
      ¬ IsCompact {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 1} ∧
      ¬ IsPolytope {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 1} := by
  let H : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ≤ 1}
  have hnb : ¬ Bornology.IsBounded H := fun hbd ↦ by
    obtain ⟨R, hR⟩ := hbd.exists_norm_le
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(|R| + 1), 0]
    have hxH : x ∈ H := by change x 0 ≤ 1; simp [x]; linarith [abs_nonneg R]
    have hx_norm := hR x hxH
    have h0_le : |x 0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 0
    have h0_val : |x 0| = |R| + 1 := by
      have : x 0 = -(|R| + 1) := rfl; rw [this, abs_neg, abs_of_pos (by positivity)]
    linarith [le_abs_self R]
  exact ⟨hnb, fun hc ↦ hnb hc.isBounded, fun hp ↦ hnb hp.isCompact.isBounded⟩

end Witnesses

end PaperLib.Convex
