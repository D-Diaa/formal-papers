module

public import PaperLib.Combinatorics.LatticePolytope.HalfOpenEhrhart

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Ehrhart–Macdonald Reciprocity and Stanley's Nonnegativity Theorem for Lattice Polytopes

This module proves Ehrhart–Macdonald reciprocity and Stanley's $h^*$-vector nonnegativity theorem
for every nonempty lattice polytope $P = \mathrm{conv}(\mathrm{inc}(S)) \subseteq \mathbb{R}^\iota$
($\iota$ finite) under standard Lean axioms, building on the half-open simplicial framework of
`PaperLib.Combinatorics.LatticePolytope.HalfOpenEhrhart`:

1. **Decomposition**: `LatticePolytope.exists_triangulation_latticePolytope`,
   `LatticePolytope.exists_halfOpenDecomposition_latticePolytope`.
2. **Main theorems**: `LatticePolytope.hStarPoly_latticePolytope_eq_sum_maskedParallelepiped`,
   `LatticePolytope.hStarPoly_latticePolytope_coeff_nonneg`,
   `LatticePolytope.one_sub_X_pow_mul_interiorLatticeSeries_latticePolytope`,
   `LatticePolytope.ehrhartReciprocity_latticePolytope`,
   `LatticePolytope.coeff_hStarPoly_affineDim_eq_interiorLatticeCount_one`.
3. **Planar witnesses**: unit square $[0, 1]^2$, $3\Delta_2$, and segment $[(0, 0), (2, 0)]$.
4. **Arbitrary-dimensional families**: unit cube $[0, 1]^d$ and standard unimodular simplex
   $\Delta_d$ in $\mathbb{R}^d$ for all $d \in \mathbb{N}$.
-/

public section

open scoped Pointwise Polynomial
open PaperLib.LatticePolytope (ehrhartPoly ehrhartPoly_unique)

namespace LatticePolytope

/-! ### Triangulation and generic-interior half-open decomposition -/

section Triangulation

private lemma affineCombination_mem_affineSpan' {ι : Type*} {S : Finset (ι → ℤ)}
    (v₀ : S) (c : S → ℝ) (hc : ∑ v : S, c v = 1) :
    ∑ v : S, c v • intCast v.1 ∈ affineSpan ℝ (latticePolytope S) := by
  rw [show ∑ v : S, c v • intCast v.1 =
      (∑ v : S, c v • (intCast v.1 - intCast v₀.1)) +ᵥ intCast v₀.1 by
    simp only [vadd_eq_add, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hc, one_smul,
      sub_add_cancel]]
  exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.sum_mem _ fun v _ ↦
    Submodule.smul_mem _ _ (direction_affineSpan ℝ (latticePolytope S) ▸
      vsub_mem_vectorSpan ℝ (intCast_mem_latticePolytope v.2)
        (intCast_mem_latticePolytope v₀.2)))
    (subset_affineSpan ℝ (latticePolytope S) (intCast_mem_latticePolytope v₀.2))

private lemma affineSpan_eq_of_subset_dim {ι : Type*} [Finite ι] {A B : Set (ι → ℝ)}
    (hAne : A.Nonempty) (hAB : A ⊆ B) (hdim : affineDim A = affineDim B) :
    affineSpan ℝ A = affineSpan ℝ B := by
  have := Fintype.ofFinite ι; obtain ⟨x, hx⟩ := hAne
  have heq : vectorSpan ℝ A = vectorSpan ℝ B := Submodule.eq_of_le_of_finrank_eq
    (vectorSpan_mono ℝ hAB) (by rw [← affineDim_def, ← affineDim_def, hdim])
  exact AffineSubspace.ext_of_direction_eq (by simp only [direction_affineSpan, heq])
    ⟨x, subset_affineSpan ℝ A hx, subset_affineSpan ℝ B (hAB hx)⟩

private lemma visibleFacets_triangulation_step {ι : Type*} [Finite ι] {S : Finset (ι → ℤ)}
    (hS : S.Nonempty) {m : ℕ} (hdim : affineDim (latticePolytope S) = m + 1) :
    ∃ (z₀ : ι → ℤ) (vis : Finset (Set (ι → ℝ))), z₀ ∈ S ∧
      (∀ F ∈ vis, Convex.IsFacet (latticePolytope S) F ∧ intCast z₀ ∉ F) ∧
      (∀ F ∈ vis, intCast z₀ ∉ affineSpan ℝ F) ∧ vis.Nonempty ∧
      latticePolytope S = ⋃ F ∈ vis, Convex.pyramid F (intCast z₀) := by
  classical
  have := Fintype.ofFinite ι; let P := latticePolytope S
  have hP := isPolytope_latticePolytope S; rcases hS with ⟨z₀, hz₀S⟩; let v₀ : ι → ℝ := intCast z₀
  have hv₀P : v₀ ∈ P := intCast_mem_latticePolytope hz₀S
  let vis := hP.nonemptyFacesFinset.filter fun F ↦ Convex.IsFacet P F ∧ v₀ ∉ F
  have hray : ∀ x ∈ intrinsicInterior ℝ P, x ≠ v₀ →
      ∃ F ∈ vis, x ∈ Convex.pyramid F v₀ := fun x hxint hxne ↦ by
    obtain ⟨T, hT1, hTfr⟩ := (isCompact_latticePolytope S).exists_lineMap_mem_intrinsicFrontier
      hv₀P (intrinsicInterior_subset hxint) hxne
    let y := AffineMap.lineMap v₀ x T
    have hyP : y ∈ P := intrinsicFrontier_subset (isCompact_latticePolytope S).isClosed hTfr
    have hy_not_int : y ∉ intrinsicInterior ℝ P := by
      rw [← closure_sdiff_intrinsicInterior, (isCompact_latticePolytope S).isClosed.closure_eq]
        at hTfr; exact hTfr.2
    obtain ⟨F, hFfacet, hMF⟩ := Convex.exists_isFacet_superset hP
      (Convex.isFace_minimalFace hP hyP) (Convex.minimalFace_nonempty P y) fun h ↦ hy_not_int
        ((Convex.eq_minimalFace_iff_mem_intrinsicInterior hP (Convex.isFace_self P) hyP).mp h.symm)
    have hFexp := Convex.isFace_iff.mp hFfacet.1; have hyF := hMF (Convex.mem_minimalFace P y)
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
    have hcombo : (1 - T⁻¹) • v₀ + T⁻¹ • y = x := by
      ext i; simp only [y, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hTpos.ne']; ring
    have hv₀_not_F : v₀ ∉ F := fun hv₀F ↦ hFfacet.2.2.1 <| IsExposed.eq_of_mem_intrinsicInterior
      hFexp (hcombo ▸ (IsExposed.convex hFexp (convex_latticePolytope S)) hv₀F hyF
        (sub_nonneg.mpr (inv_le_one_of_one_le₀ hT1)) (inv_nonneg.mpr hTpos.le)
        (sub_add_cancel 1 T⁻¹)) hxint
    exact ⟨F, Finset.mem_filter.mpr
      ⟨hP.mem_nonemptyFacesFinset_iff.mpr ⟨hFfacet.1, hFfacet.2.1⟩, hFfacet, hv₀_not_F⟩,
      (Convex.mem_pyramid_iff (IsExposed.convex hFexp (convex_latticePolytope S)) hFfacet.2.1).mpr
        ⟨1 - T⁻¹, ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hT1), by linarith [inv_pos.mpr hTpos]⟩,
          y, hyF, by simpa [add_comm] using hcombo.symm⟩⟩
  have hnot_le : ¬ affineSpan ℝ P ≤ affineSpan ℝ ({v₀} : Set (ι → ℝ)) := fun hle ↦ by
    have hfin := Submodule.finrank_mono (direction_affineSpan ℝ P ▸
      direction_affineSpan ℝ ({v₀} : Set (ι → ℝ)) ▸ AffineSubspace.direction_le hle)
    rw [← affineDim_def, hdim, vectorSpan_singleton, finrank_bot] at hfin; omega
  obtain ⟨x₀, hx₀int, hx₀_not⟩ := Convex.exists_mem_intrinsicInterior_not_mem_biUnion
    ⟨v₀, hv₀P⟩ (convex_latticePolytope S) {affineSpan ℝ ({v₀} : Set (ι → ℝ))}
    fun A hA ↦ (Finset.mem_singleton.mp hA) ▸ hnot_le
  obtain ⟨F₀, hF₀vis, -⟩ := hray x₀ hx₀int fun h ↦ hx₀_not (affineSpan ℝ {v₀})
    (Finset.mem_singleton_self _) (h ▸ subset_affineSpan ℝ _ (Set.mem_singleton _))
  have hQ_closed : IsClosed (⋃ F ∈ vis, Convex.pyramid F v₀) := isClosed_biUnion_finset fun F hF ↦
    (Convex.isPolytope_pyramid (hP.of_isFace (Finset.mem_filter.mp hF).2.1.1) v₀).isCompact.isClosed
  have hP_eq_Q : P = ⋃ F ∈ vis, Convex.pyramid F v₀ := Set.Subset.antisymm (fun x hxP ↦ by
    by_cases hxv : x = v₀
    · rw [hxv]; exact Set.mem_iUnion₂.mpr ⟨F₀, hF₀vis, Convex.apex_mem_pyramid F₀ v₀⟩
    · have hxcl : x ∈ closure (intrinsicInterior ℝ P) :=
        Convex.closure_intrinsicInterior_eq_of_isClosed
          (convex_latticePolytope S) (isCompact_latticePolytope S).isClosed ▸ hxP
      refine hQ_closed.closure_subset (mem_closure_iff.mpr fun U hU hxU ↦ ?_)
      obtain ⟨y, hyU, hyint⟩ := mem_closure_iff.mp hxcl (U \ {v₀}) (hU.sdiff isClosed_singleton)
        ⟨hxU, hxv⟩
      obtain ⟨F, hFvis, hyF⟩ := hray y hyint hyU.2
      exact ⟨y, hyU.1, Set.mem_iUnion₂.mpr ⟨F, hFvis, hyF⟩⟩) (Set.iUnion₂_subset fun F hF ↦
    convexHull_min (Set.insert_subset hv₀P
      (IsExposed.subset (Convex.isFace_iff.mp (Finset.mem_filter.mp hF).2.1.1)))
      (convex_latticePolytope S))
  have hvis_aff : ∀ F ∈ vis, v₀ ∉ affineSpan ℝ F := fun F hF hv₀A ↦ by
    obtain ⟨hFfacet, hv₀F⟩ := (Finset.mem_filter.mp hF).2
    have hFexp := Convex.isFace_iff.mp hFfacet.1
    obtain ⟨l, hl⟩ := hFexp hFfacet.2.1; obtain ⟨q₀, hq₀F⟩ := hFfacet.2.1
    have hq₀P : q₀ ∈ P ∧ ∀ y ∈ P, l y ≤ l q₀ := by simpa [hl] using hq₀F
    have hlv₀ := AffineMap.eqOn_affineSpan (f := l.toAffineMap)
      (g := AffineMap.const ℝ (ι → ℝ) (l q₀)) (fun x hxF ↦ le_antisymm
        (hq₀P.2 x (IsExposed.subset hFexp hxF)) (by rw [hl] at hxF; exact hxF.2 q₀ hq₀P.1)) hv₀A
    exact hv₀F (by rw [hl]; exact ⟨hv₀P, fun y hy ↦ (hq₀P.2 y hy).trans hlv₀.symm.le⟩)
  exact ⟨z₀, vis, hz₀S, fun F hF ↦ (Finset.mem_filter.mp hF).2, hvis_aff, ⟨F₀, hF₀vis⟩, hP_eq_Q⟩

private lemma sum_insert_univ_attach {ι : Type*} [DecidableEq (ι → ℤ)] {β : Type*}
    [AddCommMonoid β] {K : Finset (ι → ℤ)} {z₀ : ι → ℤ} (hz : z₀ ∉ K)
    (g : ↥(insert z₀ K) → β) :
    ∑ v : ↥(insert z₀ K), g v =
      g ⟨z₀, Finset.mem_insert_self z₀ K⟩ + ∑ v : K, g ⟨v.1, Finset.mem_insert_of_mem v.2⟩ := by
  let e : Option K ≃ ↥(insert z₀ K) :=
    { toFun := Option.elim' ⟨z₀, Finset.mem_insert_self _ _⟩
        fun v ↦ ⟨v.1, Finset.mem_insert_of_mem v.2⟩
      invFun := fun v ↦
        if hv : v.1 = z₀ then none else some ⟨v.1, (Finset.mem_insert.mp v.2).resolve_left hv⟩
      left_inv := fun o ↦ by
        cases o with
        | none =>
          dsimp only; split_ifs with h
          · rfl
          · exact False.elim (h rfl)
        | some v =>
          have hv : v.1 ≠ z₀ := fun h ↦ hz (h ▸ v.2)
          dsimp only; split_ifs with h
          · exact False.elim (hv h)
          · rfl
      right_inv := fun v ↦ by
        dsimp only; split_ifs with hv
        · exact Subtype.ext hv.symm
        · rfl }
  rw [← Equiv.sum_comp e g, Fintype.sum_option]; rfl

private lemma affineIndependent_insert_of_notMem_affineSpan {ι : Type*} [DecidableEq (ι → ℤ)]
    {K : Finset (ι → ℤ)} {z₀ : ι → ℤ} (hK : AffineIndependent ℝ (fun v : K ↦ intCast v.1))
    (hz₀ : intCast z₀ ∉ affineSpan ℝ (latticePolytope K)) :
    AffineIndependent ℝ (fun v : ↥(insert z₀ K) ↦ intCast v.1) := by
  have hz : z₀ ∉ K := fun h ↦ hz₀ (subset_affineSpan ℝ _ (intCast_mem_latticePolytope h))
  rw [affineIndependent_iff_of_fintype]; intro w hw_sum hw_vec v
  rw [Finset.univ.weightedVSub_eq_linear_combination hw_sum] at hw_vec
  let v₀ : ↥(insert z₀ K) := ⟨z₀, Finset.mem_insert_self z₀ K⟩
  let wK : K → ℝ := fun u ↦ w ⟨u.1, Finset.mem_insert_of_mem u.2⟩
  have hsum' : w v₀ + ∑ u : K, wK u = 0 := by rwa [← sum_insert_univ_attach hz w]
  have hvec' : w v₀ • intCast z₀ + ∑ u : K, wK u • intCast u.1 = 0 := by
    rwa [← sum_insert_univ_attach hz (fun u ↦ w u • intCast u.1)]
  have hw₀ : w v₀ = 0 := by
    by_contra hne; rcases K.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
    · simp only [Fintype.sum_empty, add_zero] at hsum'; exact hne hsum'
    · have hc_sum : ∑ u : K, (-wK u / w v₀) = 1 := by
        rw [← Finset.sum_div, Finset.sum_neg_distrib, show ∑ u : K, wK u = -w v₀ by linarith,
          neg_neg, div_self hne]
      have hcomb : intCast z₀ = ∑ u : K, (-wK u / w v₀) • intCast u.1 := by
        rw [show intCast z₀ = (w v₀)⁻¹ • -(∑ u : K, wK u • intCast u.1) by
          rw [← eq_neg_of_add_eq_zero_left hvec', inv_smul_smul₀ hne], smul_neg]
        ext i; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
          Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ by rw [div_eq_mul_inv]; ring
      exact hz₀ (hcomb ▸ affineCombination_mem_affineSpan' ⟨u₀, hu₀⟩ _ hc_sum)
  have hwK0 := hK.eq_zero_of_sum_eq_zero (by rwa [hw₀, zero_add] at hsum')
    (by rwa [hw₀, zero_smul, zero_add] at hvec')
  rcases Finset.mem_insert.mp v.2 with hv | hv
  · exact (Subtype.ext hv : v = v₀) ▸ hw₀
  · exact hwK0 ⟨v.1, hv⟩ (Finset.mem_univ _)

private lemma pyramid_param_le_of_isFace' {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {P F : Set E} (hF : Convex.IsFace P F) (hFne : F.Nonempty)
    {v₀ : E} (hv₀P : v₀ ∈ P) (hv₀F : v₀ ∉ F) {t₁ t₂ : ℝ} (ht₂ : t₂ ≤ 1) {q₁ q₂ : E}
    (hq₁ : q₁ ∈ F) (hq₂ : q₂ ∈ P) (heq : (1 - t₁) • q₁ + t₁ • v₀ = (1 - t₂) • q₂ + t₂ • v₀) :
    t₂ ≤ t₁ := by
  obtain ⟨l, hl⟩ := (Convex.isFace_iff.mp hF) hFne
  have hq₁_mem : q₁ ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x} := hl ▸ hq₁
  have hlv₀_lt : l v₀ < l q₁ := lt_of_le_of_ne (hq₁_mem.2 v₀ hv₀P) fun hv ↦
    hv₀F (hl ▸ ⟨hv₀P, fun y hy ↦ (hq₁_mem.2 y hy).trans hv.symm.le⟩)
  have hl_eq : (1 - t₁) * l q₁ + t₁ * l v₀ = (1 - t₂) * l q₂ + t₂ * l v₀ := by
    simpa only [map_add, map_smul, smul_eq_mul] using congrArg l heq
  nlinarith [mul_le_mul_of_nonneg_left (hq₁_mem.2 q₂ hq₂) (sub_nonneg.mpr ht₂)]

private lemma pyramid_intrinsicInterior_decomp {ι : Type*} [DecidableEq (ι → ℤ)]
    {K : Finset (ι → ℤ)} {z₀ : ι → ℤ} (hKne : K.Nonempty) (hz₀ : z₀ ∉ K)
    (hKaff : AffineIndependent ℝ (fun v : K ↦ intCast v.1))
    (hAff' : AffineIndependent ℝ (fun v : ↥(insert z₀ K) ↦ intCast v.1))
    {x : ι → ℝ} (hx : x ∈ intrinsicInterior ℝ (latticePolytope (insert z₀ K))) :
    ∃ (t : ℝ) (q : ι → ℝ), 0 < t ∧ t < 1 ∧ q ∈ intrinsicInterior ℝ (latticePolytope K) ∧
      (1 - t) • q + t • intCast z₀ = x := by
  rw [← halfOpenSimplex_self_eq_intrinsicInterior (Finset.insert_nonempty z₀ K) hAff',
    mem_halfOpenSimplex] at hx
  rcases hx with ⟨c, _, hcpos, hcsum, hxeq⟩
  let v₀ : ↥(insert z₀ K) := ⟨z₀, Finset.mem_insert_self z₀ K⟩; let t : ℝ := c v₀
  have ht_pos : 0 < t := hcpos v₀ (Finset.mem_insert_self z₀ K)
  have ht_lt1 : t < 1 := by
    rcases hKne with ⟨u, hu⟩
    have hne : (⟨u, Finset.mem_insert_of_mem hu⟩ : ↥(insert z₀ K)) ≠ v₀ :=
      fun h ↦ hz₀ ((show u = z₀ from congrArg Subtype.val h) ▸ hu)
    have hle := Finset.add_le_sum (fun v _ ↦ (hcpos v v.2).le) (Finset.mem_univ v₀)
      (Finset.mem_univ _) hne.symm
    linarith [hcpos ⟨u, Finset.mem_insert_of_mem hu⟩ (Finset.mem_insert_of_mem hu)]
  have hsumK : ∑ v : K, c ⟨v.1, Finset.mem_insert_of_mem v.2⟩ = 1 - t := by
    have := sum_insert_univ_attach hz₀ c; linarith
  refine ⟨t, ∑ v : K, (c ⟨v.1, Finset.mem_insert_of_mem v.2⟩ / (1 - t)) • intCast v.1, ht_pos,
    ht_lt1, ?_, ?_⟩
  · rw [← halfOpenSimplex_self_eq_intrinsicInterior hKne hKaff, mem_halfOpenSimplex]
    exact ⟨fun v ↦ c ⟨v.1, Finset.mem_insert_of_mem v.2⟩ / (1 - t),
      fun v ↦ div_nonneg (hcpos _ (Finset.mem_insert_of_mem v.2)).le (by linarith),
      fun v _ ↦ div_pos (hcpos _ (Finset.mem_insert_of_mem v.2)) (by linarith),
      by rw [← Finset.sum_div, hsumK, div_self (by linarith)], rfl⟩
  · rw [hxeq, sum_insert_univ_attach hz₀ (fun v ↦ c v • intCast v.1), add_comm, Finset.smul_sum]
    congr 1; exact Finset.sum_congr rfl fun v _ ↦ by rw [smul_smul, mul_div_cancel₀ _ (by linarith)]

/-- **Lattice Polytope Triangulation Theorem**: every nonempty lattice polytope
`latticePolytope S` ($\iota$ finite) admits a finite triangulation $T$ into affinely independent
full-dimensional lattice simplices $K \subseteq S$ with pairwise disjoint intrinsic interiors. -/
theorem exists_triangulation_latticePolytope {ι : Type*} [Finite ι] {S : Finset (ι → ℤ)}
    (hS : S.Nonempty) :
    ∃ T : Finset (Finset (ι → ℤ)),
      (∀ K ∈ T, K ⊆ S ∧ K.Nonempty ∧ AffineIndependent ℝ (fun v : K ↦ intCast v.1) ∧
        K.card = affineDim (latticePolytope S) + 1) ∧
      latticePolytope S = ⋃ K ∈ T, latticePolytope K ∧
      (∀ K₁ ∈ T, ∀ K₂ ∈ T, K₁ ≠ K₂ →
        Disjoint (intrinsicInterior ℝ (latticePolytope K₁))
          (intrinsicInterior ℝ (latticePolytope K₂))) := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ (d : ℕ) (S : Finset (ι → ℤ)), S.Nonempty → affineDim (latticePolytope S) = d →
      ∃ T : Finset (Finset (ι → ℤ)), (∀ K ∈ T, K ⊆ S ∧ K.Nonempty ∧
        AffineIndependent ℝ (fun v : K ↦ intCast v.1) ∧ K.card = d + 1) ∧
        latticePolytope S = ⋃ K ∈ T, latticePolytope K ∧ (∀ K₁ ∈ T, ∀ K₂ ∈ T, K₁ ≠ K₂ →
          Disjoint (intrinsicInterior ℝ (latticePolytope K₁))
            (intrinsicInterior ℝ (latticePolytope K₂))) from
    h (affineDim (latticePolytope S)) S hS rfl
  intro d; induction d with
  | zero =>
    intro S hS hdim
    have hsub := Convex.affineDim_eq_zero_iff_subsingleton.mp
      (by rw [Convex.affineDim_def (latticePolytope S), ← affineDim_def, hdim])
    have hcard : S.card = 1 := Finset.card_eq_one.mpr <| let ⟨z₀, hz₀⟩ := hS
      ⟨z₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨hz₀, fun z hz ↦ intCast_injective
        (hsub (intCast_mem_latticePolytope hz) (intCast_mem_latticePolytope hz₀))⟩⟩
    have : Subsingleton S := ⟨fun a b ↦ Subtype.ext (intCast_injective
      (hsub (intCast_mem_latticePolytope a.2) (intCast_mem_latticePolytope b.2)))⟩
    refine ⟨{S}, fun K hK ↦ ?_, by simp, fun K₁ hK₁ K₂ hK₂ hne ↦ by
      rw [Finset.mem_singleton.mp hK₁, Finset.mem_singleton.mp hK₂] at hne; exact (hne rfl).elim⟩
    obtain rfl := Finset.mem_singleton.mp hK
    exact ⟨Finset.Subset.rfl, hS, affineIndependent_of_subsingleton ℝ _, hcard⟩
  | succ m ih =>
    intro S hS hdim
    obtain ⟨z₀, vis, hz₀S, hvis_props, hvis_aff, -, hPcover⟩ :=
      visibleFacets_triangulation_step hS hdim
    let SF : Set (ι → ℝ) → Finset (ι → ℤ) := fun F ↦ S.filter fun z ↦ intCast z ∈ F
    have hF_data : ∀ F ∈ vis, F = latticePolytope (SF F) ∧ (SF F).Nonempty ∧
        affineDim (latticePolytope (SF F)) = m := fun F hFvis ↦ by
      have hFfacet := (hvis_props F hFvis).1
      obtain ⟨T, hTsub, hFT⟩ := exists_subset_eq_latticePolytope_of_isFace hFfacet.1
      have hFeq : F = latticePolytope (SF F) := by
        rw [hFT]; refine Set.Subset.antisymm (latticePolytope_mono fun z hzT ↦
          Finset.mem_filter.mpr ⟨hTsub hzT, hFT ▸ intCast_mem_latticePolytope hzT⟩) ?_
        rw [latticePolytope_def]; refine convexHull_min ?_ (hFT ▸ convex_latticePolytope T)
        rintro _ ⟨z, hz, rfl⟩; exact hFT ▸ (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
      have h1 := hFfacet.2.2.2
      rw [Convex.affineDim_def, Convex.affineDim_def, ← affineDim_def, ← affineDim_def,
        hdim, hFeq] at h1
      exact ⟨hFeq, latticePolytope_nonempty_iff.mp (hFeq ▸ hFfacet.2.1), by omega⟩
    choose TF hTF_props hTF_cover hTF_disj using fun F : vis ↦
      ih (SF F.1) (hF_data F.1 F.2).2.1 (hF_data F.1 F.2).2.2
    let T : Finset (Finset (ι → ℤ)) := vis.attach.biUnion fun F ↦ (TF F).image (insert z₀)
    have hz₀_not_K : ∀ F : vis, ∀ K ∈ TF F, z₀ ∉ K := fun F K hK hzK ↦
      (hvis_props F.1 F.2).2 (Finset.mem_filter.mp ((hTF_props F K hK).1 hzK)).2
    have hpyr_eq : ∀ K : Finset (ι → ℤ),
        Convex.pyramid (latticePolytope K) (intCast z₀) =
          latticePolytope (insert z₀ K) := fun K ↦ by
      rw [Convex.pyramid_def, latticePolytope_def, latticePolytope_def, Finset.coe_insert,
        Set.image_insert_eq]
      exact Set.Subset.antisymm
        (convexHull_min (Set.insert_subset (subset_convexHull ℝ _ (Set.mem_insert _ _))
          (convexHull_mono (Set.subset_insert _ _))) (convex_convexHull ℝ _))
        (convexHull_mono (Set.insert_subset_insert (subset_convexHull ℝ _)))
    refine ⟨T, ?_, ?_, ?_⟩
    · intro K' hK'; obtain ⟨F, _, hK'im⟩ := Finset.mem_biUnion.mp hK'
      obtain ⟨K, hKTF, rfl⟩ := Finset.mem_image.mp hK'im
      obtain ⟨hKsub, hKne, hKaff, hKcard⟩ := hTF_props F K hKTF
      exact ⟨Finset.insert_subset hz₀S (hKsub.trans (Finset.filter_subset _ S)),
        Finset.insert_nonempty z₀ K, affineIndependent_insert_of_notMem_affineSpan hKaff fun hmem ↦
          hvis_aff F.1 F.2 (affineSpan_mono ℝ ((hF_data F.1 F.2).1 ▸ latticePolytope_mono hKsub)
            hmem), by rw [Finset.card_insert_of_notMem (hz₀_not_K F K hKTF), hKcard]⟩
    · refine Set.Subset.antisymm (fun x hxP ↦ ?_) (Set.iUnion₂_subset fun K' hK' ↦ ?_)
      · rw [hPcover, Set.mem_iUnion₂] at hxP; rcases hxP with ⟨F, hFvis, hxpyr⟩
        have hFfacet := (hvis_props F hFvis).1
        obtain ⟨t, ht, q, hqF, rfl⟩ := (Convex.mem_pyramid_iff
          (IsExposed.convex (Convex.isFace_iff.mp hFfacet.1) (convex_latticePolytope S))
          hFfacet.2.1).mp hxpyr
        rw [(hF_data F hFvis).1, hTF_cover ⟨F, hFvis⟩, Set.mem_iUnion₂] at hqF
        rcases hqF with ⟨K, hKTF, hqK⟩
        refine Set.mem_iUnion₂.mpr ⟨insert z₀ K, Finset.mem_biUnion.mpr
          ⟨⟨F, hFvis⟩, Finset.mem_attach _ _, Finset.mem_image_of_mem _ hKTF⟩, ?_⟩
        rw [← hpyr_eq K]; exact (Convex.mem_pyramid_iff (convex_latticePolytope K)
          (latticePolytope_nonempty_iff.mpr (hTF_props ⟨F, hFvis⟩ K hKTF).2.1)).mpr
            ⟨t, ht, q, hqK, rfl⟩
      · obtain ⟨F, _, hK'im⟩ := Finset.mem_biUnion.mp hK'
        obtain ⟨K, hKTF, rfl⟩ := Finset.mem_image.mp hK'im
        exact latticePolytope_mono
          (Finset.insert_subset hz₀S ((hTF_props F K hKTF).1.trans (Finset.filter_subset _ S)))
    · intro K₁' hK₁' K₂' hK₂' hne'
      obtain ⟨F₁, _, hK₁im⟩ := Finset.mem_biUnion.mp hK₁'
      obtain ⟨F₂, _, hK₂im⟩ := Finset.mem_biUnion.mp hK₂'
      obtain ⟨K₁, hK₁TF, rfl⟩ := Finset.mem_image.mp hK₁im
      obtain ⟨K₂, hK₂TF, rfl⟩ := Finset.mem_image.mp hK₂im
      rw [Set.disjoint_left]; intro x hx₁ hx₂
      have hde : ∀ (F : vis) (K : Finset (ι → ℤ)) (hK : K ∈ TF F) {y : ι → ℝ},
          y ∈ intrinsicInterior ℝ (latticePolytope (insert z₀ K)) →
          ∃ (t : ℝ) (q : ι → ℝ), t < 1 ∧ q ∈ intrinsicInterior ℝ (latticePolytope K) ∧
            q ∈ F.1 ∧ (1 - t) • q + t • intCast z₀ = y := fun F K hK y hy ↦ by
        have hKp := hTF_props F K hK
        have hsub : latticePolytope K ⊆ F.1 := (hF_data F.1 F.2).1 ▸ latticePolytope_mono hKp.1
        obtain ⟨t, q, _, ht1, hqint, hyq⟩ := pyramid_intrinsicInterior_decomp hKp.2.1
          (hz₀_not_K F K hK) hKp.2.2.1 (affineIndependent_insert_of_notMem_affineSpan hKp.2.2.1
            fun hmem ↦ hvis_aff F.1 F.2 (affineSpan_mono ℝ hsub hmem)) hy
        exact ⟨t, q, ht1, hqint, hsub (intrinsicInterior_subset hqint), hyq⟩
      obtain ⟨t₁, q₁, ht₁_lt1, hq₁_int, hq₁_F₁, hx_combo₁⟩ := hde F₁ K₁ hK₁TF hx₁
      obtain ⟨t₂, q₂, ht₂_lt1, hq₂_int, hq₂_F₂, hx_combo₂⟩ := hde F₂ K₂ hK₂TF hx₂
      have hF₁_props := hvis_props F₁.1 F₁.2; have hF₂_props := hvis_props F₂.1 F₂.2
      have heq_combo := hx_combo₁.trans hx_combo₂.symm
      have ht_eq : t₁ = t₂ := le_antisymm
        (pyramid_param_le_of_isFace' hF₂_props.1.1 hF₂_props.1.2.1
          (intCast_mem_latticePolytope hz₀S) hF₂_props.2 ht₁_lt1.le hq₂_F₂
          (IsExposed.subset (Convex.isFace_iff.mp hF₁_props.1.1) hq₁_F₁) heq_combo.symm)
        (pyramid_param_le_of_isFace' hF₁_props.1.1 hF₁_props.1.2.1
          (intCast_mem_latticePolytope hz₀S) hF₁_props.2 ht₂_lt1.le hq₁_F₁
          (IsExposed.subset (Convex.isFace_iff.mp hF₂_props.1.1) hq₂_F₂) heq_combo)
      have hq_eq : q₁ = q₂ := by
        rw [ht_eq] at heq_combo
        simpa [inv_smul_smul₀ (show 1 - t₂ ≠ 0 by linarith)] using
          congrArg ((1 - t₂)⁻¹ • ·) (add_right_cancel heq_combo)
      by_cases hF_eq : F₁.1 = F₂.1
      · have hF_sub : F₁ = F₂ := Subtype.ext hF_eq; subst hF_sub
        exact Set.disjoint_left.mp (hTF_disj F₁ K₁ hK₁TF K₂ hK₂TF fun h ↦ hne' (by rw [h]))
          hq₁_int (hq_eq ▸ hq₂_int)
      · have hK_in_F : ∀ (F : vis) (K : Finset (ι → ℤ)) (hK : K ∈ TF F) {q : ι → ℝ},
            q ∈ intrinsicInterior ℝ (latticePolytope K) → q ∈ intrinsicInterior ℝ F.1 :=
          fun F K hK q hq ↦ by
            have hKp := hTF_props F K hK
            have hsub : latticePolytope K ⊆ F.1 := (hF_data F.1 F.2).1 ▸ latticePolytope_mono hKp.1
            have := affineDim_latticePolytope_of_affineIndependent hKp.2.1 hKp.2.2.1
            have hdimF := (hvis_props F.1 F.2).1.2.2.2
            rw [Convex.affineDim_def, Convex.affineDim_def, ← affineDim_def, ← affineDim_def,
              hdim] at hdimF
            exact TauCeti.intrinsicInterior_mono_of_affineSpan_eq hsub
              (affineSpan_eq_of_subset_dim (latticePolytope_nonempty_iff.mpr hKp.2.1) hsub
                (by omega)) hq
        exact Set.disjoint_left.mp
          (Convex.disjoint_intrinsicInterior_of_isFace_ne hF₁_props.1.1 hF₂_props.1.1 hF_eq)
          (hK_in_F F₁ K₁ hK₁TF hq₁_int) (hK_in_F F₂ K₂ hK₂TF (hq_eq ▸ hq₂_int))

private lemma simplexCoord_ray_formula {ι : Type*} {K : Finset (ι → ℤ)}
    (hAff : AffineIndependent ℝ (fun v : K ↦ intCast v.1)) (v : K) (r : ℝ) (x w : ι → ℝ) :
    simplexCoord hAff v ((1 - r) • x + r • w) =
      (1 - r) * simplexCoord hAff v x + r * simplexCoord hAff v w := by
  have h1 := (simplexCoord hAff v).map_vadd x (r • (w - x))
  have h2 := (simplexCoord hAff v).linear_apply_vsub w x
  have hpt : (1 - r) • x + r • w = r • (w - x) + x := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  simp only [vadd_eq_add, vsub_eq_sub] at h1 h2; rw [hpt, h1, map_smul, smul_eq_mul, h2]; ring

private lemma tendsto_ray_coord {ι : Type*} {K : Finset (ι → ℤ)}
    (hAff : AffineIndependent ℝ (fun v : K ↦ intCast v.1)) (v : K) (σ : ℝ) (x w : ι → ℝ)
    {α : Type*} {l : Filter α} {g : α → ℝ} (hg : Filter.Tendsto g l (nhds 0)) :
    Filter.Tendsto (fun a ↦ (1 - σ * g a) * simplexCoord hAff v x +
      (σ * g a) * simplexCoord hAff v w) l (nhds (simplexCoord hAff v x)) := by
  simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := σ)).mul hg)).mul
    (tendsto_const_nhds (x := simplexCoord hAff v x))).add
    (((tendsto_const_nhds (x := σ)).mul hg).mul (tendsto_const_nhds (x := simplexCoord hAff v w)))

private lemma mem_halfOpenSimplex_of_signed_ray {ι : Type*} {K : Finset (ι → ℤ)}
    (hAff : AffineIndependent ℝ (fun v : K ↦ intCast v.1))
    {w x : ι → ℝ} (hxA : x ∈ affineSpan ℝ (latticePolytope K)) (σ : ℝ) (B' : Finset (ι → ℤ))
    (hB' : ∀ v : K, v.1 ∈ B' ↔ σ * simplexCoord hAff v w < 0) (s : ℕ → ℝ) (hs_pos : ∀ n, 0 < s n)
    (hs_lim : Filter.Tendsto s Filter.atTop (nhds 0))
    (hmem : ∀ n, (1 - σ * s n) • x + (σ * s n) • w ∈ latticePolytope K) :
    x ∈ halfOpenSimplex K B' := by
  have hnonneg : ∀ v : K, 0 ≤ simplexCoord hAff v x := fun v ↦
    ge_of_tendsto (tendsto_ray_coord hAff v σ x w hs_lim) (Filter.Eventually.of_forall fun n ↦ by
      obtain ⟨c, hc0, hcsum, hc_eq⟩ := mem_latticePolytope_iff_exists_weights.mp (hmem n)
      rw [← simplexCoord_ray_formula, hc_eq, simplexCoord_eq_weight hAff hcsum v]; exact hc0 v)
  refine mem_halfOpenSimplex.mpr ⟨fun v ↦ simplexCoord hAff v x, hnonneg, fun v hvB ↦ ?_,
    sum_simplexCoord_eq_one hAff hxA, (sum_simplexCoord_smul_eq_self hAff hxA).symm⟩
  refine lt_of_le_of_ne (hnonneg v) fun hzero ↦ ?_; dsimp only at hzero
  obtain ⟨c, hc0, hcsum, hc_eq⟩ := mem_latticePolytope_iff_exists_weights.mp (hmem 0)
  have hneg := simplexCoord_ray_formula hAff v (σ * s 0) x w
  rw [hc_eq, simplexCoord_eq_weight hAff hcsum v, ← hzero, mul_zero, zero_add, mul_comm σ,
    mul_assoc] at hneg
  linarith [hc0 v, mul_neg_of_pos_of_neg (hs_pos 0) ((hB' v).mp hvB)]

private lemma eventually_signed_ray_interior {ι : Type*}
    {K : Finset (ι → ℤ)} (hK : K.Nonempty) (hAff : AffineIndependent ℝ (fun v : K ↦ intCast v.1))
    {w x : ι → ℝ} (hwA : w ∈ affineSpan ℝ (latticePolytope K)) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (B' : Finset (ι → ℤ)) (hB' : ∀ v : K, v.1 ∈ B' ↔ σ * simplexCoord hAff v w < 0)
    (hw_nz : ∀ v : K, simplexCoord hAff v w ≠ 0) (hx : x ∈ halfOpenSimplex K B') :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (1 - σ * t) • x + (σ * t) • w ∈ intrinsicInterior ℝ (latticePolytope K) := by
  classical
  rcases mem_halfOpenSimplex.mp hx with ⟨c, hc0, hcpos, hcsum, hxeq⟩
  have hxA := subset_affineSpan ℝ _ (halfOpenSimplex_subset_latticePolytope K B' hx)
  have hcw : ∀ v : K, simplexCoord hAff v x = c v := fun v ↦ by
    rw [hxeq, simplexCoord_eq_weight hAff hcsum v]
  have hev : ∀ v : K, ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < (1 - σ * t) * simplexCoord hAff v x + (σ * t) * simplexCoord hAff v w := fun v ↦ by
    by_cases hv : v.1 ∈ B'
    · exact (tendsto_ray_coord hAff v σ x w continuousWithinAt_id).eventually
        (isOpen_Ioi.mem_nhds (by rw [hcw v]; exact hcpos v hv))
    · have hw_pos : 0 < σ * simplexCoord hAff v w := lt_of_le_of_ne
        (not_lt.mp ((hB' v).not.mp hv))
        (mul_ne_zero (hσ.elim (· ▸ one_ne_zero) (· ▸ neg_ne_zero.mpr one_ne_zero)) (hw_nz v)).symm
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with t ht1 ht0
      have h1t : 0 ≤ 1 - σ * t := by
        rcases hσ with rfl | rfl <;> linarith [Set.mem_Ioi.mp ht0, Set.mem_Iio.mp ht1]
      have h1 : 0 ≤ (1 - σ * t) * simplexCoord hAff v x :=
        mul_nonneg h1t (by rw [hcw v]; exact hc0 v)
      have h2 : 0 < (σ * t) * simplexCoord hAff v w := by
        rw [mul_comm σ t, mul_assoc]; exact mul_pos (Set.mem_Ioi.mp ht0) hw_pos
      linarith
  filter_upwards [Filter.eventually_all.mpr hev] with t ht
  rw [← halfOpenSimplex_self_eq_intrinsicInterior hK hAff, mem_halfOpenSimplex]
  refine ⟨fun v ↦ (1 - σ * t) * simplexCoord hAff v x + (σ * t) * simplexCoord hAff v w,
    fun v ↦ (ht v).le, fun v _ ↦ ht v, ?_, ?_⟩
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_simplexCoord_eq_one hAff hxA, sum_simplexCoord_eq_one hAff hwA]; ring
  · conv_lhs =>
      rw [← sum_simplexCoord_smul_eq_self hAff hxA, ← sum_simplexCoord_smul_eq_self hAff hwA]
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [add_smul, smul_smul, smul_smul]

private lemma mem_biUnion_halfOpen_of_ray {ι : Type*} {T : Finset (Finset (ι → ℤ))}
    {P : Set (ι → ℝ)} (hTaff : ∀ K ∈ T, AffineIndependent ℝ (fun v : K ↦ intCast v.1))
    (hspan_eq : ∀ K ∈ T, affineSpan ℝ (latticePolytope K) = affineSpan ℝ P)
    {w x : ι → ℝ} (hxA : x ∈ affineSpan ℝ P) (σ : ℝ) (B' : Finset (ι → ℤ) → Finset (ι → ℤ))
    (hB' : ∀ K (hKT : K ∈ T) (v : K), v.1 ∈ B' K ↔ σ * simplexCoord (hTaff K hKT) v w < 0)
    (s : ℕ → ℝ) (hs_pos : ∀ n, 0 < s n) (hs_lim : Filter.Tendsto s Filter.atTop (nhds 0))
    (hs_mem : ∀ n, (1 - σ * s n) • x + (σ * s n) • w ∈ ⋃ K ∈ T, latticePolytope K) :
    x ∈ ⋃ K ∈ T, halfOpenSimplex K (B' K) := by
  let pickK : ℕ → T := fun n ↦
    ⟨(Set.mem_iUnion₂.mp (hs_mem n)).choose, (Set.mem_iUnion₂.mp (hs_mem n)).choose_spec.1⟩
  obtain ⟨K₀, hinf⟩ := Finite.exists_infinite_fiber pickK
  choose φ hφ_mem hφ_gt using fun n : ℕ ↦ (Set.infinite_coe_iff.mp hinf).exists_gt n
  refine Set.mem_iUnion₂.mpr ⟨K₀.1, K₀.2, mem_halfOpenSimplex_of_signed_ray (hTaff K₀.1 K₀.2)
    ((hspan_eq K₀.1 K₀.2).symm ▸ hxA) σ (B' K₀.1) (hB' K₀.1 K₀.2) (fun n ↦ s (φ n))
    (fun n ↦ hs_pos (φ n))
    (hs_lim.comp (Filter.tendsto_atTop_mono (fun n ↦ (hφ_gt n).le) Filter.tendsto_id))
    fun n ↦ congrArg Subtype.val (hφ_mem n) ▸ (Set.mem_iUnion₂.mp (hs_mem (φ n))).choose_spec.2⟩

/-- **Generic-Interior Half-Open Polytope Decomposition**: every nonempty lattice polytope
$P = \mathrm{conv}(\mathrm{inc}(S))$ ($\iota$ finite) admits a triangulation $T$, visibility
masks $B(K) \subseteq K$, and complementary masks $B'(K) = K \setminus B(K) \subseteq K$
partitioning both $P = \bigsqcup_{K \in T} \Delta(K, B(K))$ (with a unique $K_0$ having
$B(K_0) = \emptyset$) and $\mathrm{relint}(P) = \bigsqcup_{K \in T} \Delta(K, B'(K))$. -/
theorem exists_halfOpenDecomposition_latticePolytope {ι : Type*} [Finite ι]
    {S : Finset (ι → ℤ)} (hS : S.Nonempty) :
    ∃ (T : Finset (Finset (ι → ℤ))) (B B' : Finset (ι → ℤ) → Finset (ι → ℤ)),
      (∀ K ∈ T, K ⊆ S ∧ K.Nonempty ∧ AffineIndependent ℝ (fun v : K ↦ intCast v.1) ∧
        K.card = affineDim (latticePolytope S) + 1 ∧ B K ⊆ K ∧ B' K ⊆ K ∧
        (∀ v ∈ K, v ∈ B' K ↔ v ∉ B K) ∧ ∃ v ∈ K, v ∉ B K) ∧
      latticePolytope S = ⋃ K ∈ T, halfOpenSimplex K (B K) ∧
      (∀ K₁ ∈ T, ∀ K₂ ∈ T, K₁ ≠ K₂ →
        Disjoint (halfOpenSimplex K₁ (B K₁)) (halfOpenSimplex K₂ (B K₂))) ∧
      (∃! K₀ ∈ T, B K₀ = ∅) ∧
      intrinsicInterior ℝ (latticePolytope S) = ⋃ K ∈ T, halfOpenSimplex K (B' K) ∧
      (∀ K₁ ∈ T, ∀ K₂ ∈ T, K₁ ≠ K₂ →
        Disjoint (halfOpenSimplex K₁ (B' K₁)) (halfOpenSimplex K₂ (B' K₂))) := by
  classical
  have := Fintype.ofFinite ι
  let : DecidableEq (ι → ℤ) := Classical.decEq (ι → ℤ)
  let P := latticePolytope S
  obtain ⟨T, hTprops, hTcover, hTdisj⟩ := exists_triangulation_latticePolytope hS
  let facetSpan : Finset (ι → ℤ) → (ι → ℤ) → AffineSubspace ℝ (ι → ℝ) :=
    fun K z ↦ affineSpan ℝ (intCast '' ((K.erase z : Finset (ι → ℤ)) : Set (ι → ℤ)))
  let badSpaces : Finset (AffineSubspace ℝ (ι → ℝ)) := T.biUnion fun K ↦ K.image (facetSpan K)
  have hnot_le : ∀ A ∈ badSpaces, ¬ affineSpan ℝ P ≤ A := fun A hA hle ↦ by
    obtain ⟨K, hKT, hAim⟩ := Finset.mem_biUnion.mp hA
    obtain ⟨z, hzK, rfl⟩ := Finset.mem_image.mp hAim; have hKaff := (hTprops K hKT).2.2.1
    have hval := AffineMap.eqOn_affineSpan
      (s := intCast '' ((K.erase z : Finset (ι → ℤ)) : Set (ι → ℤ)))
      (f := simplexCoord hKaff ⟨z, hzK⟩) (g := AffineMap.const ℝ (ι → ℝ) 0)
      (fun y ⟨u, hu, hy⟩ ↦ by
        subst hy
        have hu' := Finset.mem_erase.mp (Finset.mem_coe.mp hu)
        exact simplexCoord_vertex_of_ne hKaff (v₀ := ⟨z, hzK⟩) (u := ⟨u, hu'.2⟩) fun h ↦
          hu'.1 (congrArg Subtype.val h))
      (hle (subset_affineSpan ℝ P (intCast_mem_latticePolytope ((hTprops K hKT).1 hzK))))
    change simplexCoord hKaff ⟨z, hzK⟩ (intCast (⟨z, hzK⟩ : K).1) = 0 at hval
    rw [simplexCoord_vertex_self] at hval; exact one_ne_zero hval
  obtain ⟨w, hwint, hw_not⟩ := Convex.exists_mem_intrinsicInterior_not_mem_biUnion
    (latticePolytope_nonempty_iff.mpr hS) (convex_latticePolytope S) badSpaces hnot_le
  have hspan_eq : ∀ K ∈ T, affineSpan ℝ (latticePolytope K) = affineSpan ℝ P := fun K hKT ↦
    affineSpan_eq_of_subset_dim (latticePolytope_nonempty_iff.mpr (hTprops K hKT).2.1)
      (latticePolytope_mono (hTprops K hKT).1) (by
        have := affineDim_latticePolytope_of_affineIndependent
          (hTprops K hKT).2.1 (hTprops K hKT).2.2.1
        have h2 : K.card = affineDim P + 1 := (hTprops K hKT).2.2.2; omega)
  have hwA : ∀ K ∈ T, w ∈ affineSpan ℝ (latticePolytope K) := fun K hKT ↦
    (hspan_eq K hKT).symm ▸ subset_affineSpan ℝ P (intrinsicInterior_subset hwint)
  have hw_nz : ∀ K (hKT : K ∈ T) (v : K), simplexCoord (hTprops K hKT).2.2.1 v w ≠ 0 := by
    intro K hKT v hzero; have hKaff := (hTprops K hKT).2.2.1
    have hcsum : ∑ u ∈ K.attach.erase v, simplexCoord hKaff u w = 1 := by
      have h := Finset.add_sum_erase K.attach (fun u ↦ simplexCoord hKaff u w) (Finset.mem_univ v)
      rw [hzero, zero_add] at h; exact h.trans (sum_simplexCoord_eq_one hKaff (hwA K hKT))
    obtain ⟨u₀, hu₀⟩ : (K.attach.erase v).Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hcsum
      norm_num at hcsum
    have mem_f : ∀ u ∈ K.attach.erase v, intCast u.1 ∈ intCast ''
        ((K.erase v.1 : Finset (ι → ℤ)) : Set (ι → ℤ)) := fun u hu ↦ ⟨u.1, Finset.mem_coe.mpr
      (Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h), u.2⟩), rfl⟩
    have hwvec : ∑ u ∈ K.attach.erase v, simplexCoord hKaff u w • intCast u.1 = w := by
      have h := Finset.add_sum_erase K.attach (fun u ↦ simplexCoord hKaff u w • intCast u.1)
        (Finset.mem_univ v)
      rw [hzero, zero_smul, zero_add] at h
      exact h.trans (sum_simplexCoord_smul_eq_self hKaff (hwA K hKT))
    refine hw_not (facetSpan K v.1)
      (Finset.mem_biUnion.mpr ⟨K, hKT, Finset.mem_image_of_mem _ v.2⟩) ?_
    have hdiff : w = (∑ u ∈ K.attach.erase v,
        simplexCoord hKaff u w • (intCast u.1 - intCast u₀.1)) +ᵥ intCast u₀.1 := by
      simp only [vadd_eq_add, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hcsum, one_smul,
        hwvec, sub_add_cancel]
    rw [hdiff]; refine AffineSubspace.vadd_mem_of_mem_direction (Submodule.sum_mem _ fun u hu ↦
      Submodule.smul_mem _ _ ?_) (subset_affineSpan ℝ _ (mem_f u₀ hu₀))
    rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ (mem_f u hu) (mem_f u₀ hu₀)
  let B : Finset (ι → ℤ) → Finset (ι → ℤ) := fun K ↦
    K.filter fun z ↦ ∃ (hKT : K ∈ T) (hz : z ∈ K), simplexCoord (hTprops K hKT).2.2.1 ⟨z, hz⟩ w < 0
  let B' : Finset (ι → ℤ) → Finset (ι → ℤ) := fun K ↦ K \ B K
  have hB_iff : ∀ K (hKT : K ∈ T) (v : K),
      v.1 ∈ B K ↔ simplexCoord (hTprops K hKT).2.2.1 v w < 0 := fun K hKT v ↦ by
    simp only [B, Finset.mem_filter]; exact ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ⟨v.2, hKT, v.2, h⟩⟩
  have hBsdiff_iff : ∀ K (hKT : K ∈ T) (v : K),
      v.1 ∈ B' K ↔ (-1 : ℝ) * simplexCoord (hTprops K hKT).2.2.1 v w < 0 := fun K hKT v ↦ by
    simp only [B', Finset.mem_sdiff, hB_iff K hKT v, neg_one_mul, neg_lt_zero]
    exact ⟨fun ⟨_, h⟩ ↦ lt_of_le_of_ne (not_lt.mp h) (hw_nz K hKT v).symm,
      fun h ↦ ⟨v.2, not_lt.mpr h.le⟩⟩
  have hSdiff_ne : ∀ K (hKT : K ∈ T), ∃ v ∈ K, v ∉ B K := fun K hKT ↦ by
    by_contra hempty; push Not at hempty
    have hsum := sum_simplexCoord_eq_one (hTprops K hKT).2.2.1 (hwA K hKT)
    have : Nonempty K := (hTprops K hKT).2.1.coe_sort
    have hlt := Finset.sum_neg (fun v _ ↦ (hB_iff K hKT v).mp (hempty v.1 v.2))
      Finset.univ_nonempty
    linarith
  have hdisj_gen : ∀ (σ : ℝ) (_ : σ = 1 ∨ σ = -1) (M : Finset (ι → ℤ) → Finset (ι → ℤ))
      (_ : ∀ K (hKT : K ∈ T) (v : K), v.1 ∈ M K ↔ σ * simplexCoord (hTprops K hKT).2.2.1 v w < 0),
      ∀ K₁ ∈ T, ∀ K₂ ∈ T, K₁ ≠ K₂ →
        Disjoint (halfOpenSimplex K₁ (M K₁)) (halfOpenSimplex K₂ (M K₂)) :=
    fun σ hσ M hM K₁ hK₁ K₂ hK₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      obtain ⟨_, ht₁, ht₂⟩ := ((eventually_signed_ray_interior (hTprops K₁ hK₁).2.1
        (hTprops K₁ hK₁).2.2.1 (hwA K₁ hK₁) σ hσ (M K₁) (hM K₁ hK₁) (hw_nz K₁ hK₁) hx₁).and
        (eventually_signed_ray_interior (hTprops K₂ hK₂).2.1 (hTprops K₂ hK₂).2.2.1
        (hwA K₂ hK₂) σ hσ (M K₂) (hM K₂ hK₂) (hw_nz K₂ hK₂) hx₂)).exists
      exact Set.disjoint_left.mp (hTdisj K₁ hK₁ K₂ hK₂ hne) ht₁ ht₂
  have hPcover : P = ⋃ K ∈ T, halfOpenSimplex K (B K) := by
    refine Set.Subset.antisymm (fun x hxP ↦ mem_biUnion_halfOpen_of_ray
      (fun K hKT ↦ (hTprops K hKT).2.2.1) hspan_eq (subset_affineSpan ℝ P hxP) 1 B
      (fun K hKT v ↦ by rw [one_mul]; exact hB_iff K hKT v) (fun n ↦ 1 / ((n : ℝ) + 1))
      (fun _ ↦ by positivity) tendsto_one_div_add_atTop_nhds_zero_nat fun n ↦ ?_)
      (Set.iUnion₂_subset fun K hKT ↦ (halfOpenSimplex_subset_latticePolytope K (B K)).trans
        (latticePolytope_mono (hTprops K hKT).1))
    rw [one_mul, ← hTcover]
    exact (convex_latticePolytope S) hxP (intrinsicInterior_subset hwint)
      (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])))
      (by positivity) (by ring)
  have hw_relint : ∀ K (hKT : K ∈ T), B K = ∅ → w ∈ intrinsicInterior ℝ (latticePolytope K) :=
    fun K hKT hBK ↦ by
      rw [← halfOpenSimplex_self_eq_intrinsicInterior (hTprops K hKT).2.1 (hTprops K hKT).2.2.1,
        mem_halfOpenSimplex]
      have hpos : ∀ v : K, 0 < simplexCoord (hTprops K hKT).2.2.1 v w := fun v ↦ lt_of_le_of_ne
        (not_lt.mp ((hB_iff K hKT v).not.mp (hBK ▸ Finset.notMem_empty _))) (hw_nz K hKT v).symm
      exact ⟨fun v ↦ simplexCoord _ v w, fun v ↦ (hpos v).le, fun v _ ↦ hpos v,
        sum_simplexCoord_eq_one _ (hwA K hKT), (sum_simplexCoord_smul_eq_self _ (hwA K hKT)).symm⟩
  have huniq : ∃! K₀ ∈ T, B K₀ = ∅ := by
    obtain ⟨K₀, hK₀, hw_half⟩ :=
      Set.mem_iUnion₂.mp (hPcover ▸ (intrinsicInterior_subset hwint : w ∈ P))
    obtain ⟨c, hc0, _, hcsum, hweq⟩ := mem_halfOpenSimplex.mp hw_half
    have hBK₀ : B K₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
      have hzK : z ∈ K₀ := Finset.filter_subset _ K₀ hz
      have hc_neg := (hB_iff K₀ hK₀ ⟨z, hzK⟩).mp hz
      rw [hweq, simplexCoord_eq_weight (hTprops K₀ hK₀).2.2.1 hcsum ⟨z, hzK⟩] at hc_neg
      linarith [hc0 ⟨z, hzK⟩]
    exact ⟨K₀, ⟨hK₀, hBK₀⟩, fun K₁ ⟨hK₁, hBK₁⟩ ↦ by_contra fun hne ↦
      Set.disjoint_left.mp (hTdisj K₁ hK₁ K₀ hK₀ hne)
        (hw_relint K₁ hK₁ hBK₁) (hw_relint K₀ hK₀ hBK₀)⟩
  have hIcover : intrinsicInterior ℝ P = ⋃ K ∈ T, halfOpenSimplex K (B' K) := by
    refine Set.Subset.antisymm (fun x hxint ↦ ?_) (Set.iUnion₂_subset fun K hKT x hx ↦ ?_)
    · have hv : x - w ∈ (affineSpan ℝ P).direction := direction_affineSpan ℝ P ▸
        vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hxint) (intrinsicInterior_subset hwint)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
        (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hxint hv)
      let s : ℕ → ℝ := fun n ↦ (δ / 2) * (1 / ((n : ℝ) + 1))
      refine mem_biUnion_halfOpen_of_ray (fun K hKT ↦ (hTprops K hKT).2.2.1) hspan_eq
        (subset_affineSpan ℝ P (intrinsicInterior_subset hxint)) (-1) B' hBsdiff_iff
        s (fun _ ↦ by positivity) (by simpa only [mul_zero] using
          (tendsto_const_nhds (x := δ / 2)).mul tendsto_one_div_add_atTop_nhds_zero_nat) fun n ↦ ?_
      rw [← hTcover]
      have hsn_lt : s n < δ := by
        have hle : s n ≤ δ / 2 := mul_le_of_le_one_right (by positivity)
          ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        linarith [half_lt_self hδ_pos]
      have heq : x + s n • (x - w) = (1 - (-1 : ℝ) * s n) • x + ((-1 : ℝ) * s n) • w := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      exact heq ▸ hδ_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; exact hsn_lt)
    · obtain ⟨t, htP, ht0⟩ := ((eventually_signed_ray_interior (hTprops K hKT).2.1
        (hTprops K hKT).2.2.1 (hwA K hKT) (-1) (Or.inr rfl) (B' K)
        (hBsdiff_iff K hKT) (hw_nz K hKT) hx).and self_mem_nhdsWithin).exists
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht0
      have hyP : (1 - (-1 : ℝ) * t) • x + ((-1 : ℝ) * t) • w ∈ intrinsicClosure ℝ P :=
        subset_intrinsicClosure
          (latticePolytope_mono (hTprops K hKT).1 (intrinsicInterior_subset htP))
      exact (convex_latticePolytope S)
        |>.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hwint hyP
          ⟨t / (1 + t), 1 / (1 + t), by positivity, by positivity,
            by field_simp [show 1 + t ≠ 0 by linarith]; ring, by
              ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              field_simp [show 1 + t ≠ 0 by linarith]; ring⟩
  exact ⟨T, B, B', fun K hKT ↦ ⟨(hTprops K hKT).1, (hTprops K hKT).2.1, (hTprops K hKT).2.2.1,
    (hTprops K hKT).2.2.2, Finset.filter_subset _ K, Finset.sdiff_subset,
    fun v hv ↦ Finset.mem_sdiff.trans (and_iff_right hv), hSdiff_ne K hKT⟩, hPcover,
    hdisj_gen 1 (Or.inl rfl) B (fun K hKT v ↦ by rw [one_mul]; exact hB_iff K hKT v),
    huniq, hIcover, hdisj_gen (-1) (Or.inr rfl) B' hBsdiff_iff⟩

end Triangulation

/-! ### Stanley's nonnegativity theorem and general Ehrhart–Macdonald reciprocity -/

section MainReciprocity

private lemma reflect_finsetSum' {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (N : ℕ) :
    (∑ i ∈ s, f i).reflect N = ∑ i ∈ s, (f i).reflect N := by
  ext k; simp

private lemma ncard_biUnion_latticeSet_of_pairwise_disjoint {ι : Type*} [Finite ι]
    {T : Finset (Finset (ι → ℤ))} {P : Set (ι → ℝ)} {F : Finset (ι → ℤ) → Set (ι → ℝ)}
    (hPbdd : Bornology.IsBounded P) (hFsub : ∀ K ∈ T, F K ⊆ P) (hcover : P = ⋃ K ∈ T, F K)
    (hdisj : ∀ K₁ ∈ T, ∀ K₂ ∈ T, K₁ ≠ K₂ → Disjoint (F K₁) (F K₂)) {q : ℕ} (hq : 0 < q) :
    Set.ncard (latticeSet P q) = ∑ K ∈ T, Set.ncard (latticeSet (F K) q) := by
  classical
  have hfinP := finite_latticeSet_of_isBounded hPbdd q
  have hfinK : ∀ K ∈ T, (latticeSet (F K) q).Finite := fun K hK ↦ hfinP.subset fun _ hz ↦
    mem_latticeSet.mpr (Set.smul_set_mono (hFsub K hK) (mem_latticeSet.mp hz))
  have heq : hfinP.toFinset = T.attach.biUnion fun K ↦ (hfinK K.1 K.2).toFinset := by
    ext z; simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_attach, true_and,
      Subtype.exists, mem_latticeSet, Set.mem_smul_set]
    exact ⟨fun ⟨x, hxP, hqx⟩ ↦ let ⟨K, hKT, hxK⟩ := Set.mem_iUnion₂.mp (hcover ▸ hxP)
        ⟨K, hKT, x, hxK, hqx⟩,
      fun ⟨K, hKT, x, hxK, hqx⟩ ↦ ⟨x, hcover ▸ Set.mem_iUnion₂.mpr ⟨K, hKT, hxK⟩, hqx⟩⟩
  rw [Set.ncard_eq_toFinset_card _ hfinP, heq, Finset.card_biUnion]
  · simp only [← Set.ncard_eq_toFinset_card]
    exact Finset.sum_attach T fun K ↦ Set.ncard (latticeSet (F K) q)
  · intro K₁ _ K₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro z hz₁ hz₂
    rw [Set.Finite.mem_toFinset, mem_latticeSet] at hz₁ hz₂
    rcases hz₁ with ⟨x₁, hx₁, hqx₁⟩; rcases hz₂ with ⟨x₂, hx₂, hqx₂⟩
    exact Set.disjoint_left.mp (hdisj K₁.1 K₁.2 K₂.1 K₂.2 fun h ↦ hne (Subtype.ext h)) hx₁
      ((smul_right_injective (ι → ℝ) (Nat.cast_ne_zero.mpr hq.ne')
        (hqx₁.trans hqx₂.symm)) ▸ hx₂)

private lemma hStarPoly_and_interiorSeries_of_halfOpenDecomp {ι : Type*} [Finite ι]
    {S : Finset (ι → ℤ)} (hS : S.Nonempty) :
    ∃ (T : Finset (Finset (ι → ℤ))) (B : Finset (ι → ℤ) → Finset (ι → ℤ)),
      (∀ K ∈ T, K ⊆ S ∧ K.Nonempty ∧ AffineIndependent ℝ (fun v : K ↦ intCast v.1) ∧
        K.card = affineDim (latticePolytope S) + 1 ∧ B K ⊆ K ∧ ∃ v ∈ K, v ∉ B K) ∧
      hStarPoly (latticePolytope S) =
        ∑ K ∈ T, ∑ p ∈ (finite_maskedParallelepiped K (B K)).toFinset,
          Polynomial.X ^ (p none).toNat ∧
      (1 - PowerSeries.X : PowerSeries ℝ) ^ (affineDim (latticePolytope S) + 1) *
          interiorLatticeSeries (latticePolytope S) =
        ((Polynomial.X * (hStarPoly (latticePolytope S)).reflect
          (affineDim (latticePolytope S)) : ℝ[X]) : PowerSeries ℝ) := by
  classical
  obtain ⟨T, B, B', hTB, hPcover, hPdisj, huniq, hIcover, hIdisj⟩ :=
    exists_halfOpenDecomposition_latticePolytope hS
  set P := latticePolytope S; set d := affineDim P; obtain ⟨K₀, ⟨hK₀, hBK₀⟩, hK₀_uniq⟩ := huniq
  have hcoeSum : ∀ f : Finset (ι → ℤ) → ℝ[X],
      ((∑ K ∈ T, f K : ℝ[X]) : PowerSeries ℝ) = ∑ K ∈ T, (f K : PowerSeries ℝ) := fun f ↦ by
    ext k; simp only [Polynomial.coeff_coe, Polynomial.finsetSum_coeff, map_sum]
  have hEhrSer : ehrhartSeries P = ∑ K ∈ T, halfOpenSeries K (B K) := by
    ext q; rw [coeff_ehrhartSeries, map_sum]; by_cases hq : q = 0
    · subst hq
      have hsum0 : ∑ K ∈ T, PowerSeries.coeff 0 (halfOpenSeries K (B K)) =
          ∑ K ∈ T, (if K = K₀ then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun K hKT ↦ ?_
        have hiff : Disjoint K (B K) ↔ K = K₀ := by
          rw [Finset.disjoint_left]
          exact ⟨fun h ↦ hK₀_uniq K ⟨hKT, Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
              h ((hTB K hKT).2.2.2.2.1 hv) hv⟩,
            fun h ↦ fun v _ hvB ↦ by subst h; exact Finset.notMem_empty v (hBK₀ ▸ hvB)⟩
        by_cases hdisj : Disjoint K (B K)
        · rw [coeff_halfOpenSeries_zero_of_disjoint hdisj,
            ite_eq_left_iff.mpr fun h ↦ (h (hiff.mp hdisj)).elim]
        · rw [coeff_halfOpenSeries_zero_of_not_disjoint hdisj,
            ite_eq_right_iff.mpr fun h ↦ (hdisj (hiff.mpr h)).elim]
      rw [ehrCount_zero (latticePolytope_nonempty_iff.mpr hS), Nat.cast_one, hsum0,
        Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ (h hK₀).elim]
    · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
      rw [ehrCount_def, ncard_biUnion_latticeSet_of_pairwise_disjoint (isBounded_latticePolytope S)
        (fun K hKT ↦ (halfOpenSimplex_subset_latticePolytope K (B K)).trans
          (latticePolytope_mono (hTB K hKT).1)) hPcover hPdisj hqpos,
        Nat.cast_sum]
      exact Finset.sum_congr rfl fun K _ ↦ by rw [coeff_halfOpenSeries_of_pos K (B K) hqpos]
  let H : ℝ[X] := ∑ K ∈ T, ∑ p ∈ (finite_maskedParallelepiped K (B K)).toFinset,
    Polynomial.X ^ (p none).toNat
  have hHdeg : H.natDegree ≤ d := Polynomial.natDegree_sum_le_of_forall_le _ _ fun K hKT ↦
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun p hp ↦ by
      have hp_mem := (finite_maskedParallelepiped K (B K)).mem_toFinset.mp hp
      have := height_lt_card_of_mem_maskedParallelepiped (hTB K hKT).2.2.2.2.2.2.2 hp_mem
      have := height_nonneg_of_mem_maskedParallelepiped hp_mem; have := (hTB K hKT).2.2.2.1
      exact (Polynomial.natDegree_X_pow_le _).trans (by omega)
  have hhStar : hStarPoly P = H := hStarPoly_eq_of_one_sub_X_pow_mul_ehrhartSeries rfl hHdeg (by
    rw [hEhrSer, Finset.mul_sum, hcoeSum]
    exact Finset.sum_congr rfl fun K hKT ↦ by
      rw [← (hTB K hKT).2.2.2.1]
      exact one_sub_X_pow_mul_halfOpenSeries_simplex (B K) (hTB K hKT).2.1 (hTB K hKT).2.2.1)
  have hIntSer : interiorLatticeSeries P = ∑ K ∈ T, halfOpenSeries K (B' K) := by
    ext q; rw [coeff_interiorLatticeSeries, map_sum]; by_cases hq : q = 0
    · subst hq; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; symm
      exact Finset.sum_eq_zero fun K hKT ↦ by
        have hne : ¬ Disjoint K (B' K) := fun h ↦
          let ⟨v, hvK, hvB⟩ := (hTB K hKT).2.2.2.2.2.2.2
          Finset.disjoint_left.mp h hvK (((hTB K hKT).2.2.2.2.2.2.1 v hvK).mpr hvB)
        rw [coeff_halfOpenSeries_zero_of_not_disjoint hne]
    · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
      rw [ite_eq_right_iff.mpr fun h ↦ (hq h).elim, interiorLatticeCount_def,
        interiorLatticeSet_def, ncard_biUnion_latticeSet_of_pairwise_disjoint
          ((isBounded_latticePolytope S).subset intrinsicInterior_subset)
          (fun K hKT _ hx ↦ hIcover ▸ Set.mem_iUnion₂.mpr ⟨K, hKT, hx⟩) hIcover hIdisj
          hqpos, Nat.cast_sum]
      exact Finset.sum_congr rfl fun K _ ↦ by rw [coeff_halfOpenSeries_of_pos K (B' K) hqpos]
  refine ⟨T, B, fun K hKT ↦ ⟨(hTB K hKT).1, (hTB K hKT).2.1, (hTB K hKT).2.2.1,
    (hTB K hKT).2.2.2.1, (hTB K hKT).2.2.2.2.1, (hTB K hKT).2.2.2.2.2.2.2⟩, hhStar, ?_⟩
  rw [hIntSer, Finset.mul_sum, hhStar]; dsimp only [H]
  rw [reflect_finsetSum', Finset.mul_sum, hcoeSum]
  refine Finset.sum_congr rfl fun K hKT ↦ ?_
  rw [← (hTB K hKT).2.2.2.1,
    one_sub_X_pow_mul_halfOpenSeries_simplex (B' K) (hTB K hKT).2.1 (hTB K hKT).2.2.1,
    reflect_maskedParallelepiped_sum (B K) (B' K) (hTB K hKT).2.2.2.2.2.2.1
      (hTB K hKT).2.2.2.2.2.2.2 d (hTB K hKT).2.2.2.1.symm]

/-- Half-open simplicial parallelepiped expansion of $h^*(\mathrm{conv}(S); X)$. -/
theorem hStarPoly_latticePolytope_eq_sum_maskedParallelepiped {ι : Type*} [Finite ι]
    {S : Finset (ι → ℤ)} (hS : S.Nonempty) :
    ∃ (T : Finset (Finset (ι → ℤ))) (B : Finset (ι → ℤ) → Finset (ι → ℤ)),
      (∀ K ∈ T, K ⊆ S ∧ K.Nonempty ∧ AffineIndependent ℝ (fun v : K ↦ intCast v.1) ∧
        K.card = affineDim (latticePolytope S) + 1 ∧ B K ⊆ K ∧ ∃ v ∈ K, v ∉ B K) ∧
      hStarPoly (latticePolytope S) =
        ∑ K ∈ T, ∑ p ∈ (finite_maskedParallelepiped K (B K)).toFinset,
          Polynomial.X ^ (p none).toNat := by
  obtain ⟨T, B, hTB, hhStar, -⟩ := hStarPoly_and_interiorSeries_of_halfOpenDecomp hS
  exact ⟨T, B, hTB, hhStar⟩

/-- **Stanley's Nonnegativity Theorem**: $[X^j] h^*(\mathrm{conv}(S); X) \ge 0$ for all $j$. -/
theorem hStarPoly_latticePolytope_coeff_nonneg {ι : Type*} [Finite ι] {S : Finset (ι → ℤ)}
    (hS : S.Nonempty) (j : ℕ) : 0 ≤ (hStarPoly (latticePolytope S)).coeff j := by
  obtain ⟨_, _, -, hhStar⟩ := hStarPoly_latticePolytope_eq_sum_maskedParallelepiped hS
  rw [hhStar, Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun K _ ↦ ?_; rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_nonneg fun p _ ↦ by rw [Polynomial.coeff_X_pow]; split_ifs <;> norm_num

/-- General interior Ehrhart series identity for
$(1 - X)^{d + 1} \mathrm{Ehr}_{\mathrm{relint}(P)}(X)$. -/
theorem one_sub_X_pow_mul_interiorLatticeSeries_latticePolytope {ι : Type*} [Finite ι]
    {S : Finset (ι → ℤ)} (hS : S.Nonempty) :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (affineDim (latticePolytope S) + 1) *
        interiorLatticeSeries (latticePolytope S) =
      ((Polynomial.X * (hStarPoly (latticePolytope S)).reflect
        (affineDim (latticePolytope S)) : ℝ[X]) : PowerSeries ℝ) := by
  classical
  exact (hStarPoly_and_interiorSeries_of_halfOpenDecomp hS).choose_spec.choose_spec.2.2

/-- **Ehrhart–Macdonald Reciprocity Theorem**: $\mathrm{ehr}_{\mathrm{relint}(P)}(q) =
(-1)^{\dim_{\mathrm{aff}}(P)} L_P(-q)$ for all $q \ge 1$. -/
theorem ehrhartReciprocity_latticePolytope {ι : Type*} [Finite ι] {S : Finset (ι → ℤ)}
    (hS : S.Nonempty) {q : ℕ} (hq : 0 < q) :
    (interiorLatticeCount (latticePolytope S) q : ℝ) =
      (-1 : ℝ) ^ affineDim (latticePolytope S) *
        (ehrhartPoly (latticePolytope S)).eval (-(q : ℝ)) :=
  ehrhartReciprocity_of_interiorSeries (hasEhrhartRationalSeries_latticePolytope hS)
    (one_sub_X_pow_mul_interiorLatticeSeries_latticePolytope hS) hq

/-- For every nonempty lattice polytope ($\iota$ finite),
$[X^d] h^*(P; X) = |\mathrm{relint}(P) \cap \mathbb{Z}^\iota|$. -/
theorem coeff_hStarPoly_affineDim_eq_interiorLatticeCount_one {ι : Type*} [Finite ι]
    {S : Finset (ι → ℤ)} (hS : S.Nonempty) :
    (hStarPoly (latticePolytope S)).coeff (affineDim (latticePolytope S)) =
      (interiorLatticeCount (latticePolytope S) 1 : ℝ) := by
  set P := latticePolytope S
  have h1 := congrArg (PowerSeries.coeff 1)
    (one_sub_X_pow_mul_interiorLatticeSeries_latticePolytope hS)
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    Finset.sum_pair (by decide)] at h1
  simpa [coeff_interiorLatticeSeries_zero, coeff_interiorLatticeSeries_of_pos P one_pos,
    Polynomial.coeff_coe, Polynomial.coeff_reflect] using h1.symm

/-- A nonempty lattice polytope has a relative-interior lattice point iff $[X^d] h^*(P; X) > 0$. -/
theorem interiorLatticeCount_pos_iff_coeff_hStarPoly_affineDim_pos {ι : Type*} [Finite ι]
    {S : Finset (ι → ℤ)} (hS : S.Nonempty) :
    0 < interiorLatticeCount (latticePolytope S) 1 ↔
      0 < (hStarPoly (latticePolytope S)).coeff (affineDim (latticePolytope S)) := by
  rw [coeff_hStarPoly_affineDim_eq_interiorLatticeCount_one hS, Nat.cast_pos]

end MainReciprocity

/-! ### Concrete planar and arbitrary-dimensional family witnesses -/

section Witnesses

private lemma sum_pair_finset {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a b : α} (hab : a ≠ b) (f : ↥({a, b} : Finset α) → β) :
    ∑ v : ↥({a, b} : Finset α), f v = f ⟨a, by simp⟩ + f ⟨b, by simp⟩ := by
  have hu : (Finset.univ : Finset ↥({a, b} : Finset α)) = {⟨a, by simp⟩, ⟨b, by simp⟩} := by
    ext ⟨z, hz⟩; rcases Finset.mem_insert.mp hz with rfl | hz <;> simp_all
  rw [hu, Finset.sum_insert (by simp [hab]), Finset.sum_singleton]

private lemma sum_triple_finset {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : ↥({a, b, c} : Finset α) → β) :
    ∑ v : ↥({a, b, c} : Finset α), f v = f ⟨a, by simp⟩ + (f ⟨b, by simp⟩ + f ⟨c, by simp⟩) := by
  have hu : (Finset.univ : Finset ↥({a, b, c} : Finset α)) =
      {⟨a, by simp⟩, ⟨b, by simp⟩, ⟨c, by simp⟩} := by
    ext ⟨z, hz⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp
  rw [hu, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton]

private lemma interiorLatticeCount_one_of_simplex_eq_singleton {ι : Type*} {S : Finset (ι → ℤ)}
    (hS : S.Nonempty) (hAff : AffineIndependent ℝ (fun v : S ↦ intCast v.1)) {z₀ : ι → ℤ}
    (hz₀ : ∀ z, (∃ c : S → ℝ, (∀ v : S, v.1 ∈ S → 0 < c v) ∧ ∑ v : S, c v = 1 ∧
      intCast z = ∑ v : S, c v • intCast v.1) ↔ z = z₀) :
    interiorLatticeCount (latticePolytope S) 1 = 1 := by
  have hsing : interiorLatticeSet (latticePolytope S) 1 = {z₀} := by
    ext z; rw [mem_interiorLatticeSet, Nat.cast_one, one_smul,
      ← halfOpenSimplex_self_eq_intrinsicInterior hS hAff, mem_halfOpenSimplex,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨c, _, hcpos, hcsum, hzeq⟩ ↦ (hz₀ z).mp ⟨c, hcpos, hcsum, hzeq⟩, fun hz ↦
      let ⟨c, hcpos, hcsum, hzeq⟩ := (hz₀ z).mpr hz
      ⟨c, fun v ↦ (hcpos v v.2).le, hcpos, hcsum, hzeq⟩⟩
  rw [interiorLatticeCount_def, hsing, Set.ncard_singleton]

private lemma unitSquarePolytope_eq :
    latticePolytope ({![0, 0], ![1, 0], ![0, 1], ![1, 1]} : Finset (Fin 2 → ℤ)) =
      {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := by
  let S : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![0, 1], ![1, 1]}
  have hv (a b : ℤ) (hm : ![a, b] ∈ S) : ![(a : ℝ), (b : ℝ)] ∈ latticePolytope S := by
    convert intCast_mem_latticePolytope hm using 1; ext i; fin_cases i <;> rfl
  refine Set.Subset.antisymm (convexHull_min (fun y ⟨z, hzS, hy⟩ i ↦ by
    subst hy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hzS
    rcases hzS with rfl | rfl | rfl | rfl <;> fin_cases i <;> norm_num [intCast_apply])
    fun a ha b hb u v hu hv _ i ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith [(ha i).1, (hb i).1], by nlinarith [(ha i).2, (hb i).2]⟩) fun x hx ↦ ?_
  have hseg (b : ℤ) (hb0 : ![0, b] ∈ S) (hb1 : ![1, b] ∈ S) :
      ![x 0, (b : ℝ)] ∈ latticePolytope S := by
    convert (convex_latticePolytope S) (hv 0 b hb0) (hv 1 b hb1) (sub_nonneg.mpr (hx 0).2)
      (hx 0).1 (sub_add_cancel 1 (x 0)) using 1; ext i; fin_cases i <;> [simp; (simp; ring)]
  convert (convex_latticePolytope S) (hseg 0 (by simp [S]) (by simp [S]))
    (hseg 1 (by simp [S]) (by simp [S])) (sub_nonneg.mpr (hx 1).2) (hx 1).1
    (sub_add_cancel 1 (x 1)) using 1; ext i; fin_cases i <;> [simp; simp]; ring

private lemma unitSquarePolytope_interior_eq :
    interior (latticePolytope ({![0, 0], ![1, 0], ![0, 1], ![1, 1]} : Finset (Fin 2 → ℤ))) =
      {x : Fin 2 → ℝ | ∀ i, 0 < x i ∧ x i < 1} := by
  have hpi : {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1} =
      Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]
  rw [unitSquarePolytope_eq, hpi, interior_pi_set Set.finite_univ]; ext x; simp [interior_Icc]

private lemma unitSquarePolytope_affineDim :
    affineDim (latticePolytope ({![0, 0], ![1, 0], ![0, 1], ![1, 1]} : Finset (Fin 2 → ℤ))) = 2 :=
  (affineDim_eq_card_of_nonempty_interior ⟨fun _ ↦ (1 / 2 : ℝ),
    unitSquarePolytope_interior_eq.symm ▸ fun _ ↦ by norm_num⟩).trans (Fintype.card_fin 2)

/-- Witness on the unit square $[0, 1]^2$: there are no interior lattice points at $q = 1$. -/
theorem unitSquarePolytope_interiorLatticeCount_one :
    interiorLatticeCount
      (latticePolytope ({![0, 0], ![1, 0], ![0, 1], ![1, 1]} : Finset (Fin 2 → ℤ))) 1 = 0 := by
  rw [interiorLatticeCount_eq_ncard_interior (unitSquarePolytope_affineDim.trans
      (Fintype.card_fin 2).symm), unitSquarePolytope_interior_eq,
    show latticeSet {x : Fin 2 → ℝ | ∀ i, 0 < x i ∧ x i < 1} 1 = ∅ from by
      ext z; simp only [mem_latticeSet, Nat.cast_one, one_smul, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_forall]; refine ⟨0, fun ⟨h0, h1⟩ ↦ ?_⟩
      have : (0 : ℤ) < z 0 := by exact_mod_cast h0
      have : z 0 < (1 : ℤ) := by exact_mod_cast h1
      omega, Set.ncard_empty]

/-- Witness on $[0, 1]^2$: the $2$-nd dilate $(0, 2)^2$ contains uniquely $(1, 1)$. -/
theorem unitSquarePolytope_interiorLatticeCount_two :
    interiorLatticeCount
      (latticePolytope ({![0, 0], ![1, 0], ![0, 1], ![1, 1]} : Finset (Fin 2 → ℤ))) 2 = 1 := by
  rw [interiorLatticeCount_eq_ncard_interior (unitSquarePolytope_affineDim.trans
      (Fintype.card_fin 2).symm), unitSquarePolytope_interior_eq,
    show latticeSet {x : Fin 2 → ℝ | ∀ i, 0 < x i ∧ x i < 1} 2 = {![1, 1]} from by
      ext z; rw [mem_latticeSet, Set.mem_smul_set, Set.mem_singleton_iff]; constructor
      · rintro ⟨x, hx, hqx⟩; ext i; have hi : (z i : ℝ) = 2 * x i := (congrFun hqx i).symm
        have : (0 : ℤ) < z i := by exact_mod_cast (hi ▸ mul_pos two_pos (hx i).1 : (0 : ℝ) < z i)
        have : z i < (2 : ℤ) := by exact_mod_cast (hi ▸ by linarith [(hx i).2] : (z i : ℝ) < 2)
        have hzeq : z i = 1 := by omega
        fin_cases i <;> simpa using hzeq
      · rintro rfl; exact ⟨fun _ ↦ 1 / 2, fun _ ↦ by norm_num,
          funext fun i ↦ by fin_cases i <;> norm_num⟩, Set.ncard_singleton]

/-- Witness on the unit square $[0, 1]^2$: $[X^2] h^*([0, 1]^2; X) = 0$. -/
theorem unitSquarePolytope_coeff_two_hStarPoly :
    (hStarPoly (latticePolytope ({![0, 0], ![1, 0], ![0, 1], ![1, 1]} :
      Finset (Fin 2 → ℤ)))).coeff 2 = 0 := by
  have h1 := coeff_hStarPoly_affineDim_eq_interiorLatticeCount_one (by simp :
    ({![0, 0], ![1, 0], ![0, 1], ![1, 1]} : Finset (Fin 2 → ℤ)).Nonempty)
  rwa [unitSquarePolytope_affineDim, unitSquarePolytope_interiorLatticeCount_one,
    Nat.cast_zero] at h1

private lemma tripleSimplex_affineIndependent :
    AffineIndependent ℝ
      (fun v : ({![0, 0], ![3, 0], ![0, 3]} : Finset (Fin 2 → ℤ)) ↦ intCast v.1) := by
  rw [affineIndependent_iff_of_fintype]; intro w hw_sum hw_vec ⟨z, hz⟩
  rw [Finset.univ.weightedVSub_eq_linear_combination hw_sum] at hw_vec
  rw [sum_triple_finset (by decide) (by decide) (by decide)] at hw_sum hw_vec
  have hx0 := congrFun hw_vec 0; have hx1 := congrFun hw_vec 1
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, intCast_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul] at hx0 hx1
  norm_num at hx0 hx1; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> linarith

/-- Witness on $3\Delta_2$: $\mathrm{ehr}_{\mathrm{relint}(3\Delta_2)}(1) = 1$. -/
theorem tripleSimplex_interiorLatticeCount_one :
    interiorLatticeCount
      (latticePolytope ({![0, 0], ![3, 0], ![0, 3]} : Finset (Fin 2 → ℤ))) 1 = 1 := by
  refine interiorLatticeCount_one_of_simplex_eq_singleton (by simp) tripleSimplex_affineIndependent
    (z₀ := ![1, 1]) fun z ↦ ⟨fun ⟨c, hcpos, hcsum, hzeq⟩ ↦ ?_, fun h ↦ h ▸ ⟨fun _ ↦ 1 / 3,
      fun _ _ ↦ by norm_num,
      by rw [sum_triple_finset (by decide) (by decide) (by decide)]; norm_num,
      by rw [sum_triple_finset (by decide) (by decide) (by decide)]
         ext i; fin_cases i <;> simp [intCast_apply]⟩⟩
  rw [sum_triple_finset (by decide) (by decide) (by decide)] at hcsum hzeq
  have h0 := congrFun hzeq 0; have h1 := congrFun hzeq 1
  simp only [intCast_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1; norm_num at h0 h1
  have := hcpos ⟨![0, 0], by simp⟩ (by simp); have := hcpos ⟨![3, 0], by simp⟩ (by simp)
  have := hcpos ⟨![0, 3], by simp⟩ (by simp)
  have : (0 : ℤ) < z 0 := by exact_mod_cast (by linarith : (0 : ℝ) < z 0)
  have : (0 : ℤ) < z 1 := by exact_mod_cast (by linarith : (0 : ℝ) < z 1)
  have : z 0 + z 1 < (3 : ℤ) := by exact_mod_cast (by linarith : (z 0 : ℝ) + z 1 < 3)
  ext i; fin_cases i <;> simp <;> omega

/-- Witness on the triple simplex $3\Delta_2$: $[X^2] h^*(3\Delta_2; X) = 1$. -/
theorem tripleSimplex_coeff_two_hStarPoly :
    (hStarPoly (latticePolytope ({![0, 0], ![3, 0], ![0, 3]} :
      Finset (Fin 2 → ℤ)))).coeff 2 = 1 := by
  have hcard : ({![0, 0], ![3, 0], ![0, 3]} : Finset (Fin 2 → ℤ)).card = 3 := by decide
  have := affineDim_latticePolytope_of_affineIndependent (by simp) tripleSimplex_affineIndependent
  have h1 := coeff_hStarPoly_affineDim_eq_interiorLatticeCount_one (by simp :
    ({![0, 0], ![3, 0], ![0, 3]} : Finset (Fin 2 → ℤ)).Nonempty)
  rwa [show affineDim (latticePolytope ({![0, 0], ![3, 0], ![0, 3]} : Finset (Fin 2 → ℤ))) = 2 by
    omega, tripleSimplex_interiorLatticeCount_one, Nat.cast_one] at h1

private lemma segmentFinTwo_affineIndependent :
    AffineIndependent ℝ
      (fun v : ({![0, 0], ![2, 0]} : Finset (Fin 2 → ℤ)) ↦ intCast v.1) := by
  rw [affineIndependent_iff_of_fintype]; intro w hw_sum hw_vec ⟨z, hz⟩
  rw [Finset.univ.weightedVSub_eq_linear_combination hw_sum] at hw_vec
  rw [sum_pair_finset (by decide)] at hw_sum hw_vec; have hx0 := congrFun hw_vec 0
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, intCast_apply, Matrix.cons_val_zero,
    smul_eq_mul] at hx0; norm_num at hx0
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> linarith

/-- Non-full-dimensional witness: $[(0, 0), (2, 0)] \subseteq \mathbb{R}^2$ has affine dim $1$. -/
theorem segmentFinTwo_affineDim :
    affineDim (latticePolytope ({![0, 0], ![2, 0]} : Finset (Fin 2 → ℤ))) = 1 := by
  have hcard : ({![0, 0], ![2, 0]} : Finset (Fin 2 → ℤ)).card = 2 := by decide
  have := affineDim_latticePolytope_of_affineIndependent (by simp) segmentFinTwo_affineIndependent
  omega

/-- Non-full-dimensional witness: $[(0, 0), (2, 0)] \subseteq \mathbb{R}^2$ has empty
Euclidean interior. -/
theorem segmentFinTwo_interior_eq_empty :
    interior (latticePolytope ({![0, 0], ![2, 0]} : Finset (Fin 2 → ℤ))) = ∅ := by
  by_contra hne
  have hdim := affineDim_eq_card_of_nonempty_interior (Set.nonempty_iff_ne_empty.mpr hne)
  rw [segmentFinTwo_affineDim, Fintype.card_fin] at hdim; norm_num at hdim

/-- Non-full-dimensional witness: $\mathrm{relint}([(0, 0), (2, 0)])$ contains uniquely $(1, 0)$. -/
theorem segmentFinTwo_interiorLatticeCount_one :
    interiorLatticeCount (latticePolytope ({![0, 0], ![2, 0]} : Finset (Fin 2 → ℤ))) 1 = 1 := by
  refine interiorLatticeCount_one_of_simplex_eq_singleton (by simp) segmentFinTwo_affineIndependent
    (z₀ := ![1, 0]) fun z ↦ ⟨fun ⟨c, hcpos, hcsum, hzeq⟩ ↦ ?_, fun h ↦ h ▸ ⟨fun _ ↦ 1 / 2,
      fun _ _ ↦ by norm_num, by rw [sum_pair_finset (by decide)]; norm_num,
      by rw [sum_pair_finset (by decide)]; ext i; fin_cases i <;> simp [intCast_apply]⟩⟩
  rw [sum_pair_finset (by decide)] at hcsum hzeq
  have h0 := congrFun hzeq 0; have h1 := congrFun hzeq 1
  simp only [intCast_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1; norm_num at h0 h1
  have := hcpos ⟨![0, 0], by simp⟩ (by simp); have := hcpos ⟨![2, 0], by simp⟩ (by simp)
  have : (0 : ℤ) < z 0 := by exact_mod_cast (by linarith : (0 : ℝ) < z 0)
  have : z 0 < (2 : ℤ) := by exact_mod_cast (by linarith : (z 0 : ℝ) < 2)
  ext i; fin_cases i <;> simp <;> omega

/-- Non-full-dimensional witness: $[X^1] h^*([(0, 0), (2, 0)]; X) = 1$. -/
theorem segmentFinTwo_coeff_one_hStarPoly :
    (hStarPoly (latticePolytope ({![0, 0], ![2, 0]} : Finset (Fin 2 → ℤ)))).coeff 1 = 1 := by
  have h1 := coeff_hStarPoly_affineDim_eq_interiorLatticeCount_one (by simp :
    ({![0, 0], ![2, 0]} : Finset (Fin 2 → ℤ)).Nonempty)
  rwa [segmentFinTwo_affineDim, segmentFinTwo_interiorLatticeCount_one, Nat.cast_one] at h1

/-! #### Arbitrary-dimensional unit cubes $[0, 1]^d$ and standard simplices $\Delta_d$ -/

/-- The unit $d$-cube $[0, 1]^d \subseteq \mathbb{R}^d$. -/
@[expose] def unitCube (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- Definitional characterization of `LatticePolytope.unitCube`. -/
theorem unitCube_def (d : ℕ) : unitCube d = {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := rfl

/-- Membership characterization for `LatticePolytope.unitCube`. -/
@[simp, grind =] lemma mem_unitCube {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitCube d ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := Iff.rfl

/-- The $\{0, 1\}^d$ integer vertex set of the unit $d$-cube. -/
@[expose] def unitCubeVertices (d : ℕ) : Finset (Fin d → ℤ) :=
  Finset.univ.image fun f : Fin d → Fin 2 ↦ fun i ↦ (f i : ℤ)

/-- Definitional characterization of `LatticePolytope.unitCubeVertices`. -/
theorem unitCubeVertices_def (d : ℕ) :
    unitCubeVertices d = Finset.univ.image fun f : Fin d → Fin 2 ↦ fun i ↦ (f i : ℤ) := rfl

/-- `unitCubeVertices d` is nonempty for every dimension $d \in \mathbb{N}$. -/
theorem unitCubeVertices_nonempty (d : ℕ) : (unitCubeVertices d).Nonempty :=
  ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩

/-- For every $d \in \mathbb{N}$, $[0, 1]^d$ equals `latticePolytope (unitCubeVertices d)`. -/
theorem unitCube_eq_latticePolytope (d : ℕ) :
    unitCube d = latticePolytope (unitCubeVertices d) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) ?_
  · let g : Fin d → Fin 2 → ℝ := fun i b ↦ if b = 0 then 1 - x i else x i
    let w : (Fin d → Fin 2) → ℝ := fun f ↦ ∏ i : Fin d, g i (f i)
    let v : (Fin d → Fin 2) → (Fin d → ℝ) := fun f ↦ intCast fun i ↦ (f i : ℤ)
    have hg1 : ∀ i : Fin d, ∑ b : Fin 2, g i b = 1 := fun i ↦ by
      rw [Fin.sum_univ_two]; dsimp only [g]; simp
    have hw0 : ∀ f ∈ (Finset.univ : Finset (Fin d → Fin 2)), 0 ≤ w f := fun f _ ↦
      Finset.prod_nonneg fun i _ ↦ by
        dsimp only [g]; split_ifs
        · exact sub_nonneg.mpr (hx i).2
        · exact (hx i).1
    have hwsum : ∑ f : Fin d → Fin 2, w f = 1 := by
      rw [show (∑ f : Fin d → Fin 2, w f) = ∏ i : Fin d, ∑ b : Fin 2, g i b from
        (Fintype.prod_sum g).symm]
      exact Finset.prod_eq_one fun i _ ↦ hg1 i
    have hx_eq : ∑ f : Fin d → Fin 2, w f • v f = x := by
      ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, intCast_apply]
      let h : Fin d → Fin 2 → ℝ := fun i b ↦ if i = j then g i b * ((b : ℤ) : ℝ) else g i b
      have hterm : ∀ f : Fin d → Fin 2, w f * ((f j : ℤ) : ℝ) = ∏ i : Fin d, h i (f i) := by
        intro f; dsimp only [w]
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ g i (f i)) (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun i ↦ h i (f i)) (Finset.mem_univ j)]
        have hj : h j (f j) = g j (f j) * ((f j : ℤ) : ℝ) := by simp [h]
        have hrest : ∏ i ∈ Finset.univ.erase j, g i (f i) =
            ∏ i ∈ Finset.univ.erase j, h i (f i) :=
          Finset.prod_congr rfl fun i hi ↦ by simp [h, (Finset.mem_erase.mp hi).1]
        rw [hj, hrest]; ring
      simp_rw [hterm]
      rw [show (∑ f : Fin d → Fin 2, ∏ i : Fin d, h i (f i)) =
          ∏ i : Fin d, ∑ b : Fin 2, h i b from (Fintype.prod_sum h).symm,
        Finset.prod_eq_single j (fun i _ hi ↦ by simpa [h, hi] using hg1 i)
          (fun hm ↦ absurd (Finset.mem_univ j) hm)]
      rw [Fin.sum_univ_two]; dsimp only [h, g]; simp
    rw [← hx_eq]
    exact (convex_latticePolytope (unitCubeVertices d)).sum_mem hw0 hwsum
      fun f _ ↦ intCast_mem_latticePolytope (Finset.mem_image_of_mem _ (Finset.mem_univ f))
  · rw [latticePolytope_def]
    refine convexHull_min (fun y ⟨z, hz, hy⟩ i ↦ ?_)
      (fun a ha b hb u v hu hv _ i ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mem_unitCube] at ha hb ⊢
        exact ⟨by nlinarith [(ha i).1, (hb i).1], by nlinarith [(ha i).2, (hb i).2]⟩)
    subst hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨f, _, rfl⟩
    have hf := (f i).isLt
    simp only [intCast_apply]
    exact ⟨by exact_mod_cast (by omega : (0 : ℤ) ≤ f i),
      by exact_mod_cast (by omega : (f i : ℤ) ≤ 1)⟩

/-- The Euclidean interior of `unitCube d` is $(0, 1)^d$. -/
theorem unitCube_interior_eq (d : ℕ) :
    interior (unitCube d) = {x | ∀ i, 0 < x i ∧ x i < 1} := by
  have hpi : unitCube d = Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 := by
    ext x; simp only [mem_unitCube, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]
  rw [hpi, interior_pi_set Set.finite_univ]; ext x; simp [interior_Icc]

/-- The affine dimension of `unitCube d` is $d$. -/
theorem unitCube_affineDim (d : ℕ) : affineDim (unitCube d) = d :=
  (affineDim_eq_card_of_nonempty_interior ⟨fun _ ↦ (1 / 2 : ℝ),
    unitCube_interior_eq d ▸ fun _ ↦ by norm_num⟩).trans (Fintype.card_fin d)

/-- **Ehrhart Count of the Unit $d$-Cube**: $L_{[0, 1]^d}(q) = (q + 1)^d$
for all $d, q \in \mathbb{N}$. -/
theorem unitCube_ehrCount (d q : ℕ) : ehrCount (unitCube d) q = (q + 1) ^ d := by
  have hmem : ∀ z : Fin d → ℤ, z ∈ latticeSet (unitCube d) q ↔ ∀ i, 0 ≤ z i ∧ z i ≤ q := by
    intro z; rcases Nat.eq_zero_or_pos q with rfl | hq
    · have hne : (unitCube d).Nonempty := ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
      rw [show latticeSet (unitCube d) 0 = {0} from latticeSet_zero_of_nonempty hne,
        Set.mem_singleton_iff, funext_iff]
      exact ⟨fun h i ↦ by simp [h i], fun h i ↦ by
        have hi := h i; simp only [Nat.cast_zero] at hi; simp only [Pi.zero_apply]; omega⟩
    · have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
      rw [mem_latticeSet, Set.mem_smul_set]
      refine ⟨fun ⟨x, hx, hqx⟩ i ↦ ?_,
        fun hz ↦ ⟨fun i ↦ (z i : ℝ) / q, fun i ↦ ?_, funext fun i ↦ ?_⟩⟩
      · have hi : (z i : ℝ) = (q : ℝ) * x i := (congrFun hqx i).symm
        constructor
        · exact_mod_cast (hi ▸ mul_nonneg hqpos.le (hx i).1 : (0 : ℝ) ≤ z i)
        · exact_mod_cast (hi ▸ mul_le_of_le_one_right hqpos.le (hx i).2 : (z i : ℝ) ≤ q)
      · exact ⟨div_nonneg (by exact_mod_cast (hz i).1) hqpos.le,
          (div_le_one hqpos).mpr (by exact_mod_cast (hz i).2)⟩
      · simp [mul_div_cancel₀ _ hqpos.ne']
  let e : latticeSet (unitCube d) q ≃ (Fin d → Fin (q + 1)) :=
    { toFun := fun z i ↦ ⟨(z.1 i).toNat, by
        have hz := (hmem z.1).mp z.2 i; omega⟩
      invFun := fun g ↦ ⟨fun i ↦ (g i : ℤ), (hmem _).mpr fun i ↦ by
        have hg := (g i).isLt; omega⟩
      left_inv := fun z ↦ Subtype.ext (funext fun i ↦ by
        have hz := (hmem z.1).mp z.2 i; dsimp only; omega)
      right_inv := fun g ↦ funext fun i ↦ Fin.ext (by simp) }
  rw [ehrCount_def, ← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- **Interior Ehrhart Count of the Unit $d$-Cube**: $\mathrm{ehr}^\circ_{[0, 1]^d}(q) = (q - 1)^d$
for all $d \in \mathbb{N}$ and $q \ge 1$. -/
theorem unitCube_interiorLatticeCount (d : ℕ) {q : ℕ} (hq : 0 < q) :
    interiorLatticeCount (unitCube d) q = (q - 1) ^ d := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hmem : ∀ z : Fin d → ℤ,
      z ∈ latticeSet {x : Fin d → ℝ | ∀ i, 0 < x i ∧ x i < 1} q ↔
        ∀ i, 1 ≤ z i ∧ z i ≤ (q : ℤ) - 1 := fun z ↦ by
    rw [mem_latticeSet, Set.mem_smul_set]
    refine ⟨fun ⟨x, hx, hqx⟩ i ↦ ?_,
      fun hz ↦ ⟨fun i ↦ (z i : ℝ) / q, fun i ↦ ?_, funext fun i ↦ ?_⟩⟩
    · have hi : (z i : ℝ) = (q : ℝ) * x i := (congrFun hqx i).symm
      have h0 : (0 : ℤ) < z i := by exact_mod_cast (hi ▸ mul_pos hqpos (hx i).1 : (0 : ℝ) < z i)
      have hq' : z i < (q : ℤ) := by
        exact_mod_cast (hi ▸ mul_lt_of_lt_one_right hqpos (hx i).2 : (z i : ℝ) < q)
      omega
    · have h1 : (0 : ℝ) < z i := by exact_mod_cast (show (0 : ℤ) < z i by have := (hz i).1; omega)
      have h2 : (z i : ℝ) < q := by exact_mod_cast (show z i < (q : ℤ) by have := (hz i).2; omega)
      exact ⟨div_pos h1 hqpos, (div_lt_one hqpos).mpr h2⟩
    · simp [mul_div_cancel₀ _ hqpos.ne']
  let e : latticeSet {x : Fin d → ℝ | ∀ i, 0 < x i ∧ x i < 1} q ≃ (Fin d → Fin (q - 1)) :=
    { toFun := fun z i ↦ ⟨(z.1 i - 1).toNat, by
        have hz := (hmem z.1).mp z.2 i; omega⟩
      invFun := fun g ↦ ⟨fun i ↦ (g i : ℤ) + 1, (hmem _).mpr fun i ↦ by
        have hg := (g i).isLt; omega⟩
      left_inv := fun z ↦ Subtype.ext (funext fun i ↦ by
        have hz := (hmem z.1).mp z.2 i; dsimp only; omega)
      right_inv := fun g ↦ funext fun i ↦ Fin.ext (by simp) }
  rw [interiorLatticeCount_eq_ncard_interior
      ((unitCube_affineDim d).trans (Fintype.card_fin d).symm),
    unitCube_interior_eq d, ← Nat.card_coe_set_eq, Nat.card_congr e,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- The Ehrhart polynomial of the unit $d$-cube is $(X + 1)^d$. -/
theorem unitCube_ehrhartPoly (d : ℕ) :
    ehrhartPoly (unitCube d) = (Polynomial.X + 1) ^ d := by
  have hrat : HasEhrhartRationalSeries (unitCube d) := by
    rw [unitCube_eq_latticePolytope d]
    exact hasEhrhartRationalSeries_latticePolytope (unitCubeVertices_nonempty d)
  refine (ehrhartPoly_unique hrat fun q ↦ ?_).symm
  simp [unitCube_ehrCount d q]

/-- **Ehrhart–Macdonald Reciprocity on the Unit $d$-Cube**:
$\mathrm{ehr}^\circ_{[0, 1]^d}(q) = (-1)^d L_{[0, 1]^d}(-q)$
for all $d \in \mathbb{N}$ and $q \ge 1$. -/
theorem unitCube_ehrhartReciprocity (d : ℕ) {q : ℕ} (hq : 0 < q) :
    (interiorLatticeCount (unitCube d) q : ℝ) =
      (-1 : ℝ) ^ d * (ehrhartPoly (unitCube d)).eval (-(q : ℝ)) := by
  have hrec := ehrhartReciprocity_latticePolytope (unitCubeVertices_nonempty d) hq
  rwa [← unitCube_eq_latticePolytope d, unitCube_affineDim d] at hrec

/-- The standard unimodular $d$-simplex $\Delta_d \subseteq \mathbb{R}^d$. -/
@[expose] def stdSimplex (d : ℕ) : Set (Fin d → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- Definitional characterization of `LatticePolytope.stdSimplex`. -/
theorem stdSimplex_def (d : ℕ) :
    stdSimplex d = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := rfl

/-- Membership characterization for `LatticePolytope.stdSimplex`. -/
@[simp, grind =] lemma mem_stdSimplex {d : ℕ} {x : Fin d → ℝ} :
    x ∈ stdSimplex d ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := Iff.rfl

/-- The vertex set $\{0, e_0, \dots, e_{d-1}\} \subseteq \mathbb{Z}^d$ of $\Delta_d$. -/
@[expose] def stdSimplexVertices (d : ℕ) : Finset (Fin d → ℤ) :=
  insert 0 (Finset.univ.image fun i : Fin d ↦ Pi.single i (1 : ℤ))

/-- Definitional characterization of `LatticePolytope.stdSimplexVertices`. -/
theorem stdSimplexVertices_def (d : ℕ) :
    stdSimplexVertices d =
      insert 0 (Finset.univ.image fun i : Fin d ↦ Pi.single i (1 : ℤ)) := rfl

/-- `stdSimplexVertices d` is nonempty for every $d \in \mathbb{N}$. -/
theorem stdSimplexVertices_nonempty (d : ℕ) : (stdSimplexVertices d).Nonempty :=
  Finset.insert_nonempty _ _

private lemma zero_notMem_stdSimplex_image (d : ℕ) :
    (0 : Fin d → ℤ) ∉ Finset.univ.image (fun i : Fin d ↦ Pi.single i (1 : ℤ)) := by
  rw [Finset.mem_image]; rintro ⟨i, _, hi⟩
  have := congrFun hi i; simp at this

private lemma stdSimplex_single_inj (d : ℕ) :
    Function.Injective (fun i : Fin d ↦ Pi.single i (1 : ℤ)) := fun i j hij ↦ by
  by_contra hne
  have := congrFun hij i
  simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this

/-- `stdSimplexVertices d` has cardinality $d + 1$. -/
theorem stdSimplexVertices_card (d : ℕ) : (stdSimplexVertices d).card = d + 1 := by
  rw [stdSimplexVertices_def, Finset.card_insert_of_notMem (zero_notMem_stdSimplex_image d),
    Finset.card_image_of_injective _ (stdSimplex_single_inj d), Finset.card_fin, add_comm]

private noncomputable def stdSimplexVertexEquiv (d : ℕ) :
    Option (Fin d) ≃ stdSimplexVertices d where
  toFun := Option.elim' ⟨0, Finset.mem_insert_self _ _⟩ fun i ↦
    ⟨Pi.single i 1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  invFun v := if hv : v.1 = 0 then none else
    let i := Classical.choose (Finset.mem_image.mp ((Finset.mem_insert.mp v.2).resolve_left hv))
    some i
  left_inv o := by
    cases o with
    | none => simp
    | some i =>
      dsimp only
      have hne : (Pi.single i (1 : ℤ) : Fin d → ℤ) ≠ 0 := fun h ↦ by
        have := congrFun h i; simp at this
      split_ifs with h
      · exact (hne h).elim
      · congr 1
        exact stdSimplex_single_inj d
          (Classical.choose_spec (Finset.mem_image.mp
            ((Finset.mem_insert.mp (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem (fun k : Fin d ↦ Pi.single k (1 : ℤ))
                (Finset.mem_univ i)))).resolve_left h))).2
  right_inv v := by
    dsimp only; split_ifs with h
    · exact Subtype.ext h.symm
    · exact Subtype.ext
        (Classical.choose_spec (Finset.mem_image.mp ((Finset.mem_insert.mp v.2).resolve_left h))).2

/-- The vertices of the standard $d$-simplex are affinely independent over $\mathbb{R}$. -/
theorem stdSimplexVertices_affineIndependent (d : ℕ) :
    AffineIndependent ℝ (fun v : stdSimplexVertices d ↦ intCast v.1) := by
  let e := stdSimplexVertexEquiv d
  rw [affineIndependent_iff_of_fintype]; intro w hw_sum hw_vec v
  rw [Finset.univ.weightedVSub_eq_linear_combination hw_sum] at hw_vec
  have hwi : ∀ i : Fin d, w (e (some i)) = 0 := fun i ↦ by
    have hci := congrFun hw_vec i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, intCast_apply] at hci
    rw [← Equiv.sum_comp e, Fintype.sum_option] at hci
    have h0 : w (e none) * ((e none).1 i : ℝ) = 0 := by
      simp [e, stdSimplexVertexEquiv]
    have hsum : ∑ j : Fin d, w (e (some j)) * ((e (some j)).1 i : ℝ) = w (e (some i)) := by
      rw [Finset.sum_eq_single i]
      · simp [e, stdSimplexVertexEquiv]
      · intro j _ hji
        simp [e, stdSimplexVertexEquiv, Pi.single_eq_of_ne (Ne.symm hji)]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    linarith
  have hw0 : w (e none) = 0 := by
    rw [← Equiv.sum_comp e w, Fintype.sum_option] at hw_sum
    simpa [hwi] using hw_sum
  have hv_eq : e (e.symm v) = v := e.apply_symm_apply v
  rw [← hv_eq]
  cases e.symm v with
  | none => exact hw0
  | some i => exact hwi i

/-- For every $d \in \mathbb{N}$, $\Delta_d$ equals `latticePolytope (stdSimplexVertices d)`. -/
theorem stdSimplex_eq_latticePolytope (d : ℕ) :
    stdSimplex d = latticePolytope (stdSimplexVertices d) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) ?_
  · let e := stdSimplexVertexEquiv d
    let c : Option (Fin d) → ℝ := Option.elim' (1 - ∑ i, x i) x
    have hc0 : ∀ o ∈ (Finset.univ : Finset (Option (Fin d))), 0 ≤ c o := fun o _ ↦ by
      cases o with
      | none => exact sub_nonneg.mpr hx.2
      | some i => exact hx.1 i
    have hcsum : ∑ o : Option (Fin d), c o = 1 := by
      rw [Fintype.sum_option]; dsimp only [c]; simp
    have hceq : ∑ o : Option (Fin d), c o • intCast (e o).1 = x := by
      rw [Fintype.sum_option]; ext j
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, intCast_apply]
      have h0 : c none * ((e none).1 j : ℝ) = 0 := by simp [e, stdSimplexVertexEquiv]
      have h1 : ∑ i : Fin d, c (some i) * ((e (some i)).1 j : ℝ) = x j := by
        rw [Finset.sum_eq_single j]
        · simp [c, e, stdSimplexVertexEquiv]
        · intro i _ hij; simp [e, stdSimplexVertexEquiv, Pi.single_eq_of_ne (Ne.symm hij)]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      rw [h0, zero_add, h1]
    rw [← hceq]
    exact (convex_latticePolytope (stdSimplexVertices d)).sum_mem hc0 hcsum
      fun o _ ↦ intCast_mem_latticePolytope (e o).2
  · rw [latticePolytope_def]
    refine convexHull_min (fun y ⟨z, hz, hy⟩ ↦ ?_)
      (fun a ha b hb u v hu hv huv ↦ ⟨fun i ↦ add_nonneg (mul_nonneg hu (ha.1 i))
        (mul_nonneg hv (hb.1 i)), by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        nlinarith [ha.2, hb.2]⟩)
    subst hy
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | him
    · simp [mem_stdSimplex]
    · rcases Finset.mem_image.mp him with ⟨i, _, rfl⟩
      refine ⟨fun j ↦ ?_, ?_⟩
      · by_cases hji : j = i <;> simp [intCast_apply, hji]
      · simp only [intCast_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hm; exact absurd (Finset.mem_univ i) hm

/-- The affine dimension of `stdSimplex d` is $d$. -/
theorem stdSimplex_affineDim (d : ℕ) : affineDim (stdSimplex d) = d := by
  have hdim := affineDim_latticePolytope_of_affineIndependent
    (stdSimplexVertices_nonempty d) (stdSimplexVertices_affineIndependent d)
  rw [← stdSimplex_eq_latticePolytope d, stdSimplexVertices_card d] at hdim
  omega

private lemma halfOpenParallelepiped_stdSimplexVertices (d : ℕ) :
    halfOpenParallelepiped (stdSimplexVertices d) = {0} := by
  let e := stdSimplexVertexEquiv d
  ext p; rw [Set.mem_singleton_iff]
  refine ⟨fun hp ↦ ?_, fun h ↦ h ▸ zero_mem_halfOpenParallelepiped _⟩
  rcases mem_halfOpenParallelepiped.mp hp with ⟨a, ha, hpeq⟩
  have hai : ∀ i : Fin d, a (e (some i)) = 0 ∧ p (some i) = 0 := fun i ↦ by
    have hsome := congrFun hpeq (some i)
    simp only [intCast_apply, Finset.sum_apply, Pi.smul_apply, simplexConeVec_some,
      smul_eq_mul] at hsome
    rw [← Equiv.sum_comp e, Fintype.sum_option] at hsome
    have h0 : a (e none) * ((e none).1 i : ℝ) = 0 := by simp [e, stdSimplexVertexEquiv]
    have hsum : ∑ j : Fin d, a (e (some j)) * ((e (some j)).1 i : ℝ) = a (e (some i)) := by
      rw [Finset.sum_eq_single i]
      · simp [e, stdSimplexVertexEquiv]
      · intro j _ hji; simp [e, stdSimplexVertexEquiv, Pi.single_eq_of_ne (Ne.symm hji)]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [h0, zero_add, hsum] at hsome
    have hlo : (0 : ℤ) ≤ p (some i) := by exact_mod_cast hsome ▸ (ha (e (some i))).1
    have hhi : p (some i) < (1 : ℤ) := by exact_mod_cast hsome ▸ (ha (e (some i))).2
    have hp0 : p (some i) = 0 := by omega
    refine ⟨?_, hp0⟩; linarith [show (p (some i) : ℝ) = 0 by simp [hp0]]
  have hanone : p none = 0 := by
    have hnone := congrFun hpeq none
    simp only [intCast_apply, Finset.sum_apply, Pi.smul_apply, simplexConeVec_none,
      Int.cast_one, smul_eq_mul, mul_one] at hnone
    rw [← Equiv.sum_comp e, Fintype.sum_option] at hnone
    simp only [fun i ↦ (hai i).1, Finset.sum_const_zero, add_zero] at hnone
    have hlo : (0 : ℤ) ≤ p none := by exact_mod_cast hnone ▸ (ha (e none)).1
    have hhi : p none < (1 : ℤ) := by exact_mod_cast hnone ▸ (ha (e none)).2
    omega
  funext o; cases o with
  | none => exact hanone
  | some i => exact (hai i).2

/-- The $h^*$-polynomial of the standard unimodular $d$-simplex is $1$. -/
theorem stdSimplex_hStarPoly (d : ℕ) : hStarPoly (stdSimplex d) = 1 := by
  rw [stdSimplex_eq_latticePolytope d, hStarPoly_latticePolytope_of_affineIndependent
    (stdSimplexVertices_nonempty d) (stdSimplexVertices_affineIndependent d)]
  have hfin : (finite_halfOpenParallelepiped (stdSimplexVertices d)).toFinset = {0} := by
    ext p; simp [halfOpenParallelepiped_stdSimplexVertices d]
  rw [hfin, Finset.sum_singleton]; simp

/-- **Ehrhart Count of the Standard $d$-Simplex**:
$L_{\Delta_d}(q) = \binom{q + d}{d}$ for all $d, q \in \mathbb{N}$. -/
theorem stdSimplex_ehrCount (d q : ℕ) : ehrCount (stdSimplex d) q = (q + d).choose d := by
  have hser := one_sub_X_pow_mul_ehrhartSeries_simplex (stdSimplexVertices_nonempty d)
    (stdSimplexVertices_affineIndependent d)
  have hfin : (finite_halfOpenParallelepiped (stdSimplexVertices d)).toFinset = {0} := by
    ext p; simp [halfOpenParallelepiped_stdSimplexVertices d]
  rw [hfin, Finset.sum_singleton, stdSimplexVertices_card d] at hser
  simp only [Pi.zero_apply, Int.toNat_zero, pow_zero, Polynomial.coe_one] at hser
  have hinv := congrArg ((PowerSeries.invOneSubPow ℝ (d + 1)).val * ·) hser
  rw [← mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℝ (d + 1),
    Units.val_inv, one_mul, mul_one, ← stdSimplex_eq_latticePolytope d] at hinv
  have hq := congrArg (PowerSeries.coeff q) hinv
  rw [coeff_ehrhartSeries, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.coeff_mk, add_comm d q] at hq
  exact Nat.cast_injective hq

/-- **Interior Ehrhart Count of the Standard $d$-Simplex**:
$\mathrm{ehr}^\circ_{\Delta_d}(q) = \binom{q - 1}{d}$ for all $d \in \mathbb{N}$ and $q \ge 1$. -/
theorem stdSimplex_interiorLatticeCount (d : ℕ) {q : ℕ} (hq : 0 < q) :
    interiorLatticeCount (stdSimplex d) q = (q - 1).choose d := by
  have hser := one_sub_X_pow_mul_interiorLatticeSeries_simplex (stdSimplexVertices_nonempty d)
    (stdSimplexVertices_affineIndependent d)
  rw [← stdSimplex_eq_latticePolytope d, stdSimplex_affineDim d, stdSimplex_hStarPoly d,
    Polynomial.reflect_one, ← pow_succ',
    show ((Polynomial.X ^ (d + 1) : ℝ[X]) : PowerSeries ℝ) = PowerSeries.X ^ (d + 1) by simp]
    at hser
  have hinv := congrArg ((PowerSeries.invOneSubPow ℝ (d + 1)).val * ·) hser
  rw [← mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℝ (d + 1),
    Units.val_inv, one_mul, mul_comm] at hinv
  have hqcoeff := congrArg (PowerSeries.coeff q) hinv
  rw [coeff_interiorLatticeSeries_of_pos (stdSimplex d) hq, PowerSeries.coeff_X_pow_mul',
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk] at hqcoeff
  split_ifs at hqcoeff with hle
  · have hidx : d + (q - (d + 1)) = q - 1 := by omega
    rw [hidx] at hqcoeff
    exact Nat.cast_injective hqcoeff
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.cast_eq_zero.mp hqcoeff

end Witnesses

end LatticePolytope
