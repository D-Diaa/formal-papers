module

public import PaperLib.Analysis.PolyhedralBanach.FacePoly
public import PaperLib.Combinatorics.LatticePolytope.RationalPolytope
public import Mathlib.Analysis.Convex.Intrinsic

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.Analysis.Normed.Affine.AddTorsor.Bases

/-!
# Visible-Facet Covers, Simplicial Subdivisions, and Half-Open Partitions

This module constructs geometric simplicial subdivisions and half-open decompositions for convex
polytopes and rational polytopes in $\mathbb{R}^\iota$ (`[Finite ι]`):

- **Visible-facet pyramid cover** (`LatticePolytope.visibleFacets_cover_polytope`): for any
  polytope $P$ of dimension $\ge 1$ in a finite-dimensional real normed space and any $x_0 \in P$,
  the pyramids $\mathrm{conv}(\{x_0\} \cup G)$ over facets $G$ of $P$ with $x_0 \notin G$ cover
  $P$.
- **Disjoint-interior rational simplex cover** (`LatticePolytope.exists_rationalSimplexCover`):
  every nonempty rational polytope $P_{\mathbb{Q}}(S) \subseteq \mathbb{R}^\iota$ admits a finite
  cover by full-dimensional rational simplices $\sigma \subseteq S$ whose relative interiors are
  pairwise disjoint.
- **Half-open and dual-open simplex partition**
  (`LatticePolytope.exists_halfOpen_rationalSimplex_partition`): using a generic interior point
  $w \in \mathrm{relint}(P_{\mathbb{Q}}(S))$, every simplex $\sigma$ in the cover is partitioned by
  its visible facets $E(\sigma) \subsetneq \sigma$ so that the half-open simplices partition $P$
  and the complementary open-facet simplices partition $\mathrm{relint}(P)$.
-/

public section

open scoped BigOperators Pointwise

namespace LatticePolytope

section VisibleFacets

private lemma facet_of_irredundant_row_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {g : Fin n → (E →ᴬ[ℝ] ℝ)} {P : Set E}
    {J : Finset (Fin n)} {j₀ : Fin n} (hj₀ : j₀ ∈ J)
    (hPJ : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j ∈ J, g j x ≤ 0})
    (hp₀_int : ∃ p₀ ∈ P, ∀ j ∈ J, g j p₀ < 0)
    (hz_ex : ∃ z ∈ affineSpan ℝ P, (∀ j ∈ J.erase j₀, g j z ≤ 0) ∧ 0 < g j₀ z) :
    Convex.IsFacet P {x ∈ P | g j₀ x = 0} := by
  classical
  obtain ⟨p₀, hp₀P, hp₀_lt⟩ := hp₀_int
  obtain ⟨z, hzA, hzerase, hgj₀z_pos⟩ := hz_ex
  have hdenom : 0 < g j₀ z - g j₀ p₀ := by linarith [hp₀_lt j₀ hj₀]
  let t : ℝ := (-g j₀ p₀) / (g j₀ z - g j₀ p₀)
  let y : E := AffineMap.lineMap p₀ z t
  have ht_pos : 0 < t := div_pos (by linarith [hp₀_lt j₀ hj₀]) hdenom
  have ht_lt1 : t < 1 := by dsimp [t]; rw [div_lt_one hdenom]; linarith
  have hyA : y ∈ affineSpan ℝ P := AffineMap.lineMap_mem t (subset_affineSpan ℝ P hp₀P) hzA
  have hgy (j : Fin n) : g j y = (1 - t) * g j p₀ + t * g j z := by
    change (g j).toAffineMap (AffineMap.lineMap p₀ z t) = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]; rfl
  have hgy₀ : g j₀ y = 0 := by rw [hgy j₀]; dsimp [t]; field_simp; ring
  have hgy_erase : ∀ j ∈ J.erase j₀, g j y < 0 := fun j hj ↦ by
    rw [hgy j]
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr ht_lt1) (hp₀_lt j (Finset.mem_of_mem_erase hj)),
      mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hzerase j hj)]
  have hyP : y ∈ P := by
    rw [hPJ]
    exact ⟨hyA, fun j hj ↦ if h : j = j₀ then h ▸ hgy₀.le
      else (hgy_erase j (Finset.mem_erase.mpr ⟨h, hj⟩)).le⟩
  let L : vectorSpan ℝ P →ₗ[ℝ] ℝ := (g j₀).contLinear.toLinearMap.domRestrict (vectorSpan ℝ P)
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have hev := LinearMap.congr_fun h0 ⟨z - p₀,
      direction_affineSpan ℝ P ▸ AffineSubspace.vsub_mem_direction hzA (subset_affineSpan ℝ P hp₀P)⟩
    have hdiff : (g j₀).contLinear (z - p₀) = g j₀ z - g j₀ p₀ := (g j₀).contLinear_apply_vsub z p₀
    simp only [L, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe,
      LinearMap.zero_apply] at hev
    linarith
  have hspanH :
      vectorSpan ℝ {x ∈ P | g j₀ x = 0} = (LinearMap.ker L).map (vectorSpan ℝ P).subtype := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, haH, b, hbH, rfl⟩
      refine ⟨⟨a - b, vsub_mem_vectorSpan ℝ haH.1 hbH.1⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      change (g j₀).contLinear (a - b) = 0
      rw [← vsub_eq_sub, (g j₀).contLinear_apply_vsub a b, vsub_eq_sub, haH.2, hbH.2, sub_self]
    · rintro v ⟨⟨v', hv'P⟩, hv'ker, rfl⟩
      change (g j₀).contLinear v' = 0 at hv'ker
      have hev_lt : ∀ᶠ ε : ℝ in nhds (0 : ℝ), ∀ j ∈ J.erase j₀, g j (y + ε • v') < 0 :=
        (Filter.eventually_all_finset (J.erase j₀)).mpr fun j hj ↦
          (((g j).continuous.comp (continuous_const.add
            (continuous_id.smul continuous_const))).continuousAt (x := (0 : ℝ))).eventually_lt
            continuousAt_const (by change g j (y + (0 : ℝ) • v') < 0; rw [zero_smul, add_zero]
                                   exact hgy_erase j hj)
      obtain ⟨ε, hε_pos, hε_lt⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Set.Ioi 0))
        (hev_lt.filter_mono nhdsWithin_le_nhds)).exists
      have hye_A : y + ε • v' ∈ affineSpan ℝ P := by
        rw [add_comm, ← vadd_eq_add]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.smul_mem _ ε (direction_affineSpan ℝ P ▸ hv'P)) hyA
      have hye_eq : g j₀ (y + ε • v') = 0 := by
        have := (g j₀).contLinear_apply_vsub (y + ε • v') y
        simp only [vsub_eq_sub, add_sub_cancel_left, map_smul, hv'ker, smul_zero, hgy₀,
          sub_zero] at this
        exact this.symm
      have hye_H : y + ε • v' ∈ {x ∈ P | g j₀ x = 0} := ⟨by
        rw [hPJ]
        exact ⟨hye_A, fun j hj ↦ if h : j = j₀ then h ▸ hye_eq.le
          else (hε_lt j (Finset.mem_erase.mpr ⟨h, hj⟩)).le⟩, hye_eq⟩
      simpa [add_sub_cancel_left, inv_smul_smul₀ (Set.mem_Ioi.mp hε_pos).ne'] using
        (vectorSpan ℝ {x ∈ P | g j₀ x = 0}).smul_mem ε⁻¹
          (vsub_mem_vectorSpan ℝ hye_H ⟨hyP, hgy₀⟩)
  have hface : Convex.IsFace P {x ∈ P | g j₀ x = 0} := by
    rw [Convex.isFace_iff]
    refine fun _ ↦ ⟨(g j₀).contLinear, ?_⟩
    ext x; simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro hxP
    have hx_le : g j₀ x ≤ 0 := by rw [hPJ] at hxP; exact hxP.2 j₀ hj₀
    refine ⟨fun hx0 w hwP ↦ ?_, fun hmax ↦ ?_⟩
    · rw [hPJ] at hwP
      have hsub : (g j₀).contLinear w - (g j₀).contLinear x = g j₀ w - g j₀ x := by
        rw [← map_sub, ← vsub_eq_sub, (g j₀).contLinear_apply_vsub w x, vsub_eq_sub]
      linarith [hwP.2 j₀ hj₀]
    · have hmaxy := hmax y hyP
      have hsub : (g j₀).contLinear y - (g j₀).contLinear x = g j₀ y - g j₀ x := by
        rw [← map_sub, ← vsub_eq_sub, (g j₀).contLinear_apply_vsub y x, vsub_eq_sub]
      linarith
  refine ⟨hface, ⟨y, hyP, hgy₀⟩, fun hHP ↦ (hp₀_lt j₀ hj₀).ne (hHP ▸ hp₀P).2, ?_⟩
  rw [Convex.affineDim_def, Convex.affineDim_def, hspanH,
    Submodule.finrank_map_subtype_eq (vectorSpan ℝ P) (LinearMap.ker L)]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hL_ne

/-- If `P` is a convex polytope of affine dimension at least `1` in a finite-dimensional real
normed space and `x₀ ∈ P`, then the pyramids `convexHull ℝ (insert x₀ G)` over facets `G` of `P`
not containing `x₀` cover `P`. -/
theorem visibleFacets_cover_polytope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : Convex.IsPolytope P)
    (hdim : 1 ≤ Convex.affineDim P) {x₀ : E} (hx₀ : x₀ ∈ P) :
    P = ⋃ G ∈ {G : Set E | Convex.IsFacet P G ∧ x₀ ∉ G}, convexHull ℝ (insert x₀ G) := by
  classical
  have hPne : P.Nonempty := ⟨x₀, hx₀⟩
  let vis : Set (Set E) := {G : Set E | Convex.IsFacet P G ∧ x₀ ∉ G}
  have hsub : (⋃ G ∈ vis, convexHull ℝ (insert x₀ G)) ⊆ P := by
    refine Set.iUnion₂_subset fun G hG ↦ ?_
    exact convexHull_min (Set.insert_subset hx₀ (Convex.isFace_iff.mp hG.1.1).subset) hP.convex
  refine Set.Subset.antisymm (fun x hxP ↦ ?_) hsub
  obtain ⟨n, g, hPeq⟩ := TauCeti.isConvexPolyhedron_iff.mp
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hPne, hP⟩).isConvexPolyhedron
  let I : Finset (Fin n) := Finset.univ.filter (fun j ↦ ∃ p ∈ P, g j p < 0)
  have hP_I : P = {z | z ∈ affineSpan ℝ P ∧ ∀ j ∈ I, g j z ≤ 0} := by
    ext z; simp only [Set.mem_ofPred_eq]
    refine ⟨fun hzP ↦ ⟨subset_affineSpan ℝ P hzP, fun j _ ↦ by rw [hPeq] at hzP; exact hzP j⟩,
      fun ⟨hzA, hI⟩ ↦ ?_⟩
    rw [hPeq]; intro j
    exact if hj : j ∈ I then hI j hj else le_of_eq (AffineMap.eqOn_affineSpan
      (f := (g j).toAffineMap) (g := (0 : E →ᵃ[ℝ] ℝ)) (fun p hp ↦
        le_antisymm (by rw [hPeq] at hp; exact hp j) (not_lt.mp fun hlt ↦
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, p, hp, hlt⟩))) hzA)
  let valid := I.powerset.filter (fun J ↦ P = {z | z ∈ affineSpan ℝ P ∧ ∀ j ∈ J, g j z ≤ 0})
  obtain ⟨J, hJvalid, hJmin⟩ := Finset.exists_min_image valid Finset.card
    ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self I, hP_I⟩⟩
  have hJI : J ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hJvalid).1
  have hPJ : P = {z | z ∈ affineSpan ℝ P ∧ ∀ j ∈ J, g j z ≤ 0} := (Finset.mem_filter.mp hJvalid).2
  obtain ⟨p₀, hp₀int⟩ := hPne.intrinsicInterior hP.convex
  have hp₀_lt : ∀ j ∈ J, g j p₀ < 0 := fun j hj ↦
    ((TauCeti.mem_intrinsicInterior_iff_forall_lt g hPeq).mp hp₀int).2 j
      (Finset.mem_filter.mp (hJI hj)).2
  have hfacet_of : ∀ j₀ ∈ J, Convex.IsFacet P {z ∈ P | g j₀ z = 0} := fun j₀ hj₀ ↦ by
    have hz_ex : ∃ z ∈ affineSpan ℝ P, (∀ j ∈ J.erase j₀, g j z ≤ 0) ∧ 0 < g j₀ z := by
      by_contra hall; push Not at hall
      have hv : J.erase j₀ ∈ valid := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset j₀ J).trans hJI),
         Set.Subset.antisymm (fun z hz ↦ by rw [hPJ] at hz; exact ⟨hz.1, fun j hj ↦
           hz.2 j (Finset.mem_of_mem_erase hj)⟩) fun z ⟨hzA, hzJ⟩ ↦ by
           rw [hPJ]; exact ⟨hzA, fun j hj ↦ if h : j = j₀ then h ▸ hall z hzA hzJ
             else hzJ j (Finset.mem_erase.mpr ⟨h, hj⟩)⟩⟩
      linarith [hJmin (J.erase j₀) hv, Finset.card_erase_lt_of_mem hj₀]
    exact facet_of_irredundant_row_aux hj₀ hPJ ⟨p₀, intrinsicInterior_subset hp₀int, hp₀_lt⟩ hz_ex
  have hray_cover : ∀ x' ∈ P, x' ≠ x₀ → ∃ G ∈ vis, x' ∈ convexHull ℝ (insert x₀ G) := by
    intro x' hx'P hne
    let T : Set ℝ := {t : ℝ | 1 ≤ t ∧ x₀ + t • (x' - x₀) ∈ P}
    have hT_ne : T.Nonempty := ⟨1, le_rfl, by simpa using hx'P⟩
    have hT_bdd : BddAbove T := by
      obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).mp hP.isBounded
      have hv_pos : 0 < ‖x' - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      refine ⟨(max R 0 + ‖x₀‖) / ‖x' - x₀‖, fun t ⟨ht1, htP⟩ ↦ ?_⟩
      have hbd : ‖x₀ + t • (x' - x₀)‖ ≤ R := by simpa [dist_zero_right] using hR htP
      have hnm : t * ‖x' - x₀‖ = ‖t • (x' - x₀)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ t)]
      have htri : ‖t • (x' - x₀)‖ ≤ ‖x₀ + t • (x' - x₀)‖ + ‖x₀‖ := by
        simpa [add_sub_cancel_left] using norm_sub_le (x₀ + t • (x' - x₀)) x₀
      exact (le_div_iff₀ hv_pos).mpr (by linarith [le_max_left R 0])
    have hT_closed : IsClosed T := isClosed_Ici.inter
      (hP.isCompact.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
    let tStar : ℝ := sSup T
    have htStar_mem : tStar ∈ T := hT_closed.csSup_mem hT_ne hT_bdd
    have htStar_ge1 : 1 ≤ tStar := htStar_mem.1
    let y : E := x₀ + tStar • (x' - x₀)
    have hyP : y ∈ P := htStar_mem.2
    have hnot_ext : ∀ ε : ℝ, 0 < ε → y + ε • (y - x₀) ∉ P := fun ε hε hmem ↦ by
      have hsub_eq : y - x₀ = tStar • (x' - x₀) := by simp [y]
      have hmem' : (1 + ε) * tStar ∈ T := ⟨by nlinarith, by
        rwa [show x₀ + ((1 + ε) * tStar) • (x' - x₀) = y + ε • (y - x₀) by
          rw [hsub_eq, smul_smul]; dsimp [y]; module]⟩
      linarith [le_csSup hT_bdd hmem', mul_pos hε (by linarith : 0 < tStar)]
    have hyA : y ∈ affineSpan ℝ P := subset_affineSpan ℝ P hyP
    have hx₀A : x₀ ∈ affineSpan ℝ P := subset_affineSpan ℝ P hx₀
    have hex_j₀ : ∃ j₀ ∈ J, g j₀ y = 0 ∧ 0 < (g j₀).contLinear (y - x₀) := by
      by_contra hall; push Not at hall
      let Jlt := J.filter (fun j ↦ g j y < 0)
      have hev : ∀ᶠ ε : ℝ in nhds (0 : ℝ), ∀ j ∈ Jlt, g j (y + ε • (y - x₀)) < 0 :=
        (Filter.eventually_all_finset Jlt).mpr fun j hj ↦
          (((g j).continuous.comp (continuous_const.add
            (continuous_id.smul continuous_const))).continuousAt (x := (0 : ℝ))).eventually_lt
            continuousAt_const (by simpa using (Finset.mem_filter.mp hj).2)
      obtain ⟨ε, hε_pos, hε_lt⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Set.Ioi 0))
        (hev.filter_mono nhdsWithin_le_nhds)).exists
      have hyε_A : y + ε • (y - x₀) ∈ affineSpan ℝ P := by
        rw [add_comm, ← vadd_eq_add]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.smul_mem _ ε (AffineSubspace.vsub_mem_direction hyA hx₀A)) hyA
      have hyε_P : y + ε • (y - x₀) ∈ P := by
        rw [hPJ]; refine ⟨hyε_A, fun j hj ↦ ?_⟩
        have hjy_le : g j y ≤ 0 := by rw [hPJ] at hyP; exact hyP.2 j hj
        rcases lt_or_eq_of_le hjy_le with hlt | heq
        · exact (hε_lt j (Finset.mem_filter.mpr ⟨hj, hlt⟩)).le
        · have hlin := hall j hj heq
          have hval := (g j).contLinear_apply_vsub (y + ε • (y - x₀)) y
          simp only [vsub_eq_sub, add_sub_cancel_left, map_smul, heq, sub_zero, smul_eq_mul] at hval
          rw [← hval]; exact mul_nonpos_of_nonneg_of_nonpos (Set.mem_Ioi.mp hε_pos).le hlin
      exact hnot_ext ε (Set.mem_Ioi.mp hε_pos) hyε_P
    rcases hex_j₀ with ⟨j₀, hj₀J, hj₀y, hj₀pos⟩
    have hj₀x₀ : g j₀ x₀ < 0 := by
      have hdiff := (g j₀).contLinear_apply_vsub y x₀
      simp only [vsub_eq_sub, hj₀y, zero_sub] at hdiff; linarith
    let G : Set E := {z ∈ P | g j₀ z = 0}
    have hGvis : G ∈ vis := ⟨hfacet_of j₀ hj₀J, fun hm ↦ hj₀x₀.ne hm.2⟩
    refine ⟨G, hGvis, ?_⟩
    have ht_inv_pos : 0 < tStar⁻¹ := inv_pos.mpr (by linarith)
    have ht_inv_le1 : tStar⁻¹ ≤ 1 := inv_le_one_of_one_le₀ htStar_ge1
    have hx'_eq : x' = (1 - tStar⁻¹) • x₀ + tStar⁻¹ • y := by
      dsimp [y]
      rw [smul_add, smul_smul, inv_mul_cancel₀ (by linarith : tStar ≠ 0), one_smul]
      module
    rw [hx'_eq]
    exact (convex_convexHull ℝ (insert x₀ G))
      (subset_convexHull ℝ _ (Set.mem_insert x₀ G))
      (subset_convexHull ℝ _ (Set.mem_insert_of_mem x₀ ⟨hyP, hj₀y⟩))
      (sub_nonneg.mpr ht_inv_le1) ht_inv_pos.le (sub_add_cancel 1 tStar⁻¹)
  by_cases hxx₀ : x = x₀
  · subst x
    have hex_ne : ∃ x₁ ∈ P, x₁ ≠ x₀ := by
      by_contra h; push Not at h
      have hsubP : P.Subsingleton := fun a ha b hb ↦ (h a ha).trans (h b hb).symm
      have : Convex.affineDim P = 0 := Convex.affineDim_eq_zero_iff_subsingleton.mpr hsubP
      omega
    obtain ⟨x₁, hx₁P, hx₁ne⟩ := hex_ne
    obtain ⟨G, hG, -⟩ := hray_cover x₁ hx₁P hx₁ne
    exact Set.mem_iUnion₂.mpr ⟨G, hG, subset_convexHull ℝ _ (Set.mem_insert x₀ G)⟩
  · obtain ⟨G, hG, hxG⟩ := hray_cover x hxP hxx₀
    exact Set.mem_iUnion₂.mpr ⟨G, hG, hxG⟩

end VisibleFacets

section SimplexCover

private lemma rationalPolytope_mono {ι : Type*} {S T : Finset (ι → ℚ)} (hST : S ⊆ T) :
    rationalPolytope S ⊆ rationalPolytope T := by
  rw [rationalPolytope_def, rationalPolytope_def]
  exact convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hST))

private lemma rationalPolytope_insert {ι : Type*} [DecidableEq (ι → ℚ)]
    (v₀ : ι → ℚ) (τ : Finset (ι → ℚ)) :
    rationalPolytope (insert v₀ τ) = convexHull ℝ (insert (ratCast v₀) (rationalPolytope τ)) := by
  rw [rationalPolytope_def, rationalPolytope_def, Finset.coe_insert, Set.image_insert_eq]
  exact Set.Subset.antisymm
    (convexHull_mono (Set.insert_subset_insert (subset_convexHull ℝ _)))
    (convexHull_min (Set.insert_subset (subset_convexHull ℝ _ (Set.mem_insert _ _))
      (convexHull_mono (Set.subset_insert _ _))) (convex_convexHull ℝ _))

private lemma rationalPolytope_eq_range {ι : Type*} (σ : Finset (ι → ℚ)) :
    rationalPolytope σ = convexHull ℝ (Set.range fun v : ↥σ ↦ ratCast v.1) := by
  rw [rationalPolytope_def]; congr 1; ext z; simp

private lemma affineDim_rationalPolytope_eq_sub_one {ι : Type*} {σ : Finset (ι → ℚ)}
    (hσ : σ.Nonempty) (hAff : AffineIndependent ℝ (fun v : σ ↦ ratCast v.1)) :
    affineDim (rationalPolytope σ) + 1 = σ.card := by
  have : Nonempty σ := hσ.coe_sort
  rw [affineDim_def, rationalPolytope_eq_range, ← direction_affineSpan,
    affineSpan_convexHull, direction_affineSpan,
    AffineIndependent.finrank_vectorSpan_add_one hAff, Fintype.card_coe]

private lemma affineIndependent_insert_of_notMem_affineSpan {ι : Type*} [DecidableEq (ι → ℚ)]
    {τ : Finset (ι → ℚ)} (hAff : AffineIndependent ℝ (fun v : τ ↦ ratCast v.1))
    {v₀ : ι → ℚ} (hv₀ : ratCast v₀ ∉ affineSpan ℝ (rationalPolytope τ)) :
    AffineIndependent ℝ (fun v : ↥(insert v₀ τ) ↦ ratCast v.1) := by
  have hv₀τ : v₀ ∉ τ := fun hm ↦
    hv₀ (subset_affineSpan ℝ _ (ratCast_mem_rationalPolytope hm))
  let i₀ : ↥(insert v₀ τ) := ⟨v₀, Finset.mem_insert_self v₀ τ⟩
  let e : {y : ↥(insert v₀ τ) // y ≠ i₀} ≃ ↥τ :=
    { toFun := fun ⟨⟨v, hv⟩, hne⟩ ↦ ⟨v, (Finset.mem_insert.mp hv).elim
        (fun heq ↦ False.elim (hne (Subtype.ext heq))) id⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨⟨v, Finset.mem_insert_of_mem hv⟩,
        fun heq ↦ hv₀τ (by
          have h : v = v₀ := congrArg (Subtype.val : ↥(insert v₀ τ) → _) heq
          exact h ▸ hv)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have ha : AffineIndependent ℝ (fun x : {y : ↥(insert v₀ τ) // y ≠ i₀} ↦ ratCast x.1.1) :=
    hAff.comp_embedding e.toEmbedding
  have hi : ratCast i₀.1 ∉ affineSpan ℝ
      ((fun v : ↥(insert v₀ τ) ↦ ratCast v.1) '' {x | x ≠ i₀}) := by
    refine fun hmem ↦ hv₀ ?_
    have hsub : ((fun v : ↥(insert v₀ τ) ↦ ratCast v.1) '' {x | x ≠ i₀}) ⊆
        rationalPolytope τ := by
      rintro _ ⟨⟨v, hv⟩, hne, rfl⟩
      exact ratCast_mem_rationalPolytope ((Finset.mem_insert.mp hv).elim
        (fun heq ↦ False.elim (hne (Subtype.ext heq))) id)
    exact affineSpan_mono ℝ hsub hmem
  exact AffineIndependent.affineIndependent_of_notMem_span ha hi

private lemma notMem_affineSpan_of_isFace_notMem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P F : Set E} (hF : Convex.IsFace P F) (hFne : F.Nonempty)
    {x₀ : E} (hx₀P : x₀ ∈ P) (hx₀F : x₀ ∉ F) : x₀ ∉ affineSpan ℝ F := by
  intro hx₀A
  obtain ⟨l, hl⟩ := (Convex.isFace_iff.mp hF) hFne
  obtain ⟨y₀, hy₀F⟩ := hFne
  have hy₀_mem : y₀ ∈ {x ∈ P | ∀ z ∈ P, l z ≤ l x} := hl ▸ hy₀F
  have hconst : Set.EqOn l.toLinearMap.toAffineMap (AffineMap.const ℝ E (l y₀)) F := by
    intro y hyF
    have hy_mem : y ∈ {x ∈ P | ∀ z ∈ P, l z ≤ l x} := hl ▸ hyF
    exact le_antisymm (hy₀_mem.2 y hy_mem.1) (hy_mem.2 y₀ hy₀_mem.1)
  have hlx₀ : l x₀ = l y₀ := AffineMap.eqOn_affineSpan hconst hx₀A
  exact hx₀F (hl ▸ ⟨hx₀P, fun z hz ↦ hlx₀.symm ▸ hy₀_mem.2 z hz⟩)

private lemma pyramid_param_le_of_isFace_aux {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {P F : Set E} (hF : Convex.IsFace P F) (hFne : F.Nonempty)
    {x₀ : E} (hx₀P : x₀ ∈ P) (hx₀F : x₀ ∉ F) {t₁ t₂ : ℝ} (ht₂ : t₂ ≤ 1) {q₁ q₂ : E}
    (hq₁ : q₁ ∈ F) (hq₂ : q₂ ∈ P) (heq : (1 - t₁) • q₁ + t₁ • x₀ = (1 - t₂) • q₂ + t₂ • x₀) :
    t₂ ≤ t₁ := by
  obtain ⟨l, hl⟩ := (Convex.isFace_iff.mp hF) hFne
  have hq₁_mem : q₁ ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x} := hl ▸ hq₁
  have hlx₀_lt : l x₀ < l q₁ := lt_of_le_of_ne (hq₁_mem.2 x₀ hx₀P) fun hv ↦
    hx₀F (hl ▸ ⟨hx₀P, fun y hy ↦ (hq₁_mem.2 y hy).trans hv.symm.le⟩)
  have hl_eq : (1 - t₁) * l q₁ + t₁ * l x₀ = (1 - t₂) * l q₂ + t₂ * l x₀ := by
    simpa only [map_add, map_smul, smul_eq_mul] using congrArg l heq
  nlinarith [mul_le_mul_of_nonneg_left (hq₁_mem.2 q₂ hq₂) (sub_nonneg.mpr ht₂)]

private lemma convexHull_insert_inter_convexHull_insert_aux {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] {P F₁ F₂ : Set E} (hP : Convex ℝ P)
    (hF₁ : Convex.IsFace P F₁) (hF₂ : Convex.IsFace P F₂) {x₀ : E} (hx₀P : x₀ ∈ P)
    (hx₀₁ : x₀ ∉ F₁) (hx₀₂ : x₀ ∉ F₂) :
    convexHull ℝ (insert x₀ F₁) ∩ convexHull ℝ (insert x₀ F₂) =
      convexHull ℝ (insert x₀ (F₁ ∩ F₂)) := by
  refine Set.Subset.antisymm ?_ fun x hx ↦
    ⟨convexHull_mono (Set.insert_subset_insert Set.inter_subset_left) hx,
     convexHull_mono (Set.insert_subset_insert Set.inter_subset_right) hx⟩
  rcases F₁.eq_empty_or_nonempty with rfl | hF₁ne; · simp
  rcases F₂.eq_empty_or_nonempty with rfl | hF₂ne; · simp
  rintro x ⟨hx₁, hx₂⟩
  have hF₁exp := Convex.isFace_iff.mp hF₁
  have hF₂exp := Convex.isFace_iff.mp hF₂
  rw [← Convex.pyramid_def, Convex.mem_pyramid_iff (hF₁exp.convex hP) hF₁ne] at hx₁
  rw [← Convex.pyramid_def, Convex.mem_pyramid_iff (hF₂exp.convex hP) hF₂ne] at hx₂
  rcases hx₁ with ⟨t₁, ht₁, q₁, hq₁, rfl⟩
  rcases hx₂ with ⟨t₂, ht₂, q₂, hq₂, heq⟩
  have ht_eq : t₁ = t₂ := le_antisymm
    (pyramid_param_le_of_isFace_aux hF₂ hF₂ne hx₀P hx₀₂ ht₁.2 hq₂ (hF₁exp.subset hq₁) heq.symm)
    (pyramid_param_le_of_isFace_aux hF₁ hF₁ne hx₀P hx₀₁ ht₂.2 hq₁ (hF₂exp.subset hq₂) heq)
  subst ht_eq
  by_cases ht1 : t₁ = 1
  · subst ht1; simpa using subset_convexHull ℝ (insert x₀ (F₁ ∩ F₂)) (Set.mem_insert x₀ _)
  · have hq_eq : q₁ = q₂ := by
      simpa [inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm ht1))] using
        congrArg ((1 - t₁)⁻¹ • ·) (add_right_cancel heq)
    subst hq_eq
    exact (convex_convexHull ℝ (insert x₀ (F₁ ∩ F₂)))
      (subset_convexHull ℝ _ (Set.mem_insert_of_mem x₀ ⟨hq₁, hq₂⟩))
      (subset_convexHull ℝ _ (Set.mem_insert x₀ _))
      (sub_nonneg.mpr ht₁.2) ht₁.1 (sub_add_cancel 1 t₁)

private lemma affineDim_convexHull_insert_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (x₀ : E) {A : Set E} (hAne : A.Nonempty) :
    Convex.affineDim (convexHull ℝ (insert x₀ A)) ≤ Convex.affineDim A + 1 := by
  obtain ⟨a₀, ha₀⟩ := hAne
  have hsub : vectorSpan ℝ (insert x₀ A) ≤ vectorSpan ℝ A ⊔ Submodule.span ℝ {x₀ - a₀} := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hmem : ∀ z ∈ insert x₀ A,
        z - a₀ ∈ vectorSpan ℝ A ⊔ Submodule.span ℝ {x₀ - a₀} := by
      rintro z (rfl | hzA)
      · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      · exact Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hzA ha₀)
    change x -ᵥ y ∈ vectorSpan ℝ A ⊔ Submodule.span ℝ {x₀ - a₀}
    rw [vsub_eq_sub, show x - y = (x - a₀) - (y - a₀) by abel]
    exact (vectorSpan ℝ A ⊔ Submodule.span ℝ {x₀ - a₀}).sub_mem (hmem x hx) (hmem y hy)
  have h1 : Module.finrank ℝ (Submodule.span ℝ {x₀ - a₀}) ≤ 1 :=
    (finrank_span_le_card ({x₀ - a₀} : Set E)).trans (by simp)
  rw [Convex.affineDim_def, Convex.affineDim_def, ← direction_affineSpan ℝ (convexHull ℝ _),
    affineSpan_convexHull, direction_affineSpan]
  exact (Submodule.finrank_mono hsub).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left h1 _))

private lemma sum_insert_subtype_eq {α M : Type*} [AddCommMonoid M] [DecidableEq α]
    {v₀ : α} {τ : Finset α} (hv₀τ : v₀ ∉ τ) (g : ↥(insert v₀ τ) → M) :
    ∑ v : ↥τ, g ⟨v.1, Finset.mem_insert_of_mem v.2⟩ =
      ∑ v ∈ Finset.univ.erase ⟨v₀, Finset.mem_insert_self v₀ τ⟩, g v :=
  Finset.sum_bij (fun v _ ↦ ⟨v.1, Finset.mem_insert_of_mem v.2⟩)
    (fun v _ ↦ Finset.mem_erase.mpr
      ⟨fun heq ↦ hv₀τ (by
        have h : v.1 = v₀ := congrArg (Subtype.val : ↥(insert v₀ τ) → _) heq
        exact h ▸ v.2), Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥(insert v₀ τ) → _) h))
    (fun b hb ↦ ⟨⟨b.1, (Finset.mem_insert.mp b.2).elim
      (fun h ↦ False.elim ((Finset.mem_erase.mp hb).1 (Subtype.ext h))) id⟩,
      Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma mem_intrinsicInterior_rationalPolytope_insert_decomp {ι : Type*} [Finite ι]
    [DecidableEq (ι → ℚ)] {v₀ : ι → ℚ} {τ : Finset (ι → ℚ)} (hv₀τ : v₀ ∉ τ) (hτne : τ.Nonempty)
    (hτaff : AffineIndependent ℝ (fun v : ↥τ ↦ ratCast v.1))
    (hσaff : AffineIndependent ℝ (fun v : ↥(insert v₀ τ) ↦ ratCast v.1)) {x : ι → ℝ}
    (hx_int : x ∈ intrinsicInterior ℝ (rationalPolytope (insert v₀ τ))) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ y ∈ intrinsicInterior ℝ (rationalPolytope τ),
      x = t • ratCast v₀ + (1 - t) • y := by
  have := Fintype.ofFinite ι
  rw [rationalPolytope_eq_range, hσaff.mem_intrinsicInterior_convexHull_iff] at hx_int
  rcases hx_int with ⟨w, hw0, hw1, hwx⟩
  let i₀ : ↥(insert v₀ τ) := ⟨v₀, Finset.mem_insert_self v₀ τ⟩
  let t : ℝ := w i₀
  have ht0 : 0 < t := hw0 i₀
  have hsum_τ : ∑ v : ↥τ, w ⟨v.1, Finset.mem_insert_of_mem v.2⟩ = 1 - t := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset ↥(insert v₀ τ))
      w (Finset.mem_univ i₀)
    rw [hw1] at hsplit; rw [sum_insert_subtype_eq hv₀τ w]; linarith
  have ht1 : t < 1 := by
    obtain ⟨v₁, hv₁⟩ := hτne
    have : 0 < ∑ v : ↥τ, w ⟨v.1, Finset.mem_insert_of_mem v.2⟩ :=
      Finset.sum_pos (fun v _ ↦ hw0 _) ⟨⟨v₁, hv₁⟩, Finset.mem_univ _⟩
    linarith
  let u : ↥τ → ℝ := fun v ↦ w ⟨v.1, Finset.mem_insert_of_mem v.2⟩ / (1 - t)
  have hu0 : ∀ v : ↥τ, 0 < u v := fun v ↦ div_pos (hw0 _) (sub_pos.mpr ht1)
  have hu1 : ∑ v : ↥τ, u v = 1 := by
    simp only [u, ← Finset.sum_div, hsum_τ, div_self (sub_ne_zero.mpr ht1.ne')]
  refine ⟨t, ⟨ht0, ht1⟩, Finset.univ.affineCombination ℝ (fun v : ↥τ ↦ ratCast v.1) u, ?_, ?_⟩
  · rw [rationalPolytope_eq_range, hτaff.mem_intrinsicInterior_convexHull_iff]
    exact ⟨u, hu0, hu1, rfl⟩
  · rw [← hwx, Finset.univ.affineCombination_eq_linear_combination _ _ hw1,
      Finset.univ.affineCombination_eq_linear_combination _ _ hu1]
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset ↥(insert v₀ τ))
      (fun v ↦ w v • ratCast v.1) (Finset.mem_univ i₀)
    rw [← hsplit, ← sum_insert_subtype_eq hv₀τ (fun v ↦ w v • ratCast v.1)]
    change t • ratCast v₀ + _ = _
    congr 1; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hu_mul : (1 - t) * u v = w ⟨v.1, Finset.mem_insert_of_mem v.2⟩ := by
      dsimp [u]; field_simp [(sub_pos.mpr ht1).ne']
    rw [smul_smul, hu_mul]

private lemma disjoint_intrinsicInterior_visible_cones {ι : Type*} [Finite ι]
    [DecidableEq (ι → ℚ)] {V : Finset (ι → ℚ)} {v₀ : ι → ℚ} (hv₀V : v₀ ∈ V)
    {G₁ G₂ : Set (ι → ℝ)} (hG₁fac : Convex.IsFacet (rationalPolytope V) G₁ ∧ ratCast v₀ ∉ G₁)
    (hG₂fac : Convex.IsFacet (rationalPolytope V) G₂ ∧ ratCast v₀ ∉ G₂) (hGeq12 : G₁ ≠ G₂)
    {V₁ V₂ τ₁ τ₂ : Finset (ι → ℚ)} (hV₁sub : V₁ ⊆ V) (hV₂sub : V₂ ⊆ V)
    (hG₁eq : rationalPolytope V₁ = G₁) (hG₂eq : rationalPolytope V₂ = G₂)
    (hτ₁sub : τ₁ ⊆ V₁) (_hτ₁ne : τ₁.Nonempty)
    (hτ₁aff : AffineIndependent ℝ (fun v : ↥τ₁ ↦ ratCast v.1))
    (hτ₁card : τ₁.card = affineDim (rationalPolytope V₁) + 1)
    (hτ₂sub : τ₂ ⊆ V₂) (_hτ₂ne : τ₂.Nonempty)
    (hτ₂aff : AffineIndependent ℝ (fun v : ↥τ₂ ↦ ratCast v.1))
    (hτ₂card : τ₂.card = affineDim (rationalPolytope V₂) + 1) :
    Disjoint (intrinsicInterior ℝ (rationalPolytope (insert v₀ τ₁)))
      (intrinsicInterior ℝ (rationalPolytope (insert v₀ τ₂))) := by
  have := Fintype.ofFinite ι
  let P := rationalPolytope V
  let x₀ : ι → ℝ := ratCast v₀
  have hP := isPolytope_rationalPolytope V
  have hx₀P : x₀ ∈ P := ratCast_mem_rationalPolytope hv₀V
  have hv₀_not_τ₁ : v₀ ∉ τ₁ := fun hm ↦
    hG₁fac.2 (hG₁eq ▸ ratCast_mem_rationalPolytope (hτ₁sub hm))
  have hv₀_not_τ₂ : v₀ ∉ τ₂ := fun hm ↦
    hG₂fac.2 (hG₂eq ▸ ratCast_mem_rationalPolytope (hτ₂sub hm))
  have hσ₁aff := affineIndependent_insert_of_notMem_affineSpan hτ₁aff fun hm ↦
    notMem_affineSpan_of_isFace_notMem hG₁fac.1.1 hG₁fac.1.2.1 hx₀P hG₁fac.2
      (affineSpan_mono ℝ (hG₁eq ▸ rationalPolytope_mono hτ₁sub) hm)
  have hσ₂aff := affineIndependent_insert_of_notMem_affineSpan hτ₂aff fun hm ↦
    notMem_affineSpan_of_isFace_notMem hG₂fac.1.1 hG₂fac.1.2.1 hx₀P hG₂fac.2
      (affineSpan_mono ℝ (hG₂eq ▸ rationalPolytope_mono hτ₂sub) hm)
  have hdimG1 : affineDim (rationalPolytope V₁) + 1 = affineDim P := by
    rw [hG₁eq, affineDim_def, affineDim_def, ← Convex.affineDim_def, ← Convex.affineDim_def]
    exact hG₁fac.1.2.2.2
  have hdimG2 : affineDim (rationalPolytope V₂) + 1 = affineDim P := by
    rw [hG₂eq, affineDim_def, affineDim_def, ← Convex.affineDim_def, ← Convex.affineDim_def]
    exact hG₂fac.1.2.2.2
  have hdim_σ₁ : affineDim (rationalPolytope (insert v₀ τ₁)) = affineDim P := by
    have hcard1 := affineDim_rationalPolytope_eq_sub_one (Finset.insert_nonempty _ _) hσ₁aff
    rw [Finset.card_insert_of_notMem hv₀_not_τ₁, hτ₁card] at hcard1; omega
  have hdim_σ₂ : affineDim (rationalPolytope (insert v₀ τ₂)) = affineDim P := by
    have hcard2 := affineDim_rationalPolytope_eq_sub_one (Finset.insert_nonempty _ _) hσ₂aff
    rw [Finset.card_insert_of_notMem hv₀_not_τ₂, hτ₂card] at hcard2; omega
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hspan_eq : ∀ (σ : Finset (ι → ℚ)), σ ⊆ V → x ∈ rationalPolytope σ →
      affineDim (rationalPolytope σ) = affineDim P →
      affineSpan ℝ (rationalPolytope σ) = affineSpan ℝ P := fun σ hσV hxσ hdimσ ↦ by
    refine AffineSubspace.ext_of_direction_eq ?_
      ⟨x, subset_affineSpan ℝ _ hxσ, subset_affineSpan ℝ _ (rationalPolytope_mono hσV hxσ)⟩
    rw [direction_affineSpan, direction_affineSpan]
    refine Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ (rationalPolytope_mono hσV)) ?_
    rw [← affineDim_def, ← affineDim_def, hdimσ]
  have hA₁ := hspan_eq (insert v₀ τ₁) (Finset.insert_subset hv₀V (hτ₁sub.trans hV₁sub))
    (intrinsicInterior_subset hx₁) hdim_σ₁
  have hA₂ := hspan_eq (insert v₀ τ₂) (Finset.insert_subset hv₀V (hτ₂sub.trans hV₂sub))
    (intrinsicInterior_subset hx₂) hdim_σ₂
  have hinter_pyr := convexHull_insert_inter_convexHull_insert_aux hP.convex
    hG₁fac.1.1 hG₂fac.1.1 hx₀P hG₁fac.2 hG₂fac.2
  have hsub_pyr1 : rationalPolytope (insert v₀ τ₁) ⊆ convexHull ℝ (insert x₀ G₁) := by
    rw [rationalPolytope_insert]
    exact convexHull_mono (Set.insert_subset_insert (hG₁eq ▸ rationalPolytope_mono hτ₁sub))
  have hsub_pyr2 : rationalPolytope (insert v₀ τ₂) ⊆ convexHull ℝ (insert x₀ G₂) := by
    rw [rationalPolytope_insert]
    exact convexHull_mono (Set.insert_subset_insert (hG₂eq ▸ rationalPolytope_mono hτ₂sub))
  have hdir_le : vectorSpan ℝ P ≤ vectorSpan ℝ (convexHull ℝ (insert x₀ (G₁ ∩ G₂))) := by
    rw [← direction_affineSpan]
    intro v hv
    have hv₁ : v ∈ (affineSpan ℝ (rationalPolytope (insert v₀ τ₁))).direction := by
      rw [hA₁]; exact hv
    have hv₂ : v ∈ (affineSpan ℝ (rationalPolytope (insert v₀ τ₂))).direction := by
      rw [hA₂]; exact hv
    obtain ⟨ε, ⟨hε₁, hε₂⟩, hε_pos⟩ :=
      (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx₁ hv₁).and
        (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx₂ hv₂)).filter_mono
          nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
    have hx_int : x ∈ convexHull ℝ (insert x₀ (G₁ ∩ G₂)) :=
      hinter_pyr ▸ ⟨hsub_pyr1 (intrinsicInterior_subset hx₁),
        hsub_pyr2 (intrinsicInterior_subset hx₂)⟩
    have hxe_int : x + ε • v ∈ convexHull ℝ (insert x₀ (G₁ ∩ G₂)) :=
      hinter_pyr ▸ ⟨hsub_pyr1 hε₁, hsub_pyr2 hε₂⟩
    have hsub_vec : ε • v ∈ vectorSpan ℝ (convexHull ℝ (insert x₀ (G₁ ∩ G₂))) := by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hxe_int hx_int
    simpa [inv_smul_smul₀ (Set.mem_Ioi.mp hε_pos).ne'] using
      (vectorSpan ℝ (convexHull ℝ (insert x₀ (G₁ ∩ G₂)))).smul_mem ε⁻¹ hsub_vec
  have hP_le_inter :
      Convex.affineDim P ≤ Convex.affineDim (convexHull ℝ (insert x₀ (G₁ ∩ G₂))) := by
    rw [Convex.affineDim_def, Convex.affineDim_def]; exact Submodule.finrank_mono hdir_le
  have hd1 : Convex.affineDim G₁ + 1 = Convex.affineDim P := hG₁fac.1.2.2.2
  rcases (G₁ ∩ G₂).eq_empty_or_nonempty with hG12_empty | hG12_ne
  · have hsing : (insert x₀ (G₁ ∩ G₂) : Set (ι → ℝ)) = {x₀} := by simp [hG12_empty]
    rw [hsing, convexHull_singleton, Convex.affineDim_singleton] at hP_le_inter
    omega
  · have hG12_face_P : Convex.IsFace P (G₁ ∩ G₂) := hG₁fac.1.1.inter hG₂fac.1.1
    have hG12_face_G₁ : Convex.IsFace G₁ (G₁ ∩ G₂) := Convex.isFace_iff.mpr
      ((Convex.isFace_iff.mp hG12_face_P).mono
        (Convex.isFace_iff.mp hG₁fac.1.1).subset Set.inter_subset_left)
    have hG12_ne_G₁ : G₁ ∩ G₂ ≠ G₁ := fun heq ↦ by
      have hG1_face_G₂ : Convex.IsFace G₂ G₁ := Convex.isFace_iff.mpr
        ((Convex.isFace_iff.mp hG₁fac.1.1).mono
          (Convex.isFace_iff.mp hG₂fac.1.1).subset (heq ▸ Set.inter_subset_right))
      have hlt := Convex.affineDim_lt_of_isFace_ne
        ((Convex.isFace_iff.mp hG₂fac.1.1).convex hP.convex) hG1_face_G₂ hG₁fac.1.2.1 hGeq12
      have hd2 : Convex.affineDim G₂ + 1 = Convex.affineDim P := hG₂fac.1.2.2.2
      omega
    have hlt_inter : Convex.affineDim (G₁ ∩ G₂) < Convex.affineDim G₁ :=
      Convex.affineDim_lt_of_isFace_ne
        ((Convex.isFace_iff.mp hG₁fac.1.1).convex hP.convex) hG12_face_G₁ hG12_ne hG12_ne_G₁
    have hle_ins := affineDim_convexHull_insert_le x₀ hG12_ne
    omega

private lemma exists_rationalSimplexCover_of_extremePoints {ι : Type*} [Finite ι] :
    ∀ n : ℕ, ∀ V : Finset (ι → ℚ), V.card = n → V.Nonempty →
      ratCast '' (V : Set (ι → ℚ)) = (rationalPolytope V).extremePoints ℝ →
      ∃ 𝒯 : Finset (Finset (ι → ℚ)),
        𝒯.Nonempty ∧
        (∀ σ ∈ 𝒯, σ ⊆ V ∧ σ.Nonempty ∧
          AffineIndependent ℝ (fun v : ↥σ ↦ ratCast v.1) ∧
          σ.card = affineDim (rationalPolytope V) + 1) ∧
        rationalPolytope V = ⋃ σ ∈ 𝒯, rationalPolytope σ ∧
        ∀ σ₁ ∈ 𝒯, ∀ σ₂ ∈ 𝒯, σ₁ ≠ σ₂ →
          Disjoint (intrinsicInterior ℝ (rationalPolytope σ₁))
            (intrinsicInterior ℝ (rationalPolytope σ₂)) := by
  classical
  have := Fintype.ofFinite ι
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V hcard hVne hVext
    by_cases hAff : AffineIndependent ℝ (fun v : ↥V ↦ ratCast v.1)
    · refine ⟨{V}, Finset.singleton_nonempty V, ?_, by simp, ?_⟩
      · intro σ hσ; rw [Finset.mem_singleton.mp hσ]
        exact ⟨Finset.Subset.rfl, hVne, hAff,
          (affineDim_rationalPolytope_eq_sub_one hVne hAff).symm⟩
      · intro σ₁ h₁ σ₂ h₂ hne
        exact False.elim (hne ((Finset.mem_singleton.mp h₁).trans
          (Finset.mem_singleton.mp h₂).symm))
    · let P := rationalPolytope V
      have hP : Convex.IsPolytope P := isPolytope_rationalPolytope V
      have hdim_pos : 1 ≤ Convex.affineDim P := by
        by_contra h0; push Not at h0
        have hzero : Convex.affineDim P = 0 := by omega
        have hsubP := Convex.affineDim_eq_zero_iff_subsingleton.mp hzero
        have hsubV : Subsingleton ↥V := ⟨fun a b ↦ Subtype.ext (ratCast_injective
          (hsubP (ratCast_mem_rationalPolytope a.2) (ratCast_mem_rationalPolytope b.2)))⟩
        exact hAff (affineIndependent_of_subsingleton ℝ _)
      obtain ⟨v₀, hv₀V⟩ := hVne
      let x₀ : ι → ℝ := ratCast v₀
      have hx₀P : x₀ ∈ P := ratCast_mem_rationalPolytope hv₀V
      have hcover := visibleFacets_cover_polytope hP hdim_pos hx₀P
      let vis := hP.nonemptyFacesFinset.filter (fun G ↦ Convex.IsFacet P G ∧ x₀ ∉ G)
      have hvis_eq : ∀ G : Set (ι → ℝ),
          G ∈ vis ↔ Convex.IsFacet P G ∧ x₀ ∉ G := fun G ↦ by
        simp only [vis, Finset.mem_filter, hP.mem_nonemptyFacesFinset_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1.1, h.1.2.1⟩, h⟩⟩
      let Vof : Set (ι → ℝ) → Finset (ι → ℚ) := fun G ↦ V.filter (fun q ↦ ratCast q ∈ G)
      have hVof_eq : ∀ G ∈ vis, rationalPolytope (Vof G) = G ∧ (Vof G).Nonempty ∧
          (Vof G).card < n ∧ ratCast '' (Vof G : Set (ι → ℚ)) =
            (rationalPolytope (Vof G)).extremePoints ℝ := fun G hGvis ↦ by
        have hG := (hvis_eq G).mp hGvis
        have hGconv_hull := Convex.IsFace.eq_convexHull_extremePoints hP hG.1.1
        have himg_eq : ratCast '' (Vof G : Set (ι → ℚ)) = P.extremePoints ℝ ∩ G := by
          rw [← hVext]; ext x
          simp only [Vof, Set.mem_inter_iff, Set.mem_image, Finset.mem_coe, Finset.mem_filter]
          exact ⟨by rintro ⟨q, ⟨hqV, hqG⟩, rfl⟩; exact ⟨⟨q, hqV, rfl⟩, hqG⟩,
            by rintro ⟨⟨q, hqV, rfl⟩, hqG⟩; exact ⟨q, ⟨hqV, hqG⟩, rfl⟩⟩
        have hGeq : rationalPolytope (Vof G) = G := by
          rw [rationalPolytope_def, himg_eq, ← hGconv_hull]
        have hGne : (rationalPolytope (Vof G)).Nonempty := by rw [hGeq]; exact hG.1.2.1
        have hVof_ne : (Vof G).Nonempty := rationalPolytope_nonempty_iff.mp hGne
        have hv₀_not : v₀ ∉ Vof G := fun hm ↦ hG.2 (Finset.mem_filter.mp hm).2
        have hlt : (Vof G).card < n := hcard ▸ Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ V,
            fun heq ↦ hv₀_not (heq ▸ hv₀V)⟩)
        have hVof_ext : ratCast '' (Vof G : Set (ι → ℚ)) =
            (rationalPolytope (Vof G)).extremePoints ℝ := by
          rw [hGeq, Convex.IsFace.extremePoints_eq hG.1.1, himg_eq]
        exact ⟨hGeq, hVof_ne, hlt, hVof_ext⟩
      let 𝒯of : ∀ G : Set (ι → ℝ), G ∈ vis → Finset (Finset (ι → ℚ)) := fun G hG ↦
        (ih (Vof G).card (hVof_eq G hG).2.2.1 (Vof G) rfl (hVof_eq G hG).2.1
          (hVof_eq G hG).2.2.2).choose
      have h𝒯of : ∀ G (hG : G ∈ vis),
          (𝒯of G hG).Nonempty ∧
          (∀ τ ∈ 𝒯of G hG, τ ⊆ Vof G ∧ τ.Nonempty ∧
            AffineIndependent ℝ (fun v : ↥τ ↦ ratCast v.1) ∧
            τ.card = affineDim (rationalPolytope (Vof G)) + 1) ∧
          rationalPolytope (Vof G) = ⋃ τ ∈ 𝒯of G hG, rationalPolytope τ ∧
          ∀ τ₁ ∈ 𝒯of G hG, ∀ τ₂ ∈ 𝒯of G hG, τ₁ ≠ τ₂ →
            Disjoint (intrinsicInterior ℝ (rationalPolytope τ₁))
              (intrinsicInterior ℝ (rationalPolytope τ₂)) := fun G hG ↦
        (ih (Vof G).card (hVof_eq G hG).2.2.1 (Vof G) rfl (hVof_eq G hG).2.1
          (hVof_eq G hG).2.2.2).choose_spec
      let 𝒯 : Finset (Finset (ι → ℚ)) :=
        vis.attach.biUnion (fun G ↦ (𝒯of G.1 G.2).image (insert v₀))
      have hvis_ne : vis.Nonempty := by
        have hx₀' := hx₀P
        change x₀ ∈ P at hx₀'
        rw [hcover, Set.mem_iUnion₂] at hx₀'
        rcases hx₀' with ⟨G, hG, -⟩
        exact ⟨G, (hvis_eq G).mpr hG⟩
      refine ⟨𝒯, ?_, ?_, ?_, ?_⟩
      · rcases hvis_ne with ⟨G, hG⟩
        obtain ⟨τ, hτ⟩ := (h𝒯of G hG).1
        exact ⟨insert v₀ τ, Finset.mem_biUnion.mpr
          ⟨⟨G, hG⟩, Finset.mem_attach _ _, Finset.mem_image_of_mem _ hτ⟩⟩
      · intro σ hσ
        rcases Finset.mem_biUnion.mp hσ with ⟨⟨G, hG⟩, -, hσG⟩
        rcases Finset.mem_image.mp hσG with ⟨τ, hτ, rfl⟩
        have hGfac := (hvis_eq G).mp hG
        have hGeq := (hVof_eq G hG).1
        obtain ⟨hτsub, hτne, hτaff, hτcard⟩ := (h𝒯of G hG).2.1 τ hτ
        have hv₀_not_τ : v₀ ∉ τ := fun hm ↦ hGfac.2 (Finset.mem_filter.mp (hτsub hm)).2
        have hx₀_not_span : ratCast v₀ ∉ affineSpan ℝ (rationalPolytope τ) := fun hm ↦
          notMem_affineSpan_of_isFace_notMem hGfac.1.1 hGfac.1.2.1 hx₀P hGfac.2
            (affineSpan_mono ℝ (hGeq ▸ rationalPolytope_mono hτsub) hm)
        have hσaff := affineIndependent_insert_of_notMem_affineSpan hτaff hx₀_not_span
        have hdimG : affineDim (rationalPolytope (Vof G)) + 1 = affineDim P := by
          rw [hGeq, affineDim_def, affineDim_def, ← Convex.affineDim_def, ← Convex.affineDim_def]
          exact hGfac.1.2.2.2
        refine ⟨Finset.insert_subset hv₀V (hτsub.trans (Finset.filter_subset _ V)),
          Finset.insert_nonempty _ _, hσaff, ?_⟩
        rw [Finset.card_insert_of_notMem hv₀_not_τ, hτcard, hdimG]
      · refine Set.Subset.antisymm (fun x hxP ↦ ?_) (Set.iUnion₂_subset fun σ hσ ↦ ?_)
        · change x ∈ P at hxP
          rw [hcover, Set.mem_iUnion₂] at hxP
          rcases hxP with ⟨G, hGset, hxG⟩
          have hGvis : G ∈ vis := (hvis_eq G).mpr hGset
          have hGeq := (hVof_eq G hGvis).1
          have hGcov := (h𝒯of G hGvis).2.2.1
          rw [← Convex.pyramid_def, Convex.mem_pyramid_iff
            ((Convex.isFace_iff.mp hGset.1.1).convex hP.convex) hGset.1.2.1] at hxG
          rcases hxG with ⟨t, ht, y, hyG, rfl⟩
          rw [← hGeq, hGcov, Set.mem_iUnion₂] at hyG
          rcases hyG with ⟨τ, hτ, hyτ⟩
          refine Set.mem_iUnion₂.mpr ⟨insert v₀ τ, Finset.mem_biUnion.mpr
            ⟨⟨G, hGvis⟩, Finset.mem_attach _ _, Finset.mem_image_of_mem _ hτ⟩, ?_⟩
          rw [rationalPolytope_insert]
          exact (convex_convexHull ℝ (insert x₀ (rationalPolytope τ)))
            (subset_convexHull ℝ _ (Set.mem_insert_of_mem x₀ hyτ))
            (subset_convexHull ℝ _ (Set.mem_insert x₀ _))
            (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
        · rcases Finset.mem_biUnion.mp hσ with ⟨⟨G, hG⟩, -, hσG⟩
          rcases Finset.mem_image.mp hσG with ⟨τ, hτ, rfl⟩
          exact rationalPolytope_mono (Finset.insert_subset hv₀V
            ((h𝒯of G hG).2.1 τ hτ |>.1.trans (Finset.filter_subset _ V)))
      · intro σ₁ hσ₁ σ₂ hσ₂ hne
        rcases Finset.mem_biUnion.mp hσ₁ with ⟨⟨G₁, hG₁⟩, -, hσ₁G⟩
        rcases Finset.mem_image.mp hσ₁G with ⟨τ₁, hτ₁, rfl⟩
        rcases Finset.mem_biUnion.mp hσ₂ with ⟨⟨G₂, hG₂⟩, -, hσ₂G⟩
        rcases Finset.mem_image.mp hσ₂G with ⟨τ₂, hτ₂, rfl⟩
        have hG₁fac := (hvis_eq G₁).mp hG₁
        have hG₂fac := (hvis_eq G₂).mp hG₂
        have hG₁eq := (hVof_eq G₁ hG₁).1
        have hG₂eq := (hVof_eq G₂ hG₂).1
        obtain ⟨hτ₁sub, hτ₁ne, hτ₁aff, hτ₁card⟩ := (h𝒯of G₁ hG₁).2.1 τ₁ hτ₁
        obtain ⟨hτ₂sub, hτ₂ne, hτ₂aff, hτ₂card⟩ := (h𝒯of G₂ hG₂).2.1 τ₂ hτ₂
        by_cases hGeq12 : G₁ = G₂
        · subst hGeq12
          have hτne : τ₁ ≠ τ₂ := fun heq ↦ hne (congrArg (insert v₀) heq)
          have hv₀_not_τ₁ : v₀ ∉ τ₁ := fun hm ↦ hG₁fac.2 (Finset.mem_filter.mp (hτ₁sub hm)).2
          have hv₀_not_τ₂ : v₀ ∉ τ₂ := fun hm ↦ hG₁fac.2 (Finset.mem_filter.mp (hτ₂sub hm)).2
          have hσ₁aff := affineIndependent_insert_of_notMem_affineSpan hτ₁aff fun hm ↦
            notMem_affineSpan_of_isFace_notMem hG₁fac.1.1 hG₁fac.1.2.1 hx₀P hG₁fac.2
              (affineSpan_mono ℝ (hG₁eq ▸ rationalPolytope_mono hτ₁sub) hm)
          have hσ₂aff := affineIndependent_insert_of_notMem_affineSpan hτ₂aff fun hm ↦
            notMem_affineSpan_of_isFace_notMem hG₁fac.1.1 hG₁fac.1.2.1 hx₀P hG₁fac.2
              (affineSpan_mono ℝ (hG₁eq ▸ rationalPolytope_mono hτ₂sub) hm)
          rw [Set.disjoint_left]
          intro x hx₁ hx₂
          obtain ⟨t₁, ht₁_mem, y₁, hy₁_int, hxy₁⟩ :=
            mem_intrinsicInterior_rationalPolytope_insert_decomp
              hv₀_not_τ₁ hτ₁ne hτ₁aff hσ₁aff hx₁
          obtain ⟨t₂, ht₂_mem, y₂, hy₂_int, hxy₂⟩ :=
            mem_intrinsicInterior_rationalPolytope_insert_decomp
              hv₀_not_τ₂ hτ₂ne hτ₂aff hσ₂aff hx₂
          have hy₁G : y₁ ∈ G₁ :=
            hG₁eq ▸ rationalPolytope_mono hτ₁sub (intrinsicInterior_subset hy₁_int)
          have hy₂G : y₂ ∈ G₁ :=
            hG₁eq ▸ rationalPolytope_mono hτ₂sub (intrinsicInterior_subset hy₂_int)
          have ht_eq : t₁ = t₂ := by
            by_contra htne
            have hline : x₀ = AffineMap.lineMap y₁ y₂ ((1 - t₂) / (t₁ - t₂)) := by
              rw [AffineMap.lineMap_apply_module]
              have h1 : 1 - (1 - t₂) / (t₁ - t₂) = -((1 - t₁) / (t₁ - t₂)) := by
                field_simp [sub_ne_zero.mpr htne]; ring
              have hdiff : t₁ • x₀ + (1 - t₁) • y₁ = t₂ • x₀ + (1 - t₂) • y₂ :=
                hxy₁.symm.trans hxy₂
              have hcomb : (t₁ - t₂) • x₀ = (1 - t₂) • y₂ - (1 - t₁) • y₁ := by
                rw [sub_smul]; exact eq_sub_of_add_eq (by
                  calc t₁ • x₀ - t₂ • x₀ + (1 - t₁) • y₁ =
                      t₁ • x₀ + (1 - t₁) • y₁ - t₂ • x₀ := by module
                    _ = t₂ • x₀ + (1 - t₂) • y₂ - t₂ • x₀ := by rw [hdiff]
                    _ = (1 - t₂) • y₂ := by module)
              have hx₀_eq := congrArg ((t₁ - t₂)⁻¹ • ·) hcomb
              rw [inv_smul_smul₀ (sub_ne_zero.mpr htne), smul_sub, smul_smul, smul_smul] at hx₀_eq
              rw [h1, hx₀_eq]; module
            exact notMem_affineSpan_of_isFace_notMem hG₁fac.1.1 hG₁fac.1.2.1 hx₀P hG₁fac.2
              (hline ▸ AffineMap.lineMap_mem _ (subset_affineSpan ℝ G₁ hy₁G)
                (subset_affineSpan ℝ G₁ hy₂G))
          subst ht_eq
          have hy_eq : y₁ = y₂ := by
            have h1t : (1 - t₁) ≠ 0 := (sub_pos.mpr ht₁_mem.2).ne'
            simpa [inv_smul_smul₀ h1t] using
              congrArg ((1 - t₁)⁻¹ • ·) (add_left_cancel (hxy₁.symm.trans hxy₂))
          exact Set.disjoint_left.mp ((h𝒯of G₁ hG₁).2.2.2 τ₁ hτ₁ τ₂ hτ₂ hτne)
            hy₁_int (hy_eq ▸ hy₂_int)
        · exact disjoint_intrinsicInterior_visible_cones hv₀V hG₁fac hG₂fac hGeq12
            (Finset.filter_subset _ V) (Finset.filter_subset _ V) hG₁eq hG₂eq
            hτ₁sub hτ₁ne hτ₁aff hτ₁card hτ₂sub hτ₂ne hτ₂aff hτ₂card

/-- Every nonempty rational polytope `rationalPolytope V` (`[Finite ι]`) admits a finite cover by
full-dimensional rational simplices `σ ⊆ V` whose relative interiors are pairwise disjoint. -/
theorem exists_rationalSimplexCover {ι : Type*} [Finite ι] {V : Finset (ι → ℚ)}
    (hVne : V.Nonempty) :
    ∃ 𝒯 : Finset (Finset (ι → ℚ)),
      𝒯.Nonempty ∧
      (∀ σ ∈ 𝒯, σ ⊆ V ∧ σ.Nonempty ∧ AffineIndependent ℝ (fun v : ↥σ ↦ ratCast v.1) ∧
        σ.card = affineDim (rationalPolytope V) + 1) ∧
      rationalPolytope V = ⋃ σ ∈ 𝒯, rationalPolytope σ ∧
      ∀ σ₁ ∈ 𝒯, ∀ σ₂ ∈ 𝒯, σ₁ ≠ σ₂ →
        Disjoint (intrinsicInterior ℝ (rationalPolytope σ₁))
          (intrinsicInterior ℝ (rationalPolytope σ₂)) := by
  classical
  cases nonempty_fintype ι
  have hPoly := isPolytope_rationalPolytope V
  obtain ⟨V₀, hV₀ext⟩ :=
    (isRationalPolytope_rationalPolytope V).exists_finset_ratCast_eq_extremePoints
  have hV₀sub : V₀ ⊆ V := fun q hq ↦ by
    have hq_ext : ratCast q ∈ (rationalPolytope V).extremePoints ℝ := hV₀ext ▸ ⟨q, hq, rfl⟩
    rw [rationalPolytope_def] at hq_ext
    obtain ⟨q', hq'V, hq'eq⟩ := extremePoints_convexHull_subset hq_ext
    exact (ratCast_injective hq'eq) ▸ hq'V
  have hV₀_eq : rationalPolytope V₀ = rationalPolytope V := by
    rw [rationalPolytope_def, hV₀ext]
    exact hPoly.convexHull_extremePoints.symm
  have hV₀ne_r : (rationalPolytope V₀).Nonempty := by
    rw [hV₀_eq]; exact rationalPolytope_nonempty_iff.mpr hVne
  have hV₀ne : V₀.Nonempty := rationalPolytope_nonempty_iff.mp hV₀ne_r
  have hV₀ext' : ratCast '' (V₀ : Set (ι → ℚ)) = (rationalPolytope V₀).extremePoints ℝ := by
    rw [hV₀_eq]; exact hV₀ext
  obtain ⟨𝒯, h𝒯ne, h𝒯mem, h𝒯cov, h𝒯disj⟩ :=
    exists_rationalSimplexCover_of_extremePoints V₀.card V₀ rfl hV₀ne hV₀ext'
  refine ⟨𝒯, h𝒯ne, fun σ hσ ↦ ?_, hV₀_eq ▸ h𝒯cov, h𝒯disj⟩
  obtain ⟨hσV₀, hσne, hσaff, hσcard⟩ := h𝒯mem σ hσ
  exact ⟨hσV₀.trans hV₀sub, hσne, hσaff, hV₀_eq ▸ hσcard⟩

end SimplexCover

section HalfOpenPartition

private lemma mem_rationalPolytope_iff_affineCombination {ι : Type*}
    {σ : Finset (ι → ℚ)} (_hAff : AffineIndependent ℝ (fun v : ↥σ ↦ ratCast v.1))
    {x : ι → ℝ} :
    x ∈ rationalPolytope σ ↔ ∃ w : ↥σ → ℝ, (∑ v, w v = 1) ∧ (∀ v, 0 ≤ w v) ∧
      Finset.univ.affineCombination ℝ (fun v : ↥σ ↦ ratCast v.1) w = x := by
  classical
  refine ⟨fun hx ↦ ?_, fun ⟨w, hw1, hw0, hwx⟩ ↦ ?_⟩
  · have hx' : x ∈ convexHull ℝ ((σ.image ratCast : Finset (ι → ℝ)) : Set (ι → ℝ)) := by
      rwa [Finset.coe_image, ← rationalPolytope_def]
    obtain ⟨w₀, hw₀_nn, hw₀_sum, hw₀_eq⟩ := Finset.mem_convexHull'.mp hx'
    let w : ↥σ → ℝ := fun v ↦ w₀ (ratCast v.1)
    have hsum1 : ∑ v : ↥σ, w v = 1 := by
      rw [← hw₀_sum, Finset.sum_image (fun a _ b _ hab ↦ ratCast_injective hab)]
      exact Finset.sum_coe_sort σ (fun v ↦ w₀ (ratCast v))
    have hcomb : Finset.univ.affineCombination ℝ (fun v : ↥σ ↦ ratCast v.1) w = x := by
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ hsum1, ← hw₀_eq,
        Finset.sum_image (fun a _ b _ hab ↦ ratCast_injective hab)]
      exact Finset.sum_coe_sort σ (fun v ↦ w₀ (ratCast v) • ratCast v)
    exact ⟨w, hsum1, fun v ↦ hw₀_nn _ (Finset.mem_image_of_mem _ v.2), hcomb⟩
  · rw [← hwx, Finset.univ.affineCombination_eq_linear_combination _ _ hw1]
    exact (convex_rationalPolytope σ).sum_mem (fun v _ ↦ hw0 v) hw1
      fun v _ ↦ ratCast_mem_rationalPolytope v.2

private lemma continuousAffineMap_apply_eq_zero_of_mem_rationalPolytope_erase {ι : Type*}
    [DecidableEq (ι → ℚ)] {σ : Finset (ι → ℚ)} {f : ↥σ → ((ι → ℝ) →ᴬ[ℝ] ℝ)}
    (hfj : ∀ i j : ↥σ, i ≠ j → f i (ratCast j.1) = 0)
    {u : ι → ℚ} (hu : u ∈ σ) {x : ι → ℝ} (hx : x ∈ rationalPolytope (σ.erase u)) :
    f ⟨u, hu⟩ x = 0 := by
  have hsub : rationalPolytope (σ.erase u) ⊆ {y : ι → ℝ | f ⟨u, hu⟩ y = 0} := by
    rw [rationalPolytope_def]
    refine convexHull_min ?_ ((convex_singleton 0).affine_preimage (f ⟨u, hu⟩).toAffineMap)
    rintro _ ⟨v, hv, rfl⟩
    exact hfj ⟨u, hu⟩ ⟨v, Finset.mem_of_mem_erase hv⟩ fun heq ↦
      (Finset.mem_erase.mp hv).1 (congrArg Subtype.val heq).symm
  exact hsub hx

private lemma sum_subtype_filter_sdiff {α M : Type*} [AddCommMonoid M] [DecidableEq α]
    {σ J : Finset α} (g : ↥σ → M) (hg : ∀ v : ↥σ, v.1 ∉ σ \ J → g v = 0) :
    ∑ v : ↥(σ \ J), g ⟨v.1, Finset.sdiff_subset v.2⟩ = ∑ v : ↥σ, g v := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : ↥σ ↦ v.1 ∈ σ \ J) g]
  have h0 : ∑ v ∈ Finset.univ.filter (fun v : ↥σ ↦ ¬ v.1 ∈ σ \ J), g v = 0 :=
    Finset.sum_eq_zero fun v hv ↦ hg v (Finset.mem_filter.mp hv).2
  rw [h0, add_zero]
  refine Finset.sum_bij (fun v _ ↦ ⟨v.1, Finset.sdiff_subset v.2⟩)
    (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩)
    (fun a _ b _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥σ → _) h))
    (fun b hb ↦ ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_erase_subtype_eq {α M : Type*} [AddCommMonoid M] [DecidableEq α]
    {σ : Finset α} (u : ↥σ) (g : ↥σ → M) :
    ∑ z : ↥(σ.erase u.1), g ⟨z.1, Finset.mem_of_mem_erase z.2⟩ =
      ∑ z ∈ Finset.univ.erase u, g z :=
  Finset.sum_bij (fun z _ ↦ ⟨z.1, Finset.mem_of_mem_erase z.2⟩)
    (fun z _ ↦ Finset.mem_erase.mpr
      ⟨fun heq ↦ (Finset.mem_erase.mp z.2).1 (congrArg (Subtype.val : ↥σ → _) heq),
        Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥σ → _) h))
    (fun b hb ↦ ⟨⟨b.1, Finset.mem_erase.mpr
      ⟨fun heq ↦ (Finset.mem_erase.mp hb).1 (Subtype.ext heq), b.2⟩⟩,
      Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- A point lies in the half-open rational simplex `rationalPolytope σ \ ⋃ v ∈ E, rationalPolytope
(σ.erase v)` (`E ⊆ σ`) if and only if its unique barycentric coordinates `w : ↥σ → ℝ` are
nonnegative, sum to `1`, and are strictly positive on `E`. -/
theorem mem_rationalSimplex_sdiff_erase_iff {ι : Type*} [Finite ι] [DecidableEq (ι → ℚ)]
    {σ E : Finset (ι → ℚ)} (hE : E ⊆ σ)
    (hAff : AffineIndependent ℝ (fun v : ↥σ ↦ ratCast v.1)) {x : ι → ℝ} :
    x ∈ rationalPolytope σ \ ⋃ v ∈ E, rationalPolytope (σ.erase v) ↔
      ∃ w : ↥σ → ℝ, (∑ v, w v = 1) ∧ (∀ v, 0 ≤ w v) ∧
        (∀ v : ↥σ, v.1 ∈ E → 0 < w v) ∧
        Finset.univ.affineCombination ℝ (fun v : ↥σ ↦ ratCast v.1) w = x := by
  have := Fintype.ofFinite ι
  obtain ⟨f, hf, -, hfj⟩ := hAff.exists_continuousAffineMap_apply_affineCombination
  constructor
  · rintro ⟨hxσ, hxnot⟩
    obtain ⟨w, hw1, hw0, rfl⟩ := (mem_rationalPolytope_iff_affineCombination hAff).mp hxσ
    refine ⟨w, hw1, hw0, fun v hvE ↦ (hw0 v).lt_of_ne fun hv0 ↦ hxnot ?_, rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨v.1, hvE, ?_⟩
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw1]
    have hsum_erase : ∑ u ∈ Finset.univ.erase v, w u = 1 := by
      have := Finset.add_sum_erase (Finset.univ : Finset ↥σ) w (Finset.mem_univ v)
      linarith
    have hvec_erase : ∑ u : ↥σ, w u • ratCast u.1 =
        ∑ u ∈ Finset.univ.erase v, w u • ratCast u.1 := by
      have := Finset.add_sum_erase (Finset.univ : Finset ↥σ) (fun u ↦ w u • ratCast u.1)
        (Finset.mem_univ v)
      rw [← hv0, zero_smul, zero_add] at this
      exact this.symm
    rw [hvec_erase]
    exact (convex_rationalPolytope (σ.erase v.1)).sum_mem (fun u _ ↦ hw0 u) hsum_erase
      fun u hu ↦ ratCast_mem_rationalPolytope
        (Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext heq), u.2⟩)
  · rintro ⟨w, hw1, hw0, hwE, rfl⟩
    refine ⟨(mem_rationalPolytope_iff_affineCombination hAff).mpr ⟨w, hw1, hw0, rfl⟩, fun hmem ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp hmem with ⟨u, huE, hxu⟩
    have huσ : u ∈ σ := hE huE
    have h0 := continuousAffineMap_apply_eq_zero_of_mem_rationalPolytope_erase hfj huσ hxu
    rw [hf w hw1 ⟨u, huσ⟩] at h0
    exact (hwE ⟨u, huσ⟩ huE).ne' h0

/-- A point lies in the open face `intrinsicInterior ℝ (rationalPolytope (σ \ J))` of a rational
simplex `σ` if and only if its barycentric coordinates `w : ↥σ → ℝ` sum to `1`, vanish on `J`,
and are strictly positive on `σ \ J`. -/
theorem mem_intrinsicInterior_rationalSimplex_sdiff_iff {ι : Type*} [Finite ι]
    [DecidableEq (ι → ℚ)] {σ J : Finset (ι → ℚ)}
    (hAff : AffineIndependent ℝ (fun v : ↥σ ↦ ratCast v.1)) {x : ι → ℝ} :
    x ∈ intrinsicInterior ℝ (rationalPolytope (σ \ J)) ↔
      ∃ w : ↥σ → ℝ, (∑ v, w v = 1) ∧ (∀ v, 0 ≤ w v) ∧
        (∀ v : ↥σ, (v.1 ∈ J → w v = 0) ∧ (v.1 ∉ J → 0 < w v)) ∧
        Finset.univ.affineCombination ℝ (fun v : ↥σ ↦ ratCast v.1) w = x := by
  have := Fintype.ofFinite ι
  let emb : ↥(σ \ J) ↪ ↥σ :=
    ⟨fun v ↦ ⟨v.1, Finset.sdiff_subset v.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥σ → _) h)⟩
  have hAff' : AffineIndependent ℝ (fun v : ↥(σ \ J) ↦ ratCast v.1) := hAff.comp_embedding emb
  constructor
  · intro hx
    rw [rationalPolytope_eq_range, hAff'.mem_intrinsicInterior_convexHull_iff] at hx
    rcases hx with ⟨w₀, hw₀_pos, hw₀_sum, rfl⟩
    let w : ↥σ → ℝ := fun v ↦ if hv : v.1 ∈ σ \ J then w₀ ⟨v.1, hv⟩ else 0
    have hw_zero : ∀ v : ↥σ, v.1 ∉ σ \ J → w v = 0 := fun v hv ↦ by
      dsimp only [w]; rw [dite_eq_right hv]
    have hsum1 : ∑ v : ↥σ, w v = 1 := by
      have h1 := sum_subtype_filter_sdiff w hw_zero
      have h2 : ∑ v : ↥(σ \ J), w ⟨v.1, Finset.sdiff_subset v.2⟩ = ∑ v : ↥(σ \ J), w₀ v :=
        Finset.sum_congr rfl fun v _ ↦ by dsimp only [w]; rw [dite_eq_left v.2]
      linarith
    have hcomb : Finset.univ.affineCombination ℝ (fun v : ↥σ ↦ ratCast v.1) w =
        Finset.univ.affineCombination ℝ (fun v : ↥(σ \ J) ↦ ratCast v.1) w₀ := by
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ hsum1,
        Finset.univ.affineCombination_eq_linear_combination _ _ hw₀_sum]
      have h1 := sum_subtype_filter_sdiff (fun v : ↥σ ↦ w v • ratCast v.1)
        (fun v hv ↦ by rw [hw_zero v hv, zero_smul])
      rw [← h1]
      exact Finset.sum_congr rfl fun v _ ↦ by dsimp only [w]; rw [dite_eq_left v.2]
    refine ⟨w, hsum1, fun v ↦ ?_, fun v ↦ ⟨fun hvJ ↦ ?_, fun hvnot ↦ ?_⟩, hcomb⟩
    · by_cases hv : v.1 ∈ σ \ J
      · dsimp only [w]; rw [dite_eq_left hv]; exact (hw₀_pos _).le
      · dsimp only [w]; rw [dite_eq_right hv]
    · dsimp only [w]; rw [dite_eq_right (fun hm ↦ (Finset.mem_sdiff.mp hm).2 hvJ)]
    · have hv : v.1 ∈ σ \ J := Finset.mem_sdiff.mpr ⟨v.2, hvnot⟩
      dsimp only [w]; rw [dite_eq_left hv]; exact hw₀_pos _
  · rintro ⟨w, hw1, -, hwJ, rfl⟩
    let w₀ : ↥(σ \ J) → ℝ := fun v ↦ w ⟨v.1, Finset.sdiff_subset v.2⟩
    have hw_zero : ∀ v : ↥σ, v.1 ∉ σ \ J → w v = 0 := fun v hv ↦
      (hwJ v).1 (by by_contra hn; exact hv (Finset.mem_sdiff.mpr ⟨v.2, hn⟩))
    have hw₀_pos : ∀ v : ↥(σ \ J), 0 < w₀ v := fun v ↦
      (hwJ ⟨v.1, Finset.sdiff_subset v.2⟩).2 (Finset.mem_sdiff.mp v.2).2
    have hw₀_sum : ∑ v : ↥(σ \ J), w₀ v = 1 :=
      (sum_subtype_filter_sdiff w hw_zero).trans hw1
    have hcomb : Finset.univ.affineCombination ℝ (fun v : ↥(σ \ J) ↦ ratCast v.1) w₀ =
        Finset.univ.affineCombination ℝ (fun v : ↥σ ↦ ratCast v.1) w := by
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw₀_sum,
        Finset.univ.affineCombination_eq_linear_combination _ _ hw1]
      exact sum_subtype_filter_sdiff (fun v : ↥σ ↦ w v • ratCast v.1)
        (fun v hv ↦ by rw [hw_zero v hv, zero_smul])
    rw [rationalPolytope_eq_range, hAff'.mem_intrinsicInterior_convexHull_iff]
    exact ⟨w₀, hw₀_pos, hw₀_sum, hcomb⟩

/-- Intersecting a rational simplex `rationalPolytope σ` with the opposite faces
`rationalPolytope (σ.erase v)` for all `v ∈ J` yields the face `rationalPolytope (σ \ J)`. -/
theorem biInter_rationalSimplex_erase {ι : Type*} [Finite ι] [DecidableEq (ι → ℚ)]
    {σ J : Finset (ι → ℚ)} (hAff : AffineIndependent ℝ (fun v : ↥σ ↦ ratCast v.1)) :
    rationalPolytope σ ∩ ⋂ v ∈ J, rationalPolytope (σ.erase v) = rationalPolytope (σ \ J) := by
  have := Fintype.ofFinite ι
  refine Set.Subset.antisymm ?_ (Set.subset_inter (rationalPolytope_mono Finset.sdiff_subset)
    (Set.subset_iInter₂ fun v hvJ ↦ rationalPolytope_mono fun u hu ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_sdiff.mp hu).2 (heq ▸ hvJ),
        (Finset.mem_sdiff.mp hu).1⟩))
  rintro x ⟨hxσ, hxinter⟩
  obtain ⟨f, hf, -, hfj⟩ := hAff.exists_continuousAffineMap_apply_affineCombination
  obtain ⟨w, hw1, hw0, rfl⟩ := (mem_rationalPolytope_iff_affineCombination hAff).mp hxσ
  have hwJ : ∀ v : ↥σ, v.1 ∈ J → w v = 0 := fun v hvJ ↦ by
    have h0 := continuousAffineMap_apply_eq_zero_of_mem_rationalPolytope_erase hfj v.2
      (Set.mem_iInter₂.mp hxinter v.1 hvJ)
    rwa [hf w hw1 v] at h0
  have hw_zero : ∀ v : ↥σ, v.1 ∉ σ \ J → w v = 0 := fun v hv ↦
    hwJ v (by by_contra hn; exact hv (Finset.mem_sdiff.mpr ⟨v.2, hn⟩))
  have hsum1 : ∑ v : ↥(σ \ J), w ⟨v.1, Finset.sdiff_subset v.2⟩ = 1 :=
    (sum_subtype_filter_sdiff w hw_zero).trans hw1
  rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw1,
    ← sum_subtype_filter_sdiff (fun v : ↥σ ↦ w v • ratCast v.1)
      (fun v hv ↦ by rw [hw_zero v hv, zero_smul])]
  exact (convex_rationalPolytope (σ \ J)).sum_mem (fun v _ ↦ hw0 _) hsum1
    fun v _ ↦ ratCast_mem_rationalPolytope v.2

private lemma affineSpan_rationalSimplex_barycentric {ι : Type*} {σ : Finset (ι → ℚ)}
    {f : ↥σ → ((ι → ℝ) →ᴬ[ℝ] ℝ)}
    (hf : ∀ w : ↥σ → ℝ, ∑ v, w v = 1 → ∀ i : ↥σ,
      f i (Finset.univ.affineCombination ℝ (fun v : ↥σ ↦ ratCast v.1) w) = w i)
    {y : ι → ℝ} (hy : y ∈ affineSpan ℝ (rationalPolytope σ)) :
    (∑ v : ↥σ, f v y = 1) ∧
      Finset.univ.affineCombination ℝ (fun v : ↥σ ↦ ratCast v.1) (fun v ↦ f v y) = y := by
  have hspan : affineSpan ℝ (rationalPolytope σ) =
      affineSpan ℝ (Set.range fun v : ↥σ ↦ ratCast v.1) := by
    rw [rationalPolytope_def, affineSpan_convexHull]; congr 1; ext z; simp
  obtain ⟨w, hw1, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype (hspan ▸ hy)
  have hfeq : (fun v ↦ f v (Finset.univ.affineCombination ℝ
      (fun v : ↥σ ↦ ratCast v.1) w)) = w := funext (hf w hw1)
  rw [hfeq]; exact ⟨hw1, rfl⟩

private lemma continuous_lineMap_real {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] (x w : E) :
    Continuous (fun t : ℝ ↦ AffineMap.lineMap x w t) := by
  have hfun : (fun t : ℝ ↦ AffineMap.lineMap x w t) = fun t : ℝ ↦ (1 - t) • x + t • w :=
    funext fun t ↦ by simp_rw [AffineMap.lineMap_apply_module]
  rw [hfun]
  exact ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

private lemma eventually_pos_lineMap_neg_aux {ι : Type*}
    {σ : Finset (ι → ℚ)} {f : ↥σ → ((ι → ℝ) →ᴬ[ℝ] ℝ)} {J E : Finset (ι → ℚ)}
    (hJE : J ⊆ E) {w x₀ : ι → ℝ} (hfw_neg : ∀ u : ↥σ, u.1 ∈ E → f u w < 0)
    {w₀ : ↥σ → ℝ} (hw₀J : ∀ v : ↥σ, (v.1 ∈ J → w₀ v = 0) ∧ (v.1 ∉ J → 0 < w₀ v))
    (hfu_x : ∀ u : ↥σ, f u x₀ = w₀ u) :
    ∀ u : ↥σ, ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < f u (AffineMap.lineMap x₀ w (-t)) := fun u ↦ by
  have hline : ∀ t : ℝ, f u (AffineMap.lineMap x₀ w (-t)) = (1 + t) * f u x₀ - t * f u w :=
    fun t ↦ by
      change (f u).toAffineMap (AffineMap.lineMap x₀ w (-t)) = _
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
        ContinuousAffineMap.coe_toAffineMap, smul_eq_mul, smul_eq_mul]
      ring
  by_cases huJ : u.1 ∈ J
  · refine Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
    rw [hline t, hfu_x u, (hw₀J u).1 huJ]
    nlinarith [ht.1, hfw_neg u (hJE huJ)]
  · have hpos : 0 < f u x₀ := (hfu_x u) ▸ (hw₀J u).2 huJ
    have hcont : Continuous (fun t : ℝ ↦ f u (AffineMap.lineMap x₀ w (-t))) :=
      (f u).continuous.comp ((continuous_lineMap_real x₀ w).comp continuous_neg)
    exact (continuousAt_const.eventually_lt hcont.continuousAt (by simpa using hpos))
      |>.filter_mono nhdsWithin_le_nhds

/-- **Half-open and dual-open simplicial partition**: every nonempty rational polytope
`P = rationalPolytope V` (`[Finite ι]`) admits a finite simplicial cover `𝒯` and visible-facet
index subsets `E σ ⊂ σ` such that:
1. the half-open simplices `rationalPolytope σ \ ⋃ v ∈ E σ, rationalPolytope (σ.erase v)`
   (`σ ∈ 𝒯`) pairwise disjointly partition `P`, and
2. the open-face simplices `intrinsicInterior ℝ (rationalPolytope (σ \ J))`
   (`σ ∈ 𝒯`, `J ⊆ E σ`) pairwise disjointly partition `intrinsicInterior ℝ P`. -/
theorem exists_halfOpen_rationalSimplex_partition {ι : Type*} [Finite ι]
    [DecidableEq (ι → ℚ)] {V : Finset (ι → ℚ)} (hVne : V.Nonempty) :
    ∃ (𝒯 : Finset (Finset (ι → ℚ))) (E : Finset (ι → ℚ) → Finset (ι → ℚ)),
      𝒯.Nonempty ∧
      (∀ σ ∈ 𝒯, σ ⊆ V ∧ σ.Nonempty ∧ AffineIndependent ℝ (fun v : ↥σ ↦ ratCast v.1) ∧
        σ.card = affineDim (rationalPolytope V) + 1) ∧
      (∀ σ ∈ 𝒯, E σ ⊂ σ) ∧
      rationalPolytope V =
        ⋃ σ ∈ 𝒯, (rationalPolytope σ \ ⋃ v ∈ E σ, rationalPolytope (σ.erase v)) ∧
      (∀ σ₁ ∈ 𝒯, ∀ σ₂ ∈ 𝒯, σ₁ ≠ σ₂ →
        Disjoint (rationalPolytope σ₁ \ ⋃ v ∈ E σ₁, rationalPolytope (σ₁.erase v))
          (rationalPolytope σ₂ \ ⋃ v ∈ E σ₂, rationalPolytope (σ₂.erase v))) ∧
      intrinsicInterior ℝ (rationalPolytope V) =
        ⋃ σ ∈ 𝒯, ⋃ J ∈ (E σ).powerset,
          intrinsicInterior ℝ (rationalPolytope (σ \ J)) ∧
      (∀ σ₁ ∈ 𝒯, ∀ J₁ ∈ (E σ₁).powerset, ∀ σ₂ ∈ 𝒯, ∀ J₂ ∈ (E σ₂).powerset,
        (σ₁, J₁) ≠ (σ₂, J₂) →
        Disjoint (intrinsicInterior ℝ (rationalPolytope (σ₁ \ J₁)))
          (intrinsicInterior ℝ (rationalPolytope (σ₂ \ J₂)))) ∧
      (∃ σ₀ ∈ 𝒯, ∀ σ ∈ 𝒯, E σ = ∅ ↔ σ = σ₀) := by
  classical
  have := Fintype.ofFinite ι
  let P : Set (ι → ℝ) := rationalPolytope V
  have hPne : P.Nonempty := rationalPolytope_nonempty_iff.mpr hVne
  have hPconv : Convex ℝ P := convex_rationalPolytope V
  obtain ⟨𝒯, h𝒯ne, h𝒯mem, h𝒯cov, h𝒯disj⟩ := exists_rationalSimplexCover hVne
  choose f hf_comb _ hf_off using fun σ : ↥𝒯 ↦
    (h𝒯mem σ.1 σ.2).2.2.1.exists_continuousAffineMap_apply_affineCombination
  have hspan_σ : ∀ σ ∈ 𝒯, affineSpan ℝ (rationalPolytope σ) = affineSpan ℝ P := fun σ hσ ↦ by
    obtain ⟨hσV, hσne, hσaff, _⟩ := h𝒯mem σ hσ
    obtain ⟨v, hv⟩ := hσne
    refine AffineSubspace.ext_of_direction_eq ?_
      ⟨ratCast v, subset_affineSpan ℝ _ (ratCast_mem_rationalPolytope hv),
        subset_affineSpan ℝ _ (ratCast_mem_rationalPolytope (hσV hv))⟩
    rw [direction_affineSpan, direction_affineSpan]
    refine Submodule.eq_of_le_of_finrank_eq
      (vectorSpan_mono ℝ (rationalPolytope_mono hσV)) ?_
    have hdim := affineDim_rationalPolytope_eq_sub_one ⟨v, hv⟩ hσaff
    have hcard := (h𝒯mem σ hσ).2.2.2
    rw [← affineDim_def, ← affineDim_def]; dsimp only [P] at *; omega
  let Ssub : Finset (AffineSubspace ℝ (ι → ℝ)) :=
    𝒯.biUnion fun σ ↦ σ.image fun v ↦ affineSpan ℝ (rationalPolytope (σ.erase v))
  have hSsub : ∀ A ∈ Ssub, ¬ affineSpan ℝ P ≤ A := fun A hA hle ↦ by
    rcases Finset.mem_biUnion.mp hA with ⟨σ, hσ, hAσ⟩
    rcases Finset.mem_image.mp hAσ with ⟨v, hv, rfl⟩
    obtain ⟨-, -, hσaff, hσcard⟩ := h𝒯mem σ hσ
    rcases (σ.erase v).eq_empty_or_nonempty with hemp | hne_er
    · rw [hemp, rationalPolytope_def, Finset.coe_empty, Set.image_empty, convexHull_empty,
        (affineSpan_eq_bot ℝ).mpr rfl] at hle
      obtain ⟨p₀, hp₀⟩ := hPne
      exact AffineSubspace.notMem_bot ℝ (ι → ℝ) p₀ (hle (subset_affineSpan ℝ P hp₀))
    · let emb : ↥(σ.erase v) ↪ ↥σ :=
        ⟨fun u ↦ ⟨u.1, Finset.mem_of_mem_erase u.2⟩,
          fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥σ → _) h)⟩
      have hAff_er : AffineIndependent ℝ (fun u : ↥(σ.erase v) ↦ ratCast u.1) :=
        hσaff.comp_embedding emb
      have hdim_er := affineDim_rationalPolytope_eq_sub_one hne_er hAff_er
      have hcard_er : (σ.erase v).card + 1 = σ.card := Finset.card_erase_add_one hv
      have hdir := Submodule.finrank_mono (AffineSubspace.direction_le hle)
      rw [direction_affineSpan, direction_affineSpan, ← affineDim_def, ← affineDim_def] at hdir
      dsimp only [P] at hdir
      omega
  obtain ⟨w, hw_int, hw_not⟩ :=
    Convex.exists_mem_intrinsicInterior_not_mem_biUnion hPne hPconv Ssub hSsub
  have hwP : w ∈ P := intrinsicInterior_subset hw_int
  have hfw_ne : ∀ (σ : ↥𝒯) (u : ↥σ.1), f σ u w ≠ 0 := fun σ u h0 ↦ by
    have hwσ : w ∈ affineSpan ℝ (rationalPolytope σ.1) :=
      hspan_σ σ.1 σ.2 ▸ subset_affineSpan ℝ P hwP
    obtain ⟨hsum1, hcomb⟩ := affineSpan_rationalSimplex_barycentric (hf_comb σ) hwσ
    apply hw_not _ (Finset.mem_biUnion.mpr ⟨σ.1, σ.2, Finset.mem_image_of_mem _ u.2⟩)
    let c : ↥(σ.1.erase u.1) → ℝ := fun z ↦ f σ ⟨z.1, Finset.mem_of_mem_erase z.2⟩ w
    have hbij_sum : ∑ z : ↥(σ.1.erase u.1), c z = 1 := by
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset ↥σ.1) (fun z ↦ f σ z w)
        (Finset.mem_univ u)
      rw [h0, zero_add] at hsplit
      exact (sum_erase_subtype_eq u (fun z ↦ f σ z w)).trans (hsplit.trans hsum1)
    have hbij_vec : ∑ z : ↥(σ.1.erase u.1), c z • ratCast z.1 = w := by
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset ↥σ.1)
        (fun z ↦ f σ z w • ratCast z.1) (Finset.mem_univ u)
      rw [h0, zero_smul, zero_add] at hsplit
      exact (sum_erase_subtype_eq u (fun z ↦ f σ z w • ratCast z.1)).trans
        (hsplit.trans ((Finset.univ.affineCombination_eq_linear_combination _ _ hsum1).symm.trans
          hcomb))
    have hmem_span : Finset.univ.affineCombination ℝ
        (fun z : ↥(σ.1.erase u.1) ↦ ratCast z.1) c ∈
        affineSpan ℝ (Set.range fun z : ↥(σ.1.erase u.1) ↦ ratCast z.1) :=
      affineCombination_mem_affineSpan hbij_sum _
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hbij_sum, hbij_vec] at hmem_span
    refine affineSpan_mono ℝ ?_ hmem_span
    rintro _ ⟨z, rfl⟩; exact ratCast_mem_rationalPolytope z.2
  let E : Finset (ι → ℚ) → Finset (ι → ℚ) := fun σ ↦
    if h : σ ∈ 𝒯 then σ.filter (fun u ↦ if hu : u ∈ σ then f ⟨σ, h⟩ ⟨u, hu⟩ w < 0 else False)
    else ∅
  have hmemE : ∀ (σ : ↥𝒯) (u : ↥σ.1), u.1 ∈ E σ.1 ↔ f σ u w < 0 := fun σ u ↦ by
    simp [E, σ.2, u.2]
  have hE_ssub : ∀ σ ∈ 𝒯, E σ ⊂ σ := fun σ hσ ↦ by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨by simp [E, hσ, Finset.filter_subset], fun heq ↦ ?_⟩
    obtain ⟨hsum1, -⟩ := affineSpan_rationalSimplex_barycentric (hf_comb ⟨σ, hσ⟩)
      (hspan_σ σ hσ ▸ subset_affineSpan ℝ P hwP)
    have hneg : ∀ u : ↥σ, f ⟨σ, hσ⟩ u w < 0 := fun u ↦
      (hmemE ⟨σ, hσ⟩ u).mp (by rw [heq]; exact u.2)
    have : Nonempty ↥σ := (h𝒯mem σ hσ).2.1.coe_sort
    have hsum_neg := Finset.sum_neg (fun u _ ↦ hneg u) Finset.univ_nonempty
    linarith
  have hline_eval : ∀ (a : (ι → ℝ) →ᴬ[ℝ] ℝ) (x y : ι → ℝ) (t : ℝ),
      a (AffineMap.lineMap x y t) = (1 - t) * a x + t * a y := fun a x y t ↦ by
    change a.toAffineMap (AffineMap.lineMap x y t) = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
      ContinuousAffineMap.coe_toAffineMap, smul_eq_mul, smul_eq_mul]
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by positivity
  have hε_tend : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hε_eq : ε = (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∘ (fun n : ℕ ↦ n + 1) :=
      funext fun n ↦ by dsimp [ε]; push_cast; rw [add_assoc, one_add_one_eq_two]
    rw [hε_eq]
    exact h1.comp (Filter.tendsto_add_atTop_nat 1)
  have hto_int : ∀ (σ : ↥𝒯) (y : ι → ℝ), y ∈ affineSpan ℝ (rationalPolytope σ.1) →
      (∀ u : ↥σ.1, 0 < f σ u y) → y ∈ intrinsicInterior ℝ (rationalPolytope σ.1) :=
    fun σ y hy hpos ↦ by
      obtain ⟨hs, hc⟩ := affineSpan_rationalSimplex_barycentric (hf_comb σ) hy
      rw [rationalPolytope_eq_range,
        (h𝒯mem σ.1 σ.2).2.2.1.mem_intrinsicInterior_convexHull_iff]
      exact ⟨fun u ↦ f σ u y, hpos, hs, hc⟩
  have h_half_cov : rationalPolytope V =
      ⋃ σ ∈ 𝒯, (rationalPolytope σ \ ⋃ v ∈ E σ, rationalPolytope (σ.erase v)) := by
    refine Set.Subset.antisymm (fun x hxP ↦ ?_) (Set.iUnion₂_subset fun σ hσ ↦ ?_)
    · have hε_lt1 : ∀ n : ℕ, ε n < 1 := fun n ↦ by
        dsimp [ε]; rw [div_lt_one (by positivity)]; linarith
      have hmem_int : ∀ n : ℕ, AffineMap.lineMap x w (ε n) ∈ P := fun n ↦ by
        have hopen : AffineMap.lineMap x w (ε n) ∈ openSegment ℝ w x := by
          rw [openSegment_eq_image']
          refine ⟨1 - ε n, ⟨by linarith [hε_lt1 n], by linarith [hε_pos n]⟩, ?_⟩
          rw [AffineMap.lineMap_apply_module]; dsimp only; module
        exact intrinsicInterior_subset
          (Convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
            hPconv hw_int (subset_intrinsicClosure hxP) hopen)
      have hex_cov : ∀ n : ℕ, ∃ σ : ↥𝒯, AffineMap.lineMap x w (ε n) ∈ rationalPolytope σ.1 :=
        fun n ↦ by
          have hn := hmem_int n; dsimp only [P] at hn; rw [h𝒯cov, Set.mem_iUnion₂] at hn
          rcases hn with ⟨σ, hσ, hxσ⟩; exact ⟨⟨σ, hσ⟩, hxσ⟩
      choose p hp using hex_cov
      obtain ⟨σ, hinf⟩ := Finite.exists_infinite_fiber p
      have hfreq : ∀ N : ℕ, ∃ n > N, AffineMap.lineMap x w (ε n) ∈ rationalPolytope σ.1 :=
        fun N ↦ by
          obtain ⟨n, hn, hnN⟩ := (Set.infinite_coe_iff.mp hinf).exists_gt N
          exact ⟨n, hnN, (Set.mem_preimage.mp hn : p n = σ) ▸ hp n⟩
      obtain ⟨hsum1, hcomb⟩ := affineSpan_rationalSimplex_barycentric (hf_comb σ)
        (hspan_σ σ.1 σ.2 ▸ subset_affineSpan ℝ P hxP)
      have hnn : ∀ u : ↥σ.1, 0 ≤ f σ u x := fun u ↦ by
        by_contra hlt; push Not at hlt
        have htend : Filter.Tendsto (fun n : ℕ ↦ f σ u (AffineMap.lineMap x w (ε n)))
            Filter.atTop (nhds (f σ u x)) := by
          simpa using ((tendsto_const_nhds.sub hε_tend).mul tendsto_const_nhds).add
            (hε_tend.mul tendsto_const_nhds) |>.congr (fun n ↦ (hline_eval (f σ u) x w (ε n)).symm)
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually_lt tendsto_const_nhds hlt)
        obtain ⟨n, hnN, hmem_n⟩ := hfreq N
        obtain ⟨c, hc1, hc0, hce⟩ :=
          (mem_rationalPolytope_iff_affineCombination (h𝒯mem σ.1 σ.2).2.2.1).mp hmem_n
        have hfc : f σ u (AffineMap.lineMap x w (ε n)) = c u := by
          rw [← hce, hf_comb σ c hc1 u]
        linarith [hN n hnN.le, hc0 u]
      have hposE : ∀ u : ↥σ.1, u.1 ∈ E σ.1 → 0 < f σ u x := fun u huE ↦ by
        refine (hnn u).lt_of_ne fun h0 ↦ ?_
        obtain ⟨n, -, hmem_n⟩ := hfreq 0
        obtain ⟨c, hc1, hc0, hce⟩ :=
          (mem_rationalPolytope_iff_affineCombination (h𝒯mem σ.1 σ.2).2.2.1).mp hmem_n
        have hfc : f σ u (AffineMap.lineMap x w (ε n)) = c u := by
          rw [← hce, hf_comb σ c hc1 u]
        rw [hline_eval (f σ u) x w (ε n), ← h0, mul_zero, zero_add] at hfc
        have := mul_neg_of_pos_of_neg (hε_pos n) ((hmemE σ u).mp huE)
        linarith [hc0 u]
      refine Set.mem_iUnion₂.mpr ⟨σ.1, σ.2,
        (mem_rationalSimplex_sdiff_erase_iff (hE_ssub σ.1 σ.2).subset
          (h𝒯mem σ.1 σ.2).2.2.1).mpr ⟨fun u ↦ f σ u x, hsum1, hnn, hposE, hcomb⟩⟩
    · exact Set.sdiff_subset.trans (rationalPolytope_mono (h𝒯mem σ hσ).1)
  have h_half_disj : ∀ σ₁ ∈ 𝒯, ∀ σ₂ ∈ 𝒯, σ₁ ≠ σ₂ →
      Disjoint (rationalPolytope σ₁ \ ⋃ v ∈ E σ₁, rationalPolytope (σ₁.erase v))
        (rationalPolytope σ₂ \ ⋃ v ∈ E σ₂, rationalPolytope (σ₂.erase v)) := by
    intro σ₁ hσ₁ σ₂ hσ₂ hne
    rw [Set.disjoint_left]
    rintro x hx₁ hx₂
    obtain ⟨w₁, hw₁1, hw₁0, hw₁E, rfl⟩ :=
      (mem_rationalSimplex_sdiff_erase_iff (hE_ssub σ₁ hσ₁).subset
        (h𝒯mem σ₁ hσ₁).2.2.1).mp hx₁
    obtain ⟨w₂, hw₂1, hw₂0, hw₂E, hx₂eq⟩ :=
      (mem_rationalSimplex_sdiff_erase_iff (hE_ssub σ₂ hσ₂).subset
        (h𝒯mem σ₂ hσ₂).2.2.1).mp hx₂
    let x₀ := Finset.univ.affineCombination ℝ (fun v : ↥σ₁ ↦ ratCast v.1) w₁
    have hev_closed : ∀ (σ : ↥𝒯) (w_s : ↥σ.1 → ℝ),
        (∀ u, 0 ≤ w_s u) → (∀ u : ↥σ.1, u.1 ∈ E σ.1 → 0 < w_s u) →
        (∀ u : ↥σ.1, f σ u x₀ = w_s u) →
        ∀ u : ↥σ.1, ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
          0 < f σ u (AffineMap.lineMap x₀ w t) := fun σ w_s hw0 hwE hfx u ↦ by
      by_cases huE : u.1 ∈ E σ.1
      · have hcont : Continuous (fun t : ℝ ↦ f σ u (AffineMap.lineMap x₀ w t)) :=
          (f σ u).continuous.comp (continuous_lineMap_real x₀ w)
        exact (continuousAt_const.eventually_lt hcont.continuousAt
          (by simpa [hfx u] using hwE u huE)).filter_mono nhdsWithin_le_nhds
      · have hfw_pos : 0 < f σ u w :=
          lt_of_le_of_ne (not_lt.mp (mt (hmemE σ u).mpr huE)) (hfw_ne σ u).symm
        refine Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
        rw [hline_eval, hfx u]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) (hw0 u))
          (mul_pos ht.1 hfw_pos)
    have hev1 := hev_closed ⟨σ₁, hσ₁⟩ w₁ hw₁0 hw₁E (fun u ↦ hf_comb ⟨σ₁, hσ₁⟩ w₁ hw₁1 u)
    have hev2 := hev_closed ⟨σ₂, hσ₂⟩ w₂ hw₂0 hw₂E
      (fun u ↦ by
        rw [show x₀ = Finset.univ.affineCombination ℝ (fun v : ↥σ₂ ↦ ratCast v.1) w₂
          from hx₂eq.symm]
        exact hf_comb ⟨σ₂, hσ₂⟩ w₂ hw₂1 u)
    obtain ⟨t, ht1, ht2⟩ :=
      ((Filter.eventually_all.mpr hev1).and (Filter.eventually_all.mpr hev2)).exists
    let y := AffineMap.lineMap x₀ w t
    have hx₀_span1 : x₀ ∈ affineSpan ℝ (rationalPolytope σ₁) := by
      refine subset_affineSpan ℝ _ ?_
      dsimp only [x₀]; rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw₁1]
      exact (convex_rationalPolytope σ₁).sum_mem (fun u _ ↦ hw₁0 u) hw₁1
        fun u _ ↦ ratCast_mem_rationalPolytope u.2
    have hy_span1 : y ∈ affineSpan ℝ (rationalPolytope σ₁) :=
      AffineMap.lineMap_mem t hx₀_span1 (hspan_σ σ₁ hσ₁ ▸ subset_affineSpan ℝ P hwP)
    have hy_span2 : y ∈ affineSpan ℝ (rationalPolytope σ₂) :=
      hspan_σ σ₂ hσ₂ ▸ (hspan_σ σ₁ hσ₁ ▸ hy_span1)
    exact Set.disjoint_left.mp (h𝒯disj σ₁ hσ₁ σ₂ hσ₂ hne)
      (hto_int ⟨σ₁, hσ₁⟩ y hy_span1 ht1) (hto_int ⟨σ₂, hσ₂⟩ y hy_span2 ht2)
  have h_half_empty : ∃ σ₀ ∈ 𝒯, ∀ σ ∈ 𝒯, E σ = ∅ ↔ σ = σ₀ := by
    have hw_cov := h_half_cov.subset hwP
    rw [Set.mem_iUnion₂] at hw_cov
    rcases hw_cov with ⟨σ₀, hσ₀, hwσ₀⟩
    have hE₀ : E σ₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
      obtain ⟨w₀, hw₀1, -, hw₀E, hw₀eq⟩ :=
        (mem_rationalSimplex_sdiff_erase_iff (hE_ssub σ₀ hσ₀).subset
          (h𝒯mem σ₀ hσ₀).2.2.1).mp hwσ₀
      have hfu := (hmemE ⟨σ₀, hσ₀⟩ ⟨u, (hE_ssub σ₀ hσ₀).subset hu⟩).mp hu
      have hf_eq := hf_comb ⟨σ₀, hσ₀⟩ w₀ hw₀1 ⟨u, (hE_ssub σ₀ hσ₀).subset hu⟩
      dsimp only at hf_eq
      rw [hw₀eq] at hf_eq
      linarith [hw₀E ⟨u, (hE_ssub σ₀ hσ₀).subset hu⟩ hu]
    refine ⟨σ₀, hσ₀, fun σ hσ ↦ ⟨fun hEσ ↦ ?_, fun heq ↦ heq ▸ hE₀⟩⟩
    by_contra hne
    obtain ⟨hs, hc⟩ := affineSpan_rationalSimplex_barycentric (hf_comb ⟨σ, hσ⟩)
      (hspan_σ σ hσ ▸ subset_affineSpan ℝ P hwP)
    have hwσ : w ∈ rationalPolytope σ \ ⋃ v ∈ E σ, rationalPolytope (σ.erase v) :=
      (mem_rationalSimplex_sdiff_erase_iff (hE_ssub σ hσ).subset (h𝒯mem σ hσ).2.2.1).mpr
        ⟨fun u ↦ f ⟨σ, hσ⟩ u w, hs,
          fun u ↦ not_lt.mp (fun hlt ↦ by
            have := (hmemE ⟨σ, hσ⟩ u).mpr hlt; rw [hEσ] at this; exact Finset.notMem_empty _ this),
          fun u hu ↦ False.elim (by rw [hEσ] at hu; exact Finset.notMem_empty _ hu), hc⟩
    exact Set.disjoint_left.mp (h_half_disj σ hσ σ₀ hσ₀ hne) hwσ hwσ₀
  refine ⟨𝒯, E, h𝒯ne, h𝒯mem, hE_ssub, h_half_cov, h_half_disj, ?_, ?_, h_half_empty⟩
  · refine Set.Subset.antisymm (fun x hx_int ↦ ?_)
      (Set.iUnion₂_subset fun σ hσ ↦ Set.iUnion₂_subset fun J hJE x hx_in ↦ ?_)
    · have hw_x_dir : w - x ∈ (affineSpan ℝ P).direction := by
        rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ hwP (intrinsicInterior_subset hx_int)
      have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx_int
        ((affineSpan ℝ P).direction.neg_mem hw_x_dir)
      have hev_n : ∀ᶠ n : ℕ in Filter.atTop, AffineMap.lineMap x w (-(ε n)) ∈ P := by
        filter_upwards [hε_tend.eventually hev] with n hn
        have hline_eq : AffineMap.lineMap x w (-(ε n)) = x + ε n • -(w - x) := by
          rw [AffineMap.lineMap_apply_module]; module
        rw [hline_eq]; exact hn
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_n
      have hex_cov : ∀ k : ℕ,
          ∃ σ : ↥𝒯, AffineMap.lineMap x w (-(ε (N₀ + k))) ∈ rationalPolytope σ.1 := fun k ↦ by
        have hk := hN₀ (N₀ + k) (Nat.le_add_right N₀ k)
        dsimp only [P] at hk; rw [h𝒯cov, Set.mem_iUnion₂] at hk
        rcases hk with ⟨σ, hσ, hxσ⟩; exact ⟨⟨σ, hσ⟩, hxσ⟩
      choose p hp using hex_cov
      obtain ⟨σ, hinf⟩ := Finite.exists_infinite_fiber p
      have hfreq : ∀ N : ℕ, ∃ k > N,
          AffineMap.lineMap x w (-(ε (N₀ + k))) ∈ rationalPolytope σ.1 := fun N ↦ by
        obtain ⟨k, hk, hkN⟩ := (Set.infinite_coe_iff.mp hinf).exists_gt N
        exact ⟨k, hkN, (Set.mem_preimage.mp hk : p k = σ) ▸ hp k⟩
      obtain ⟨hsum1, hcomb⟩ := affineSpan_rationalSimplex_barycentric (hf_comb σ)
        (hspan_σ σ.1 σ.2 ▸ subset_affineSpan ℝ P (intrinsicInterior_subset hx_int))
      have hnn : ∀ u : ↥σ.1, 0 ≤ f σ u x := fun u ↦ by
        by_contra hlt; push Not at hlt
        have htend : Filter.Tendsto
            (fun k : ℕ ↦ f σ u (AffineMap.lineMap x w (-(ε (N₀ + k)))))
            Filter.atTop (nhds (f σ u x)) := by
          have hε_shift : Filter.Tendsto (fun k : ℕ ↦ ε (N₀ + k)) Filter.atTop (nhds 0) :=
            hε_tend.comp (by simpa [add_comm] using Filter.tendsto_add_atTop_nat N₀)
          simpa using ((tendsto_const_nhds.sub hε_shift.neg).mul tendsto_const_nhds).add
            (hε_shift.neg.mul tendsto_const_nhds) |>.congr
            (fun k ↦ (hline_eval (f σ u) x w (-(ε (N₀ + k)))).symm)
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually_lt tendsto_const_nhds hlt)
        obtain ⟨k, hkN, hmem_k⟩ := hfreq N
        obtain ⟨c, hc1, hc0, hce⟩ :=
          (mem_rationalPolytope_iff_affineCombination (h𝒯mem σ.1 σ.2).2.2.1).mp hmem_k
        have hfc : f σ u (AffineMap.lineMap x w (-(ε (N₀ + k)))) = c u := by
          rw [← hce, hf_comb σ c hc1 u]
        linarith [hN k hkN.le, hc0 u]
      have hnotE_pos : ∀ u : ↥σ.1, u.1 ∉ E σ.1 → 0 < f σ u x := fun u huE ↦ by
        refine (hnn u).lt_of_ne fun h0 ↦ ?_
        have hfw_pos : 0 < f σ u w :=
          lt_of_le_of_ne (not_lt.mp (mt (hmemE σ u).mpr huE)) (hfw_ne σ u).symm
        obtain ⟨k, -, hmem_k⟩ := hfreq 0
        obtain ⟨c, hc1, hc0, hce⟩ :=
          (mem_rationalPolytope_iff_affineCombination (h𝒯mem σ.1 σ.2).2.2.1).mp hmem_k
        have hfc : f σ u (AffineMap.lineMap x w (-(ε (N₀ + k)))) = c u := by
          rw [← hce, hf_comb σ c hc1 u]
        rw [hline_eval (f σ u) x w (-(ε (N₀ + k))), ← h0, mul_zero, zero_add] at hfc
        have := mul_neg_of_neg_of_pos (neg_lt_zero.mpr (hε_pos (N₀ + k))) hfw_pos
        linarith [hc0 u]
      let J : Finset (ι → ℚ) :=
        σ.1.filter (fun u ↦ if hu : u ∈ σ.1 then f σ ⟨u, hu⟩ x = 0 else False)
      have hJE : J ∈ (E σ.1).powerset := Finset.mem_powerset.mpr fun u huJ ↦ by
        simp only [J, Finset.mem_filter] at huJ
        rcases huJ with ⟨huσ, hu0⟩
        simp only [huσ, ↓reduceDIte] at hu0
        by_contra huE; exact (hnotE_pos ⟨u, huσ⟩ huE).ne' hu0
      refine Set.mem_iUnion₂.mpr ⟨σ.1, σ.2, Set.mem_iUnion₂.mpr ⟨J, hJE, ?_⟩⟩
      refine (mem_intrinsicInterior_rationalSimplex_sdiff_iff (h𝒯mem σ.1 σ.2).2.2.1).mpr
        ⟨fun u ↦ f σ u x, hsum1, hnn, fun u ↦ ⟨fun huJ ↦ ?_, fun huJ ↦ ?_⟩, hcomb⟩
      · simp only [J, Finset.mem_filter, u.2, ↓reduceDIte, true_and] at huJ; exact huJ
      · exact (hnn u).lt_of_ne fun h0 ↦ huJ (by simp [J, u.2, h0])
    · have hy_span := hspan_σ σ hσ ▸ subset_affineSpan ℝ P
        (rationalPolytope_mono (h𝒯mem σ hσ).1
          (rationalPolytope_mono Finset.sdiff_subset (intrinsicInterior_subset hx_in)))
      obtain ⟨w₀, hw₀1, hw₀0, hw₀J, rfl⟩ :=
        (mem_intrinsicInterior_rationalSimplex_sdiff_iff (h𝒯mem σ hσ).2.2.1).mp hx_in
      let x₀ := Finset.univ.affineCombination ℝ (fun v : ↥σ ↦ ratCast v.1) w₀
      have hev := eventually_pos_lineMap_neg_aux (Finset.mem_powerset.mp hJE)
        (fun u huE ↦ (hmemE ⟨σ, hσ⟩ u).mp huE) hw₀J (fun u ↦ hf_comb ⟨σ, hσ⟩ w₀ hw₀1 u)
      obtain ⟨t, ht_pos, ht_all⟩ :=
        (Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one) (Filter.eventually_all.mpr hev)).exists
      let y := AffineMap.lineMap x₀ w (-t)
      have hy_span_σ : y ∈ affineSpan ℝ (rationalPolytope σ) :=
        AffineMap.lineMap_mem (-t) hy_span (hspan_σ σ hσ ▸ subset_affineSpan ℝ P hwP)
      obtain ⟨hs, hc⟩ := affineSpan_rationalSimplex_barycentric (hf_comb ⟨σ, hσ⟩) hy_span_σ
      have hy_mem_σ : y ∈ rationalPolytope σ := by
        rw [← hc, Finset.univ.affineCombination_eq_linear_combination _ _ hs]
        exact (convex_rationalPolytope σ).sum_mem (fun u _ ↦ (ht_all u).le) hs
          fun u _ ↦ ratCast_mem_rationalPolytope u.2
      have hx_open : x₀ ∈ openSegment ℝ w y := by
        rw [openSegment_eq_image']
        have h1t_pos : 0 < 1 + t := by linarith [ht_pos.1]
        refine ⟨1 / (1 + t), ⟨div_pos one_pos h1t_pos, by
          rw [div_lt_one h1t_pos]; linarith [ht_pos.1]⟩, ?_⟩
        dsimp [y]; rw [AffineMap.lineMap_apply_module]
        have ht1 : (1 + t) ≠ 0 := h1t_pos.ne'
        ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        field_simp [ht1]; ring
      exact Convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
        hPconv hw_int (subset_intrinsicClosure (rationalPolytope_mono (h𝒯mem σ hσ).1 hy_mem_σ))
        hx_open
  · intro σ₁ hσ₁ J₁ hJ₁ σ₂ hσ₂ J₂ hJ₂ hne
    rw [Set.disjoint_left]
    rintro x hx₁ hx₂
    obtain ⟨w₁, hw₁1, hw₁0, hw₁J, rfl⟩ :=
      (mem_intrinsicInterior_rationalSimplex_sdiff_iff (h𝒯mem σ₁ hσ₁).2.2.1).mp hx₁
    obtain ⟨w₂, hw₂1, hw₂0, hw₂J, hx₂eq⟩ :=
      (mem_intrinsicInterior_rationalSimplex_sdiff_iff (h𝒯mem σ₂ hσ₂).2.2.1).mp hx₂
    let x₀ := Finset.univ.affineCombination ℝ (fun v : ↥σ₁ ↦ ratCast v.1) w₁
    by_cases hσeq : σ₁ = σ₂
    · subst hσeq
      have hJne : J₁ ≠ J₂ := fun hJeq ↦ hne (congrArg (σ₁, ·) hJeq)
      have hJsub1 : J₁ ⊆ σ₁ := (Finset.mem_powerset.mp hJ₁).trans (hE_ssub σ₁ hσ₁).subset
      have hJsub2 : J₂ ⊆ σ₁ := (Finset.mem_powerset.mp hJ₂).trans (hE_ssub σ₁ hσ₁).subset
      have hw12 : ∀ u : ↥σ₁, w₁ u = w₂ u := fun u ↦ by
        have h1 := hf_comb ⟨σ₁, hσ₁⟩ w₁ hw₁1 u
        have h2 := hf_comb ⟨σ₁, hσ₁⟩ w₂ hw₂1 u
        dsimp only at h1 h2; rw [← h1, ← hx₂eq, h2]
      apply hJne; ext u; constructor
      · intro hu1; by_contra hu2
        linarith [(hw₁J ⟨u, hJsub1 hu1⟩).1 hu1, (hw₂J ⟨u, hJsub1 hu1⟩).2 hu2,
          hw12 ⟨u, hJsub1 hu1⟩]
      · intro hu2; by_contra hu1
        linarith [(hw₂J ⟨u, hJsub2 hu2⟩).1 hu2, (hw₁J ⟨u, hJsub2 hu2⟩).2 hu1,
          hw12 ⟨u, hJsub2 hu2⟩]
    · have hev1 := eventually_pos_lineMap_neg_aux (Finset.mem_powerset.mp hJ₁)
        (fun u huE ↦ (hmemE ⟨σ₁, hσ₁⟩ u).mp huE) hw₁J (fun u ↦ hf_comb ⟨σ₁, hσ₁⟩ w₁ hw₁1 u)
      have hev2 := eventually_pos_lineMap_neg_aux (x₀ := x₀) (Finset.mem_powerset.mp hJ₂)
        (fun u huE ↦ (hmemE ⟨σ₂, hσ₂⟩ u).mp huE) hw₂J
        (fun u ↦ by
          rw [show x₀ = Finset.univ.affineCombination ℝ (fun v : ↥σ₂ ↦ ratCast v.1) w₂
            from hx₂eq.symm]
          exact hf_comb ⟨σ₂, hσ₂⟩ w₂ hw₂1 u)
      obtain ⟨t, ht1, ht2⟩ :=
        ((Filter.eventually_all.mpr hev1).and (Filter.eventually_all.mpr hev2)).exists
      let y := AffineMap.lineMap x₀ w (-t)
      have hx₀_span1 : x₀ ∈ affineSpan ℝ (rationalPolytope σ₁) := by
        refine subset_affineSpan ℝ _ ?_
        dsimp only [x₀]; rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw₁1]
        exact (convex_rationalPolytope σ₁).sum_mem (fun u _ ↦ hw₁0 u) hw₁1
          fun u _ ↦ ratCast_mem_rationalPolytope u.2
      have hy_span1 : y ∈ affineSpan ℝ (rationalPolytope σ₁) :=
        AffineMap.lineMap_mem (-t) hx₀_span1 (hspan_σ σ₁ hσ₁ ▸ subset_affineSpan ℝ P hwP)
      have hy_span2 : y ∈ affineSpan ℝ (rationalPolytope σ₂) :=
        hspan_σ σ₂ hσ₂ ▸ (hspan_σ σ₁ hσ₁ ▸ hy_span1)
      exact Set.disjoint_left.mp (h𝒯disj σ₁ hσ₁ σ₂ hσ₂ hσeq)
        (hto_int ⟨σ₁, hσ₁⟩ y hy_span1 ht1) (hto_int ⟨σ₂, hσ₂⟩ y hy_span2 ht2)

end HalfOpenPartition

end LatticePolytope
