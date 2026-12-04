module

public import PaperLib.Topology.SurfaceMappingClass.PlanarCycleDecomp

import PaperLib.Topology.JordanCurve.Enclosure
import PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut
import PaperLib.Topology.Path.Arc
import PaperLib.Topology.Path.FirstHit
import PaperLib.Topology.Path.Reparam
import PaperLib.Topology.SurfaceMappingClass.PlanarPolygonal
import PaperLib.Topology.SurfaceMappingClass.PlanarSchoenflies
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.JordanCurve.Path

/-!
# Annulus Splitting for 2-Regular Planar Domains

This module implements Phase 2 of the planar domain disk-splitting theorem:

1. `Homeomorph.MappingClassGroup.exists_outer_circle_of_domain_circles`: identifies the unique
   outer boundary curve `C i₀` of a bounded open connected region bounded by disjoint Jordan curves.
2. `Homeomorph.MappingClassGroup.exists_connecting_arc_between_circles`: constructs a simple arc
   inside an open connected region connecting boundary points on two boundary circles.
3. `Homeomorph.MappingClassGroup.exists_planar_disk_decomp_of_deg_two`: decomposes any 2-regular
   `PlanarDomain` into a `PlanarDiskDecomp` by strong induction on the number of boundary circles.
-/

public section

open Bornology Function Metric Set Topology
open scoped unitInterval Real

namespace Homeomorph.MappingClassGroup

/-! ### 2. Outer Circle Characterization and Connecting Arcs -/

/-- For a bounded open connected `U ⊆ ℂ` whose frontier is a finite disjoint union of Jordan
curves `C 0, ..., C (r - 1)`, there is a unique outer curve `C i₀` enclosing `U` and all other
curves `C j` (`j ≠ i₀`), and `U = jordanInside (C i₀) \ ⋃ j ≠ i₀, filledHull (C j)`. -/
theorem exists_outer_circle_of_domain_circles {r : ℕ} {U : Set ℂ}
    (hU_open : IsOpen U) (hU_bdd : IsBounded U) (hU_conn : IsConnected U)
    {C : Fin r → Set ℂ} (hC : ∀ i, TauCeti.IsJordanCurve (C i))
    (hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hfr : frontier U = ⋃ i : Fin r, C i) :
    ∃ i₀ : Fin r,
      U ⊆ TauCeti.jordanInside (C i₀) ∧
      (∀ j, j ≠ i₀ → U ⊆ TauCeti.jordanOutside (C j) ∧ C j ⊆ TauCeti.jordanInside (C i₀)) ∧
      (∀ j k, j ≠ i₀ → k ≠ i₀ → j ≠ k →
        Disjoint (TauCeti.filledHull (C j)) (TauCeti.filledHull (C k))) ∧
      U = TauCeti.jordanInside (C i₀) \ ⋃ j : {j : Fin r // j ≠ i₀}, TauCeti.filledHull (C j.1) ∧
      closure U = TauCeti.filledHull (C i₀) \
        ⋃ j : {j : Fin r // j ≠ i₀}, TauCeti.jordanInside (C j.1) := by
  have hU_disj : ∀ i, Disjoint U (C i) := fun i ↦ by
    rw [disjoint_left]; intro z hzU hzC
    exact (hU_open.frontier_eq.subset (hfr ▸ mem_iUnion.mpr ⟨i, hzC⟩)).2 hzU
  have hU_side : ∀ i, U ⊆ TauCeti.jordanInside (C i) ∨ U ⊆ TauCeti.jordanOutside (C i) := fun i ↦
    (hC i).subset_jordanInside_or_jordanOutside hU_conn.isPreconnected (hU_disj i)
  -- Show `∃ i₀, U ⊆ jordanInside (C i₀)` using boundedness + Janiszewski.
  have hex : ∃ i₀ : Fin r, U ⊆ TauCeti.jordanInside (C i₀) := by
    by_contra hnone; push Not at hnone
    have hall_out : ∀ i, U ⊆ TauCeti.jordanOutside (C i) := fun i ↦
      (hU_side i).resolve_left (hnone i)
    obtain ⟨z₀, hz₀⟩ := hU_conn.nonempty
    have hK_bdd : IsBounded (U ∪ ⋃ i : Fin r, TauCeti.filledHull (C i)) :=
      hU_bdd.union (isBounded_iUnion.mpr fun i ↦ (hC i).isCompact_filledHull.isBounded)
    obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : ℂ)
    let w₀ : ℂ := ((max R 0 + 1 : ℝ) : ℂ)
    have hw₀_notU : w₀ ∉ U := fun h ↦ by
      have := mem_closedBall_zero_iff.mp (hR (Or.inl h))
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ max R 0 + 1)] at this
      linarith [le_max_left R 0]
    have hw₀_out : ∀ i, w₀ ∈ TauCeti.jordanOutside (C i) := fun i ↦ by
      rw [TauCeti.mem_jordanOutside_iff]; intro h
      have := mem_closedBall_zero_iff.mp (hR (Or.inr (mem_iUnion.mpr ⟨i, h⟩)))
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ max R 0 + 1)] at this
      linarith [le_max_left R 0]
    have hcomp_all : w₀ ∈ connectedComponentIn (⋃ i : Fin r, C i)ᶜ z₀ :=
      mem_connectedComponentIn_compl_iUnion_of_pairwise_disjoint
        (fun i ↦ (hC i).isCompact) hC_disj fun i ↦ by
          rw [(hC i).connectedComponentIn_compl_eq_jordanOutside (hall_out i hz₀)]
          exact hw₀_out i
    have hz₀_compl : z₀ ∈ (⋃ i : Fin r, C i)ᶜ := by
      rw [← hfr]; exact fun h ↦ (hU_open.frontier_eq.subset h).2 hz₀
    have hcc_conn := isConnected_connectedComponentIn_iff.mpr hz₀_compl
    have hcov : connectedComponentIn (⋃ i : Fin r, C i)ᶜ z₀ ⊆ U ∪ (closure U)ᶜ := fun z hz ↦ by
      by_cases hzU : z ∈ U
      · exact Or.inl hzU
      · exact Or.inr fun hcl ↦ connectedComponentIn_subset _ _ hz
          (hfr ▸ hU_open.frontier_eq.symm.subset ⟨hcl, hzU⟩)
    have hw₀_cl : w₀ ∈ (closure U)ᶜ := (hcov hcomp_all).resolve_left hw₀_notU
    obtain ⟨w, _, hwU, hwnotcl⟩ := hcc_conn.isPreconnected U (closure U)ᶜ hU_open
      isClosed_closure.isOpen_compl hcov ⟨z₀, mem_connectedComponentIn hz₀_compl, hz₀⟩
      ⟨w₀, hcomp_all, hw₀_cl⟩
    exact hwnotcl (subset_closure hwU)
  obtain ⟨i₀, hi₀⟩ := hex
  have hcl_sub_fill : closure U ⊆ TauCeti.filledHull (C i₀) :=
    (hC i₀).isCompact_filledHull.isClosed.closure_subset_iff.mpr
      (hi₀.trans (TauCeti.jordanInside_subset_filledHull (C i₀)))
  have hC_sub_fill : ∀ j, C j ⊆ TauCeti.filledHull (C i₀) := fun j z hz ↦
    hcl_sub_fill (hfr ▸ mem_iUnion.mpr ⟨j, hz⟩ : z ∈ frontier U).1
  have hC_sub_in : ∀ j, j ≠ i₀ → C j ⊆ TauCeti.jordanInside (C i₀) := fun j hj z hz ↦
    TauCeti.mem_jordanInside_iff.mpr ⟨hC_sub_fill j hz,
      fun h0 ↦ disjoint_left.mp (hC_disj hj) hz h0⟩
  have hU_out : ∀ j, j ≠ i₀ → U ⊆ TauCeti.jordanOutside (C j) := fun j hj ↦ by
    rcases hU_side j with hin | hout
    · exfalso
      have hfill_j : TauCeti.filledHull (C j) ⊆ TauCeti.jordanInside (C i₀) :=
        TauCeti.JordanStrictlyEncloses.filledHull_subset_jordanInside (hC j) (hC i₀)
          (TauCeti.jordanStrictlyEncloses_iff.mpr (hC_sub_in j hj))
      have hcl_j : closure U ⊆ TauCeti.filledHull (C j) :=
        (hC j).isCompact_filledHull.isClosed.closure_subset_iff.mpr
          (hin.trans (TauCeti.jordanInside_subset_filledHull (C j)))
      obtain ⟨z, hz⟩ := (hC i₀).isConnected.nonempty
      have hz_in : z ∈ TauCeti.jordanInside (C i₀) :=
        hfill_j (hcl_j (hfr ▸ mem_iUnion.mpr ⟨i₀, hz⟩ : z ∈ frontier U).1)
      exact (TauCeti.mem_jordanInside_iff.mp hz_in).2 hz
    · exact hout
  have hholes_disj : ∀ j k, j ≠ i₀ → k ≠ i₀ → j ≠ k →
      Disjoint (TauCeti.filledHull (C j)) (TauCeti.filledHull (C k)) := fun j k hj hk hjk ↦ by
    have hCk_side := (hC j).subset_jordanInside_or_jordanOutside
      (hC k).isConnected.isPreconnected (hC_disj hjk.symm)
    have hCk_out : C k ⊆ TauCeti.jordanOutside (C j) := hCk_side.resolve_left fun hkin ↦ by
      obtain ⟨z, hz⟩ := (hC k).isConnected.nonempty
      have hz_in : z ∈ TauCeti.jordanInside (C j) := hkin hz
      have hz_cl : z ∈ closure U := (hfr ▸ mem_iUnion.mpr ⟨k, hz⟩ : z ∈ frontier U).1
      obtain ⟨w, hw_in, hw_U⟩ := mem_closure_iff.mp hz_cl (TauCeti.jordanInside (C j))
        (hC j).isOpen_jordanInside hz_in
      exact (TauCeti.mem_jordanOutside_iff.mp (hU_out j hj hw_U))
        (TauCeti.jordanInside_subset_filledHull (C j) hw_in)
    have hCj_side := (hC k).subset_jordanInside_or_jordanOutside
      (hC j).isConnected.isPreconnected (hC_disj hjk)
    have hCj_out : C j ⊆ TauCeti.jordanOutside (C k) := hCj_side.resolve_left fun hjin ↦ by
      obtain ⟨z, hz⟩ := (hC j).isConnected.nonempty
      have hz_in : z ∈ TauCeti.jordanInside (C k) := hjin hz
      have hz_cl : z ∈ closure U := (hfr ▸ mem_iUnion.mpr ⟨j, hz⟩ : z ∈ frontier U).1
      obtain ⟨w, hw_in, hw_U⟩ := mem_closure_iff.mp hz_cl (TauCeti.jordanInside (C k))
        (hC k).isOpen_jordanInside hz_in
      exact (TauCeti.mem_jordanOutside_iff.mp (hU_out k hk hw_U))
        (TauCeti.jordanInside_subset_filledHull (C k) hw_in)
    exact ((hC j).disjoint_filledHull_iff_subset_jordanOutside (hC k)).mpr ⟨hCj_out, hCk_out⟩
  -- Show `U = jordanInside (C i₀) \ ⋃ j ≠ i₀, filledHull (C j)` using `janiszewski`.
  have hU_eq : U = TauCeti.jordanInside (C i₀) \
      ⋃ j : {j : Fin r // j ≠ i₀}, TauCeti.filledHull (C j.1) := by
    refine Subset.antisymm (fun z hzU ↦ ⟨hi₀ hzU, fun hmem ↦ by
      obtain ⟨⟨j, hj⟩, hzj⟩ := mem_iUnion.mp hmem
      exact (TauCeti.mem_jordanOutside_iff.mp (hU_out j hj hzU)) hzj⟩) ?_
    intro b ⟨hb0, hbout⟩
    obtain ⟨a, haU⟩ := hU_conn.nonempty
    have ha_compl : a ∈ (⋃ i : Fin r, C i)ᶜ := fun h ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp h; exact disjoint_left.mp (hU_disj i) haU hi
    have hcomp_b : b ∈ connectedComponentIn (⋃ i : Fin r, C i)ᶜ a :=
      mem_connectedComponentIn_compl_iUnion_of_pairwise_disjoint
        (fun i ↦ (hC i).isCompact) hC_disj fun i ↦ by
          by_cases hi : i = i₀
          · subst hi
            rw [(hC i).connectedComponentIn_compl_eq_jordanInside (hi₀ haU)]; exact hb0
          · rw [(hC i).connectedComponentIn_compl_eq_jordanOutside (hU_out i hi haU)]
            rw [TauCeti.mem_jordanOutside_iff]
            exact fun h ↦ hbout (mem_iUnion.mpr ⟨⟨i, hi⟩, h⟩)
    have hcc_conn := isConnected_connectedComponentIn_iff.mpr ha_compl
    have hcov : connectedComponentIn (⋃ i : Fin r, C i)ᶜ a ⊆ U ∪ (closure U)ᶜ := fun z hz ↦ by
      by_cases hzU : z ∈ U
      · exact Or.inl hzU
      · exact Or.inr fun hcl ↦ connectedComponentIn_subset _ _ hz
          (hfr ▸ hU_open.frontier_eq.symm.subset ⟨hcl, hzU⟩)
    by_contra hbnotU
    obtain ⟨w, _, hwU, hwnotcl⟩ := hcc_conn.isPreconnected U (closure U)ᶜ hU_open
      isClosed_closure.isOpen_compl hcov ⟨a, mem_connectedComponentIn ha_compl, haU⟩
      ⟨b, hcomp_b, (hcov hcomp_b).resolve_left hbnotU⟩
    exact hwnotcl (subset_closure hwU)
  -- Deduce `closure U = filledHull (C i₀) \ ⋃ j ≠ i₀, jordanInside (C j)`.
  have hcl_eq : closure U = TauCeti.filledHull (C i₀) \
      ⋃ j : {j : Fin r // j ≠ i₀}, TauCeti.jordanInside (C j.1) := by
    have hcl_split : closure U = U ∪ frontier U := by
      rw [hU_open.frontier_eq, union_sdiff_cancel subset_closure]
    rw [hcl_split, hfr, hU_eq]
    ext z; simp only [mem_union, mem_sdiff, mem_iUnion, Subtype.exists]
    constructor
    · rintro (⟨hz0, hnot⟩ | ⟨i, hzi⟩)
      · exact ⟨TauCeti.jordanInside_subset_filledHull (C i₀) hz0, fun ⟨j, hj, hzj⟩ ↦
          hnot ⟨j, hj, TauCeti.jordanInside_subset_filledHull (C j) hzj⟩⟩
      · refine ⟨hC_sub_fill i hzi, fun ⟨j, hj, hzj⟩ ↦ ?_⟩
        by_cases hij : i = j
        · subst hij; exact (TauCeti.mem_jordanInside_iff.mp hzj).2 hzi
        · by_cases hi0 : i = i₀
          · subst hi0
            have hfill_j := TauCeti.JordanStrictlyEncloses.filledHull_subset_jordanInside
              (hC j) (hC i) (TauCeti.jordanStrictlyEncloses_iff.mpr (hC_sub_in j hj))
            exact (TauCeti.mem_jordanInside_iff.mp
              (hfill_j (TauCeti.jordanInside_subset_filledHull (C j) hzj))).2 hzi
          · exact disjoint_left.mp (hholes_disj i j hi0 hj hij)
              (TauCeti.subset_filledHull hzi) (TauCeti.jordanInside_subset_filledHull (C j) hzj)
    · rintro ⟨hz0, hnot⟩
      by_cases hzC0 : z ∈ C i₀
      · exact Or.inr ⟨i₀, hzC0⟩
      · by_cases hex_j : ∃ j, ∃ hj : j ≠ i₀, z ∈ TauCeti.filledHull (C j)
        · obtain ⟨j, hj, hzj⟩ := hex_j
          have hzCj : z ∈ C j := by
            by_contra hnotCj
            exact hnot ⟨j, hj, TauCeti.mem_jordanInside_iff.mpr ⟨hzj, hnotCj⟩⟩
          exact Or.inr ⟨j, hzCj⟩
        · exact Or.inl ⟨TauCeti.mem_jordanInside_iff.mpr ⟨hz0, hzC0⟩, hex_j⟩
  exact ⟨i₀, hi₀, fun j hj ↦ ⟨hU_out j hj, hC_sub_in j hj⟩, hholes_disj, hU_eq, hcl_eq⟩

/-- Given an open connected region `W ⊆ ℂ`, two disjoint Jordan curves `C_a, C_b ⊆ frontier W`
with `W ⊆ jordanInside C_a` and `W ⊆ jordanOutside C_b`, and points `x_a ∈ C_a`, `x_b ∈ C_b`
having open balls that meet `frontier W` only inside `C_a` and `C_b` respectively, there exists
an injective path `β : Path x_a x_b` whose open interior lies in `W`. -/
theorem exists_connecting_arc_between_circles {W C_a C_b : Set ℂ}
    (hW_open : IsOpen W) (hW_conn : IsConnected W)
    (hCa : TauCeti.IsJordanCurve C_a) (hCb : TauCeti.IsJordanCurve C_b)
    (hCab_disj : Disjoint C_a C_b)
    (hW_in_a : W ⊆ TauCeti.jordanInside C_a) (hW_out_b : W ⊆ TauCeti.jordanOutside C_b)
    {x_a x_b : ℂ} (hxa : x_a ∈ C_a) (hxb : x_b ∈ C_b)
    (hxa_fr : x_a ∈ frontier W) (hxb_fr : x_b ∈ frontier W)
    {δa δb : ℝ} (hδa : 0 < δa) (hδb : 0 < δb)
    (hball_a : ball x_a δa ∩ frontier W ⊆ C_a)
    (hball_b : ball x_b δb ∩ frontier W ⊆ C_b) :
    ∃ β : Path x_a x_b, Injective β ∧ β '' Ioo (0 : I) 1 ⊆ W := by
  obtain ⟨ea⟩ := TauCeti.isJordanCurve_iff.mp hCa
  obtain ⟨Ea, _, hEa_sp, hEa_in, hEa_cb⟩ :=
    TauCeti.exists_homeomorph_complex_filledHull_of_boundary hCa
      ((TauCeti.sphereCircleHomeomorph 0 one_pos).trans ea.symm)
  obtain ⟨eb⟩ := TauCeti.isJordanCurve_iff.mp hCb
  obtain ⟨Eb, _, hEb_sp, hEb_in, hEb_cb⟩ :=
    TauCeti.exists_homeomorph_complex_filledHull_of_boundary hCb
      ((TauCeti.sphereCircleHomeomorph 0 one_pos).trans eb.symm)
  -- Shrink `δa, δb` so `ball x_a δa` and `ball x_b δb` are disjoint.
  have hxab_ne : x_a ≠ x_b := fun h ↦ disjoint_left.mp hCab_disj hxa (h ▸ hxb)
  let δ₁ := min δa (dist x_a x_b / 3)
  let δ₂ := min δb (dist x_a x_b / 3)
  have hδ₁_pos : 0 < δ₁ := lt_min hδa (div_pos (dist_pos.mpr hxab_ne) (by norm_num))
  have hδ₂_pos : 0 < δ₂ := lt_min hδb (div_pos (dist_pos.mpr hxab_ne) (by norm_num))
  have hballs_disj : Disjoint (ball x_a δ₁) (ball x_b δ₂) := by
    rw [disjoint_left]; intro z hz1 hz2
    have h1 : dist z x_a < dist x_a x_b / 3 := lt_of_lt_of_le (mem_ball.mp hz1) (min_le_right _ _)
    have h2 : dist z x_b < dist x_a x_b / 3 := lt_of_lt_of_le (mem_ball.mp hz2) (min_le_right _ _)
    have htri := dist_triangle_left x_a x_b z
    linarith [dist_pos.mpr hxab_ne]
  -- Construct inward radial stub `ra : Path x_a y_a` with `ra '' Ioc 0 1 ⊆ W ∩ ball x_a δ₁`.
  let ua : ℂ := Ea.symm x_a
  have hua_sp : ua ∈ sphere (0 : ℂ) 1 := by
    have : x_a ∈ Ea '' sphere 0 1 := hEa_sp.symm ▸ hxa
    obtain ⟨u, hu, hEq⟩ := this
    have hua_eq : ua = u := Ea.injective (by simp [ua, hEq])
    exact hua_eq ▸ hu
  have hua_norm : ‖ua‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hua_sp
  obtain ⟨ηa, hηa_pos, hηa⟩ := Metric.continuousAt_iff.mp Ea.continuous.continuousAt δ₁ hδ₁_pos
  let εa : ℝ := min (1 / 2) (ηa / 2)
  have hεa_pos : 0 < εa := lt_min (by norm_num) (half_pos hηa_pos)
  let ra : Path x_a (Ea (((1 - εa : ℝ) : ℂ) * ua)) :=
    { toFun := fun t ↦ Ea (((1 - (t : ℝ) * εa : ℝ) : ℂ) * ua)
      continuous_toFun := Ea.continuous.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_subtype_val.mul continuous_const))).mul
            continuous_const)
      source' := by simp [ua]
      target' := by simp }
  have hra_inj : Injective ra := fun s t hEq ↦ by
    have h1 := Ea.injective hEq
    have hua_ne : ua ≠ 0 := by intro h; rw [h, norm_zero] at hua_norm; norm_num at hua_norm
    have h2 := mul_right_cancel₀ hua_ne h1
    have h3 : (1 : ℝ) - (s : ℝ) * εa = 1 - (t : ℝ) * εa := Complex.ofReal_injective h2
    exact Subtype.ext (mul_right_cancel₀ hεa_pos.ne' (by linarith))
  have hra_ball : range ra ⊆ ball x_a δ₁ := by
    rintro _ ⟨t, rfl⟩
    have hdist : dist (((1 - (t : ℝ) * εa : ℝ) : ℂ) * ua) ua < ηa := by
      rw [dist_eq_norm, show (((1 - (t : ℝ) * εa : ℝ) : ℂ) * ua) - ua =
        ((-(t : ℝ) * εa : ℝ) : ℂ) * ua by push_cast; ring,
        norm_mul, Complex.norm_real, hua_norm, mul_one, Real.norm_eq_abs, abs_mul,
        abs_neg, abs_of_nonneg t.2.1, abs_of_pos hεa_pos]
      have hle : εa ≤ ηa / 2 := min_le_right _ _
      nlinarith [t.2.2, hηa_pos]
    simpa [ra, ua] using hηa hdist
  have hra_in : ∀ t : I, (0 : I) < t → ra t ∈ TauCeti.jordanInside C_a := fun t ht ↦ by
    have hlt : ‖(((1 - (t : ℝ) * εa : ℝ) : ℂ) * ua)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, hua_norm, mul_one, Real.norm_of_nonneg]
      · have : (0 : ℝ) < t.1 := ht; nlinarith [hεa_pos]
      · have : εa ≤ 1 / 2 := min_le_left _ _; nlinarith [t.2.2]
    have hmem : ra t ∈ Ea '' ball 0 1 := ⟨_, mem_ball_zero_iff.mpr hlt, rfl⟩
    rw [hEa_in] at hmem
    exact TauCeti.mem_jordanInside_iff.mpr hmem
  have hra_W : ∀ t : I, (0 : I) < t → ra t ∈ W := by
    -- `Ea '' (ball ua ηa ∩ ball 0 1)` is connected, misses `frontier W`, and meets `W`!
    let Ua : Set ℂ := ball ua (min ηa (1 / 2)) ∩ ball 0 1
    have hUa_open : IsOpen Ua := isOpen_ball.inter isOpen_ball
    have hUa_conv : Convex ℝ Ua := (convex_ball _ _).inter (convex_ball _ _)
    have hUa_sub_W : Ea '' Ua ⊆ W := by
      have hdisj_fr : Disjoint (Ea '' Ua) (frontier W) := by
        rw [disjoint_left]; rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩ hfrW
        have hball1 : Ea u ∈ ball x_a δ₁ := by
          simpa [ua] using hηa (lt_of_lt_of_le (mem_ball.mp hu1) (min_le_left _ _))
        have hCa_mem : Ea u ∈ C_a :=
          hball_a ⟨ball_subset_ball (min_le_left _ _) hball1, hfrW⟩
        have hin : Ea u ∈ TauCeti.filledHull C_a \ C_a := hEa_in ▸ ⟨u, hu2, rfl⟩
        exact hin.2 hCa_mem
      have hmeets_W : (Ea '' Ua ∩ W).Nonempty := by
        have hEa_open : IsOpen (Ea '' ball ua (min ηa (1 / 2))) :=
          Ea.isOpenMap _ isOpen_ball
        have hx_in : x_a ∈ Ea '' ball ua (min ηa (1 / 2)) :=
          ⟨ua, mem_ball_self (lt_min hηa_pos (by norm_num)), Ea.apply_symm_apply x_a⟩
        obtain ⟨z, hz_ball, hzW⟩ := mem_closure_iff.mp hxa_fr.1 _ hEa_open hx_in
        obtain ⟨u, hu, rfl⟩ := hz_ball
        have hu_in : u ∈ ball 0 1 := by
          have : Ea u ∈ Ea '' ball 0 1 :=
            hEa_in.symm ▸ TauCeti.mem_jordanInside_iff.mp (hW_in_a hzW)
          obtain ⟨u', hu', hEq⟩ := this; exact Ea.injective hEq ▸ hu'
        exact ⟨Ea u, ⟨u, ⟨hu, hu_in⟩, rfl⟩, hzW⟩
      have hconn : IsPreconnected (Ea '' Ua) :=
        (hUa_conv.isPreconnected).image Ea Ea.continuous.continuousOn
      have hcov : Ea '' Ua ⊆ W ∪ (closure W)ᶜ := fun z hz ↦ by
        by_cases hzW : z ∈ W
        · exact Or.inl hzW
        · exact Or.inr fun hcl ↦
            disjoint_left.mp hdisj_fr hz (hW_open.frontier_eq.symm.subset ⟨hcl, hzW⟩)
      by_contra hnot
      obtain ⟨z, hz, hznotW⟩ := not_subset.mp hnot
      obtain ⟨z₁, hz₁, hz₁W⟩ := hmeets_W
      obtain ⟨w, _, hwW, hwnotcl⟩ := hconn W (closure W)ᶜ hW_open isClosed_closure.isOpen_compl
        hcov ⟨z₁, hz₁, hz₁W⟩ ⟨z, hz, (hcov hz).resolve_left hznotW⟩
      exact hwnotcl (subset_closure hwW)
    intro t ht
    have hdisj_ra : Disjoint (ra '' Ioc (0 : I) 1) (frontier W) := by
      rw [disjoint_left]; rintro _ ⟨s, ⟨hs0, _⟩, rfl⟩ hfrW
      have hCa_mem :=
        hball_a ⟨ball_subset_ball (min_le_left _ _) (hra_ball (mem_range_self s)), hfrW⟩
      exact (TauCeti.mem_jordanInside_iff.mp (hra_in s hs0)).2 hCa_mem
    have hra_meets : (ra '' Ioc (0 : I) 1 ∩ W).Nonempty := by
      let t₀ : I := ⟨min (1 / 2) ((min ηa (1 / 2)) / (2 * εa)),
        le_min (by norm_num) (div_nonneg (le_min hηa_pos.le (by norm_num)) (by positivity)),
        (min_le_left _ _).trans (by norm_num)⟩
      have ht₀_pos : (0 : I) < t₀ := lt_min (by norm_num)
        (div_pos (lt_min hηa_pos (by norm_num)) (by positivity))
      refine ⟨ra t₀, ⟨t₀, ⟨ht₀_pos, t₀.2.2⟩, rfl⟩, hUa_sub_W ⟨_, ⟨?_, ?_⟩, rfl⟩⟩
      · rw [mem_ball, dist_eq_norm, show (((1 - (t₀ : ℝ) * εa : ℝ) : ℂ) * ua) - ua =
          ((-(t₀ : ℝ) * εa : ℝ) : ℂ) * ua by push_cast; ring,
          norm_mul, Complex.norm_real, hua_norm, mul_one, Real.norm_eq_abs, abs_mul,
          abs_neg, abs_of_nonneg t₀.2.1, abs_of_pos hεa_pos]
        have hle : (t₀ : ℝ) ≤ (min ηa (1 / 2)) / (2 * εa) := min_le_right _ _
        have hmul : (t₀ : ℝ) * εa ≤ min ηa (1 / 2) / 2 := by
          calc (t₀ : ℝ) * εa ≤ (min ηa (1 / 2) / (2 * εa)) * εa :=
                mul_le_mul_of_nonneg_right hle hεa_pos.le
            _ = min ηa (1 / 2) / 2 := by field_simp [hεa_pos.ne']
        linarith [lt_min hηa_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, hua_norm, mul_one, Real.norm_of_nonneg]
        · have : (0 : ℝ) < t₀.1 := ht₀_pos; nlinarith [hεa_pos]
        · have : εa ≤ 1 / 2 := min_le_left _ _; nlinarith [t₀.2.2]
    have hconn_ra : IsPreconnected (ra '' Ioc (0 : I) 1) :=
      (isConnected_Ioc zero_lt_one).isPreconnected.image ra ra.continuous.continuousOn
    have hcov : ra '' Ioc (0 : I) 1 ⊆ W ∪ (closure W)ᶜ := fun z hz ↦ by
      by_cases hzW : z ∈ W
      · exact Or.inl hzW
      · exact Or.inr fun hcl ↦
          disjoint_left.mp hdisj_ra hz (hW_open.frontier_eq.symm.subset ⟨hcl, hzW⟩)
    by_contra hnotW
    obtain ⟨z₁, hz₁, hz₁W⟩ := hra_meets
    obtain ⟨w, _, hwW, hwnotcl⟩ := hconn_ra W (closure W)ᶜ hW_open isClosed_closure.isOpen_compl
      hcov ⟨z₁, hz₁, hz₁W⟩ ⟨ra t, ⟨t, ⟨ht, t.2.2⟩, rfl⟩,
        (hcov ⟨t, ⟨ht, t.2.2⟩, rfl⟩).resolve_left hnotW⟩
    exact hwnotcl (subset_closure hwW)
  -- Symmetrically construct outward radial stub `rb` with `rb '' Ioc 0 1 ⊆ W ∩ ball x_b δ₂`.
  let ub : ℂ := Eb.symm x_b
  have hub_sp : ub ∈ sphere (0 : ℂ) 1 := by
    have : x_b ∈ Eb '' sphere 0 1 := hEb_sp.symm ▸ hxb
    obtain ⟨u, hu, hEq⟩ := this
    have hub_eq : ub = u := Eb.injective (by simp [ub, hEq])
    exact hub_eq ▸ hu
  have hub_norm : ‖ub‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hub_sp
  obtain ⟨ηb, hηb_pos, hηb⟩ := Metric.continuousAt_iff.mp Eb.continuous.continuousAt δ₂ hδ₂_pos
  let εb : ℝ := min (1 / 2) (ηb / 2)
  have hεb_pos : 0 < εb := lt_min (by norm_num) (half_pos hηb_pos)
  let rb : Path x_b (Eb (((1 + εb : ℝ) : ℂ) * ub)) :=
    { toFun := fun t ↦ Eb (((1 + (t : ℝ) * εb : ℝ) : ℂ) * ub)
      continuous_toFun := Eb.continuous.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.add (continuous_subtype_val.mul continuous_const))).mul
            continuous_const)
      source' := by simp [ub]
      target' := by simp }
  have hrb_inj : Injective rb := fun s t hEq ↦ by
    have h1 := Eb.injective hEq
    have hub_ne : ub ≠ 0 := by intro h; rw [h, norm_zero] at hub_norm; norm_num at hub_norm
    have h2 := mul_right_cancel₀ hub_ne h1
    have h3 : (1 : ℝ) + (s : ℝ) * εb = 1 + (t : ℝ) * εb := Complex.ofReal_injective h2
    exact Subtype.ext (mul_right_cancel₀ hεb_pos.ne' (by linarith))
  have hrb_ball : range rb ⊆ ball x_b δ₂ := by
    rintro _ ⟨t, rfl⟩
    have hdist : dist (((1 + (t : ℝ) * εb : ℝ) : ℂ) * ub) ub < ηb := by
      rw [dist_eq_norm, show (((1 + (t : ℝ) * εb : ℝ) : ℂ) * ub) - ub =
        (((t : ℝ) * εb : ℝ) : ℂ) * ub by push_cast; ring,
        norm_mul, Complex.norm_real, hub_norm, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg t.2.1, abs_of_pos hεb_pos]
      have hle : εb ≤ ηb / 2 := min_le_right _ _
      nlinarith [t.2.2, hηb_pos]
    simpa [rb, ub] using hηb hdist
  have hrb_out : ∀ t : I, (0 : I) < t → rb t ∈ TauCeti.jordanOutside C_b := fun t ht ↦ by
    rw [TauCeti.mem_jordanOutside_iff]
    intro hmem
    rw [← hEb_cb] at hmem
    obtain ⟨u, hu, hEq⟩ := hmem
    have hEq' := Eb.injective hEq
    have hnorm := mem_closedBall_zero_iff.mp hu
    rw [hEq', norm_mul, Complex.norm_real, hub_norm, mul_one, Real.norm_of_nonneg] at hnorm
    · have : (0 : ℝ) < t.1 := ht; nlinarith [hεb_pos]
    · nlinarith [t.2.1, hεb_pos]
  have hrb_W : ∀ t : I, (0 : I) < t → rb t ∈ W := by
    -- Invert `ball ub⁻¹ r₀ ∩ ball 0 1` under `z ↦ z⁻¹` to get a connected neighborhood in `W`.
    let r₀ : ℝ := min (ηb / 4) (1 / 4)
    have hr₀_pos : 0 < r₀ := lt_min (div_pos hηb_pos (by norm_num)) (by norm_num)
    have hub_ne : ub ≠ 0 := by intro h; rw [h, norm_zero] at hub_norm; norm_num at hub_norm
    have hub_inv_norm : ‖ub⁻¹‖ = 1 := by rw [norm_inv, hub_norm, inv_one]
    let Ub₀ : Set ℂ := ball ub⁻¹ r₀ ∩ ball 0 1
    let Ub : Set ℂ := (·⁻¹) '' Ub₀
    have hUb_ne0 : ∀ w ∈ ball ub⁻¹ r₀, w ≠ 0 := fun w hw h0 ↦ by
      have h1 : dist 0 ub⁻¹ < r₀ := h0 ▸ mem_ball.mp hw
      rw [dist_zero_left, hub_inv_norm] at h1
      linarith [min_le_right (ηb / 4) (1 / 4)]
    have hUb_sub_ball : ∀ w ∈ ball ub⁻¹ r₀, dist w⁻¹ ub < ηb := fun w hw ↦ by
      have hw0 := hUb_ne0 w hw
      have hdist : ‖w - ub⁻¹‖ < r₀ := by simpa [dist_eq_norm] using mem_ball.mp hw
      have hwnorm : 1 / 2 < ‖w‖ := by
        have htri := norm_sub_norm_le ub⁻¹ w
        rw [hub_inv_norm, norm_sub_rev] at htri
        linarith [min_le_right (ηb / 4) (1 / 4)]
      have hEq : w⁻¹ - ub = -(w - ub⁻¹) * (w⁻¹ * ub) := by field_simp [hw0, hub_ne]; ring
      rw [dist_eq_norm, hEq, norm_mul, norm_neg, norm_mul, norm_inv, hub_norm, mul_one]
      have hdiv : ‖w - ub⁻¹‖ * ‖w‖⁻¹ < r₀ * 2 := by
        have hinv : ‖w‖⁻¹ < 2 := by
          rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
        exact mul_lt_mul'' hdist hinv (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))
      linarith [min_le_left (ηb / 4) (1 / 4)]
    have hUb_out : ∀ z ∈ Ub, z ∉ closedBall (0 : ℂ) 1 := by
      rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩ hz
      have hw0 := hUb_ne0 w hw1
      have h1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw2
      have h2 : ‖w⁻¹‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
      rw [norm_inv] at h2
      have := (inv_le_one₀ (norm_pos_iff.mpr hw0)).mp h2
      linarith
    have hUb_sub_W : Eb '' Ub ⊆ W := by
      have hdisj_fr : Disjoint (Eb '' Ub) (frontier W) := by
        rw [disjoint_left]; rintro _ ⟨_, ⟨w, ⟨hw1, hw2⟩, rfl⟩, rfl⟩ hfrW
        have hball2 : Eb w⁻¹ ∈ ball x_b δ₂ := by
          simpa [ub] using hηb (hUb_sub_ball w hw1)
        have hCb_mem : Eb w⁻¹ ∈ C_b :=
          hball_b ⟨ball_subset_ball (min_le_left _ _) hball2, hfrW⟩
        have hw_not_cb : w⁻¹ ∉ closedBall (0 : ℂ) 1 := hUb_out w⁻¹ ⟨w, ⟨hw1, hw2⟩, rfl⟩
        have hw_cb : w⁻¹ ∈ closedBall (0 : ℂ) 1 := by
          have : Eb w⁻¹ ∈ Eb '' closedBall 0 1 := hEb_cb.symm ▸ TauCeti.subset_filledHull hCb_mem
          obtain ⟨u', hu', hEq⟩ := this; exact Eb.injective hEq ▸ hu'
        exact hw_not_cb hw_cb
      have hmeets_W : (Eb '' Ub ∩ W).Nonempty := by
        let N : Set ℂ := Eb '' ((·⁻¹) '' ball ub⁻¹ r₀)
        have hN_open : IsOpen N := by
          have hinv_open : IsOpen ((·⁻¹ : ℂ → ℂ) '' ball ub⁻¹ r₀) := by
            have hEq : ((·⁻¹ : ℂ → ℂ) '' ball ub⁻¹ r₀) = (·⁻¹) ⁻¹' ball ub⁻¹ r₀ := by
              ext z; constructor
              · rintro ⟨w, hw, rfl⟩; simpa using hw
              · intro hz; exact ⟨z⁻¹, hz, inv_inv z⟩
            rw [hEq]
            have hsub0 : (·⁻¹ : ℂ → ℂ) ⁻¹' ball ub⁻¹ r₀ ⊆ ({0} : Set ℂ)ᶜ := fun z hz h0 ↦ by
              rw [mem_preimage, h0, inv_zero] at hz; exact hUb_ne0 0 hz rfl
            rw [isOpen_iff_mem_nhds]
            intro z hz
            exact (continuousAt_inv₀ (hsub0 hz)).preimage_mem_nhds (isOpen_ball.mem_nhds hz)
          exact Eb.isOpenMap _ hinv_open
        have hxb_N : x_b ∈ N :=
          ⟨ub, ⟨ub⁻¹, mem_ball_self hr₀_pos, inv_inv ub⟩, Eb.apply_symm_apply x_b⟩
        obtain ⟨z, hzN, hzW⟩ := mem_closure_iff.mp hxb_fr.1 N hN_open hxb_N
        obtain ⟨u, ⟨w, hw1, rfl⟩, rfl⟩ := hzN
        have hw0 := hUb_ne0 w hw1
        have hw_in : w ∈ ball (0 : ℂ) 1 := by
          have hout : Eb w⁻¹ ∈ TauCeti.jordanOutside C_b := hW_out_b hzW
          have hnot_cb : w⁻¹ ∉ closedBall (0 : ℂ) 1 := fun hcb ↦
            (TauCeti.mem_jordanOutside_iff.mp hout) (hEb_cb ▸ ⟨w⁻¹, hcb, rfl⟩)
          rw [mem_closedBall_zero_iff, not_le, norm_inv] at hnot_cb
          rw [mem_ball_zero_iff]
          exact (one_lt_inv₀ (norm_pos_iff.mpr hw0)).mp hnot_cb
        exact ⟨Eb w⁻¹, ⟨w⁻¹, ⟨w, ⟨hw1, hw_in⟩, rfl⟩, rfl⟩, hzW⟩
      have hconn_Ub₀ : IsPreconnected Ub₀ :=
        ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      have hcont_inv : ContinuousOn (fun w : ℂ ↦ Eb w⁻¹) Ub₀ :=
        Eb.continuous.continuousOn.comp (continuousOn_inv₀.mono fun w hw ↦ hUb_ne0 w hw.1)
          (mapsTo_univ _ _)
      have hconn_Eb : IsPreconnected (Eb '' Ub) := by
        rw [image_image]; exact hconn_Ub₀.image _ hcont_inv
      have hcov : Eb '' Ub ⊆ W ∪ (closure W)ᶜ := fun z hz ↦ by
        by_cases hzW : z ∈ W
        · exact Or.inl hzW
        · exact Or.inr fun hcl ↦
            disjoint_left.mp hdisj_fr hz (hW_open.frontier_eq.symm.subset ⟨hcl, hzW⟩)
      by_contra hnot
      obtain ⟨z, hz, hznotW⟩ := not_subset.mp hnot
      obtain ⟨z₁, hz₁, hz₁W⟩ := hmeets_W
      obtain ⟨w, _, hwW, hwnotcl⟩ := hconn_Eb W (closure W)ᶜ hW_open isClosed_closure.isOpen_compl
        hcov ⟨z₁, hz₁, hz₁W⟩ ⟨z, hz, (hcov hz).resolve_left hznotW⟩
      exact hwnotcl (subset_closure hwW)
    intro t ht
    have hdisj_rb : Disjoint (rb '' Ioc (0 : I) 1) (frontier W) := by
      rw [disjoint_left]; rintro _ ⟨s, ⟨hs0, _⟩, rfl⟩ hfrW
      have hCb_mem :=
        hball_b ⟨ball_subset_ball (min_le_left _ _) (hrb_ball (mem_range_self s)), hfrW⟩
      exact (TauCeti.mem_jordanOutside_iff.mp (hrb_out s hs0)) (TauCeti.subset_filledHull hCb_mem)
    have hrb_meets : (rb '' Ioc (0 : I) 1 ∩ W).Nonempty := by
      let t₀ : I := ⟨min (1 / 2) (r₀ / (2 * εb)),
        le_min (by norm_num) (div_nonneg hr₀_pos.le (by positivity)),
        (min_le_left _ _).trans (by norm_num)⟩
      have ht₀_pos : (0 : I) < t₀ := lt_min (by norm_num) (div_pos hr₀_pos (by positivity))
      let w₀ : ℂ := (((1 + (t₀ : ℝ) * εb : ℝ) : ℂ) * ub)⁻¹
      have h1pos : (0 : ℝ) < 1 + (t₀ : ℝ) * εb := by nlinarith [t₀.2.1, hεb_pos]
      have hw₀_inv : w₀⁻¹ = (((1 + (t₀ : ℝ) * εb : ℝ) : ℂ) * ub) := inv_inv _
      refine ⟨rb t₀, ⟨t₀, ⟨ht₀_pos, t₀.2.2⟩, rfl⟩,
        hUb_sub_W ⟨w₀⁻¹, ⟨w₀, ⟨?_, ?_⟩, rfl⟩, by rw [hw₀_inv]; rfl⟩⟩
      · rw [mem_ball, dist_eq_norm]
        have hEq : w₀ - ub⁻¹ = (((-((t₀ : ℝ) * εb) / (1 + (t₀ : ℝ) * εb) : ℝ) : ℂ)) * ub⁻¹ := by
          dsimp only [w₀]; rw [mul_inv, mul_comm]
          have hreal : (1 + (t₀ : ℝ) * εb)⁻¹ - 1 =
              -((t₀ : ℝ) * εb) / (1 + (t₀ : ℝ) * εb) := by
            field_simp [h1pos.ne']; ring
          have hc : (((1 + (t₀ : ℝ) * εb : ℝ) : ℂ)⁻¹ - 1) =
              (((-((t₀ : ℝ) * εb) / (1 + (t₀ : ℝ) * εb) : ℝ) : ℂ)) := by
            rw [← hreal]; push_cast; rfl
          calc ub⁻¹ * ((1 + (t₀ : ℝ) * εb : ℝ) : ℂ)⁻¹ - ub⁻¹
              = (((1 + (t₀ : ℝ) * εb : ℝ) : ℂ)⁻¹ - 1) * ub⁻¹ := by ring
            _ = _ := by rw [hc]
        rw [hEq, norm_mul, Complex.norm_real, hub_inv_norm, mul_one, Real.norm_eq_abs,
          abs_div, abs_neg, abs_of_pos (mul_pos (show (0 : ℝ) < t₀.1 from ht₀_pos) hεb_pos),
          abs_of_pos h1pos]
        have hle : (t₀ : ℝ) * εb ≤ r₀ / 2 := by
          calc (t₀ : ℝ) * εb ≤ (r₀ / (2 * εb)) * εb :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hεb_pos.le
            _ = r₀ / 2 := by field_simp [hεb_pos.ne']
        have hlt : (t₀ : ℝ) * εb / (1 + (t₀ : ℝ) * εb) < (t₀ : ℝ) * εb := by
          rw [div_lt_iff₀ h1pos]
          have hp : 0 < (t₀ : ℝ) * εb := mul_pos (show (0 : ℝ) < t₀.1 from ht₀_pos) hεb_pos
          nlinarith [sq_pos_of_pos hp]
        linarith
      · rw [mem_ball_zero_iff]
        dsimp only [w₀]
        rw [norm_inv, norm_mul, Complex.norm_real, hub_norm, mul_one, Real.norm_of_nonneg h1pos.le]
        rw [inv_lt_one₀ h1pos]
        nlinarith [show (0 : ℝ) < t₀.1 from ht₀_pos, hεb_pos]
    have hconn_rb : IsPreconnected (rb '' Ioc (0 : I) 1) :=
      (isConnected_Ioc zero_lt_one).isPreconnected.image rb rb.continuous.continuousOn
    have hcov : rb '' Ioc (0 : I) 1 ⊆ W ∪ (closure W)ᶜ := fun z hz ↦ by
      by_cases hzW : z ∈ W
      · exact Or.inl hzW
      · exact Or.inr fun hcl ↦
          disjoint_left.mp hdisj_rb hz (hW_open.frontier_eq.symm.subset ⟨hcl, hzW⟩)
    by_contra hnotW
    obtain ⟨z₁, hz₁, hz₁W⟩ := hrb_meets
    obtain ⟨w, _, hwW, hwnotcl⟩ := hconn_rb W (closure W)ᶜ hW_open isClosed_closure.isOpen_compl
      hcov ⟨z₁, hz₁, hz₁W⟩ ⟨rb t, ⟨t, ⟨ht, t.2.2⟩, rfl⟩,
        (hcov ⟨t, ⟨ht, t.2.2⟩, rfl⟩).resolve_left hnotW⟩
    exact hwnotcl (subset_closure hwW)
  -- Connect `ra 1 ∈ W` to `rb 1 ∈ W` via a simple polygonal path `P` inside `W`.
  have hra1_W : ra 1 ∈ W := hra_W 1 zero_lt_one
  have hrb1_W : rb 1 ∈ W := hrb_W 1 zero_lt_one
  have hne1 : ra 1 ≠ rb 1 := fun h ↦
    disjoint_left.mp hballs_disj (hra_ball (mem_range_self 1)) (h ▸ hrb_ball (mem_range_self 1))
  obtain ⟨P, hP_simp, hP_start, hP_end, hP_sub⟩ :=
    TauCeti.PolygonalPath.exists_simple_polygonalPath_in_open_connected
      hW_open hW_conn hra1_W hrb1_W hne1
  let γP : Path (ra 1) (rb 1) := P.toPath.cast hP_start.symm hP_end.symm
  have hγP_inj : Injective γP := hP_simp.injective_toPath
  have hγP_sub : range γP ⊆ W := by
    have : range γP = P.trace := P.range_toPath
    exact this ▸ hP_sub
  have hne_aP : (range ra ∩ range γP).Nonempty := ⟨ra 1, mem_range_self 1, γP.source_mem_range⟩
  let t₁ : I := Path.firstHit ra (isCompact_range γP.continuous).isClosed hne_aP
  have ht₁_mem : ra t₁ ∈ range γP := Path.firstHit_mem ra _ hne_aP
  have ht₁_pos : (0 : I) < t₁ := lt_of_le_of_ne t₁.2.1 fun h ↦ by
    have hEq : x_a = ra t₁ := ra.source.symm.trans (congrArg ra h)
    exact (hW_open.frontier_eq.subset hxa_fr).2 (hγP_sub (mem_of_eq_of_mem hEq ht₁_mem))
  obtain ⟨s₁, hs₁⟩ := ht₁_mem
  have hs₁_lt1 : s₁ < 1 := lt_of_le_of_ne s₁.2.2 fun h ↦ by
    have hEq : ra t₁ = rb 1 := hs₁.symm.trans (by rw [h, γP.target])
    exact disjoint_left.mp hballs_disj (hra_ball (mem_range_self t₁))
      (hEq ▸ hrb_ball (mem_range_self 1))
  let γP_tail : Path (ra t₁) (rb 1) := (γP.subpath s₁ 1).cast hs₁.symm γP.target.symm
  have hγP_tail_inj : Injective γP_tail := (Path.injective_subpath_iff hγP_inj s₁ 1).mpr hs₁_lt1.ne
  have hγP_tail_sub : range γP_tail ⊆ range γP := by
    change range (γP.subpath s₁ 1) ⊆ range γP
    rw [Path.range_subpath]; rintro _ ⟨s, -, rfl⟩; exact mem_range_self s
  have hne_Pb : (range γP_tail ∩ range rb).Nonempty :=
    ⟨rb 1, γP_tail.target_mem_range, mem_range_self 1⟩
  let u₂ : I := Path.firstHit γP_tail (isCompact_range rb.continuous).isClosed hne_Pb
  have hu₂_mem : γP_tail u₂ ∈ range rb := Path.firstHit_mem γP_tail _ hne_Pb
  have hu₂_pos : (0 : I) < u₂ := lt_of_le_of_ne u₂.2.1 fun h ↦ by
    have hEq : ra t₁ = γP_tail u₂ := γP_tail.source.symm.trans (congrArg γP_tail h)
    exact disjoint_left.mp hballs_disj (hra_ball (mem_range_self t₁))
      (hrb_ball (mem_of_eq_of_mem hEq hu₂_mem))
  obtain ⟨t₂, ht₂⟩ := hu₂_mem
  have ht₂_pos : (0 : I) < t₂ := lt_of_le_of_ne t₂.2.1 fun h ↦ by
    have hEq : x_b = γP_tail u₂ := (rb.source.symm.trans (congrArg rb h)).trans ht₂
    exact (hW_open.frontier_eq.subset hxb_fr).2
      (hγP_sub (hγP_tail_sub (mem_of_eq_of_mem hEq (mem_range_self u₂))))
  let α₁ : Path x_a (ra t₁) := (ra.subpath 0 t₁).cast ra.source.symm rfl
  let α₂ : Path (ra t₁) (rb t₂) := (γP_tail.subpath 0 u₂).cast γP_tail.source.symm ht₂
  let α₃ : Path (rb t₂) x_b := ((rb.subpath 0 t₂).cast rb.source.symm rfl).symm
  have hα₁_inj : Injective α₁ := (Path.injective_subpath_iff hra_inj 0 t₁).mpr ht₁_pos.ne
  have hα₂_inj : Injective α₂ := (Path.injective_subpath_iff hγP_tail_inj 0 u₂).mpr hu₂_pos.ne
  have hα₃_inj : Injective α₃ := fun a b hEq ↦ by
    have hsub : Injective (rb.subpath 0 t₂) :=
      (Path.injective_subpath_iff hrb_inj 0 t₂).mpr ht₂_pos.ne
    have hσ : σ a = σ b := hsub hEq
    exact (unitInterval.symm_symm a).symm.trans ((congrArg σ hσ).trans (unitInterval.symm_symm b))
  have hα₁_range : range α₁ = ra '' Icc 0 t₁ := by
    change range (ra.subpath 0 t₁) = _
    rw [Path.range_subpath, Set.uIcc_of_le (show (0 : I) ≤ t₁ from t₁.2.1)]
  have hα₂_range : range α₂ = γP_tail '' Icc 0 u₂ := by
    change range (γP_tail.subpath 0 u₂) = _
    rw [Path.range_subpath, Set.uIcc_of_le (show (0 : I) ≤ u₂ from u₂.2.1)]
  have hα₃_range : range α₃ = rb '' Icc 0 t₂ := by
    ext z; simp only [α₃, mem_range, Path.symm_apply, Path.cast_coe]
    have hsub : range (rb.subpath 0 t₂) = rb '' Icc 0 t₂ := by
      rw [Path.range_subpath, Set.uIcc_of_le (show (0 : I) ≤ t₂ from t₂.2.1)]
    rw [← hsub, mem_range]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨σ t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨σ t, by simpa using ht⟩⟩
  have hmeet12 : range α₁ ∩ range α₂ = {ra t₁} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨α₁.target_mem_range, α₂.source_mem_range⟩)
    rintro z ⟨hz1, hz2⟩
    rw [hα₁_range] at hz1; rw [hα₂_range] at hz2
    obtain ⟨t, ⟨_, ht1⟩, rfl⟩ := hz1
    obtain ⟨u, _, hu_eq⟩ := hz2
    have hmemP : ra t ∈ range γP := hγP_tail_sub (hu_eq ▸ mem_range_self u)
    have hge : t₁ ≤ t := by
      by_contra hlt; push Not at hlt
      exact Path.notMem_of_lt_firstHit ra (isCompact_range γP.continuous).isClosed hne_aP hlt hmemP
    rw [le_antisymm ht1 hge]; exact mem_singleton_iff.mpr rfl
  have hmeet12_3 : range (α₁.trans α₂) ∩ range α₃ = {rb t₂} := by
    rw [Path.trans_range]
    refine Subset.antisymm ?_
      (singleton_subset_iff.mpr ⟨Or.inr α₂.target_mem_range, α₃.source_mem_range⟩)
    rintro z ⟨hz1 | hz2, hz3⟩
    · exfalso
      rw [hα₁_range] at hz1; rw [hα₃_range] at hz3
      obtain ⟨t, _, rfl⟩ := hz1; obtain ⟨s, _, hs⟩ := hz3
      exact disjoint_left.mp hballs_disj (hra_ball (mem_range_self t))
        (hs ▸ hrb_ball (mem_range_self s))
    · rw [hα₂_range] at hz2; rw [hα₃_range] at hz3
      obtain ⟨u, ⟨_, hu2⟩, rfl⟩ := hz2
      obtain ⟨s, _, hs⟩ := hz3
      have hmem_rb : γP_tail u ∈ range rb := hs ▸ mem_range_self s
      have hge : u₂ ≤ u := by
        by_contra hlt; push Not at hlt
        exact Path.notMem_of_lt_firstHit γP_tail (isCompact_range rb.continuous).isClosed
          hne_Pb hlt hmem_rb
      rw [le_antisymm hu2 hge, ← ht₂]; exact mem_singleton_iff.mpr rfl
  let β : Path x_a x_b := (α₁.trans α₂).trans α₃
  have hβ_inj : Injective β :=
    injective_trans_of_inter_eq_singleton
      (injective_trans_of_inter_eq_singleton hα₁_inj hα₂_inj hmeet12) hα₃_inj hmeet12_3
  refine ⟨β, hβ_inj, ?_⟩
  rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hne_a : β t ≠ x_a := fun h ↦ ht0.ne' (hβ_inj (h.trans β.source.symm))
  have hne_b : β t ≠ x_b := fun h ↦ ht1.ne (hβ_inj (h.trans β.target.symm))
  have hmem : β t ∈ range α₁ ∪ range α₂ ∪ range α₃ := by
    have : range β = (range α₁ ∪ range α₂) ∪ range α₃ := by
      simp only [β, Path.trans_range]
    exact this ▸ mem_range_self t
  rcases hmem with (h1 | h2) | h3
  · rw [hα₁_range] at h1
    obtain ⟨s, _, hEq⟩ := h1
    have hs_pos : (0 : I) < s := lt_of_le_of_ne s.2.1 fun h ↦ hne_a (hEq.symm.trans (h ▸ ra.source))
    exact hEq ▸ hra_W s hs_pos
  · rw [hα₂_range] at h2
    obtain ⟨u, _, hEq⟩ := h2
    exact hEq ▸ hγP_sub (hγP_tail_sub (mem_range_self u))
  · rw [hα₃_range] at h3
    obtain ⟨s, _, hEq⟩ := h3
    have hs_pos : (0 : I) < s := lt_of_le_of_ne s.2.1 fun h ↦ hne_b (hEq.symm.trans (h ▸ rb.source))
    exact hEq ▸ hrb_W s hs_pos

end Homeomorph.MappingClassGroup
