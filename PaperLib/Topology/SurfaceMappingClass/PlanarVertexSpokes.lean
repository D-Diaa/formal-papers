module

public import PaperLib.Topology.SurfaceMappingClass.PlanarDomainSplit

import PaperLib.Topology.Path.Arc
import PaperLib.Topology.Path.FirstHit
import PaperLib.Topology.SurfaceMappingClass.PlanarShortcut
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve

/-!
# Vertex Spokes and Minimum Degree Around Boundary Vertices

This module extracts the truncated radial spokes and shortcutting Jordan curve `P'` around any
boundary vertex `v ∈ D.graph.verts` of a `PlanarDomain D`, and deduces that every boundary vertex
has degree at least `2`.

## Main results
- `Homeomorph.MappingClassGroup.PlanarDomain.exists_vertex_spokes`: constructs `d := D.graph.degree
  v` oriented incident edge paths `e i`, a shortcutting Jordan curve `P'` enclosing `v`, and cutoff
  parameters `u i ∈ (0, 1)` such that `jordanInside P' ∩ D.graph.locus = ⋃ i, e i '' Ico 0 (u i)`.
- `Homeomorph.MappingClassGroup.PlanarDomain.two_le_degree`: proves `2 ≤ D.graph.degree v` for
  every `v ∈ D.graph.verts`.
-/

open Bornology Function Metric Set Topology
open scoped unitInterval

namespace Homeomorph.MappingClassGroup

private lemma subpath_zero_apply {x y : ℂ} (γ : Path x y) (s t : I) :
    γ.subpath 0 s t = γ ⟨(t : ℝ) * (s : ℝ), mul_nonneg t.2.1 s.2.1,
      by nlinarith [t.2.1, t.2.2, s.2.1, s.2.2]⟩ := by
  have h : (γ.subpath 0 s) t = γ (Icc.convexComb (0 : I) s t) :=
    congrFun (Path.coe_subpath γ 0 s) t
  rw [h]; congr 1; apply Subtype.ext
  simp [Icc.coe_convexComb]

public section

/-- Around any boundary vertex `v ∈ D.graph.verts` of a `PlanarDomain D`, there exist oriented
incident edge paths `e : ∀ i : Fin (D.graph.degree v), Path v (dst i)`, a Jordan curve `P'`
enclosing `v`, and cutoff parameters `u i ∈ (0, 1)` such that the initial segments `e i '' Ico 0
(u i)` lie in `jordanInside P'`, hit `P'` only at `e i (u i)`, pairwise meet only at `v`, and
exhaust `jordanInside P' ∩ D.graph.locus`. -/
theorem PlanarDomain.exists_vertex_spokes (D : PlanarDomain) {v : ℂ} (hv : v ∈ D.graph.verts) :
    let d := D.graph.degree v
    ∃ (dst : Fin d → ℂ) (e : ∀ i : Fin d, Path v (dst i))
      (P' : Set ℂ) (u : Fin d → I),
      (∀ i, Injective (e i)) ∧
      (∀ i, range (e i) ∈ D.graph.edges) ∧
      (∀ i, dst i ∈ D.graph.verts ∧ dst i ≠ v ∧
        range (e i) ∩ (D.graph.verts : Set ℂ) = {v, dst i}) ∧
      (Pairwise fun i j ↦ range (e i) ≠ range (e j)) ∧
      TauCeti.IsJordanCurve P' ∧
      v ∈ TauCeti.jordanInside P' ∧
      (∀ i, (0 : I) < u i ∧ u i < 1) ∧
      (∀ i, e i (u i) ∈ P') ∧
      (∀ i, e i '' Ico 0 (u i) ⊆ TauCeti.jordanInside P') ∧
      (Pairwise fun i j ↦
        range ((e i).subpath 0 (u i)) ∩ range ((e j).subpath 0 (u j)) = {v}) ∧
      (∀ i, range ((e i).subpath 0 (u i)) ∩ P' = {e i (u i)}) ∧
      TauCeti.jordanInside P' ∩ D.graph.locus = ⋃ i : Fin d, e i '' Ico 0 (u i) := by
  classical
  intro d
  -- Enumerate the `d` incident edges at `v` and orient each away from `v`.
  let eInc : Fin d ≃ {E : Set ℂ // E ∈ D.graph.incident v} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact (D.graph.degree_def v).symm)).symm
  have hedge_data : ∀ i : Fin d,
      ∃ (w : ℂ) (γ : Path v w), Injective γ ∧ range γ = (eInc i).1 ∧
        w ∈ D.graph.verts ∧ w ≠ v ∧ range γ ∩ (D.graph.verts : Set ℂ) = {v, w} := by
    intro i
    have hmem := D.graph.mem_incident_iff.mp (eInc i).2
    obtain ⟨a, haV, b, hbV, hab, γ, hγ, hrange, hinter⟩ := D.graph.edge_arc _ hmem.1
    have hinter' : range γ ∩ (D.graph.verts : Set ℂ) = {a, b} := hrange.symm ▸ hinter
    have hv_ab : v ∈ ({a, b} : Set ℂ) := hinter'.subset ⟨hrange.symm ▸ hmem.2, hv⟩
    rcases hv_ab with rfl | rfl
    · exact ⟨b, γ, hγ, hrange, hbV, hab.symm, hinter'⟩
    · refine ⟨a, γ.symm, (Path.injective_symm_iff γ).mpr hγ,
        by rw [Path.symm_range]; exact hrange, haV, hab, ?_⟩
      rw [Path.symm_range, hinter', Set.pair_comm]
  choose dst e he_inj he_range hdst_V hdst_ne he_verts using hedge_data
  have he_edges : ∀ i, range (e i) ∈ D.graph.edges := fun i ↦
    he_range i ▸ (D.graph.mem_incident_iff.mp (eInc i).2).1
  have he_ne : Pairwise fun i j ↦ range (e i) ≠ range (e j) := fun i j hij hEq ↦
    hij (eInc.injective (Subtype.ext ((he_range i).symm.trans (hEq.trans (he_range j)))))
  -- Step 1: Choose `ε₀ > 0` avoiding all vertices `≠ v` and all non-incident edges.
  let nonInc : Set ℂ :=
    (⋃ w ∈ D.graph.verts.erase v, ({w} : Set ℂ)) ∪
      ⋃ E ∈ D.graph.edges \ D.graph.incident v, E
  have hnonInc_closed : IsClosed nonInc :=
    (isClosed_biUnion_finset fun _ _ ↦ isClosed_singleton).union
      (isClosed_biUnion_finset fun E hE ↦ D.graph.isClosed_edge (Finset.mem_sdiff.mp hE).1)
  have hv_not_nonInc : v ∉ nonInc := by
    rintro (hw | hE)
    · obtain ⟨w, hw', hEq⟩ := mem_iUnion₂.mp hw
      exact (Finset.mem_erase.mp hw').1 (mem_singleton_iff.mp hEq).symm
    · obtain ⟨E, hE', hvE⟩ := mem_iUnion₂.mp hE
      have ⟨hEe, hnotI⟩ := Finset.mem_sdiff.mp hE'
      exact hnotI (D.graph.mem_incident_iff.mpr ⟨hEe, hvE⟩)
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := Metric.isOpen_iff.mp hnonInc_closed.isOpen_compl v hv_not_nonInc
  -- Step 2: Truncate each `e i` at its first hit `s i` on `(ball v (ε₀ / 2))ᶜ`.
  have hdst_out : ∀ i, dst i ∉ ball v (ε₀ / 2) := fun i h ↦
    hε₀ (Metric.ball_subset_ball (half_lt_self hε₀_pos).le h)
      (Or.inl (mem_iUnion₂.mpr ⟨dst i, Finset.mem_erase.mpr ⟨hdst_ne i, hdst_V i⟩, rfl⟩))
  have hs_ne : ∀ i, (range (e i) ∩ (ball v (ε₀ / 2))ᶜ).Nonempty := fun i ↦
    ⟨dst i, (e i).target_mem_range, hdst_out i⟩
  let s : Fin d → I := fun i ↦ Path.firstHit (e i) isOpen_ball.isClosed_compl (hs_ne i)
  have hs_pos : ∀ i, (0 : I) < s i := fun i ↦
    (Path.firstHit_pos_iff (e i) isOpen_ball.isClosed_compl (hs_ne i)).mpr
      (by simp [mem_ball_self (half_pos hε₀_pos)])
  have hs_sub : ∀ i, e i '' Icc 0 (s i) ⊆ ball v ε₀ := by
    rintro i _ ⟨t, ⟨-, hts⟩, rfl⟩
    rcases eq_or_lt_of_le hts with rfl | hlt
    · have hfr := Path.firstHit_mem_frontier (e i) isOpen_ball.isClosed_compl (hs_ne i)
        (by simp [mem_ball_self (half_pos hε₀_pos)])
      rw [frontier_compl, frontier_ball v (half_pos hε₀_pos).ne'] at hfr
      rw [mem_ball, mem_sphere.mp hfr]; linarith
    · exact Metric.ball_subset_ball (half_lt_self hε₀_pos).le
        (not_not.mp (Path.notMem_of_lt_firstHit (e i) isOpen_ball.isClosed_compl (hs_ne i) hlt))
  -- Step 3: Shrink `ε < ε₀ / 2` so `closedBall v ε` avoids all tails `e i '' Icc (s i) 1`.
  let tails : Set ℂ := ⋃ i : Fin d, e i '' Icc (s i) 1
  have htails_closed : IsClosed tails :=
    isClosed_iUnion_of_finite fun i ↦ (isCompact_Icc.image (e i).continuous).isClosed
  have hv_not_tails : v ∉ tails := by
    intro h; obtain ⟨i, t, ⟨ht, -⟩, hEq⟩ := mem_iUnion.mp h
    exact (hs_pos i).not_ge (he_inj i (hEq.trans (e i).source.symm) ▸ ht)
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.isOpen_iff.mp htails_closed.isOpen_compl v hv_not_tails
  let ε := min (ε₀ / 2) (ε₁ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀_pos) (half_pos hε₁_pos)
  have hε_lt_ε₀ : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀_pos)
  have hε_cb_disj_tails : Disjoint (closedBall v ε) tails := by
    rw [disjoint_left]; intro z hz hzt
    exact hε₁ (Metric.closedBall_subset_ball
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₁_pos)) hz) hzt
  -- Step 4: Apply `exists_vertex_shortcut_jordanCurve` to `e_tr i := (e i).subpath 0 (s i)`.
  let e_tr : ∀ i : Fin d, Path v (e i (s i)) := fun i ↦
    ((e i).subpath 0 (s i)).cast (e i).source.symm rfl
  have hetr_range : ∀ i, range (e_tr i) = e i '' Icc 0 (s i) := fun i ↦ by
    change range ((e i).subpath 0 (s i)) = _
    rw [Path.range_subpath, Set.uIcc_of_le (show (0 : I) ≤ s i from (s i).2.1)]
  have hetr_inj : ∀ i, Injective (e_tr i) := fun i ↦
    (Path.injective_subpath_iff (he_inj i) 0 (s i)).mpr (hs_pos i).ne
  have hetr_dst : ∀ i, e i (s i) ∉ closedBall v ε := fun i h ↦
    disjoint_left.mp hε_cb_disj_tails h (mem_iUnion.mpr ⟨i, s i, ⟨le_rfl, (s i).2.2⟩, rfl⟩)
  have hetr_disj : Pairwise fun i j ↦ range (e_tr i) ∩ range (e_tr j) = {v} := fun i j hij ↦ by
    refine Subset.antisymm ?_
      (singleton_subset_iff.mpr ⟨(e_tr i).source_mem_range, (e_tr j).source_mem_range⟩)
    intro z ⟨hzi, hzj⟩
    have hzi' : z ∈ range (e i) := by
      rw [hetr_range i] at hzi; rcases hzi with ⟨t, -, rfl⟩; exact mem_range_self t
    have hzj' : z ∈ range (e j) := by
      rw [hetr_range j] at hzj; rcases hzj with ⟨t, -, rfl⟩; exact mem_range_self t
    have hzV : z ∈ D.graph.verts :=
      D.graph.edge_disj _ (he_edges i) _ (he_edges j) (he_ne hij) ⟨hzi', hzj'⟩
    have hzball : z ∈ ball v ε₀ := hs_sub i (hetr_range i ▸ hzi)
    by_contra hne
    exact hε₀ hzball (Or.inl (mem_iUnion₂.mpr ⟨z, Finset.mem_erase.mpr ⟨hne, hzV⟩, rfl⟩))
  obtain ⟨P', u₀, w₀, hP', _, hvP', hfill_sub, huw, hP'_inter, hP'_in, hP'_out⟩ :=
    exists_vertex_shortcut_jordanCurve hε_pos (fun i ↦ e i (s i)) e_tr hetr_inj hetr_dst hetr_disj
  -- Define `u i := u₀ i * s i ∈ Ioo 0 1`.
  let u : Fin d → I := fun i ↦
    ⟨(u₀ i : ℝ) * (s i : ℝ), mul_nonneg (u₀ i).2.1 (s i).2.1,
      by nlinarith [(u₀ i).2.1, (u₀ i).2.2, (s i).2.1, (s i).2.2]⟩
  have hu_bounds : ∀ i, (0 : I) < u i ∧ u i < 1 := fun i ↦ by
    have hs_pos' : (0 : ℝ) < (s i : ℝ) := hs_pos i
    have hu_pos' : (0 : ℝ) < (u₀ i : ℝ) := (huw i).1
    have hu_lt1 : (u₀ i : ℝ) < 1 := lt_of_le_of_lt (huw i).2.1 (huw i).2.2
    refine ⟨Subtype.mk_lt_mk.mpr (mul_pos hu_pos' hs_pos'), Subtype.mk_lt_mk.mpr ?_⟩
    nlinarith [(s i).2.2]
  have hetr_apply : ∀ i (t : I), e_tr i t = e i ⟨(t : ℝ) * (s i : ℝ),
      mul_nonneg t.2.1 (s i).2.1,
      by nlinarith [t.2.1, t.2.2, (s i).2.1, (s i).2.2]⟩ := fun i t ↦
    subpath_zero_apply (e i) (s i) t
  have he_u_eq : ∀ i, e i (u i) = e_tr i (u₀ i) := fun i ↦ (hetr_apply i (u₀ i)).symm
  have hIco_eq : ∀ i, e i '' Ico 0 (u i) = e_tr i '' Ico 0 (u₀ i) := fun i ↦ by
    have hs_pos' : (0 : ℝ) < (s i : ℝ) := hs_pos i
    ext z; constructor
    · rintro ⟨t, ⟨-, htu⟩, rfl⟩
      have htv : (t : ℝ) / (s i : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg t.2.1 hs_pos'.le, (div_le_one hs_pos').mpr
          (le_trans (le_of_lt htu)
            (by change (u₀ i : ℝ) * (s i : ℝ) ≤ (s i : ℝ); nlinarith [(u₀ i).2.2]))⟩
      refine ⟨⟨(t : ℝ) / (s i : ℝ), htv⟩,
        ⟨Subtype.mk_le_mk.mpr htv.1, Subtype.mk_lt_mk.mpr ((div_lt_iff₀ hs_pos').mpr htu)⟩, ?_⟩
      rw [hetr_apply]; congr 1; apply Subtype.ext; exact div_mul_cancel₀ _ hs_pos'.ne'
    · rintro ⟨t, ⟨-, htu⟩, rfl⟩
      rw [hetr_apply]
      exact ⟨_, ⟨Subtype.mk_le_mk.mpr (mul_nonneg t.2.1 (s i).2.1),
        Subtype.mk_lt_mk.mpr (mul_lt_mul_of_pos_right htu hs_pos')⟩, rfl⟩
  have hsub_eq : ∀ i, range ((e i).subpath 0 (u i)) = e_tr i '' Icc 0 (u₀ i) := fun i ↦ by
    rw [Path.range_subpath, Set.uIcc_of_le (show (0 : I) ≤ u i from (u i).2.1)]
    have hs_pos' : (0 : ℝ) < (s i : ℝ) := hs_pos i
    ext z; constructor
    · rintro ⟨t, ⟨-, htu⟩, rfl⟩
      have htv : (t : ℝ) / (s i : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg t.2.1 hs_pos'.le, (div_le_one hs_pos').mpr
          (le_trans htu
            (by change (u₀ i : ℝ) * (s i : ℝ) ≤ (s i : ℝ); nlinarith [(u₀ i).2.2]))⟩
      refine ⟨⟨(t : ℝ) / (s i : ℝ), htv⟩,
        ⟨Subtype.mk_le_mk.mpr htv.1, Subtype.mk_le_mk.mpr ((div_le_iff₀ hs_pos').mpr htu)⟩, ?_⟩
      rw [hetr_apply]; congr 1; apply Subtype.ext; exact div_mul_cancel₀ _ hs_pos'.ne'
    · rintro ⟨t, ⟨-, htu⟩, rfl⟩
      rw [hetr_apply]
      exact ⟨_, ⟨Subtype.mk_le_mk.mpr (mul_nonneg t.2.1 (s i).2.1),
        Subtype.mk_le_mk.mpr (mul_le_mul_of_nonneg_right htu hs_pos'.le)⟩, rfl⟩
  refine ⟨dst, e, P', u, he_inj, he_edges, fun i ↦ ⟨hdst_V i, hdst_ne i, he_verts i⟩,
    he_ne, hP', hvP', hu_bounds,
    fun i ↦ by
      rw [he_u_eq i]
      exact ((hP'_inter i).symm.subset ⟨u₀ i, ⟨le_rfl, (huw i).2.1⟩, rfl⟩).1,
    fun i ↦ by rw [hIco_eq i]; exact hP'_in i, ?_, ?_, ?_⟩
  · intro i j hij
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨by
      rw [Path.range_subpath, Set.uIcc_of_le (show (0 : I) ≤ u i from (u i).2.1)]
      exact ⟨0, ⟨le_rfl, (u i).2.1⟩, (e i).source⟩, by
      rw [Path.range_subpath, Set.uIcc_of_le (show (0 : I) ≤ u j from (u j).2.1)]
      exact ⟨0, ⟨le_rfl, (u j).2.1⟩, (e j).source⟩⟩)
    intro z ⟨hzi, hzj⟩
    rw [hsub_eq i] at hzi; rw [hsub_eq j] at hzj
    exact hetr_disj hij ▸ ⟨(by rcases hzi with ⟨t, -, rfl⟩; exact mem_range_self t),
      (by rcases hzj with ⟨t, -, rfl⟩; exact mem_range_self t)⟩
  · intro i
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨by
      rw [Path.range_subpath, Set.uIcc_of_le (show (0 : I) ≤ u i from (u i).2.1)]
      exact ⟨u i, ⟨(u i).2.1, le_rfl⟩, rfl⟩,
      by
        rw [he_u_eq i]
        exact ((hP'_inter i).symm.subset ⟨u₀ i, ⟨le_rfl, (huw i).2.1⟩, rfl⟩).1⟩)
    rintro z ⟨hzs, hzP'⟩
    rw [hsub_eq i] at hzs
    obtain ⟨t, ⟨-, htu⟩, rfl⟩ := hzs
    rcases eq_or_lt_of_le htu with rfl | hlt
    · exact mem_singleton_iff.mpr (he_u_eq i).symm
    · exact ((TauCeti.mem_jordanInside_iff.mp (hP'_in i ⟨t, ⟨t.2.1, hlt⟩, rfl⟩)).2 hzP').elim
  · refine Subset.antisymm ?_ (iUnion_subset fun i z hz ↦
      ⟨(hIco_eq i ▸ hP'_in i) (hIco_eq i ▸ hz), ?_⟩)
    · rintro z ⟨hzP', hzloc⟩
      obtain ⟨E, hEe, hzE⟩ := mem_iUnion₂.mp (D.graph.locus_def ▸ hzloc)
      have hzball : z ∈ ball v ε := hfill_sub (TauCeti.jordanInside_subset_filledHull P' hzP')
      have hEinc : E ∈ D.graph.incident v := by
        by_contra hnot
        exact hε₀ (Metric.ball_subset_ball hε_lt_ε₀.le hzball)
          (Or.inr (mem_iUnion₂.mpr ⟨E, Finset.mem_sdiff.mpr ⟨hEe, hnot⟩, hzE⟩))
      let i : Fin d := eInc.symm ⟨E, hEinc⟩
      have hze : z ∈ range (e i) := by rw [he_range i]; simpa [i] using hzE
      obtain ⟨t, rfl⟩ := hze
      have hts : t < s i := by
        by_contra hge; push Not at hge
        exact disjoint_left.mp hε_cb_disj_tails (ball_subset_closedBall hzball)
          (mem_iUnion.mpr ⟨i, t, ⟨hge, t.2.2⟩, rfl⟩)
      have hze_tr : e i t ∈ range (e_tr i) := by
        rw [hetr_range i]; exact ⟨t, ⟨t.2.1, hts.le⟩, rfl⟩
      obtain ⟨t₀, ht₀⟩ := hze_tr
      have ht₀_lt : t₀ < u₀ i := by
        by_contra hge; push Not at hge
        by_cases hle : t₀ ≤ w₀ i
        · exact (TauCeti.mem_jordanInside_iff.mp hzP').2
            (ht₀ ▸ ((hP'_inter i).symm.subset ⟨t₀, ⟨hge, hle⟩, rfl⟩).1)
        · exact TauCeti.mem_jordanOutside_iff.mp
            (ht₀ ▸ hP'_out i ⟨t₀, ⟨not_le.mp hle, t₀.2.2⟩, rfl⟩)
            (TauCeti.jordanInside_subset_filledHull P' hzP')
      exact mem_iUnion.mpr ⟨i, (hIco_eq i).symm.subset ⟨t₀, ⟨t₀.2.1, ht₀_lt⟩, ht₀⟩⟩
    · rcases hz with ⟨t, -, rfl⟩
      exact D.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨range (e i), he_edges i, mem_range_self t⟩

/-- Every boundary vertex of a `PlanarDomain` has degree at least `2` in `D.graph`. -/
theorem PlanarDomain.two_le_degree (D : PlanarDomain) {v : ℂ} (hv : v ∈ D.graph.verts) :
    2 ≤ D.graph.degree v := by
  have hd_pos : 0 < D.graph.degree v := by
    obtain ⟨E, hEe, hvE⟩ := D.graph.vert_mem_edge v hv
    rw [PlanarGraph.degree_def]
    exact Finset.card_pos.mpr ⟨E, D.graph.mem_incident_iff.mpr ⟨hEe, hvE⟩⟩
  by_contra hlt
  have hd1 : D.graph.degree v = 1 := by omega
  obtain ⟨_, e, P', u, he_inj, he_edges, he_verts, _, hP', hvP', hu_bounds,
      _, hP'_in, _, hsp_P', hjord_loc⟩ := D.exists_vertex_spokes hv
  let i0 : Fin (D.graph.degree v) := ⟨0, hd_pos⟩
  let sp : Path v (e i0 (u i0)) := ((e i0).subpath 0 (u i0)).cast (e i0).source.symm rfl
  have hsp_inj : Injective sp :=
    (Path.injective_subpath_iff (he_inj i0) 0 (u i0)).mpr (hu_bounds i0).1.ne
  have hsp_range : range sp = e i0 '' Icc 0 (u i0) := by
    change range ((e i0).subpath 0 (u i0)) = _
    rw [Path.range_subpath, Set.uIcc_of_le (show (0 : I) ≤ u i0 from (u i0).2.1)]
  have hsp_comp : IsCompact (range sp) := isCompact_range sp.continuous
  have hW_disj_loc : Disjoint (TauCeti.jordanInside P' \ range sp) D.graph.locus := by
    rw [disjoint_left]; rintro z ⟨hzP', hznot⟩ hzloc
    obtain ⟨i, hzi⟩ := mem_iUnion.mp (hjord_loc.subset ⟨hzP', hzloc⟩)
    have hi_eq : i = i0 := Fin.ext (by omega)
    subst hi_eq
    rcases hzi with ⟨t, ⟨ht0, htu⟩, rfl⟩
    exact hznot (hsp_range ▸ ⟨t, ⟨ht0, htu.le⟩, rfl⟩)
  have hW_meet : (TauCeti.jordanInside P' \ range sp ∩ D.region).Nonempty := by
    have hv_cl : v ∈ closure D.region :=
      (D.frontier_eq.symm.subset (D.graph.verts_subset_locus hv)).1
    obtain ⟨w, hwP', hwD⟩ := mem_closure_iff.mp hv_cl _ hP'.isOpen_jordanInside hvP'
    refine ⟨w, ⟨hwP', fun hwsp ↦ ?_⟩, hwD⟩
    rcases hsp_range.subset hwsp with ⟨t, -, rfl⟩
    exact disjoint_left.mp D.disjoint_region_locus hwD
      (D.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨range (e i0), he_edges i0, mem_range_self t⟩)
  obtain ⟨a, haW, haD⟩ := hW_meet
  have hP'_sp_inter : P' ∩ range sp = {e i0 (u i0)} := by rw [inter_comm]; exact hsp_P' i0
  have ha_c : a ∈ (P' ∪ range sp)ᶜ := fun h ↦
    h.elim (TauCeti.mem_jordanInside_iff.mp haW.1).2 haW.2
  have hsub_all : TauCeti.jordanInside P' \ range sp ⊆
      connectedComponentIn (P' ∪ range sp)ᶜ a := fun z hz ↦
    TauCeti.janiszewski hP'.isCompact.isClosed hsp_comp.isClosed
      hP'.isCompact.isBounded hsp_comp.isBounded
      (hP'_sp_inter ▸ isPreconnected_singleton)
      (by rw [hP'.connectedComponentIn_compl_eq_jordanInside haW.1]; exact hz.1)
      (by
        have hc := Path.isConnected_compl_range_of_injective sp hsp_inj
        exact (hc.isPreconnected.connectedComponentIn haW.2).symm ▸ hz.2)
  have hcc_sub_W : connectedComponentIn (P' ∪ range sp)ᶜ a ⊆
      TauCeti.jordanInside P' \ range sp := by
    have hcc_conn := isConnected_connectedComponentIn_iff.mpr ha_c
    have hcov : connectedComponentIn (P' ∪ range sp)ᶜ a ⊆
        (TauCeti.jordanInside P' \ range sp) ∪ TauCeti.jordanOutside P' := fun z hz ↦ by
      have hzc : z ∉ P' ∪ range sp := connectedComponentIn_subset _ _ hz
      by_cases hzf : z ∈ TauCeti.filledHull P'
      · exact Or.inl ⟨TauCeti.mem_jordanInside_iff.mpr ⟨hzf, fun h ↦ hzc (Or.inl h)⟩,
          fun h ↦ hzc (Or.inr h)⟩
      · exact Or.inr (TauCeti.mem_jordanOutside_iff.mpr hzf)
    by_contra hnot
    obtain ⟨c, hc_cc, hc_not⟩ := not_subset.mp hnot
    obtain ⟨w, _, hw1, hw2⟩ := hcc_conn.isPreconnected
      (TauCeti.jordanInside P' \ range sp) (TauCeti.jordanOutside P')
      (hP'.isOpen_jordanInside.sdiff hsp_comp.isClosed) hP'.isOpen_jordanOutside hcov
      ⟨a, mem_connectedComponentIn ha_c, haW⟩
      ⟨c, hc_cc, (hcov hc_cc).resolve_left hc_not⟩
    exact TauCeti.mem_jordanOutside_iff.mp hw2 (TauCeti.jordanInside_subset_filledHull P' hw1.1)
  have hW_conn : IsConnected (TauCeti.jordanInside P' \ range sp) := by
    rw [Subset.antisymm hsub_all hcc_sub_W]
    exact isConnected_connectedComponentIn_iff.mpr ha_c
  have hW_sub_D : TauCeti.jordanInside P' \ range sp ⊆ D.region := fun b hbW ↦ by
    by_contra hbnotD
    have hcovD : TauCeti.jordanInside P' \ range sp ⊆ D.region ∪ (closure D.region)ᶜ :=
      fun z hz ↦ by
        by_cases hzD : z ∈ D.region
        · exact Or.inl hzD
        · exact Or.inr fun hcl ↦ disjoint_left.mp hW_disj_loc hz
            (D.frontier_eq ▸ D.isOpen_region.frontier_eq.symm.subset ⟨hcl, hzD⟩)
    obtain ⟨w, _, hw1, hw2⟩ := hW_conn.isPreconnected D.region (closure D.region)ᶜ
      D.isOpen_region isClosed_closure.isOpen_compl hcovD ⟨a, haW, haD⟩
      ⟨b, hbW, (hcovD hbW).resolve_left hbnotD⟩
    exact hw2 (subset_closure hw1)
  -- Contradict `D.one_sided` at the midpoint `e i0 (u i0 / 2)`.
  let mid : I := ⟨(u i0 : ℝ) / 2, by linarith [(u i0).2.1], by linarith [(u i0).2.2]⟩
  have hmid_pos : (0 : I) < mid := Subtype.mk_lt_mk.mpr (half_pos (hu_bounds i0).1)
  have hmid_lt : mid < u i0 := Subtype.mk_lt_mk.mpr (half_lt_self (hu_bounds i0).1)
  have hmid_inP : e i0 mid ∈ TauCeti.jordanInside P' := hP'_in i0 ⟨mid, ⟨mid.2.1, hmid_lt⟩, rfl⟩
  have hmid_notV : e i0 mid ∉ (D.graph.verts : Set ℂ) := fun hv' ↦ by
    rcases (he_verts i0).2.2.subset ⟨mem_range_self mid, hv'⟩ with hEq | hEq
    · exact hmid_pos.ne' (he_inj i0 (hEq.trans (e i0).source.symm))
    · exact (lt_trans hmid_lt (hu_bounds i0).2).ne (he_inj i0 (hEq.trans (e i0).target.symm))
  have hP'_sub_union : TauCeti.jordanInside P' ⊆ D.region ∪ range (e i0) := fun z hz ↦ by
    by_cases hzsp : z ∈ range sp
    · rcases hsp_range.subset hzsp with ⟨t, -, rfl⟩
      exact Or.inr (mem_range_self t)
    · exact Or.inl (hW_sub_D ⟨hz, hzsp⟩)
  exact D.one_sided (range (e i0)) (he_edges i0) (e i0 mid) ⟨mem_range_self mid, hmid_notV⟩
    (interior_maximal hP'_sub_union hP'.isOpen_jordanInside hmid_inP)

end

end Homeomorph.MappingClassGroup
