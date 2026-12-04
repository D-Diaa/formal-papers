module

public import PaperLib.Geometry.MeanCurvatureBernstein.HolderNormalField
public import Mathlib.Topology.MetricSpace.Holder
import PaperLib.Geometry.MeanCurvatureBernstein.CylinderSlicing
import PaperLib.Geometry.MeanCurvatureBernstein.GraphNormalApprox
import PaperLib.Geometry.MeanCurvatureBernstein.HeightBound
import PaperLib.Geometry.MeanCurvatureBernstein.MinimalGraphCalibration
import PaperLib.Geometry.MeanCurvatureBernstein.PerimeterMinimizer
import PaperLib.Geometry.MeanCurvatureBernstein.TiltExcess

/-!
# De Giorgi `C^{1,α}` Regularity of Perimeter Minimizers

This module completes De Giorgi's `ε`-regularity theorem for global perimeter minimizers
`s ⊆ ℝ^{n+1}` (`n ≥ 1`):

1. **Exact `C^{1,α}` minimal graph representation**
   (`exists_c1_holder_minimal_graph_of_tiltExcess`):
   when `tiltExcess s 0 8 (eLast n) ≤ ε₂` and `0 ∈ perimeterSupport ⊤ s`, `perimeterSupport ⊤ s`
   coincides in `openCylinder (1/2) (1/2)` with the graph of a `C^{1,α}` function `u` with
   `‖∇u‖ ≤ 1/3`, `s =ᵐ graphSubgraph u` in `openCylinder (1/2) (1/2)`, and `u` solves the weak
   minimal surface equation on `ball 0 (1/2)`.
2. **Half-space tangent cone corollary**
   (`exists_c1_holder_minimal_graph_of_halfSpace_tangentCone`): at any point of
   `perimeterSupport ⊤ s` admitting a half-space tangent cone `{z | ⟪z, ν₀⟫ < 0}`, a rescaled and
   rotated copy of `s` is locally the subgraph of a `C^{1,α}` weak minimal graph with `u 0 = 0`
   and `gradient u 0 = 0`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace symmDiff

namespace TauCeti

open PaperLib.Geometry.MeanCurvatureBernstein

section GraphHelpers

private lemma eLast_apply_last (n : ℕ) : eLast n (Fin.last n) = 1 := by
  have h := inner_eLast_left (eLast n)
  rw [real_inner_self_eq_norm_sq, norm_eLast n, one_pow] at h
  exact h.symm

private lemma mem_openCylinder_iff_coords {n : ℕ} {r h : ℝ}
    {z : EuclideanSpace ℝ (Fin (n + 1))} :
    z ∈ openCylinder r h ↔ ‖projInit n z‖ < r ∧ -h < z (Fin.last n) ∧ z (Fin.last n) < h := by
  have h1 := graphSplitCLE_mem_openCylinder_iff (n := n) (r := r) (h := h)
    (x := projInit n z) (t := z (Fin.last n))
  rwa [graphSplitCLE_projInit_last, mem_ball_zero_iff, mem_Ioo] at h1

private lemma mem_openSlab_iff_coords {n : ℕ} {r a b : ℝ}
    {z : EuclideanSpace ℝ (Fin (n + 1))} :
    z ∈ openSlab r a b ↔ ‖projInit n z‖ < r ∧ a < z (Fin.last n) ∧ z (Fin.last n) < b := by
  have h1 := graphSplitCLE_mem_openSlab_iff (n := n) (r := r) (a := a) (b := b)
    (x := projInit n z) (t := z (Fin.last n))
  rwa [graphSplitCLE_projInit_last, mem_ball_zero_iff, mem_Ioo] at h1

private lemma clamp_lipschitz (h : ℝ) :
    LipschitzWith 1 (fun t : ℝ ↦ max (-h) (min h t)) := by
  have hmax (c x y : ℝ) : |max c x - max c y| ≤ |x - y| := by
    rw [max_comm c x, max_comm c y]
    exact abs_max_sub_max_le_abs x y c
  intro a b
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.dist_eq, Real.dist_eq]
  have hmin : |min h a - min h b| ≤ |a - b| := by
    have h1 : min h a = -max (-h) (-a) := by rw [← min_neg_neg, neg_neg, neg_neg]
    have h2 : min h b = -max (-h) (-b) := by rw [← min_neg_neg, neg_neg, neg_neg]
    rw [h1, h2, neg_sub_neg, abs_sub_comm]
    have h3 : |-a - -b| = |a - b| := by rw [neg_sub_neg, abs_sub_comm]
    exact (hmax (-h) (-a) (-b)).trans_eq h3
  exact (hmax (-h) (min h a) (min h b)).trans hmin

private lemma volume_graph_eq_zero {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : Continuous u) :
    volume {z : EuclideanSpace ℝ (Fin (n + 1)) | z (Fin.last n) = u (projInit n z)} = 0 := by
  let S : Set (EuclideanSpace ℝ (Fin (n + 1))) := {z | z (Fin.last n) = u (projInit n z)}
  have hS_meas : MeasurableSet S :=
    isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).continuous
      (hu.comp (projInit n).continuous) |>.measurableSet
  have hpre : (graphSplitCLE n) ⁻¹' S = {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 = u p.1} := by
    ext ⟨x', t⟩
    simp [S]
  have hmp := measurePreserving_graphSplitCLE n
  rw [← hmp.measure_preimage hS_meas.nullMeasurableSet, hpre]
  have hprod_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 = u p.1} :=
    (isClosed_eq continuous_snd (hu.comp continuous_fst)).measurableSet
  rw [Measure.prod_apply hprod_meas]
  have hslice : ∀ x' : EuclideanSpace ℝ (Fin n),
      volume (Prod.mk x' ⁻¹' {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 = u p.1}) = 0 := fun x' ↦ by
    have heq : Prod.mk x' ⁻¹' {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 = u p.1} = {u x'} := by
      ext t; simp
    rw [heq, Real.volume_singleton]
  simp only [hslice, lintegral_const, zero_mul]

/-- Vertical existence of a `perimeterSupport` point over every `x' ∈ ball 0 (1/2)` once the
top and bottom slabs are a.e. empty and a.e. full respectively. -/
private lemma exists_mem_perimeterSupport_above {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {h₀ : ℝ} (hh₀_nn : 0 ≤ h₀) (hh₀_lt : h₀ < 1 / 4)
    (hempty : volume (s ∩ openSlab (n := n) (1 / 2) h₀ (1 / 2)) = 0)
    (hfull : volume (openSlab (n := n) (1 / 2) (-(1 / 2)) (-h₀) \ s) = 0)
    {x' : EuclideanSpace ℝ (Fin n)} (hx' : x' ∈ ball 0 (1 / 2)) :
    ∃ t ∈ Icc (-(1 / 4 : ℝ)) (1 / 4),
      graphSplitCLE n (x', t) ∈ perimeterSupport (⊤ : Opens _) s := by
  by_contra hnone
  push Not at hnone
  let L : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    (fun t : ℝ ↦ graphSplitCLE n (x', t)) '' Icc (-(1 / 4 : ℝ)) (1 / 4)
  have hL_cpt : IsCompact L :=
    isCompact_Icc.image ((graphSplitCLE n).continuous.comp (continuous_const.prodMk continuous_id))
  have hclosed : IsClosed (perimeterSupport (⊤ : Opens _) s) := by
    rw [← closure_eq_iff_isClosed]
    have h := closure_perimeterSupport_inter_eq (⊤ : Opens _) s
    simpa using h
  have hL_sub : L ⊆ (perimeterSupport (⊤ : Opens _) s)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩; exact hnone t ht
  have hdist_pos : ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
      ∃ δ > (0 : ℝ), z ∈ L → ball z δ ⊆ (perimeterSupport (⊤ : Opens _) s)ᶜ := by
    intro z
    by_cases hz : z ∈ L
    · obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl z (hL_sub hz)
      exact ⟨δ, hδ, fun _ ↦ hsub⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hz⟩
  let r_cov : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ (Classical.choose (hdist_pos z)) / 2
  have hr_cov_pos : ∀ z, 0 < r_cov z := fun z ↦ half_pos (Classical.choose_spec (hdist_pos z)).1
  have hcov : L ⊆ ⋃ z ∈ L, ball z (r_cov z) := fun z hz ↦
    mem_biUnion hz (mem_ball_self (hr_cov_pos z))
  obtain ⟨F, hFL, hF_fin, hFcov⟩ := hL_cpt.elim_finite_subcover_image (fun _ _ ↦ isOpen_ball) hcov
  let Fs : Finset (EuclideanSpace ℝ (Fin (n + 1))) := hF_fin.toFinset
  have hF_ne : Fs.Nonempty := by
    by_contra hF0
    rw [Finset.not_nonempty_iff_eq_empty] at hF0
    have h0 : graphSplitCLE n (x', 0) ∈ L := ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
    obtain ⟨z, hzF, _⟩ := mem_iUnion₂.mp (hFcov h0)
    have : z ∈ Fs := hF_fin.mem_toFinset.mpr hzF
    rw [hF0] at this
    exact Finset.notMem_empty z this
  let δ₀ : ℝ := Fs.inf' hF_ne r_cov
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hF_ne).mpr fun z _ ↦ hr_cov_pos z
  have hx'_dist : 0 < 1 / 2 - ‖x'‖ := sub_pos.mpr (mem_ball_zero_iff.mp hx')
  let δ : ℝ := min δ₀ (1 / 2 - ‖x'‖)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos hx'_dist
  let Uset : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    graphSplitCLE n '' (ball x' δ ×ˢ Ioo (-(1 / 4 : ℝ)) (1 / 4))
  have hU_open : IsOpen Uset :=
    (graphSplitCLE n).toHomeomorph.isOpenMap _ (isOpen_ball.prod isOpen_Ioo)
  let U : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Uset, hU_open⟩
  have hU_conn : IsConnected (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    have hprod : IsConnected (ball x' δ ×ˢ Ioo (-(1 / 4 : ℝ)) (1 / 4)) :=
      ⟨⟨(x', 0), mem_ball_self hδ_pos, by norm_num, by norm_num⟩,
        ((convex_ball x' δ).prod (convex_Ioo (-(1 / 4 : ℝ)) (1 / 4))).isPreconnected⟩
    exact hprod.image (graphSplitCLE n) (graphSplitCLE n).continuous.continuousOn
  have hU_disj : Disjoint (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (perimeterSupport (⊤ : Opens _) s) := by
    rw [disjoint_left]
    rintro _ ⟨⟨y', t⟩, ⟨hy', ht⟩, rfl⟩
    have hptL : graphSplitCLE n (x', t) ∈ L := ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
    obtain ⟨z, hzF, hz_ball⟩ := mem_iUnion₂.mp (hFcov hptL)
    have hzL : z ∈ L := hFL hzF
    have hδz : δ ≤ r_cov z :=
      (min_le_left _ _).trans (Finset.inf'_le r_cov (hF_fin.mem_toFinset.mpr hzF))
    have hdist_yx : dist (graphSplitCLE n (y', t)) (graphSplitCLE n (x', t)) < δ := by
      rw [dist_eq_norm, ← map_sub]
      have hsub_eq : (y', t) - (x', t) = (y' - x', 0) := by ext <;> simp
      rw [hsub_eq, show ‖graphSplitCLE n (y' - x', 0)‖ = ‖y' - x'‖ by
        have hsq := norm_sq_eq_projInit_add_last (graphSplitCLE n (y' - x', 0))
        rw [projInit_graphSplitCLE, graphSplitCLE_last] at hsq
        nlinarith [norm_nonneg (graphSplitCLE n (y' - x', 0)), norm_nonneg (y' - x')]]
      exact mem_ball.mp hy'
    have hmem_big : graphSplitCLE n (y', t) ∈ ball z (Classical.choose (hdist_pos z)) := by
      rw [mem_ball] at hz_ball ⊢
      calc dist (graphSplitCLE n (y', t)) z
          ≤ dist (graphSplitCLE n (y', t)) (graphSplitCLE n (x', t)) +
              dist (graphSplitCLE n (x', t)) z := dist_triangle _ _ _
        _ < δ + r_cov z := add_lt_add hdist_yx hz_ball
        _ ≤ Classical.choose (hdist_pos z) := by dsimp only [r_cov] at hδz ⊢; linarith
    exact (Classical.choose_spec (hdist_pos z)).2 hzL hmem_big
  have hball_sub : ball x' δ ⊆ ball 0 (1 / 2) := fun y' hy' ↦ by
    rw [mem_ball, dist_eq_norm] at hy'
    rw [mem_ball_zero_iff]
    have h1 : δ ≤ 1 / 2 - ‖x'‖ := min_le_right _ _
    have htri : ‖y'‖ ≤ ‖y' - x'‖ + ‖x'‖ := by
      simpa [sub_add_cancel] using norm_add_le (y' - x') x'
    linarith
  rcases empty_or_full_of_isConnected_disjoint_perimeterSupport hU_conn hU_disj with hemU | hfuU
  · let Vbot : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      graphSplitCLE n '' (ball x' δ ×ˢ Ioo (-(1 / 4 : ℝ)) (-h₀))
    have hV_open : IsOpen Vbot :=
      (graphSplitCLE n).toHomeomorph.isOpenMap _ (isOpen_ball.prod isOpen_Ioo)
    have hV_ne : Vbot.Nonempty :=
      ⟨graphSplitCLE n (x', (-(1 / 4) + (-h₀)) / 2),
        ⟨(x', (-(1 / 4) + (-h₀)) / 2),
          ⟨mem_ball_self hδ_pos, by constructor <;> linarith⟩, rfl⟩⟩
    have hV_pos : 0 < volume Vbot := hV_open.measure_pos volume hV_ne
    have hV_subU : Vbot ⊆ Uset :=
      image_mono (prod_mono Subset.rfl fun t ht ↦ ⟨ht.1, ht.2.trans_le (by linarith)⟩)
    have hV_sub_slab : Vbot ⊆ openSlab (n := n) (1 / 2) (-(1 / 2)) (-h₀) := by
      rintro _ ⟨⟨y', t⟩, ⟨hy', ht⟩, rfl⟩
      exact graphSplitCLE_mem_openSlab_iff.mpr ⟨hball_sub hy', by linarith [ht.1], ht.2⟩
    have hle : volume Vbot ≤
        volume (s ∩ Uset) + volume (openSlab (n := n) (1 / 2) (-(1 / 2)) (-h₀) \ s) := by
      calc volume Vbot
          ≤ volume ((s ∩ Uset) ∪ (openSlab (n := n) (1 / 2) (-(1 / 2)) (-h₀) \ s)) := by
            refine measure_mono fun z hz ↦ ?_
            by_cases hzs : z ∈ s
            · exact Or.inl ⟨hzs, hV_subU hz⟩
            · exact Or.inr ⟨hV_sub_slab hz, hzs⟩
        _ ≤ _ := measure_union_le _ _
    change volume (s ∩ Uset) = 0 at hemU
    rw [hemU, hfull, add_zero] at hle
    exact hV_pos.not_ge hle
  · let Vtop : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      graphSplitCLE n '' (ball x' δ ×ˢ Ioo h₀ (1 / 4 : ℝ))
    have hV_open : IsOpen Vtop :=
      (graphSplitCLE n).toHomeomorph.isOpenMap _ (isOpen_ball.prod isOpen_Ioo)
    have hV_ne : Vtop.Nonempty :=
      ⟨graphSplitCLE n (x', (h₀ + 1 / 4) / 2),
        ⟨(x', (h₀ + 1 / 4) / 2), ⟨mem_ball_self hδ_pos, by constructor <;> linarith⟩, rfl⟩⟩
    have hV_pos : 0 < volume Vtop := hV_open.measure_pos volume hV_ne
    have hV_subU : Vtop ⊆ Uset :=
      image_mono (prod_mono Subset.rfl fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩)
    have hV_sub_slab : Vtop ⊆ openSlab (n := n) (1 / 2) h₀ (1 / 2) := by
      rintro _ ⟨⟨y', t⟩, ⟨hy', ht⟩, rfl⟩
      exact graphSplitCLE_mem_openSlab_iff.mpr ⟨hball_sub hy', ht.1, by linarith [ht.2]⟩
    have hle : volume Vtop ≤
        volume (s ∩ openSlab (n := n) (1 / 2) h₀ (1 / 2)) + volume (Uset \ s) := by
      calc volume Vtop
          ≤ volume ((s ∩ openSlab (n := n) (1 / 2) h₀ (1 / 2)) ∪ (Uset \ s)) := by
            refine measure_mono fun z hz ↦ ?_
            by_cases hzs : z ∈ s
            · exact Or.inl ⟨hzs, hV_sub_slab hz⟩
            · exact Or.inr ⟨hV_subU hz, hzs⟩
        _ ≤ _ := measure_union_le _ _
    change volume (Uset \ s) = 0 at hfuU
    rw [hempty, hfuU, add_zero] at hle
    exact hV_pos.not_ge hle

/-- If `perimeterSupport ⊤ s ∩ openCylinder (1/2) (1/2)` is the graph of a continuous function `u`
with `|u| ≤ h₀ < 1/2` and the slabs above `h₀` and below `-h₀` are a.e. empty and a.e. full, then
`s` coincides a.e. with `graphSubgraph u` inside `openCylinder (1/2) (1/2)`. -/
private lemma volume_symmDiff_graphSubgraph_eq_zero {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {h₀ : ℝ} (hh₀_nn : 0 ≤ h₀) (hh₀_lt : h₀ < 1 / 2)
    (hempty : volume (s ∩ openSlab (n := n) (1 / 2) h₀ (1 / 2)) = 0)
    (hfull : volume (openSlab (n := n) (1 / 2) (-(1 / 2)) (-h₀) \ s) = 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : Continuous u)
    (hu_bd : ∀ x', |u x'| ≤ h₀)
    (hgraph : ∀ z ∈ perimeterSupport (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2),
      z (Fin.last n) = u (projInit n z)) :
    volume ((s ∆ graphSubgraph u) ∩ openCylinder (1 / 2) (1 / 2)) = 0 := by
  let Uabove : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {z ∈ openCylinder (1 / 2) (1 / 2) | u (projInit n z) < z (Fin.last n)}
  let Ubelow : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {z ∈ openCylinder (1 / 2) (1 / 2) | z (Fin.last n) < u (projInit n z)}
  have hUa_open : IsOpen Uabove :=
    (isOpen_openCylinder _ _).inter (isOpen_lt (hu_cont.comp (projInit n).continuous)
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).continuous)
  have hUb_open : IsOpen Ubelow :=
    (isOpen_openCylinder _ _).inter (isOpen_lt
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).continuous
      (hu_cont.comp (projInit n).continuous))
  have hprod_conn : IsConnected (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo (0 : ℝ) 1) :=
    ⟨⟨(0, 1 / 2), mem_ball_self (by norm_num), by norm_num, by norm_num⟩,
      ((convex_ball _ _).prod (convex_Ioo _ _)).isPreconnected⟩
  have hUa_conn : IsConnected Uabove := by
    let φ : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun p ↦ graphSplitCLE n (p.1, u p.1 + p.2 * (1 / 2 - u p.1))
    have hφ_cont : Continuous φ :=
      (graphSplitCLE n).continuous.comp (continuous_fst.prodMk
        ((hu_cont.comp continuous_fst).add (continuous_snd.mul
          (continuous_const.sub (hu_cont.comp continuous_fst)))))
    have hφ_img :
        φ '' (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo (0 : ℝ) 1) = Uabove := by
      ext z
      constructor
      · rintro ⟨⟨x', τ⟩, ⟨hx', hτ0, hτ1⟩, rfl⟩
        have hu_le : u x' ≤ h₀ := (abs_le.mp (hu_bd x')).2
        have hu_ge : -h₀ ≤ u x' := (abs_le.mp (hu_bd x')).1
        have hpos : 0 < 1 / 2 - u x' := by linarith
        refine ⟨graphSplitCLE_mem_openCylinder_iff.mpr ⟨hx', by nlinarith, by nlinarith⟩, ?_⟩
        simp only [φ, projInit_graphSplitCLE, graphSplitCLE_last]
        nlinarith
      · rintro ⟨hz_cyl, hz_gt⟩
        obtain ⟨hz1, _, hz3⟩ := mem_openCylinder_iff_coords.mp hz_cyl
        have hx' : projInit n z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) :=
          mem_ball_zero_iff.mpr hz1
        have hu_le : u (projInit n z) ≤ h₀ := (abs_le.mp (hu_bd _)).2
        have hpos : 0 < 1 / 2 - u (projInit n z) := by linarith
        let τ : ℝ := (z (Fin.last n) - u (projInit n z)) / (1 / 2 - u (projInit n z))
        refine ⟨(projInit n z, τ), ⟨hx', div_pos (by linarith) hpos,
          (div_lt_one hpos).mpr (by linarith)⟩, ?_⟩
        dsimp only [φ, τ]
        rw [div_mul_cancel₀ _ hpos.ne', add_sub_cancel, graphSplitCLE_projInit_last]
    rw [← hφ_img]
    exact hprod_conn.image φ hφ_cont.continuousOn
  have hUb_conn : IsConnected Ubelow := by
    let ψ : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun p ↦ graphSplitCLE n (p.1, u p.1 - p.2 * (u p.1 + 1 / 2))
    have hψ_cont : Continuous ψ :=
      (graphSplitCLE n).continuous.comp (continuous_fst.prodMk
        ((hu_cont.comp continuous_fst).sub (continuous_snd.mul
          ((hu_cont.comp continuous_fst).add continuous_const))))
    have hψ_img :
        ψ '' (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Ioo (0 : ℝ) 1) = Ubelow := by
      ext z
      constructor
      · rintro ⟨⟨x', τ⟩, ⟨hx', hτ0, hτ1⟩, rfl⟩
        have hu_le : u x' ≤ h₀ := (abs_le.mp (hu_bd x')).2
        have hu_ge : -h₀ ≤ u x' := (abs_le.mp (hu_bd x')).1
        have hpos : 0 < u x' + 1 / 2 := by linarith
        refine ⟨graphSplitCLE_mem_openCylinder_iff.mpr ⟨hx', by nlinarith, by nlinarith⟩, ?_⟩
        simp only [ψ, projInit_graphSplitCLE, graphSplitCLE_last]
        nlinarith
      · rintro ⟨hz_cyl, hz_lt⟩
        obtain ⟨hz1, hz2, _⟩ := mem_openCylinder_iff_coords.mp hz_cyl
        have hx' : projInit n z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) :=
          mem_ball_zero_iff.mpr hz1
        have hu_ge : -h₀ ≤ u (projInit n z) := (abs_le.mp (hu_bd _)).1
        have hpos : 0 < u (projInit n z) + 1 / 2 := by linarith
        let τ : ℝ := (u (projInit n z) - z (Fin.last n)) / (u (projInit n z) + 1 / 2)
        refine ⟨(projInit n z, τ), ⟨hx', div_pos (by linarith) hpos,
          (div_lt_one hpos).mpr (by linarith)⟩, ?_⟩
        dsimp only [ψ, τ]
        rw [div_mul_cancel₀ _ hpos.ne', sub_sub_cancel, graphSplitCLE_projInit_last]
    rw [← hψ_img]
    exact hprod_conn.image ψ hψ_cont.continuousOn
  have hUa_disj : Disjoint Uabove (perimeterSupport (⊤ : Opens _) s) := by
    rw [disjoint_left]
    intro z hz hzs
    exact hz.2.ne (hgraph z ⟨hzs, hz.1⟩).symm
  have hUb_disj : Disjoint Ubelow (perimeterSupport (⊤ : Opens _) s) := by
    rw [disjoint_left]
    intro z hz hzs
    exact hz.2.ne (hgraph z ⟨hzs, hz.1⟩)
  have hUa_empty : volume (s ∩ Uabove) = 0 := by
    rcases empty_or_full_of_isConnected_disjoint_perimeterSupport (U := ⟨Uabove, hUa_open⟩)
      hUa_conn hUa_disj with h0 | h1
    · exact h0
    · exfalso
      have hsub : openSlab (n := n) (1 / 2) h₀ (1 / 2) ⊆ Uabove := fun z hz ↦ by
        obtain ⟨hz1, hz2, hz3⟩ := mem_openSlab_iff_coords.mp hz
        exact ⟨mem_openCylinder_iff_coords.mpr ⟨hz1, by linarith, hz3⟩,
          lt_of_le_of_lt (abs_le.mp (hu_bd (projInit n z))).2 hz2⟩
      have hpos : 0 < volume (openSlab (n := n) (1 / 2) h₀ (1 / 2)) :=
        (isOpen_openSlab _ _ _).measure_pos volume
          ⟨graphSplitCLE n (0, (h₀ + 1 / 2) / 2), graphSplitCLE_mem_openSlab_iff.mpr
            ⟨mem_ball_self (by norm_num), by linarith, by linarith⟩⟩
      have hle : volume (openSlab (n := n) (1 / 2) h₀ (1 / 2)) ≤
          volume (s ∩ openSlab (n := n) (1 / 2) h₀ (1 / 2)) + volume (Uabove \ s) := by
        calc volume (openSlab (n := n) (1 / 2) h₀ (1 / 2))
            ≤ volume ((s ∩ openSlab (n := n) (1 / 2) h₀ (1 / 2)) ∪ (Uabove \ s)) := by
              refine measure_mono fun z hz ↦ ?_
              by_cases hzs : z ∈ s
              · exact Or.inl ⟨hzs, hz⟩
              · exact Or.inr ⟨hsub hz, hzs⟩
          _ ≤ _ := measure_union_le _ _
      change volume (Uabove \ s) = 0 at h1
      rw [hempty, h1, add_zero] at hle
      exact hpos.not_ge hle
  have hUb_full : volume (Ubelow \ s) = 0 := by
    rcases empty_or_full_of_isConnected_disjoint_perimeterSupport (U := ⟨Ubelow, hUb_open⟩)
      hUb_conn hUb_disj with h0 | h1
    · exfalso
      have hsub : openSlab (n := n) (1 / 2) (-(1 / 2)) (-h₀) ⊆ Ubelow := fun z hz ↦ by
        obtain ⟨hz1, hz2, hz3⟩ := mem_openSlab_iff_coords.mp hz
        exact ⟨mem_openCylinder_iff_coords.mpr ⟨hz1, hz2, by linarith⟩,
          lt_of_lt_of_le hz3 (abs_le.mp (hu_bd (projInit n z))).1⟩
      have hpos : 0 < volume (openSlab (n := n) (1 / 2) (-(1 / 2)) (-h₀)) :=
        (isOpen_openSlab _ _ _).measure_pos volume
          ⟨graphSplitCLE n (0, (-(1 / 2) + (-h₀)) / 2), graphSplitCLE_mem_openSlab_iff.mpr
            ⟨mem_ball_self (by norm_num), by linarith, by linarith⟩⟩
      have hle : volume (openSlab (n := n) (1 / 2) (-(1 / 2)) (-h₀)) ≤
          volume (s ∩ Ubelow) + volume (openSlab (n := n) (1 / 2) (-(1 / 2)) (-h₀) \ s) := by
        calc volume (openSlab (n := n) (1 / 2) (-(1 / 2)) (-h₀))
            ≤ volume ((s ∩ Ubelow) ∪ (openSlab (n := n) (1 / 2) (-(1 / 2)) (-h₀) \ s)) := by
              refine measure_mono fun z hz ↦ ?_
              by_cases hzs : z ∈ s
              · exact Or.inl ⟨hzs, hsub hz⟩
              · exact Or.inr ⟨hz, hzs⟩
          _ ≤ _ := measure_union_le _ _
      change volume (s ∩ Ubelow) = 0 at h0
      rw [h0, hfull, add_zero] at hle
      exact hpos.not_ge hle
    · exact h1
  let G : Set (EuclideanSpace ℝ (Fin (n + 1))) := {z | z (Fin.last n) = u (projInit n z)}
  have hsub_all : (s ∆ graphSubgraph u) ∩ openCylinder (1 / 2) (1 / 2) ⊆
      (s ∩ Uabove) ∪ (Ubelow \ s) ∪ G := by
    rintro z ⟨hz_sd, hz_cyl⟩
    rcases hz_sd with ⟨hzs, hzn⟩ | ⟨hzu, hzns⟩
    · rw [mem_graphSubgraph_iff, not_lt] at hzn
      rcases eq_or_lt_of_le hzn with heq | hlt
      · exact Or.inr heq.symm
      · exact Or.inl (Or.inl ⟨hzs, hz_cyl, hlt⟩)
    · exact Or.inl (Or.inr ⟨⟨hz_cyl, mem_graphSubgraph_iff.mp hzu⟩, hzns⟩)
  refine measure_mono_null hsub_all ?_
  have h1 : volume ((s ∩ Uabove) ∪ (Ubelow \ s) ∪ G) ≤
      volume (s ∩ Uabove) + volume (Ubelow \ s) + volume G :=
    (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
  rw [hUa_empty, hUb_full, volume_graph_eq_zero hu_cont, add_zero, add_zero] at h1
  exact le_antisymm h1 bot_le

/-- Pointwise differentiability of the graphical boundary `u` at `x' ∈ ball 0 (1/2)` with
exact gradient `-(ν_x_n)⁻¹ • projInit n ν_x`, deduced from the rotated height bound and
`r^{2α}` excess decay. -/
private lemma hasGradientAt_graph_of_decay {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_lip : LipschitzWith (1 / 3 : ℝ≥0) u)
    {x' : EuclideanSpace ℝ (Fin n)} (hx' : x' ∈ ball 0 (1 / 2))
    (hu_supp : ∀ y' ∈ ball 0 (1 / 2), graphSplitCLE n (y', u y') ∈ perimeterSupport (⊤ : Opens _) s)
    {α C_ex : ℝ} (hα : 0 < α) (hC_ex_nn : 0 ≤ C_ex)
    {ν_x : EuclideanSpace ℝ (Fin (n + 1))} (hν_unit : ‖ν_x‖ = 1) (hν_last : 0 < ν_x (Fin.last n))
    (hdec : ∀ {r : ℝ}, 0 < r → r ≤ 4 →
      tiltExcess s (graphSplitCLE n (x', u x')) r ν_x ≤ C_ex * r ^ (2 * α))
    {e₁_h C_h : ℝ} (hCh_nn : 0 ≤ C_h)
    (hheight_ball : ∀ {s' : Set (EuclideanSpace ℝ (Fin (n + 1)))}
      {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ},
      0 < r → IsPerimeterMinimizerOn (⊤ : Opens _) s' →
      x₀ ∈ perimeterSupport (⊤ : Opens _) s' →
      tiltExcess s' x₀ (2 * r) (eLast n) ≤ e₁_h →
      ∀ z ∈ perimeterSupport (⊤ : Opens _) s' ∩ ball x₀ r,
        |(z - x₀) (Fin.last n)| ≤
          C_h * tiltExcess s' x₀ (2 * r) (eLast n) ^ ((4 * n + 2 : ℝ)⁻¹) * r)
    (hC_ex_small : C_ex * (4 : ℝ) ^ (2 * α) ≤ e₁_h) :
    HasGradientAt u (-(ν_x (Fin.last n))⁻¹ • projInit n ν_x) x' := by
  let x : EuclideanSpace ℝ (Fin (n + 1)) := graphSplitCLE n (x', u x')
  let g : EuclideanSpace ℝ (Fin n) := -(ν_x (Fin.last n))⁻¹ • projInit n ν_x
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_map_unit (norm_eLast n) hν_unit
  let s_Q : Set (EuclideanSpace ℝ (Fin (n + 1))) := Q ⁻¹' s
  have hs_Q : IsPerimeterMinimizerOn (⊤ : Opens _) s_Q := isPerimeterMinimizerOn_top_lie hs Q
  let x_Q : EuclideanSpace ℝ (Fin (n + 1)) := Q.symm x
  have hx_Q : x_Q ∈ perimeterSupport (⊤ : Opens _) s_Q := by
    rw [mem_perimeterSupport_preimage_lie Q Q.measurePreserving, Q.apply_symm_apply]
    exact hu_supp x' hx'
  let β : ℝ := 2 * α / (4 * n + 2 : ℝ)
  have hβ_pos : 0 < β := div_pos (by positivity) (by positivity)
  let C_diff : ℝ := (ν_x (Fin.last n))⁻¹ *
    (C_h * C_ex ^ ((4 * n + 2 : ℝ)⁻¹) * (3 : ℝ) ^ β * (3 / 2))
  have hC_diff_nn : 0 ≤ C_diff := by positivity
  rw [hasGradientAt_iff_tendsto]
  have hbd : ∀ᶠ y' in 𝓝 x',
      ‖y' - x'‖⁻¹ * ‖u y' - u x' - ⟪g, y' - x'⟫‖ ≤ C_diff * ‖y' - x'‖ ^ β := by
    filter_upwards [isOpen_ball.mem_nhds hx', ball_mem_nhds x' (by norm_num : (0 : ℝ) < 1 / 2)]
      with y' hy'_B hy'_x
    by_cases hyx : y' = x'
    · subst hyx
      simp only [sub_self, norm_zero, inv_zero, zero_mul, Real.zero_rpow hβ_pos.ne', mul_zero,
        le_refl]
    · have hd_pos : 0 < ‖y' - x'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      have hd_lt : ‖y' - x'‖ < 1 / 2 := by simpa [mem_ball, dist_eq_norm] using hy'_x
      let y : EuclideanSpace ℝ (Fin (n + 1)) := graphSplitCLE n (y', u y')
      let r : ℝ := (3 / 2 : ℝ) * ‖y' - x'‖
      have hr_pos : 0 < r := by positivity
      have h2r_le4 : 2 * r ≤ 4 := by dsimp only [r]; linarith
      have hy_ball : Q.symm y ∈ ball x_Q r := by
        rw [mem_ball, dist_eq_norm, ← map_sub, Q.symm.norm_map]
        have hlip : |u y' - u x'| ≤ (1 / 3 : ℝ) * ‖y' - x'‖ := by
          simpa [Real.dist_eq, dist_eq_norm] using hu_lip.dist_le_mul y' x'
        have hsq := norm_sq_eq_projInit_add_last (y - x)
        have hpi : projInit n (y - x) = y' - x' := by
          rw [map_sub, projInit_graphSplitCLE, projInit_graphSplitCLE]
        have hlast : (y - x) (Fin.last n) = u y' - u x' := by
          change y (Fin.last n) - x (Fin.last n) = u y' - u x'
          rw [graphSplitCLE_last, graphSplitCLE_last]
        rw [hpi, hlast] at hsq
        have hsq_u : (u y' - u x') ^ 2 ≤ ((1 / 3 : ℝ) * ‖y' - x'‖) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
        have hlt_sq : ‖y - x‖ ^ 2 < r ^ 2 := by dsimp only [r]; nlinarith
        nlinarith [norm_nonneg (y - x)]
      have hy_supp : Q.symm y ∈ perimeterSupport (⊤ : Opens _) s_Q := by
        rw [mem_perimeterSupport_preimage_lie Q Q.measurePreserving, Q.apply_symm_apply]
        exact hu_supp y' hy'_B
      have hex_Q : tiltExcess s_Q x_Q (2 * r) (eLast n) = tiltExcess s x (2 * r) ν_x := by
        have h1 := tiltExcess_preimage_lie Q s x_Q (2 * r) ν_x
        rw [Q.apply_symm_apply] at h1
        have hsymm : Q.symm ν_x = eLast n := by rw [← hQ, Q.symm_apply_apply]
        rwa [hsymm] at h1
      have hdec_2r : tiltExcess s x (2 * r) ν_x ≤ C_ex * (2 * r) ^ (2 * α) :=
        hdec (by positivity) h2r_le4
      have hex_le : tiltExcess s_Q x_Q (2 * r) (eLast n) ≤ e₁_h := by
        rw [hex_Q]
        refine hdec_2r.trans ?_
        have hp : (2 * r) ^ (2 * α) ≤ (4 : ℝ) ^ (2 * α) :=
          Real.rpow_le_rpow (by positivity) h2r_le4 (by positivity)
        exact (mul_le_mul_of_nonneg_left hp hC_ex_nn).trans hC_ex_small
      have hhb := hheight_ball hr_pos hs_Q hx_Q hex_le (Q.symm y) ⟨hy_supp, hy_ball⟩
      rw [hex_Q] at hhb
      have hinner_eq : (Q.symm y - x_Q) (Fin.last n) = ⟪y - x, ν_x⟫ := by
        rw [← inner_eLast_right, ← map_sub, ← hQ, ← Q.inner_map_map, Q.apply_symm_apply]
      have hinner_id : ⟪y - x, ν_x⟫ = ν_x (Fin.last n) * (u y' - u x' - ⟪g, y' - x'⟫) := by
        have hdecomp : y - x = graphSplitCLE n (y' - x', 0) + (u y' - u x') • eLast n := by
          rw [← graphSplitCLE_projInit_last (y - x)]
          have hpi : projInit n (y - x) = y' - x' := by
            rw [map_sub, projInit_graphSplitCLE, projInit_graphSplitCLE]
          have hlast : (y - x) (Fin.last n) = u y' - u x' := by
            change y (Fin.last n) - x (Fin.last n) = u y' - u x'
            rw [graphSplitCLE_last, graphSplitCLE_last]
          rw [hpi, hlast]
          apply (graphSplitCLE n).symm.injective
          simp [graphSplitCLE_symm_apply, map_add, map_smul, projInit_eLast, eLast_apply_last]
        rw [hdecomp, inner_add_left, inner_graphSplitCLE_zero, real_inner_smul_left,
          inner_eLast_left]
        dsimp only [g]
        rw [real_inner_smul_left, real_inner_comm (projInit n ν_x) (y' - x')]
        field_simp [hν_last.ne']
        ring
      rw [hinner_eq, hinner_id, abs_mul, abs_of_pos hν_last] at hhb
      have hrem : |u y' - u x' - ⟪g, y' - x'⟫| ≤
          (ν_x (Fin.last n))⁻¹ *
            (C_h * (C_ex * (2 * r) ^ (2 * α)) ^ ((4 * n + 2 : ℝ)⁻¹) * r) := by
        have hex_nn : 0 ≤ tiltExcess s x (2 * r) ν_x :=
          tiltExcess_nonneg s x (by positivity) hν_unit
        have hrpow_le : tiltExcess s x (2 * r) ν_x ^ ((4 * n + 2 : ℝ)⁻¹) ≤
            (C_ex * (2 * r) ^ (2 * α)) ^ ((4 * n + 2 : ℝ)⁻¹) :=
          Real.rpow_le_rpow hex_nn hdec_2r (by positivity)
        have h1 : ν_x (Fin.last n) * |u y' - u x' - ⟪g, y' - x'⟫| ≤
            C_h * (C_ex * (2 * r) ^ (2 * α)) ^ ((4 * n + 2 : ℝ)⁻¹) * r :=
          hhb.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrpow_le hCh_nn) hr_pos.le)
        rw [← le_inv_mul_iff₀ hν_last] at h1
        exact h1
      rw [Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr hd_pos.le)).trans_eq ?_
      have h2r_eq : 2 * r = 3 * ‖y' - x'‖ := by dsimp only [r]; ring
      rw [h2r_eq, Real.mul_rpow hC_ex_nn (by positivity),
        ← Real.rpow_mul (by positivity),
        show (2 * α) * (4 * n + 2 : ℝ)⁻¹ = β by dsimp only [β]; rw [div_eq_mul_inv],
        Real.mul_rpow (by norm_num) hd_pos.le]
      dsimp only [C_diff, r]
      field_simp [hd_pos.ne']
  have hzero : Tendsto (fun y' ↦ C_diff * ‖y' - x'‖ ^ β) (𝓝 x') (𝓝 0) := by
    have hsub : Tendsto (fun y' ↦ ‖y' - x'‖) (𝓝 x') (𝓝 0) := by
      simpa [sub_self] using (continuous_id.sub (continuous_const (y := x'))).norm.tendsto x'
    have hrpow : Tendsto (fun t : ℝ ↦ t ^ β) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hβ_pos.ne'] using (Real.continuous_rpow_const hβ_pos.le).tendsto 0
    simpa [mul_zero] using (hrpow.comp hsub).const_mul C_diff
  exact squeeze_zero' (Eventually.of_forall fun y' ↦ by positivity) hbd hzero

/-- From a `C^{0,α}` unit normal field close to `eLast n` and pointwise `HasGradientAt`, deduce
`‖∇u‖ ≤ 1/3`, `HolderOnWith K α (gradient u) (ball 0 (1/2))`, and `ContDiffOn ℝ 1 u (ball 0 (1/2))`.
-/
private lemma c1_holder_of_normalField {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_lip : LipschitzWith (1 / 3 : ℝ≥0) u)
    (hu_supp : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      graphSplitCLE n (x', u x') ∈ perimeterSupport (⊤ : Opens _) s)
    (hu_cyl : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      graphSplitCLE n (x', u x') ∈ openCylinder (1 / 2) (1 / 2))
    {ν_field : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {α : ℝ≥0} (hα : 0 < α) {M_hold : ℝ} (hM_nn : 0 ≤ M_hold)
    (hν_unit : ∀ z ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1, ‖ν_field z‖ = 1)
    (hν_close : ∀ z ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1, ‖ν_field z - eLast n‖ ≤ 1 / 4)
    (hν_hold : ∀ x ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1,
      ∀ y ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1,
        ‖ν_field x - ν_field y‖ ≤ M_hold * ‖x - y‖ ^ (α : ℝ))
    (hgrad_at : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      HasGradientAt u (-(ν_field (graphSplitCLE n (x', u x')) (Fin.last n))⁻¹ •
        projInit n (ν_field (graphSplitCLE n (x', u x')))) x') :
    ∃ K : ℝ≥0,
      ContDiffOn ℝ 1 u (ball 0 (1 / 2)) ∧
      (∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ‖gradient u x'‖ ≤ 1 / 3) ∧
      HolderOnWith K α (gradient u) (ball 0 (1 / 2)) := by
  have hgrad_eq : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      gradient u x' = -(ν_field (graphSplitCLE n (x', u x')) (Fin.last n))⁻¹ •
        projInit n (ν_field (graphSplitCLE n (x', u x'))) :=
    fun x' hx' ↦ (hgrad_at x' hx').gradient
  have hlast_ge (z : EuclideanSpace ℝ (Fin (n + 1)))
      (hz : z ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1) :
      (3 / 4 : ℝ) ≤ ν_field z (Fin.last n) := by
    have h1 : |ν_field z (Fin.last n) - 1| ≤ ‖ν_field z - eLast n‖ := by
      simpa [eLast_apply_last] using PiLp.norm_apply_le (ν_field z - eLast n) (Fin.last n)
    linarith [(abs_le.mp (h1.trans (hν_close z hz))).1]
  have hgrad_bd : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ‖gradient u x'‖ ≤ 1 / 3 := by
    intro x' hx'
    let x := graphSplitCLE n (x', u x')
    have hx_mem : x ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1 :=
      ⟨hu_supp x' hx', openCylinder_subset_ball zero_le_one (by norm_num) (hu_cyl x' hx')⟩
    have hν_dist : ‖ν_field x - eLast n‖ ≤ 1 / 4 := hν_close x hx_mem
    have hν_last : (3 / 4 : ℝ) ≤ ν_field x (Fin.last n) := hlast_ge x hx_mem
    have hpi_le : ‖projInit n (ν_field x)‖ ≤ 1 / 4 := by
      have h1 : projInit n (ν_field x) = projInit n (ν_field x - eLast n) := by
        rw [map_sub, projInit_eLast, sub_zero]
      rw [h1]
      exact (norm_projInit_le _).trans hν_dist
    rw [hgrad_eq x' hx', norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.mpr (by linarith only [hν_last]))]
    calc (ν_field x (Fin.last n))⁻¹ * ‖projInit n (ν_field x)‖
        ≤ (3 / 4 : ℝ)⁻¹ * (1 / 4) := by gcongr
      _ = 1 / 3 := by norm_num
  let K_r : ℝ := (28 / 9 : ℝ) * M_hold * (4 / 3 : ℝ) ^ (α : ℝ)
  have hK_r_nn : 0 ≤ K_r := by positivity
  have hgrad_hold : HolderOnWith K_r.toNNReal α (gradient u) (ball 0 (1 / 2)) := by
    intro x' hx' y' hy'
    rw [edist_dist, edist_dist]
    have hdist_le : dist (gradient u x') (gradient u y') ≤ K_r * dist x' y' ^ (α : ℝ) := by
      let x := graphSplitCLE n (x', u x')
      let y := graphSplitCLE n (y', u y')
      have hx_mem : x ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1 :=
        ⟨hu_supp x' hx', openCylinder_subset_ball zero_le_one (by norm_num) (hu_cyl x' hx')⟩
      have hy_mem : y ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1 :=
        ⟨hu_supp y' hy', openCylinder_subset_ball zero_le_one (by norm_num) (hu_cyl y' hy')⟩
      have hax : (3 / 4 : ℝ) ≤ ν_field x (Fin.last n) := hlast_ge x hx_mem
      have hay : (3 / 4 : ℝ) ≤ ν_field y (Fin.last n) := hlast_ge y hy_mem
      have hax_pos : 0 < ν_field x (Fin.last n) := by linarith only [hax]
      have hay_pos : 0 < ν_field y (Fin.last n) := by linarith only [hay]
      have hdiff_eq : gradient u x' - gradient u y' =
          (ν_field x (Fin.last n))⁻¹ • (projInit n (ν_field y - ν_field x)) +
            ((ν_field y (Fin.last n))⁻¹ - (ν_field x (Fin.last n))⁻¹) •
              projInit n (ν_field y) := by
        rw [hgrad_eq x' hx', hgrad_eq y' hy', map_sub]
        module
      have hinv_diff : |(ν_field y (Fin.last n))⁻¹ - (ν_field x (Fin.last n))⁻¹| ≤
          (16 / 9 : ℝ) * ‖ν_field x - ν_field y‖ := by
        have h1 : (ν_field y (Fin.last n))⁻¹ - (ν_field x (Fin.last n))⁻¹ =
            (ν_field x (Fin.last n) - ν_field y (Fin.last n)) /
              (ν_field x (Fin.last n) * ν_field y (Fin.last n)) := by
          field_simp [hax_pos.ne', hay_pos.ne']
        rw [h1, abs_div, abs_of_pos (mul_pos hax_pos hay_pos)]
        have hnum : |ν_field x (Fin.last n) - ν_field y (Fin.last n)| ≤
            ‖ν_field x - ν_field y‖ := by
          simpa using PiLp.norm_apply_le (ν_field x - ν_field y) (Fin.last n)
        have hden : (9 / 16 : ℝ) ≤ ν_field x (Fin.last n) * ν_field y (Fin.last n) := by
          nlinarith only [hax, hay]
        calc |ν_field x (Fin.last n) - ν_field y (Fin.last n)| /
              (ν_field x (Fin.last n) * ν_field y (Fin.last n))
            ≤ ‖ν_field x - ν_field y‖ / (9 / 16 : ℝ) := by gcongr
          _ = (16 / 9 : ℝ) * ‖ν_field x - ν_field y‖ := by ring
      have hstep1 : ‖gradient u x' - gradient u y'‖ ≤ (28 / 9 : ℝ) * ‖ν_field x - ν_field y‖ := by
        rw [hdiff_eq]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hax_pos)]
        have h1 : (ν_field x (Fin.last n))⁻¹ ≤ 4 / 3 := by
          rw [inv_le_comm₀ hax_pos (by norm_num)]; linarith only [hax]
        have h2 : ‖projInit n (ν_field y - ν_field x)‖ ≤ ‖ν_field x - ν_field y‖ := by
          rw [← norm_sub_rev]; exact norm_projInit_le _
        have h3 : ‖projInit n (ν_field y)‖ ≤ 1 :=
          (norm_projInit_le _).trans (hν_unit y hy_mem).le
        have ht1 : (ν_field x (Fin.last n))⁻¹ * ‖projInit n (ν_field y - ν_field x)‖ ≤
            (4 / 3 : ℝ) * ‖ν_field x - ν_field y‖ :=
          mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
        have ht2 : |(ν_field y (Fin.last n))⁻¹ - (ν_field x (Fin.last n))⁻¹| *
            ‖projInit n (ν_field y)‖ ≤ (16 / 9 : ℝ) * ‖ν_field x - ν_field y‖ :=
          (mul_le_of_le_one_right (abs_nonneg _) h3).trans hinv_diff
        linarith only [ht1, ht2]
      have hxy_le : ‖x - y‖ ≤ (4 / 3 : ℝ) * ‖x' - y'‖ := by
        have hsq := norm_sq_eq_projInit_add_last (x - y)
        have hpi : projInit n (x - y) = x' - y' := by
          rw [map_sub, projInit_graphSplitCLE, projInit_graphSplitCLE]
        have hlast : (x - y) (Fin.last n) = u x' - u y' := by
          change x (Fin.last n) - y (Fin.last n) = u x' - u y'
          rw [graphSplitCLE_last, graphSplitCLE_last]
        rw [hpi, hlast] at hsq
        have hlip : |u x' - u y'| ≤ (1 / 3 : ℝ) * ‖x' - y'‖ := by
          simpa [Real.dist_eq, dist_eq_norm] using hu_lip.dist_le_mul x' y'
        have hsq_u : (u x' - u y') ^ 2 ≤ ((1 / 3 : ℝ) * ‖x' - y'‖) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
        nlinarith [norm_nonneg (x - y), norm_nonneg (x' - y')]
      rw [dist_eq_norm, dist_eq_norm]
      calc ‖gradient u x' - gradient u y'‖
          ≤ (28 / 9 : ℝ) * ‖ν_field x - ν_field y‖ := hstep1
        _ ≤ (28 / 9 : ℝ) * (M_hold * ‖x - y‖ ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left (hν_hold x hx_mem y hy_mem) (by norm_num)
        _ ≤ (28 / 9 : ℝ) * (M_hold * ((4 / 3 : ℝ) * ‖x' - y'‖) ^ (α : ℝ)) := by gcongr
        _ = K_r * ‖x' - y'‖ ^ (α : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
            dsimp only [K_r]; ring
    calc ENNReal.ofReal (dist (gradient u x') (gradient u y'))
        ≤ ENNReal.ofReal (K_r * dist x' y' ^ (α : ℝ)) := ENNReal.ofReal_le_ofReal hdist_le
      _ = (K_r.toNNReal : ℝ≥0∞) * ENNReal.ofReal (dist x' y') ^ (α : ℝ) := by
          rw [ENNReal.ofReal_mul hK_r_nn, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
            ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hK_r_nn]
  have hu_cd1 : ContDiffOn ℝ 1 u (ball 0 (1 / 2)) := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_fderivWithin isOpen_ball.uniqueDiffOn]
    refine ⟨fun x' hx' ↦ (hgrad_at x' hx').differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    rw [contDiffOn_zero]
    have hcont_g : ContinuousOn (fun x' ↦ (innerSL ℝ (gradient u x') :
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) (ball 0 (1 / 2)) :=
      (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] _).continuous.comp_continuousOn
        (hgrad_hold.continuousOn hα)
    refine hcont_g.congr fun x' hx' ↦ ?_
    rw [fderivWithin_of_isOpen isOpen_ball hx']
    have hfd : HasFDerivAt u (innerSL ℝ (gradient u x')) x' := by
      convert (hgrad_at x' hx').hasFDerivAt using 1
      ext v
      simp [innerSL_apply_apply, hgrad_eq x' hx']
    exact hfd.fderiv
  exact ⟨K_r.toNNReal, hu_cd1, hgrad_bd, hgrad_hold⟩

/-- Weak minimal surface equation on `ball 0 (1/2)` deduced from stationarity of the perimeter
minimizer `s` whose boundary in `openCylinder (1/2) (1/2)` is the exact graph of `u`. -/
private lemma weak_minimal_graph_of_graph {n : ℕ} (hn : 1 ≤ n)
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    {h₀ : ℝ} (hh₀_nn : 0 ≤ h₀) (hh₀_le48 : h₀ ≤ 1 / 48)
    (hheight_cyl : ∀ z ∈ perimeterSupport (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2),
      |z (Fin.last n)| ≤ h₀)
    (hempty : volume (s ∩ openSlab (n := n) (1 / 2) h₀ (1 / 2)) = 0)
    (hfull : volume (openSlab (n := n) (1 / 2) (-(1 / 2)) (-h₀) \ s) = 0)
    (hslope_supp : ∀ x ∈ perimeterSupport (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2),
      ∀ y ∈ perimeterSupport (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2),
        |y (Fin.last n) - x (Fin.last n)| ≤ (1 / 3 : ℝ) * ‖projInit n y - projInit n x‖)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_lip : LipschitzWith (1 / 3 : ℝ≥0) u)
    (hu_bd : ∀ x', |u x'| ≤ h₀)
    (hu_supp : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      graphSplitCLE n (x', u x') ∈ perimeterSupport (⊤ : Opens _) s)
    (hu_cyl : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      graphSplitCLE n (x', u x') ∈ openCylinder (1 / 2) (1 / 2))
    (hgraph_eq : perimeterSupport (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2) =
      (fun x' ↦ graphSplitCLE n (x', u x')) '' ball 0 (1 / 2))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cd : ContDiff ℝ 1 φ)
    (hφ_hc : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ ball 0 (1 / 2)) :
    ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      ⟪(Real.sqrt (1 + ‖gradient u x'‖ ^ 2))⁻¹ • gradient u x', gradient φ x'⟫ = 0 := by
  have hstat := integral_inner_gradient_outerNormal_eq_zero hn hs
    (fun z hz ↦ (hheight_cyl z ⟨reducedBoundary_subset_perimeterSupport hz.1, hz.2⟩).trans
      (hh₀_le48.trans (by norm_num))) hφ_cd hφ_hc hφ_supp
  let G_map : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun x' ↦ graphSplitCLE n (x', u x')
  let A : Set (EuclideanSpace ℝ (Fin n)) :=
    ball 0 (1 / 2) ∩ G_map ⁻¹' reducedBoundary volume (⊤ : Opens _) s
  have hA_meas : MeasurableSet A :=
    measurableSet_ball.inter (measurableSet_reducedBoundary_measurability.preimage
      ((graphSplitCLE n).continuous.comp (continuous_id.prodMk hu_lip.continuous)).measurable)
  have hA_sub : A ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) := inter_subset_left
  have hG_img : reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2) =
      G_map '' A := by
    ext z
    constructor
    · rintro ⟨hz_rb, hz_cyl⟩
      have hz_supp : z ∈ perimeterSupport (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2) :=
        ⟨reducedBoundary_subset_perimeterSupport hz_rb, hz_cyl⟩
      rw [hgraph_eq] at hz_supp
      rcases hz_supp with ⟨x', hx', rfl⟩
      exact ⟨x', ⟨hx', hz_rb⟩, rfl⟩
    · rintro ⟨x', ⟨hx', hx'_rb⟩, rfl⟩
      exact ⟨hx'_rb, hu_cyl x' hx'⟩
  have hmiss_zero : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) \ A) = 0 := by
    have hproj := volume_subset_le_projected_perimeter hs.1 hh₀_nn (by linarith)
      (fun z hz ↦ hheight_cyl z ⟨reducedBoundary_subset_perimeterSupport hz.1, hz.2⟩)
      hempty hfull (measurableSet_ball.diff hA_meas) sdiff_subset
    have hempty_int :
        (reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2)) ∩
          projInit n ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) \ A) = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_preimage, Set.mem_sdiff, mem_empty_iff_false, iff_false,
        not_and]
      intro hz _ hnotA
      have hz' : z ∈ reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2) := hz
      rw [hG_img] at hz'
      rcases hz' with ⟨x', hx'A, rfl⟩
      exact hnotA (by simpa [G_map] using hx'A)
    rw [hempty_int, measure_empty] at hproj
    exact le_antisymm hproj bot_le
  have hA_ae : (A : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] ball 0 (1 / 2) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (sdiff_eq_empty.mpr hA_sub).subset measure_empty, hmiss_zero⟩
  rw [hG_img, integral_graphSplitCLE_image hu_lip hA_meas] at hstat
  have hslope_A : ∀ y' ∈ A,
      ∀ w ∈ perimeterSupport (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2),
        |w (Fin.last n) - u y'| ≤ (1 / 3 : ℝ) * ‖projInit n w - y'‖ := by
    intro y' hy' w hw
    have h1 := hslope_supp (G_map y') ⟨hu_supp y' hy'.1, hu_cyl y' hy'.1⟩ w hw
    simpa only [G_map, graphSplitCLE_last, projInit_graphSplitCLE] using h1
  have hae_n := ae_outerNormal_eq_graphNormal_of_slope hn hh₀_le48 hempty hfull
    hu_lip hu_bd hA_meas hA_sub (fun y' hy' ↦ ⟨hy'.2, hu_cyl y' hy'.1⟩) hslope_A
  have hcongr : ∫ x' in A,
      Real.sqrt (1 + ‖fderiv ℝ u x'‖ ^ 2) *
        (⟪gradient φ (projInit n (G_map x')),
          projInit n (outerNormal volume (⊤ : Opens _) s (G_map x'))⟫ *
        outerNormal volume (⊤ : Opens _) s (G_map x') (Fin.last n)) =
      ∫ x' in A, -(⟪(Real.sqrt (1 + ‖gradient u x'‖ ^ 2))⁻¹ • gradient u x',
        gradient φ x'⟫) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_n] with x' hx'
    rcases hx' with ⟨hlast, hproj⟩
    have hnf : ‖fderiv ℝ u x'‖ = ‖gradient u x'‖ := by simp [gradient]
    have hd_pos : 0 < Real.sqrt (1 + ‖gradient u x'‖ ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    simp only [G_map, projInit_graphSplitCLE]
    rw [hnf, hlast, hproj, inner_neg_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_comm (gradient φ x') (gradient u x')]
    field_simp [hd_pos.ne']
  rw [hcongr, integral_neg, neg_eq_zero] at hstat
  rwa [← setIntegral_congr_set hA_ae]

end GraphHelpers

section C1AlphaGraph

/-- **De Giorgi `C^{1,α}` regularity theorem under small tilt-excess**: for `n ≥ 1`, there exist
universal constants `α ∈ (0, 1/12]` and `ε₂ > 0` such that if `s ⊆ ℝ^{n+1}` is a global
perimeter minimizer with `0 ∈ perimeterSupport ⊤ s` and `tiltExcess s 0 8 (eLast n) ≤ ε₂`, then
there exist `K : ℝ≥0` and `u : ℝⁿ → ℝ` such that:
1. `u 0 = 0`, `LipschitzWith (1 / 3) u`, `∀ x', |u x'| ≤ 1 / 48`,
2. `ContDiffOn ℝ 1 u (ball 0 (1 / 2))`, `∀ x' ∈ ball 0 (1 / 2), ‖gradient u x'‖ ≤ 1 / 3`,
3. `HolderOnWith K α (gradient u) (ball 0 (1 / 2))`,
4. `perimeterSupport ⊤ s ∩ openCylinder (1 / 2) (1 / 2)` is the graph of `u` over `ball 0 (1 / 2)`,
5. `volume ((s ∆ graphSubgraph u) ∩ openCylinder (1 / 2) (1 / 2)) = 0`,
6. `u` solves the weak minimal surface equation on `ball 0 (1 / 2)`. -/
theorem exists_c1_holder_minimal_graph_of_tiltExcess {n : ℕ} (hn : 1 ≤ n) :
    ∃ α : ℝ≥0, 0 < α ∧ (α : ℝ) ≤ 1 / 12 ∧ ∃ ε₂ > (0 : ℝ),
      ∀ {s : Set (EuclideanSpace ℝ (Fin (n + 1)))},
        IsPerimeterMinimizerOn (⊤ : Opens _) s →
        (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ perimeterSupport (⊤ : Opens _) s →
        tiltExcess s 0 8 (eLast n) ≤ ε₂ →
        ∃ (K : ℝ≥0) (u : EuclideanSpace ℝ (Fin n) → ℝ),
          u 0 = 0 ∧
          LipschitzWith (1 / 3 : ℝ≥0) u ∧
          (∀ x', |u x'| ≤ 1 / 48) ∧
          ContDiffOn ℝ 1 u (ball 0 (1 / 2)) ∧
          (∀ x' ∈ ball 0 (1 / 2), ‖gradient u x'‖ ≤ 1 / 3) ∧
          HolderOnWith K α (gradient u) (ball 0 (1 / 2)) ∧
          perimeterSupport (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2) =
            (fun x' ↦ graphSplitCLE n (x', u x')) '' ball 0 (1 / 2) ∧
          volume ((s ∆ graphSubgraph u) ∩ openCylinder (1 / 2) (1 / 2)) = 0 ∧
          (∀ {φ : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ 1 φ → HasCompactSupport φ →
            tsupport φ ⊆ ball 0 (1 / 2) →
            ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
              ⟪(Real.sqrt (1 + ‖gradient u x'‖ ^ 2))⁻¹ • gradient u x', gradient φ x'⟫ = 0) := by
  obtain ⟨α_r, hα_pos, hα_le, C_rot', hC_rot', C_dec, hC_dec, C_hold, hC_hold,
    C_unif, hC_unif, ε₁, hε₁, hfield⟩ := exists_holder_normalField_of_tiltExcess hn
  obtain ⟨e₁_h, he₁_h, C_h, hC_h, hheight_ball⟩ := exists_heightBound_of_tiltExcess_ball hn
  let α : ℝ≥0 := ⟨α_r, hα_pos.le⟩
  have hα_nn_pos : 0 < α := by exact_mod_cast hα_pos
  let e_small1 : ℝ := min ε₁ (min (e₁_h / C_unif) (e₁_h / (C_dec * (2 : ℝ) ^ n)))
  let e_small2 : ℝ := min ((1 / (48 * C_h)) ^ (4 * n + 2) / C_unif)
    ((1 / (4 * C_rot')) ^ 2 / (2 : ℝ) ^ n)
  let ε₂ : ℝ := min e_small1 e_small2
  have hε₂_pos : 0 < ε₂ := by
    have h1 : 0 < e_small1 := lt_min hε₁ (lt_min (by positivity) (by positivity))
    have h2 : 0 < e_small2 := lt_min (by positivity) (by positivity)
    exact lt_min h1 h2
  refine ⟨α, hα_nn_pos, hα_le, ε₂, hε₂_pos, ?_⟩
  intro s hs h0_supp hE₈_le
  let E₈ : ℝ := tiltExcess s 0 8 (eLast n)
  have hE₈_nn : 0 ≤ E₈ := tiltExcess_nonneg s 0 (by norm_num) (norm_eLast n)
  have hE₈_le1 : E₈ ≤ ε₁ := hE₈_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hCunif_le_e1 : C_unif * E₈ ≤ e₁_h := by
    have h1 : E₈ ≤ e₁_h / C_unif :=
      hE₈_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    exact (le_div_iff₀' hC_unif).mp h1
  have hCdec_le_e1 : C_dec * ((2 : ℝ) ^ n * E₈) ≤ e₁_h := by
    have h1 : E₈ ≤ e₁_h / (C_dec * (2 : ℝ) ^ n) :=
      hE₈_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 := (le_div_iff₀' (by positivity : 0 < C_dec * (2 : ℝ) ^ n)).mp h1
    linarith
  have hh_unif_le : C_h * (C_unif * E₈) ^ ((4 * n + 2 : ℝ)⁻¹) ≤ 1 / 48 := by
    have h1 : C_unif * E₈ ≤ (1 / (48 * C_h)) ^ (4 * n + 2) := by
      have h0 : E₈ ≤ (1 / (48 * C_h)) ^ (4 * n + 2) / C_unif :=
        hE₈_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      exact (le_div_iff₀' hC_unif).mp h0
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (4 * n + 2 : ℝ)⁻¹)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    have hmul : ((4 * n + 2 : ℕ) : ℝ) * (4 * n + 2 : ℝ)⁻¹ = 1 := by
      push_cast; exact mul_inv_cancel₀ (by positivity)
    rw [hmul, Real.rpow_one] at h2
    calc C_h * (C_unif * E₈) ^ ((4 * n + 2 : ℝ)⁻¹)
        ≤ C_h * (1 / (48 * C_h)) := mul_le_mul_of_nonneg_left h2 hC_h.le
      _ = 1 / 48 := by field_simp [hC_h.ne']
  have hrot_le : C_rot' * Real.sqrt ((2 : ℝ) ^ n * E₈) ≤ 1 / 4 := by
    have h1 : (2 : ℝ) ^ n * E₈ ≤ (1 / (4 * C_rot')) ^ 2 := by
      have h0 : E₈ ≤ (1 / (4 * C_rot')) ^ 2 / (2 : ℝ) ^ n :=
        hE₈_le.trans ((min_le_right _ _).trans (min_le_right _ _))
      exact (le_div_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp h0
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by positivity)] at h2
    calc C_rot' * Real.sqrt ((2 : ℝ) ^ n * E₈)
        ≤ C_rot' * (1 / (4 * C_rot')) := mul_le_mul_of_nonneg_left h2 hC_rot'.le
      _ = 1 / 4 := by field_simp [hC_rot'.ne']
  obtain ⟨ν_field, hν_props, hν_hold⟩ := hfield hs hE₈_le1
  -- Height bound and slab separation at `x₀ = 0, r = 1`.
  have h0_ex2 : tiltExcess s 0 (2 * 1) (eLast n) ≤ C_unif * E₈ :=
    (hν_props 0 ⟨h0_supp, mem_ball_self one_pos⟩).2.2.2 (by norm_num) (by norm_num)
  obtain ⟨⟨hh₀_nn, _⟩, hheight0, hslab0⟩ :=
    hheight_ball one_pos hs h0_supp (h0_ex2.trans hCunif_le_e1)
  let h₀ : ℝ := C_h * tiltExcess s 0 (2 * 1) (eLast n) ^ ((4 * n + 2 : ℝ)⁻¹)
  have hh₀_nn' : 0 ≤ h₀ := hh₀_nn
  have hh₀_le48 : h₀ ≤ 1 / 48 := by
    have hex_nn : 0 ≤ tiltExcess s 0 (2 * 1) (eLast n) :=
      tiltExcess_nonneg s 0 (by norm_num) (norm_eLast n)
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hex_nn h0_ex2 (by positivity))
      hC_h.le).trans hh_unif_le
  have hheight_cyl : ∀ z ∈ perimeterSupport (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2),
      |z (Fin.last n)| ≤ h₀ := fun z ⟨hzs, hzc⟩ ↦ by
    have hzb : z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
      openCylinder_subset_ball zero_le_one (by norm_num) hzc
    have h1 := hheight0 z ⟨hzs, hzb⟩
    rw [sub_zero, mul_one] at h1
    exact h1
  have hslab_12 : volume (s ∩ openSlab (n := n) (1 / 2) h₀ (1 / 2)) = 0 ∧
      volume (openSlab (n := n) (1 / 2) (-(1 / 2)) (-h₀) \ s) = 0 := by
    have h1 := hslab0 (ρ := 1 / 2) (H := 1 / 2) (by norm_num)
      (by change h₀ < 1 / 2; linarith only [hh₀_le48]) (by norm_num)
    have hpre0 (T : Set (EuclideanSpace ℝ (Fin (n + 1)))) : (· - 0) ⁻¹' T = T := by
      ext z; simp
    change volume (s ∩ (· - 0) ⁻¹' openSlab ((1 / 2) * 1) (h₀ * 1) ((1 / 2) * 1)) = 0 ∧
      volume ((· - 0) ⁻¹' openSlab ((1 / 2) * 1) (-((1 / 2) * 1)) (-(h₀ * 1)) \ s) = 0 at h1
    rw [mul_one, mul_one, hpre0, hpre0] at h1
    exact h1
  -- Uniform `(1/3)` slope bound between any two points of `perimeterSupport ⊤ s ∩ C_{1/2,1/2}`.
  have hslope_supp : ∀ x ∈ perimeterSupport (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2),
      ∀ y ∈ perimeterSupport (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2),
        |y (Fin.last n) - x (Fin.last n)| ≤ (1 / 3 : ℝ) * ‖projInit n y - projInit n x‖ := by
    intro x hx y hy
    by_cases hxy : y = x
    · subst hxy; simp
    · have hxb : x ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
        openCylinder_subset_ball zero_le_one (by norm_num) hx.2
      have hx_h : |x (Fin.last n)| ≤ 1 / 48 := (hheight_cyl x hx).trans hh₀_le48
      have hy_h : |y (Fin.last n)| ≤ 1 / 48 := (hheight_cyl y hy).trans hh₀_le48
      have hpi_lt : ‖projInit n (y - x)‖ < 1 := by
        rw [map_sub]
        have h1 : ‖projInit n y‖ < 1 / 2 := (mem_openCylinder_iff_coords.mp hy.2).1
        have h2 : ‖projInit n x‖ < 1 / 2 := (mem_openCylinder_iff_coords.mp hx.2).1
        exact (norm_sub_le _ _).trans_lt (by linarith only [h1, h2])
      have hlast_le : |(y - x) (Fin.last n)| ≤ 1 / 24 := by
        change |y (Fin.last n) - x (Fin.last n)| ≤ 1 / 24
        linarith only [abs_sub (y (Fin.last n)) (x (Fin.last n)), hx_h, hy_h]
      have hdist_lt : ‖y - x‖ < 5 / 4 := by
        have hsq := norm_sq_eq_projInit_add_last (y - x)
        have h1 : ‖projInit n (y - x)‖ ^ 2 < 1 ^ 2 :=
          sq_lt_sq' (by linarith [norm_nonneg (projInit n (y - x))]) hpi_lt
        have h2 : ((y - x) (Fin.last n)) ^ 2 ≤ (1 / 24 : ℝ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlast_le 2
        nlinarith [norm_nonneg (y - x)]
      let r : ℝ := (3 / 2 : ℝ) * ‖y - x‖
      have hr_pos : 0 < r := mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
      have h2r_le4 : 2 * r ≤ 4 := by dsimp only [r]; linarith only [hdist_lt]
      have hex_xr : tiltExcess s x (2 * r) (eLast n) ≤ C_unif * E₈ :=
        (hν_props x ⟨hx.1, hxb⟩).2.2.2 (by positivity) h2r_le4
      have hy_ball : y ∈ ball x r := by
        rw [mem_ball, dist_eq_norm]
        have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        dsimp only [r]; linarith only [hpos]
      have hhb := (hheight_ball hr_pos hs hx.1 (hex_xr.trans hCunif_le_e1)).2.1 y ⟨hy.1, hy_ball⟩
      have hex_nn : 0 ≤ tiltExcess s x (2 * r) (eLast n) :=
        tiltExcess_nonneg s x (by positivity) (norm_eLast n)
      have hh_xr_le : C_h * tiltExcess s x (2 * r) (eLast n) ^ ((4 * n + 2 : ℝ)⁻¹) ≤ 1 / 48 :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hex_nn hex_xr (by positivity))
          hC_h.le).trans hh_unif_le
      have hstep : |(y - x) (Fin.last n)| ≤ (1 / 32 : ℝ) * ‖y - x‖ := by
        calc |(y - x) (Fin.last n)|
            ≤ (1 / 48 : ℝ) * r := hhb.trans (mul_le_mul_of_nonneg_right hh_xr_le hr_pos.le)
          _ = (1 / 32 : ℝ) * ‖y - x‖ := by dsimp only [r]; ring
      have hnorm_le : ‖y - x‖ ≤ ‖projInit n (y - x)‖ + |(y - x) (Fin.last n)| := by
        have hsq := norm_sq_eq_projInit_add_last (y - x)
        have : ((y - x) (Fin.last n)) ^ 2 = |(y - x) (Fin.last n)| ^ 2 := (sq_abs _).symm
        nlinarith [norm_nonneg (y - x), norm_nonneg (projInit n (y - x)),
          abs_nonneg ((y - x) (Fin.last n))]
      have hlast_eq : (y - x) (Fin.last n) = y (Fin.last n) - x (Fin.last n) := rfl
      rw [hlast_eq] at hstep hnorm_le
      rw [map_sub] at hnorm_le
      linarith only [hstep, hnorm_le, norm_nonneg (projInit n y - projInit n x)]
  -- Define `u₀` on `ball 0 (1/2)` and extend via Kirszbraun + clamp to a global `u`.
  have hex_vert : ∀ x' : EuclideanSpace ℝ (Fin n),
      ∃ t : ℝ, x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) →
        |t| ≤ h₀ ∧ graphSplitCLE n (x', t) ∈ perimeterSupport (⊤ : Opens _) s := by
    intro x'
    by_cases hx' : x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)
    · obtain ⟨t, ht, hmem⟩ := exists_mem_perimeterSupport_above hh₀_nn'
        (by linarith only [hh₀_le48]) hslab_12.1 hslab_12.2 hx'
      have hcyl : graphSplitCLE n (x', t) ∈ openCylinder (1 / 2) (1 / 2) :=
        graphSplitCLE_mem_openCylinder_iff.mpr ⟨hx', by linarith [ht.1], by linarith [ht.2]⟩
      have hht : |t| ≤ h₀ := by
        simpa only [graphSplitCLE_last] using hheight_cyl _ ⟨hmem, hcyl⟩
      exact ⟨t, fun _ ↦ ⟨hht, hmem⟩⟩
    · exact ⟨0, fun h ↦ absurd h hx'⟩
  let u₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x' ↦ Classical.choose (hex_vert x')
  have hu₀_spec : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      |u₀ x'| ≤ h₀ ∧ graphSplitCLE n (x', u₀ x') ∈ perimeterSupport (⊤ : Opens _) s :=
    fun x' hx' ↦ Classical.choose_spec (hex_vert x') hx'
  have hu₀_lip : LipschitzOnWith (1 / 3 : ℝ≥0) u₀ (ball 0 (1 / 2)) := by
    intro x' hx' y' hy'
    rw [edist_dist, edist_dist]
    have h1 := hslope_supp (graphSplitCLE n (x', u₀ x'))
      ⟨(hu₀_spec x' hx').2, graphSplitCLE_mem_openCylinder_iff.mpr
        ⟨hx', by linarith [(abs_le.mp (hu₀_spec x' hx').1).1, hh₀_le48],
          by linarith [(abs_le.mp (hu₀_spec x' hx').1).2, hh₀_le48]⟩⟩
      (graphSplitCLE n (y', u₀ y'))
      ⟨(hu₀_spec y' hy').2, graphSplitCLE_mem_openCylinder_iff.mpr
        ⟨hy', by linarith [(abs_le.mp (hu₀_spec y' hy').1).1, hh₀_le48],
          by linarith [(abs_le.mp (hu₀_spec y' hy').1).2, hh₀_le48]⟩⟩
    rw [graphSplitCLE_last, graphSplitCLE_last,
      projInit_graphSplitCLE, projInit_graphSplitCLE] at h1
    rw [Real.dist_eq, abs_sub_comm, dist_eq_norm, norm_sub_rev]
    calc ENNReal.ofReal |u₀ y' - u₀ x'|
        ≤ ENNReal.ofReal ((1 / 3 : ℝ) * ‖y' - x'‖) := ENNReal.ofReal_le_ofReal h1
      _ = ((1 / 3 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ‖y' - x'‖ := by
          rw [ENNReal.ofReal_mul (by norm_num)]
          congr 1
          rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl
  obtain ⟨u_ext, hu_ext_lip, hu_ext_eq⟩ := hu₀_lip.extend_real
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x' ↦ max (-h₀) (min h₀ (u_ext x'))
  have hu_lip : LipschitzWith (1 / 3 : ℝ≥0) u := fun x' y' ↦ by
    have h1 := (clamp_lipschitz h₀) (u_ext x') (u_ext y')
    have h2 := hu_ext_lip x' y'
    rw [ENNReal.coe_one, one_mul] at h1
    exact h1.trans h2
  have hu_bd_h₀ : ∀ x', |u x'| ≤ h₀ := fun x' ↦ by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith only [hh₀_nn']) (min_le_left _ _)⟩
  have hu_bd48 : ∀ x', |u x'| ≤ 1 / 48 := fun x' ↦ (hu_bd_h₀ x').trans hh₀_le48
  have hu_eq_u₀ : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), u x' = u₀ x' := by
    intro x' hx'
    have heq : u_ext x' = u₀ x' := (hu_ext_eq hx').symm
    have hbd := abs_le.mp (hu₀_spec x' hx').1
    dsimp only [u]
    rw [heq, min_eq_right hbd.2, max_eq_right hbd.1]
  have hu_supp : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      graphSplitCLE n (x', u x') ∈ perimeterSupport (⊤ : Opens _) s := fun x' hx' ↦ by
    rw [hu_eq_u₀ x' hx']; exact (hu₀_spec x' hx').2
  have hu_cyl : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      graphSplitCLE n (x', u x') ∈ openCylinder (1 / 2) (1 / 2) := fun x' hx' ↦
    graphSplitCLE_mem_openCylinder_iff.mpr
      ⟨hx', by linarith [(abs_le.mp (hu_bd48 x')).1], by linarith [(abs_le.mp (hu_bd48 x')).2]⟩
  have hgraph_eq : perimeterSupport (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2) =
      (fun x' ↦ graphSplitCLE n (x', u x')) '' ball 0 (1 / 2) := by
    ext z
    constructor
    · rintro ⟨hzs, hzc⟩
      have hx' : projInit n z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) :=
        mem_ball_zero_iff.mpr (mem_openCylinder_iff_coords.mp hzc).1
      refine ⟨projInit n z, hx', ?_⟩
      have h1 := hslope_supp (graphSplitCLE n (projInit n z, u (projInit n z)))
        ⟨hu_supp _ hx', hu_cyl _ hx'⟩ z ⟨hzs, hzc⟩
      rw [projInit_graphSplitCLE, graphSplitCLE_last, sub_self, norm_zero, mul_zero] at h1
      have hlast : z (Fin.last n) = u (projInit n z) :=
        sub_eq_zero.mp (abs_nonpos_iff.mp h1)
      dsimp only
      rw [← hlast, graphSplitCLE_projInit_last]
    · rintro ⟨x', hx', rfl⟩
      exact ⟨hu_supp x' hx', hu_cyl x' hx'⟩
  have hu0 : u 0 = 0 := by
    have h0_cyl : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ openCylinder (1 / 2) (1 / 2) :=
      mem_openCylinder_iff_coords.mpr ⟨by simp, by norm_num, by norm_num⟩
    have h1 := hslope_supp (graphSplitCLE n (0, u 0))
      ⟨hu_supp 0 (mem_ball_self (by norm_num)), hu_cyl 0 (mem_ball_self (by norm_num))⟩
      0 ⟨h0_supp, h0_cyl⟩
    rw [projInit_graphSplitCLE, graphSplitCLE_last, map_zero, sub_self, norm_zero, mul_zero] at h1
    change |(0 : ℝ) - u 0| ≤ 0 at h1
    linarith [abs_nonpos_iff.mp h1]
  have hsymm_zero : volume ((s ∆ graphSubgraph u) ∩ openCylinder (1 / 2) (1 / 2)) = 0 := by
    refine volume_symmDiff_graphSubgraph_eq_zero hh₀_nn' (by linarith only [hh₀_le48])
      hslab_12.1 hslab_12.2 hu_lip.continuous hu_bd_h₀ fun z hz ↦ ?_
    rw [hgraph_eq] at hz
    rcases hz with ⟨x', _, rfl⟩
    simp
  have hgrad_at : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      HasGradientAt u (-(ν_field (graphSplitCLE n (x', u x')) (Fin.last n))⁻¹ •
        projInit n (ν_field (graphSplitCLE n (x', u x')))) x' := by
    intro x' hx'
    let x := graphSplitCLE n (x', u x')
    have hx_mem : x ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1 :=
      ⟨hu_supp x' hx', openCylinder_subset_ball zero_le_one (by norm_num) (hu_cyl x' hx')⟩
    obtain ⟨hνu, hνd, hνdec, _⟩ := hν_props x hx_mem
    have hν_last_ge : (3 / 4 : ℝ) ≤ ν_field x (Fin.last n) := by
      have hcoord : |ν_field x (Fin.last n) - 1| ≤ 1 / 4 := by
        have h1 : |ν_field x (Fin.last n) - (eLast n) (Fin.last n)| ≤ ‖ν_field x - eLast n‖ := by
          simpa using PiLp.norm_apply_le (ν_field x - eLast n) (Fin.last n)
        rw [eLast_apply_last] at h1
        exact h1.trans (hνd.trans hrot_le)
      linarith [(abs_le.mp hcoord).1]
    let C_ex : ℝ := C_dec * ((2 : ℝ) ^ n * E₈) / (4 : ℝ) ^ (2 * α_r)
    have hC_ex_nn : 0 ≤ C_ex := by positivity
    have hC_ex_sm : C_ex * (4 : ℝ) ^ (2 * α_r) ≤ e₁_h := by
      dsimp only [C_ex]
      rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by norm_num) _).ne']
      exact hCdec_le_e1
    refine hasGradientAt_graph_of_decay hs hu_lip hx' hu_supp hα_pos hC_ex_nn hνu
      (by linarith only [hν_last_ge]) (fun {r} hr hr4 ↦ ?_) hC_h.le
      (fun hr' hs' hx₀' hex' ↦ (hheight_ball hr' hs' hx₀' hex').2.1) hC_ex_sm
    refine (hνdec hr hr4).trans_eq ?_
    rw [Real.div_rpow hr.le (by norm_num)]
    dsimp only [C_ex]; ring
  obtain ⟨K, hu_cd1, hgrad_bd, hgrad_hold⟩ := c1_holder_of_normalField hu_lip hu_supp hu_cyl
    hα_nn_pos (mul_nonneg hC_hold.le (Real.sqrt_nonneg _))
    (fun z hz ↦ (hν_props z hz).1)
    (fun z hz ↦ (hν_props z hz).2.1.trans hrot_le)
    hν_hold hgrad_at
  refine ⟨K, u, hu0, hu_lip, hu_bd48, hu_cd1, hgrad_bd, hgrad_hold, hgraph_eq, hsymm_zero, ?_⟩
  intro φ hφ_cd hφ_hc hφ_supp
  exact weak_minimal_graph_of_graph hn hs hh₀_nn' hh₀_le48 hheight_cyl hslab_12.1 hslab_12.2
    hslope_supp hu_lip hu_bd_h₀ hu_supp hu_cyl hgraph_eq hφ_cd hφ_hc hφ_supp

/-- **Local `C^{1,α}` minimal graph at any half-space tangent cone point**: if `s ⊆ ℝ^{n+1}`
(`n ≥ 1`) is a global perimeter minimizer, `x₀ ∈ perimeterSupport ⊤ s`, and the rescalings of `s`
at `x₀` along some sequence `r_k → 0+` converge in `L¹_loc` to `{z | ⟪z, ν₀⟫ < 0}` (with
`‖ν₀‖ = 1`), then there exist a scale `r > 0`, a linear isometry `Q` with `Q (eLast n) = ν₀`,
an exponent `α ∈ (0, 1/12]`, `K : ℝ≥0`, and a `C^{1,α}` weak minimal graph `u : ℝⁿ → ℝ` with
`u 0 = 0` and `gradient u 0 = 0` describing `s' := Q ⁻¹' ((r • ·) ⁻¹' ((· + x₀) ⁻¹' s))` in
`openCylinder (1 / 2) (1 / 2)`. -/
theorem exists_c1_holder_minimal_graph_of_halfSpace_tangentCone {n : ℕ} (hn : 1 ≤ n)
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hx₀ : x₀ ∈ perimeterSupport (⊤ : Opens _) s) (hν₀ : ‖ν₀‖ = 1)
    {rseq : ℕ → ℝ} (hr_pos : ∀ k, 0 < rseq k) (hr_lim : Tendsto rseq atTop (𝓝 0))
    (hconv : ∀ R > 0, Tendsto (fun k ↦ volume
        ((((rseq k • ·) ⁻¹' ((· + x₀) ⁻¹' s)) ∆ {z | ⟪z, ν₀⟫ < 0}) ∩ ball 0 R))
      atTop (𝓝 0)) :
    ∃ (r : ℝ) (_ : 0 < r)
      (Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
      Q (eLast n) = ν₀ ∧
      ∃ α : ℝ≥0, 0 < α ∧ (α : ℝ) ≤ 1 / 12 ∧ ∃ (K : ℝ≥0) (u : EuclideanSpace ℝ (Fin n) → ℝ),
        let s' : Set (EuclideanSpace ℝ (Fin (n + 1))) := Q ⁻¹' ((r • ·) ⁻¹' ((· + x₀) ⁻¹' s))
        u 0 = 0 ∧
        gradient u 0 = 0 ∧
        LipschitzWith (1 / 3 : ℝ≥0) u ∧
        (∀ x', |u x'| ≤ 1 / 48) ∧
        ContDiffOn ℝ 1 u (ball 0 (1 / 2)) ∧
        (∀ x' ∈ ball 0 (1 / 2), ‖gradient u x'‖ ≤ 1 / 3) ∧
        HolderOnWith K α (gradient u) (ball 0 (1 / 2)) ∧
        perimeterSupport (⊤ : Opens _) s' ∩ openCylinder (1 / 2) (1 / 2) =
          (fun x' ↦ graphSplitCLE n (x', u x')) '' ball 0 (1 / 2) ∧
        volume ((s' ∆ graphSubgraph u) ∩ openCylinder (1 / 2) (1 / 2)) = 0 ∧
        (∀ {φ : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ 1 φ → HasCompactSupport φ →
          tsupport φ ⊆ ball 0 (1 / 2) →
          ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
            ⟪(Real.sqrt (1 + ‖gradient u x'‖ ^ 2))⁻¹ • gradient u x', gradient φ x'⟫ = 0) := by
  obtain ⟨α, hα_pos, hα_le, ε₂, hε₂_pos, hreg⟩ :=
    exists_c1_holder_minimal_graph_of_tiltExcess hn
  have hdim : 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_euclideanSpace_fin]; omega
  let Eseq : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun k ↦ (rseq k • ·) ⁻¹' ((· + x₀) ⁻¹' s)
  have hEseq_min : ∀ k, IsPerimeterMinimizerOn (⊤ : Opens _) (Eseq k) := fun k ↦
    isPerimeterMinimizerOn_top_smul (isPerimeterMinimizerOn_top_addRight hs x₀) (hr_pos k)
  have htend8 : Tendsto (fun k ↦ tiltExcess (Eseq k) 0 8 ν₀) atTop (𝓝 0) :=
    tendsto_tiltExcess_zero_of_tendsto_halfSpace hdim hEseq_min hν₀ hconv (by norm_num)
  have hev : ∀ᶠ k in atTop, tiltExcess (Eseq k) 0 8 ν₀ < ε₂ :=
    htend8.eventually (Iio_mem_nhds hε₂_pos)
  obtain ⟨k₀, hk₀⟩ := hev.exists
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_map_unit (norm_eLast n) hν₀
  let r : ℝ := rseq k₀
  have hr : 0 < r := hr_pos k₀
  let s' : Set (EuclideanSpace ℝ (Fin (n + 1))) := Q ⁻¹' ((r • ·) ⁻¹' ((· + x₀) ⁻¹' s))
  have hs' : IsPerimeterMinimizerOn (⊤ : Opens _) s' :=
    isPerimeterMinimizerOn_top_lie (hEseq_min k₀) Q
  have h0' : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ perimeterSupport (⊤ : Opens _) s' := by
    rw [mem_perimeterSupport_preimage_lie Q Q.measurePreserving, map_zero,
      mem_perimeterSupport_preimage_smul hr, smul_zero,
      mem_perimeterSupport_preimage_addRight, zero_add]
    exact hx₀
  have hex8 : tiltExcess s' 0 8 (eLast n) ≤ ε₂ := by
    have h1 := tiltExcess_preimage_lie Q (Eseq k₀) 0 8 ν₀
    have hsymm : Q.symm ν₀ = eLast n := by rw [← hQ, Q.symm_apply_apply]
    rw [hsymm, map_zero] at h1
    rw [show s' = Q ⁻¹' (Eseq k₀) from rfl, h1]
    exact hk₀.le
  obtain ⟨K, u, hu0, hu_lip, hu_bd, hu_cd1, hgrad_bd, hgrad_hold, hgraph_eq, hsymm_zero,
    hweak⟩ := hreg hs' h0' hex8
  -- Show `gradient u 0 = 0` by comparing the blow-up of `graphSubgraph u` with `{z_n < 0}`.
  have hgrad0 : gradient u 0 = 0 := by
    let g0 := gradient u 0
    let ρseq : ℕ → ℝ := fun k ↦ rseq k / r
    have hρ_pos : ∀ k, 0 < ρseq k := fun k ↦ div_pos (hr_pos k) hr
    have hρ_lim : Tendsto ρseq atTop (𝓝 0) := by
      simpa [ρseq, zero_div] using hr_lim.div_const r
    have hconv_s' : ∀ R > 0, Tendsto (fun k ↦ volume
        ((((ρseq k • ·) ⁻¹' s') ∆ {z | ⟪z, eLast n⟫ < 0}) ∩ ball 0 R)) atTop (𝓝 0) := by
      intro R hR
      have hpre_eq (k : ℕ) : (ρseq k • ·) ⁻¹' s' = Q ⁻¹' (Eseq k) := by
        ext z
        simp only [mem_preimage, s', Eseq, ρseq]
        rw [← map_smul, smul_smul, mul_div_cancel₀ _ hr.ne', map_smul]
      have hhalf_eq : {z : EuclideanSpace ℝ (Fin (n + 1)) | ⟪z, eLast n⟫ < 0} =
          Q ⁻¹' {z | ⟪z, ν₀⟫ < 0} := by
        ext z
        simp only [mem_ofPred_eq, mem_preimage, ← hQ, Q.inner_map_map]
      have hball_eq : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R = Q ⁻¹' ball 0 R := by
        ext z; simp
      have hmeas_eq (k : ℕ) :
          volume ((((ρseq k • ·) ⁻¹' s') ∆ {z | ⟪z, eLast n⟫ < 0}) ∩ ball 0 R) =
            volume ((Eseq k ∆ {z | ⟪z, ν₀⟫ < 0}) ∩ ball 0 R) := by
        conv_lhs => rw [hpre_eq k, hhalf_eq, hball_eq, ← preimage_symmDiff, ← preimage_inter]
        exact Q.measurePreserving.measure_preimage_emb Q.toHomeomorph.measurableEmbedding _
      simpa only [hmeas_eq] using hconv R hR
    by_contra hg0_ne
    let z₀ : EuclideanSpace ℝ (Fin (n + 1)) := graphSplitCLE n (g0, ‖g0‖ ^ 2 / 2)
    have hz₀_in_u : z₀ (Fin.last n) < ⟪g0, projInit n z₀⟫ := by
      rw [graphSplitCLE_last, projInit_graphSplitCLE, real_inner_self_eq_norm_sq]
      have : 0 < ‖g0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg0_ne)
      linarith
    have hz₀_out_e : 0 < z₀ (Fin.last n) := by
      rw [graphSplitCLE_last]
      have : 0 < ‖g0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg0_ne)
      linarith
    let W : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      {z | z (Fin.last n) < ⟪g0, projInit n z⟫ ∧ 0 < z (Fin.last n)}
    have hW_open : IsOpen W :=
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).continuous
        (continuous_const.inner (projInit n).continuous)).inter
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).continuous)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hW_open z₀ ⟨hz₀_in_u, hz₀_out_e⟩
    have hW_ball_pos : 0 < volume (ball z₀ (δ / 2)) :=
      measure_ball_pos volume z₀ (half_pos hδ_pos)
    let R₀ : ℝ := ‖z₀‖ + δ + 1
    have hR₀_pos : 0 < R₀ := by positivity
    have hball_sub_R₀ : ball z₀ (δ / 2) ⊆ ball 0 R₀ := fun z hz ↦ by
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - z₀) z₀
      dsimp only [R₀]; linarith
    have hmargin : ∃ η > (0 : ℝ), ∀ z ∈ closedBall z₀ (δ / 2),
        z (Fin.last n) + η ≤ ⟪g0, projInit n z⟫ := by
      have hcont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ⟪g0, projInit n z⟫ - z (Fin.last n)) (closedBall z₀ (δ / 2)) :=
        ((continuous_const.inner (projInit n).continuous).sub
          (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).continuous).continuousOn
      obtain ⟨zm, hzm_mem, hzm_min⟩ := (isCompact_closedBall z₀ (δ / 2)).exists_isMinOn
        ⟨z₀, mem_closedBall_self (half_pos hδ_pos).le⟩ hcont
      have hzm_in : zm ∈ ball z₀ δ := closedBall_subset_ball (by linarith) hzm_mem
      have hzm_pos : 0 < ⟪g0, projInit n zm⟫ - zm (Fin.last n) := sub_pos.mpr (hδ_sub hzm_in).1
      refine ⟨⟪g0, projInit n zm⟫ - zm (Fin.last n), hzm_pos, fun z hz ↦ ?_⟩
      have hle : ⟪g0, projInit n zm⟫ - zm (Fin.last n) ≤ ⟪g0, projInit n z⟫ - z (Fin.last n) :=
        hzm_min hz
      linarith
    obtain ⟨η, hη_pos, hη_bd⟩ := hmargin
    have hfd0 : HasGradientAt u g0 0 := by
      have hfd := (hu_cd1.differentiableOn one_ne_zero).hasFDerivAt
        (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))
      exact hfd.hasGradientAt
    have ho0 :=
      (hasGradientAt_iff_isLittleO.mp hfd0).bound (c := η / (2 * (R₀ + 1))) (by positivity)
    obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.eventually_nhds_iff.mp ho0
    have hev_k : ∀ᶠ k in atTop, ρseq k < min (min (ρ₁ / (R₀ + 1)) (1 / (4 * R₀))) 1 :=
      hρ_lim.eventually (Iio_mem_nhds (lt_min (lt_min (by positivity) (by positivity)) one_pos))
    have hle_ev : ∀ᶠ k in atTop,
        volume (ball z₀ (δ / 2)) ≤
          volume ((((ρseq k • ·) ⁻¹' s') ∆ {z | ⟪z, eLast n⟫ < 0}) ∩ ball 0 R₀) := by
      filter_upwards [hev_k] with k hk
      have hρk : 0 < ρseq k := hρ_pos k
      have hρk_1 : ρseq k * R₀ < 1 / 4 := by
        have h1 : ρseq k < 1 / (4 * R₀) :=
          hk.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        have h2 := (lt_div_iff₀ (by positivity : 0 < 4 * R₀)).mp h1
        linarith
      have hρk_2 : ρseq k * R₀ < ρ₁ := by
        have h1 : ρseq k < ρ₁ / (R₀ + 1) :=
          hk.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        have h2 := (lt_div_iff₀ (by positivity : 0 < R₀ + 1)).mp h1
        nlinarith
      have hsub_cyl : ball z₀ (δ / 2) ⊆
          (ρseq k • ·) ⁻¹' (graphSubgraph u ∩ openCylinder (1 / 2) (1 / 2)) := by
        intro z hz
        have hzR : ‖z‖ < R₀ := mem_ball_zero_iff.mp (hball_sub_R₀ hz)
        have hpi_le : ‖projInit n z‖ < R₀ := (norm_projInit_le z).trans_lt hzR
        have hlast_le : |z (Fin.last n)| < R₀ :=
          (show |z (Fin.last n)| ≤ ‖z‖ by simpa using PiLp.norm_apply_le z (Fin.last n)).trans_lt
            hzR
        have hmem_cyl : ρseq k • z ∈ openCylinder (1 / 2) (1 / 2) := by
          refine mem_openCylinder_iff_coords.mpr ⟨?_, ?_, ?_⟩
          · rw [map_smul, norm_smul, Real.norm_of_nonneg hρk.le]
            nlinarith
          · change -(1 / 2) < ρseq k * z (Fin.last n)
            have := (abs_lt.mp hlast_le).1
            nlinarith
          · change ρseq k * z (Fin.last n) < 1 / 2
            have := (abs_lt.mp hlast_le).2
            nlinarith
        have hmem_sub : ρseq k • z ∈ graphSubgraph u := by
          rw [mem_graphSubgraph_iff, map_smul]
          change ρseq k * z (Fin.last n) < u (ρseq k • projInit n z)
          have harg : dist (ρseq k • projInit n z) 0 < ρ₁ := by
            rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hρk.le]
            nlinarith
          have herr := hρ₁_sub harg
          rw [hu0, sub_zero, sub_zero, Real.norm_eq_abs, norm_smul,
            Real.norm_of_nonneg hρk.le, real_inner_smul_right] at herr
          have hrem_bd : |u (ρseq k • projInit n z) - ρseq k * ⟪g0, projInit n z⟫| ≤
              ρseq k * (η / 2) := by
            calc |u (ρseq k • projInit n z) - ρseq k * ⟪g0, projInit n z⟫|
                ≤ η / (2 * (R₀ + 1)) * (ρseq k * ‖projInit n z‖) := herr
              _ ≤ η / (2 * (R₀ + 1)) * (ρseq k * (R₀ + 1)) := by
                  have : ‖projInit n z‖ ≤ R₀ + 1 := by linarith
                  gcongr
              _ = ρseq k * (η / 2) := by field_simp [(by positivity : R₀ + 1 ≠ 0)]
          have hlow := (abs_le.mp hrem_bd).1
          have hgap := hη_bd z (ball_subset_closedBall hz)
          nlinarith
        exact ⟨hmem_sub, hmem_cyl⟩
      have hnull_k : volume ((ρseq k • ·) ⁻¹'
          ((s' ∆ graphSubgraph u) ∩ openCylinder (1 / 2) (1 / 2))) = 0 := by
        rw [Measure.addHaar_preimage_smul volume hρk.ne', hsymm_zero, mul_zero]
      have hsub_u : ball z₀ (δ / 2) ⊆
          ((((ρseq k • ·) ⁻¹' s') ∆ {z | ⟪z, eLast n⟫ < 0}) ∩ ball 0 R₀) ∪
            ((ρseq k • ·) ⁻¹' ((s' ∆ graphSubgraph u) ∩ openCylinder (1 / 2) (1 / 2))) := by
        intro z hz
        have hz_sub := hsub_cyl hz
        by_cases hzs : ρseq k • z ∈ s'
        · refine Or.inl ⟨Or.inl ⟨hzs, ?_⟩, hball_sub_R₀ hz⟩
          rw [mem_ofPred_eq, inner_eLast_right, not_lt]
          exact (hδ_sub (ball_subset_ball (by linarith) hz)).2.le
        · exact Or.inr ⟨Or.inr ⟨hz_sub.1, hzs⟩, hz_sub.2⟩
      calc volume (ball z₀ (δ / 2))
          ≤ volume (((((ρseq k • ·) ⁻¹' s') ∆ {z | ⟪z, eLast n⟫ < 0}) ∩ ball 0 R₀) ∪
              ((ρseq k • ·) ⁻¹' ((s' ∆ graphSubgraph u) ∩ openCylinder (1 / 2) (1 / 2)))) :=
            measure_mono hsub_u
        _ ≤ volume ((((ρseq k • ·) ⁻¹' s') ∆ {z | ⟪z, eLast n⟫ < 0}) ∩ ball 0 R₀) +
              volume ((ρseq k • ·) ⁻¹' ((s' ∆ graphSubgraph u) ∩
                openCylinder (1 / 2) (1 / 2))) := measure_union_le _ _
        _ = volume ((((ρseq k • ·) ⁻¹' s') ∆ {z | ⟪z, eLast n⟫ < 0}) ∩ ball 0 R₀) := by
            rw [hnull_k, add_zero]
    exact (hW_ball_pos.trans_le (ge_of_tendsto (hconv_s' R₀ hR₀_pos) hle_ev)).false
  exact ⟨r, hr, Q, hQ, α, hα_pos, hα_le, K, u, hu0, hgrad0, hu_lip, hu_bd, hu_cd1, hgrad_bd,
    hgrad_hold, hgraph_eq, hsymm_zero, hweak⟩

end C1AlphaGraph

end TauCeti
