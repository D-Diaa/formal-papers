module

public import PaperLib.Geometry.Metric.ThinSpace.Projection
public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Topology.EMetricSpace.Ascoli
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.MetricSpace.Arclength.Basic

/-!
# Compact Thin Metric Spaces and Isometric Circles

Structure theory of compact geodesic $(R, D)$-thin metric spaces (Cucinotta–Mondino): diameter
realization, maximal geodesic triangle projection/separation bounds, the compact thin space
dichotomy (segment neighborhood vs. isometric circle), and `[Nontrivial]` witnesses.

## Main declarations

- `Metric.exists_maximal_isMetricSegment`
- `Metric.IsThinSpace.metricProjImage_net_of_segment_interior`
- `Metric.IsThinSpace.lt_length_of_metricProj_inter_segment`
- `Metric.IsThinSpace.metricProjImage_subset_collars_of_maximal_triangle`
- `Metric.IsThinSpace.dist_midpoint_ge_of_metricProj_subset_collars`
- `Metric.IsThinSpace.dist_vertex_midpoint_ge_of_maximal_triangle`
- `Metric.IsThinSpace.dist_midpoint_midpoint_ge_of_maximal_triangle`
- `Metric.IsThinSpace.infDist_maximal_segment_lt_or_exists_isometry_addCircle`
- `Metric.IsThinSpace.exists_isMetricSegment_or_isometry_addCircle_of_compactSpace`
- `Metric.isGeodesicSpace_Icc`, `Metric.isThinSpace_Icc`
-/

public section

open Filter Set
open scoped Topology ENNReal

namespace Metric

/-! ### Maximal-length metric segments -/

section CompactThin

variable {X : Type*} [MetricSpace X]

/-- In any compact nonempty geodesic metric space $X$, there exists a metric segment of length
equal to the diameter $\mathrm{diam}(X)$ of $X$. -/
theorem exists_maximal_isMetricSegment [CompactSpace X] [Nonempty X] [TauCeti.IsGeodesicSpace X] :
    ∃ l : ℝ → X, IsMetricSegment l (Metric.diam (Set.univ : Set X)) := by
  obtain ⟨⟨x₀, y₀⟩, -, hmax⟩ := (isCompact_univ : IsCompact (Set.univ : Set (X × X))).exists_isMaxOn
    Set.univ_nonempty (continuous_dist : Continuous fun p : X × X ↦ dist p.1 p.2).continuousOn
  have hdiam : dist x₀ y₀ = Metric.diam (Set.univ : Set X) := le_antisymm
    (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x₀) (mem_univ y₀))
    (Metric.diam_le_of_forall_dist_le dist_nonneg fun x _ y _ ↦ hmax (mem_univ (x, y)))
  obtain ⟨l, hl, -, -⟩ := exists_isMetricSegment_endpoints x₀ y₀; exact ⟨l, hdiam ▸ hl⟩

/-! ### Projection dichotomy and midpoint separation for maximal segments -/

private abbrev IsNet (r : ℝ → X) (L a b D : ℝ) (A : Set X) : Prop :=
  ∀ y ∈ r '' Set.Icc a b, ∃ z ∈ metricProjImage (r '' Set.Icc 0 L) A, dist y z < 3 * D

omit [MetricSpace X] in
private lemma image_Icc_reverse_eq_of {r : ℝ → X} {L a b : ℝ} :
    (fun t ↦ r (L - t)) '' Set.Icc a b = r '' Set.Icc (L - b) (L - a) :=
  Set.ext fun _ ↦ ⟨fun ⟨t, h, e⟩ ↦ ⟨L - t, ⟨by linarith [h.2], by linarith [h.1]⟩, e⟩,
    fun ⟨t, h, e⟩ ↦ ⟨L - t, ⟨by linarith [h.2], by linarith [h.1]⟩, by simpa using e⟩⟩

omit [MetricSpace X] in
private lemma image_Icc_reverse_eq {r : ℝ → X} {L : ℝ} :
    (fun t ↦ r (L - t)) '' Set.Icc 0 L = r '' Set.Icc 0 L := by
  rw [image_Icc_reverse_eq_of, sub_self, sub_zero]

omit [MetricSpace X] in
private lemma collars_reverse_eq {r : ℝ → X} {L c : ℝ} :
    (fun t ↦ r (L - t)) '' Set.Icc 0 c ∪ (fun t ↦ r (L - t)) '' Set.Icc (L - c) L =
      r '' Set.Icc 0 c ∪ r '' Set.Icc (L - c) L := by
  rw [image_Icc_reverse_eq_of, image_Icc_reverse_eq_of, sub_zero, sub_self, sub_sub_cancel,
    union_comm]

private lemma IsMetricSegment.dist_eq_sub {r : ℝ → X} {L u v : ℝ} (hr : IsMetricSegment r L)
    (hu : u ∈ Set.Icc 0 L) (hv : v ∈ Set.Icc 0 L) (huv : u ≤ v) : dist (r u) (r v) = v - u := by
  rw [hr.dist_eq hu hv, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv)]

private lemma IsMetricSegment.lipschitzOnWith {r : ℝ → X} {L : ℝ} (hr : IsMetricSegment r L) :
    LipschitzOnWith 1 r (Set.Icc 0 L) := LipschitzOnWith.of_dist_le_mul fun _ hs _ ht ↦ by
  rw [hr.dist_eq hs ht, NNReal.coe_one, one_mul, Real.dist_eq]

private lemma IsMetricSegment.dist_midpoint_endpoints {r : ℝ → X} {L : ℝ}
    (hr : IsMetricSegment r L) :
    dist (r (L / 2)) (r 0) = L / 2 ∧ dist (r (L / 2)) (r L) = L / 2 :=
  have h := hr.nonneg
  ⟨by rw [dist_comm, hr.dist_eq_sub ⟨le_rfl, h⟩ ⟨by linarith, by linarith⟩ (by linarith)]; ring,
   by rw [hr.dist_eq_sub ⟨by linarith, by linarith⟩ ⟨h, le_rfl⟩ (by linarith)]; ring⟩

private lemma IsThinSpace.exists_close_of_net {R D L : ℝ} (hX : IsThinSpace R D X) {r : ℝ → X}
    {A S : Set X} (hr : IsMetricSegment r L) (hL : 2 * R < L) (s : ℝ)
    (hs : s ∈ Set.Icc (R + 3 * D) (L - R - 3 * D))
    (hnet : ∀ y ∈ S, ∃ z ∈ metricProjImage (r '' Set.Icc 0 L) A, dist y z < 3 * D)
    (hmem : r s ∈ S) : ∃ x ∈ A, dist (r s) x < 4 * D :=
  let ⟨_, hz, hdz⟩ := hnet (r s) hmem
  hX.exists_dist_lt_four_mul_of_dist_lt_three_mul hr hL hs hz hdz

private lemma IsThinSpace.exists_close_left_of_net {R D L w : ℝ} (hX : IsThinSpace R D X)
    {r : ℝ → X} {A : Set X} (hr : IsMetricSegment r L) (hL : 10 * R ≤ L) (hw : R + 3 * D ≤ w)
    (hnet : IsNet r L R w D A) : ∃ x ∈ A, dist (r 0) x < R + 7 * D := by
  have hD := hX.D_pos; have h20 := hX.twenty_mul_le; have hR := hX.R_pos
  obtain ⟨x, hx, hd⟩ := hX.exists_close_of_net hr (by linarith) (R + 3 * D) ⟨le_rfl, by linarith⟩
    hnet ⟨R + 3 * D, ⟨by linarith, hw⟩, rfl⟩
  have h0 := hr.dist_eq_sub (u := 0) (v := R + 3 * D) ⟨le_rfl, hr.nonneg⟩
    ⟨by linarith, by linarith⟩ (by linarith)
  exact ⟨x, hx, by linarith [dist_triangle (r 0) (r (R + 3 * D)) x]⟩

private lemma IsThinSpace.exists_close_right_of_net {R D L w : ℝ} (hX : IsThinSpace R D X)
    {r : ℝ → X} {A : Set X} (hr : IsMetricSegment r L) (hL : 10 * R ≤ L) (hw : w ≤ L - R - 3 * D)
    (hnet : IsNet r L w (L - R) D A) : ∃ x ∈ A, dist (r L) x < R + 7 * D := by
  have hD := hX.D_pos; have h20 := hX.twenty_mul_le; have hR := hX.R_pos
  obtain ⟨x, hx, hd⟩ := hX.exists_close_of_net hr (by linarith) (L - R - 3 * D)
    ⟨by linarith, le_rfl⟩ hnet ⟨L - R - 3 * D, ⟨hw, by linarith⟩, rfl⟩
  have h1 := hr.dist_eq_sub (u := L - R - 3 * D) (v := L) ⟨by linarith, by linarith⟩
    ⟨hr.nonneg, le_rfl⟩ (by linarith)
  rw [dist_comm] at h1; exact ⟨x, hx, by linarith [dist_triangle (r L) (r (L - R - 3 * D)) x]⟩

private lemma IsMetricSegment.dist_proj_param_lt {r : ℝ → X} {L s u c : ℝ} {x : X}
    (hr : IsMetricSegment r L) (hs : s ∈ Set.Icc 0 L) (hu : u ∈ Set.Icc 0 L)
    (hproj : r u ∈ metricProj (r '' Set.Icc 0 L) x) (hx : dist x (r s) < c) : |u - s| < 2 * c := by
  have hdu := (mem_metricProj_iff.1 hproj).2.le.trans (infDist_le_dist_of_mem ⟨s, hs, rfl⟩)
  have ht := dist_triangle (r u) x (r s); rw [dist_comm (r u) x, hr.dist_eq hu hs] at ht; linarith

private lemma side_len_ge_of_infDist {L₀ L₁ t₀ c : ℝ} {l b : ℝ → X} {p : X}
    (ht₀ : t₀ ∈ Set.Icc 0 L₀) (hb : IsMetricSegment b L₁)
    (hp : c ≤ Metric.infDist p (l '' Set.Icc 0 L₀))
    (h01 : (b 0 = l t₀ ∧ b L₁ = p) ∨ (b 0 = p ∧ b L₁ = l t₀)) : c ≤ L₁ := by
  have h := hp.trans (infDist_le_dist_of_mem ⟨t₀, ht₀, rfl⟩)
  rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rwa [← h1, ← h0, dist_comm, hb.dist_endpoints] at h
  · rwa [← h0, ← h1, hb.dist_endpoints] at h

/-- **Projection-spanning lemma**: in an $(R, D)$-thin metric space, if a metric segment $l'$
starts at an endpoint of a metric segment $l$ of length $L \ge 10R$, ends with projection inside
the $R$-collars of $l$, and projects somewhere into $l([3R, L - 3R])$, then
$\pi_{l([0, L])}(l'([0, L']))$ contains an open $3D$-net of $l([R, L - R])$. -/
theorem IsThinSpace.metricProjImage_net_of_segment_interior {R D L L' : ℝ}
    (hX : IsThinSpace R D X) {l l' : ℝ → X} (hl : IsMetricSegment l L) (hL : 10 * R ≤ L)
    (hl' : IsMetricSegment l' L') (hl'0 : l' 0 = l 0 ∨ l' 0 = l L)
    (hl'end : metricProj (l '' Set.Icc 0 L) (l' L') ⊆
      l '' Set.Icc 0 R ∪ l '' Set.Icc (L - R) L)
    (hmid : ∃ t₀ ∈ Set.Icc 0 L', ∃ t ∈ Set.Icc (3 * R) (L - 3 * R),
      l t ∈ metricProj (l '' Set.Icc 0 L) (l' t₀)) :
    ∀ y ∈ l '' Set.Icc R (L - R),
      ∃ z ∈ metricProjImage (l '' Set.Icc 0 L) (l' '' Set.Icc 0 L'), dist y z < 3 * D := by
  have hD := hX.D_pos; have h20 := hX.twenty_mul_le; have hR := hX.R_pos
  have hL2 : 2 * R < L := by linarith
  obtain ⟨t₀, ht₀, t, ht, hproj_t⟩ := hmid
  have hm1 : MapsTo (fun s ↦ t₀ - s) (Set.Icc 0 t₀) (Set.Icc 0 L') := fun _ hs ↦
    ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩
  have hm2 : MapsTo (fun s ↦ t₀ + s) (Set.Icc 0 (L' - t₀)) (Set.Icc 0 L') := fun _ hs ↦
    ⟨by linarith [hs.1, ht₀.1], by linarith [hs.2]⟩
  obtain ⟨u₁, hu₁_m, hu₁_p⟩ :
      ∃ u₁ ∈ Set.Icc 0 R ∪ Set.Icc (L - R) L, l u₁ ∈ metricProj (l '' Set.Icc 0 L) (l' 0) :=
    hl'0.elim (fun h0 ↦ ⟨0, Or.inl ⟨le_rfl, hR.le⟩,
        h0.symm ▸ mem_metricProj_self ⟨0, ⟨le_rfl, hl.nonneg⟩, rfl⟩⟩)
      (fun h0 ↦ ⟨L, Or.inr ⟨by linarith, le_rfl⟩,
        h0.symm ▸ mem_metricProj_self ⟨L, ⟨hl.nonneg, le_rfl⟩, rfl⟩⟩)
  obtain ⟨u₂, hu₂_m, hu₂_p⟩ :
      ∃ u₂ ∈ Set.Icc 0 R ∪ Set.Icc (L - R) L, l u₂ ∈ metricProj (l '' Set.Icc 0 L) (l' L') :=
    let ⟨_, hq⟩ := hl.nonempty_metricProj (l' L')
    (hl'end hq).elim (fun ⟨u, hu, he⟩ ↦ ⟨u, Or.inl hu, he ▸ hq⟩)
      (fun ⟨u, hu, he⟩ ↦ ⟨u, Or.inr hu, he ▸ hq⟩)
  have hnet1 := hX.metricProjImage_net_segment_of_boundary hl hL2 ht₀.1
    (hl'.continuousOn.comp (by fun_prop) hm1) hu₁_m (by simpa using hproj_t) (by simpa using hu₁_p)
  have hnet2 := hX.metricProjImage_net_segment_of_boundary hl hL2 (sub_nonneg.2 ht₀.2)
    (hl'.continuousOn.comp (by fun_prop) hm2) hu₂_m (by simpa using hproj_t) (by simpa using hu₂_p)
  have hdt0 := hX.dist_lt_of_mem_metricProj_segment hl hL2
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ hproj_t
  have hsame : ∀ s ∈ Set.Icc (R + 3 * D) (L - R - 3 * D), 2 * R - 3 * D ≤ |t - s| →
      (∃ z₁ ∈ metricProjImage (l '' Set.Icc 0 L) ((fun s ↦ l' (t₀ - s)) '' Set.Icc 0 t₀),
        dist (l s) z₁ < 3 * D) →
      (∃ z₂ ∈ metricProjImage (l '' Set.Icc 0 L) ((fun s ↦ l' (t₀ + s)) '' Set.Icc 0 (L' - t₀)),
        dist (l s) z₂ < 3 * D) → False := fun s hs hts ⟨_, hz₁, hd₁⟩ ⟨_, hz₂, hd₂⟩ ↦ by
    obtain ⟨_, ⟨u, hu, rfl⟩, hls₁⟩ :=
      hX.exists_dist_lt_four_mul_of_dist_lt_three_mul hl hL2 hs hz₁ hd₁
    obtain ⟨_, ⟨v, hv, rfl⟩, hls₂⟩ :=
      hX.exists_dist_lt_four_mul_of_dist_lt_three_mul hl hL2 hs hz₂ hd₂
    have h12 := dist_triangle (l' (t₀ - u)) (l s) (l' (t₀ + v))
    rw [hl'.dist_eq_sub (hm1 hu) (hm2 hv) (by linarith [hu.1, hv.1]), dist_comm (l' _)] at h12
    have htri := dist_triangle4 (l t) (l' t₀) (l' (t₀ - u)) (l s)
    rw [hl.dist_eq ⟨by linarith [ht.1], by linarith [ht.2]⟩
      ⟨by linarith [hs.1], by linarith [hs.2]⟩, dist_comm (l' t₀),
      hl'.dist_eq_sub (hm1 hu) ht₀ (by linarith [hu.1]), dist_comm (l t),
      dist_comm (l' (t₀ - u))] at htri; linarith [hv.1]
  have hcomb : ∀ {A₁ A₂ : Set X}, A₁ ⊆ l' '' Set.Icc 0 L' → A₂ ⊆ l' '' Set.Icc 0 L' →
      IsNet l L R t D A₁ → IsNet l L t (L - R) D A₂ → IsNet l L R (L - R) D (l' '' Set.Icc 0 L') :=
    fun hA₁ hA₂ hL_net hR_net _ ⟨s, hs, hys⟩ ↦ hys ▸ (le_or_gt s t).elim
      (fun hst ↦ let ⟨z, hz, hd⟩ := hL_net _ ⟨s, ⟨hs.1, hst⟩, rfl⟩
        ⟨z, metricProjImage_mono_right hA₁ hz, hd⟩)
      (fun hst ↦ let ⟨z, hz, hd⟩ := hR_net _ ⟨s, ⟨hst.le, hs.2⟩, rfl⟩
        ⟨z, metricProjImage_mono_right hA₂ hz, hd⟩)
  have hsub1 : (fun s ↦ l' (t₀ - s)) '' Set.Icc 0 t₀ ⊆ l' '' Set.Icc 0 L' :=
    fun _ ⟨_, hs, h⟩ ↦ ⟨_, hm1 hs, h⟩
  have hsub2 : (fun s ↦ l' (t₀ + s)) '' Set.Icc 0 (L' - t₀) ⊆ l' '' Set.Icc 0 L' :=
    fun _ ⟨_, hs, h⟩ ↦ ⟨_, hm2 hs, h⟩
  rcases hnet1 with h1L | h1R <;> rcases hnet2 with h2L | h2R
  · exact False.elim <| hsame (R + 3 * D) ⟨le_rfl, by linarith⟩
      (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1])
      (h1L _ ⟨R + 3 * D, ⟨by linarith, by linarith [ht.1]⟩, rfl⟩)
      (h2L _ ⟨R + 3 * D, ⟨by linarith, by linarith [ht.1]⟩, rfl⟩)
  · exact hcomb hsub1 hsub2 h1L h2R
  · exact hcomb hsub2 hsub1 h2L h1R
  · exact False.elim <| hsame (L - R - 3 * D) ⟨by linarith, le_rfl⟩
      (by rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]; linarith [ht.2])
      (h1R _ ⟨L - R - 3 * D, ⟨by linarith [ht.2], by linarith⟩, rfl⟩)
      (h2R _ ⟨L - R - 3 * D, ⟨by linarith [ht.2], by linarith⟩, rfl⟩)

/-- **Segment-lengthening lemma**: in an $(R, D)$-thin metric space, if $l$ is a metric segment of
length $L \ge 10R$, $d(p, l([0, L])) \ge 10R$, and a metric segment $l'$ from an endpoint of $l$
to $p$ projects into $l([3R, L - 3R])$, then $L < L'$. -/
theorem IsThinSpace.lt_length_of_metricProj_inter_segment {R D L L' : ℝ}
    (hX : IsThinSpace R D X) {l l' : ℝ → X} {p : X} (hl : IsMetricSegment l L) (hL : 10 * R ≤ L)
    (hp : 10 * R ≤ Metric.infDist p (l '' Set.Icc 0 L)) (hl' : IsMetricSegment l' L')
    (hl'0 : l' 0 = l 0 ∨ l' 0 = l L) (hl'L' : l' L' = p)
    (hmid : ∃ t₀ ∈ Set.Icc 0 L', ∃ t ∈ Set.Icc (3 * R) (L - 3 * R),
      l t ∈ metricProj (l '' Set.Icc 0 L) (l' t₀)) : L < L' := by
  have hD := hX.D_pos; have h20 := hX.twenty_mul_le; have hR := hX.R_pos
  wlog hl0 : l' 0 = l 0 generalizing l
  · obtain ⟨t₀, ht₀, t, ht, hproj⟩ := hmid
    have h0' : l' 0 = (fun s ↦ l (L - s)) 0 := by simpa using hl'0.resolve_left hl0
    exact this hl.reverse (by rwa [image_Icc_reverse_eq]) (Or.inl h0')
      ⟨t₀, ht₀, L - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        by simpa [image_Icc_reverse_eq] using hproj⟩ h0'
  obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hds₀⟩ := hX.exists_close_of_net hl (by linarith) (L - R - 3 * D)
    ⟨by linarith, le_rfl⟩ (hX.metricProjImage_net_of_segment_interior hl hL hl' (Or.inl hl0)
      (hX.metricProj_segment_subset_of_le_infDist hl (by linarith) (hl'L' ▸ by linarith)) hmid)
    ⟨L - R - 3 * D, ⟨by linarith, by linarith⟩, rfl⟩
  have h1 := dist_triangle (l 0) (l' s₀) (l (L - R - 3 * D))
  rw [hl.dist_eq_sub ⟨le_rfl, hl.nonneg⟩ ⟨by linarith, by linarith⟩ (by linarith),
    ← hl0, dist_comm (l' s₀)] at h1
  have h2 := dist_triangle p (l' s₀) (l (L - R - 3 * D))
  rw [dist_comm p (l' s₀), dist_comm (l' s₀) (l _)] at h2
  have hinf := infDist_le_dist_of_mem (x := p) (s := l '' Set.Icc 0 L)
    ⟨L - R - 3 * D, ⟨by linarith, by linarith⟩, rfl⟩
  have hlen : L' = dist (l' 0) (l' s₀) + dist (l' s₀) p := by
    rw [← hl'L', hl'.dist_eq_sub ⟨le_rfl, hl'.nonneg⟩ hs₀ hs₀.1,
      hl'.dist_eq_sub hs₀ ⟨hl'.nonneg, le_rfl⟩ hs₀.2]; ring
  linarith

private lemma metricProj_endpoint_subset_collars {R D L₀ L₁ : ℝ} (hX : IsThinSpace R D X)
    {b : ℝ → X} (q : X) (hb : IsMetricSegment b L₁) (hL₁ : 10 * R ≤ L₁)
    (hL₁_le : L₁ ≤ L₀) (hd0 : dist (b 0) q = L₀) (hd1 : 10 * R ≤ dist q (b L₁)) :
    metricProj (b '' Set.Icc 0 L₁) q ⊆ b '' Set.Icc 0 R ∪ b '' Set.Icc (L₁ - R) L₁ := by
  have hD := hX.D_pos; have h20 := hX.twenty_mul_le; have hR := hX.R_pos
  intro y hy; obtain ⟨w, hw, rfl⟩ := metricProj_subset _ _ hy
  rcases le_or_gt w R with h | h; · exact Or.inl ⟨w, ⟨hw.1, h⟩, rfl⟩
  rcases le_or_gt (L₁ - R) w with h' | h'; · exact Or.inr ⟨w, ⟨h', hw.2⟩, rfl⟩
  have hdw := hX.dist_lt_of_mem_metricProj_segment hb (by linarith) ⟨h, h'⟩ hy
  have ht1 := dist_triangle q (b w) (b L₁); rw [hb.dist_eq_sub hw ⟨hb.nonneg, le_rfl⟩ hw.2] at ht1
  have ht2 := dist_triangle (b 0) (b w) q
  rw [hd0, hb.dist_eq_sub ⟨le_rfl, hb.nonneg⟩ hw hw.1, dist_comm (b w)] at ht2; linarith

private lemma metricProjImage_side_l_subset_collars {R D L₀ L₁ : ℝ} (hX : IsThinSpace R D X)
    {l b : ℝ → X} {p : X} (hl : IsMetricSegment l L₀) (hmax : ∀ x y : X, dist x y ≤ L₀)
    (hp : 10 * R ≤ Metric.infDist p (l '' Set.Icc 0 L₀)) (hb : IsMetricSegment b L₁)
    (hb0 : b 0 = l 0) (hb1 : b L₁ = p) :
    metricProjImage (b '' Set.Icc 0 L₁) (l '' Set.Icc 0 L₀) ⊆
      b '' Set.Icc 0 (3 * R) ∪ b '' Set.Icc (L₁ - 3 * R) L₁ := by
  have hD := hX.D_pos; have h20 := hX.twenty_mul_le; have hR := hX.R_pos
  have hL₁_ge := side_len_ge_of_infDist ⟨le_rfl, hl.nonneg⟩ hb hp (Or.inl ⟨hb0, hb1⟩)
  have hend := metricProj_endpoint_subset_collars hX (l L₀) hb hL₁_ge
    (hb.dist_endpoints ▸ hmax (b 0) (b L₁)) (by rw [hb0, hl.dist_endpoints])
    (by rw [hb1, dist_comm]; exact hp.trans (infDist_le_dist_of_mem ⟨L₀, ⟨hl.nonneg, le_rfl⟩, rfl⟩))
  rintro y hy; obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hy_p⟩ := mem_metricProjImage_iff.1 hy
  obtain ⟨t, ht, rfl⟩ := metricProj_subset _ _ hy_p
  rcases le_or_gt t (3 * R) with h | h; · exact Or.inl ⟨t, ⟨ht.1, h⟩, rfl⟩
  rcases le_or_gt (L₁ - 3 * R) t with h' | h'; · exact Or.inr ⟨t, ⟨h', ht.2⟩, rfl⟩
  obtain ⟨q, hq_m, hdq⟩ := hX.exists_close_right_of_net hb hL₁_ge (by linarith)
    (hX.metricProjImage_net_of_segment_interior hb hL₁_ge hl (Or.inl hb0.symm)
      hend ⟨t₀, ht₀, t, ⟨h.le, h'.le⟩, hy_p⟩)
  rw [hb1] at hdq; linarith [infDist_le_dist_of_mem (x := p) hq_m]

private lemma metricProjImage_side_side_subset_collars {R D L₀ L₁ L₂ : ℝ} (hX : IsThinSpace R D X)
    {l γ₁ γ₂ : ℝ → X} {p : X} (hl : IsMetricSegment l L₀) (hmax : ∀ x y : X, dist x y ≤ L₀)
    (hp : 10 * R ≤ Metric.infDist p (l '' Set.Icc 0 L₀)) (hγ₁ : IsMetricSegment γ₁ L₁)
    (hγ₂ : IsMetricSegment γ₂ L₂) (hγ₁0 : γ₁ 0 = l L₀) (hγ₁1 : γ₁ L₁ = p)
    (hγ₂0 : γ₂ 0 = p) (hγ₂1 : γ₂ L₂ = l 0) :
    metricProjImage (γ₁ '' Set.Icc 0 L₁) (γ₂ '' Set.Icc 0 L₂) ⊆
      γ₁ '' Set.Icc 0 (3 * R) ∪ γ₁ '' Set.Icc (L₁ - 3 * R) L₁ := by
  have hD := hX.D_pos; have h20 := hX.twenty_mul_le; have hR := hX.R_pos
  have hL₁_ge := side_len_ge_of_infDist ⟨hl.nonneg, le_rfl⟩ hγ₁ hp (Or.inl ⟨hγ₁0, hγ₁1⟩)
  have hL₂_le : L₂ ≤ L₀ := hγ₂.dist_endpoints ▸ hmax (γ₂ 0) (γ₂ L₂)
  have hend := metricProj_endpoint_subset_collars hX (γ₂ L₂) hγ₁ hL₁_ge
    (hγ₁.dist_endpoints ▸ hmax (γ₁ 0) (γ₁ L₁)) (by rw [hγ₁0, hγ₂1, dist_comm, hl.dist_endpoints])
    (by rw [hγ₁1, hγ₂1, dist_comm]
        exact hp.trans (infDist_le_dist_of_mem ⟨0, ⟨le_rfl, hl.nonneg⟩, rfl⟩))
  rintro y hy; obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hy_p⟩ := mem_metricProjImage_iff.1 hy
  obtain ⟨t, ht, rfl⟩ := metricProj_subset _ _ hy_p
  rcases le_or_gt t (3 * R) with h | h; · exact Or.inl ⟨t, ⟨ht.1, h⟩, rfl⟩
  rcases le_or_gt (L₁ - 3 * R) t with h' | h'; · exact Or.inr ⟨t, ⟨h', ht.2⟩, rfl⟩
  obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hds₀⟩ := hX.exists_close_left_of_net hγ₁ hL₁_ge (by linarith)
    (hX.metricProjImage_net_of_segment_interior hγ₁ hL₁_ge hγ₂
      (Or.inr (hγ₂0.trans hγ₁1.symm)) hend ⟨t₀, ht₀, t, ⟨h.le, h'.le⟩, hy_p⟩)
  rw [hγ₁0] at hds₀
  have hdp : 10 * R ≤ dist (γ₂ 0) (l L₀) :=
    hγ₂0.symm ▸ hp.trans (infDist_le_dist_of_mem ⟨L₀, ⟨hl.nonneg, le_rfl⟩, rfl⟩)
  have ht1 := dist_triangle (γ₂ 0) (γ₂ s₀) (l L₀); rw [dist_comm (γ₂ s₀) (l L₀)] at ht1
  have ht2 := dist_triangle (l L₀) (γ₂ s₀) (l 0)
  rw [dist_comm (l L₀) (l 0), hl.dist_endpoints, ← hγ₂1] at ht2
  have hlen : L₂ = dist (γ₂ 0) (γ₂ s₀) + dist (γ₂ s₀) (γ₂ L₂) := by
    rw [hγ₂.dist_eq_sub ⟨le_rfl, hγ₂.nonneg⟩ hs₀ hs₀.1,
      hγ₂.dist_eq_sub hs₀ ⟨hγ₂.nonneg, le_rfl⟩ hs₀.2]; ring
  linarith

/-- **Collar projection dichotomy for maximal geodesic triangles**: in an $(R, D)$-thin metric
space, given a maximal-length segment $l$ of length $L_0 \ge 10R$, a point $p$ with
$d(p, l([0, L_0])) \ge 10R$, and segments $\gamma_1$ from $l(L_0)$ to $p$ and $\gamma_2$ from $p$
to $l(0)$, every distinct ordered pair of sides $(b_i, b_j)$ ($i \neq j \in \mathrm{Fin}\, 3$)
projects into the $3R$-collars of $b_i$. -/
theorem IsThinSpace.metricProjImage_subset_collars_of_maximal_triangle {R D L₀ L₁ L₂ : ℝ}
    (hX : IsThinSpace R D X) {l γ₁ γ₂ : ℝ → X} {p : X} (hl : IsMetricSegment l L₀)
    (hmax : ∀ x y : X, dist x y ≤ L₀) (hL₀ : 10 * R ≤ L₀)
    (hp : 10 * R ≤ Metric.infDist p (l '' Set.Icc 0 L₀))
    (hγ₁ : IsMetricSegment γ₁ L₁) (hγ₂ : IsMetricSegment γ₂ L₂)
    (hγ₁0 : γ₁ 0 = l L₀) (hγ₁1 : γ₁ L₁ = p) (hγ₂0 : γ₂ 0 = p) (hγ₂1 : γ₂ L₂ = l 0) :
    let b : Fin 3 → ℝ → X := ![l, γ₁, γ₂]; let Lb : Fin 3 → ℝ := ![L₀, L₁, L₂]
    ∀ i j : Fin 3, i ≠ j →
      metricProjImage (b i '' Set.Icc 0 (Lb i)) (b j '' Set.Icc 0 (Lb j)) ⊆
        b i '' Set.Icc 0 (3 * R) ∪ b i '' Set.Icc (Lb i - 3 * R) (Lb i) := by
  intro b Lb i j hij
  have hl_case : ∀ {r : ℝ → X} {Lr : ℝ}, IsMetricSegment r Lr → Lr ≤ L₀ →
      (r 0 = l 0 ∨ r 0 = l L₀) → r Lr = p →
      metricProjImage (l '' Set.Icc 0 L₀) (r '' Set.Icc 0 Lr) ⊆
        l '' Set.Icc 0 (3 * R) ∪ l '' Set.Icc (L₀ - 3 * R) L₀ := fun hr hLr hr0 hrp y hy ↦ by
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hy_p⟩ := mem_metricProjImage_iff.1 hy
    obtain ⟨t, ht, rfl⟩ := metricProj_subset _ _ hy_p
    rcases le_or_gt t (3 * R) with h | h; · exact Or.inl ⟨t, ⟨ht.1, h⟩, rfl⟩
    rcases le_or_gt (L₀ - 3 * R) t with h' | h'; · exact Or.inr ⟨t, ⟨h', ht.2⟩, rfl⟩
    exact absurd (hX.lt_length_of_metricProj_inter_segment hl hL₀ hp hr hr0 hrp
      ⟨t₀, ht₀, t, ⟨h.le, h'.le⟩, hy_p⟩) (not_lt.2 hLr)
  fin_cases i <;> fin_cases j <;> dsimp [b, Lb] <;> try exact absurd rfl hij
  · exact hl_case hγ₁ (hγ₁.dist_endpoints ▸ hmax _ _) (Or.inr hγ₁0) hγ₁1
  · simpa only [image_Icc_reverse_eq] using hl_case hγ₂.reverse (hγ₂.dist_endpoints ▸ hmax _ _)
      (Or.inl (by simpa using hγ₂1)) (by simpa using hγ₂0)
  · simpa only [image_Icc_reverse_eq] using metricProjImage_side_l_subset_collars hX hl.reverse
      hmax (by rwa [image_Icc_reverse_eq]) hγ₁ (by simpa using hγ₁0) hγ₁1
  · exact metricProjImage_side_side_subset_collars hX hl hmax hp hγ₁ hγ₂ hγ₁0 hγ₁1 hγ₂0 hγ₂1
  · simpa only [image_Icc_reverse_eq, collars_reverse_eq] using
      metricProjImage_side_l_subset_collars hX hl hmax hp hγ₂.reverse
        (by simpa using hγ₂1) (by simpa using hγ₂0)
  · simpa only [image_Icc_reverse_eq, collars_reverse_eq] using
      metricProjImage_side_side_subset_collars hX hl.reverse hmax (by rwa [image_Icc_reverse_eq])
        hγ₂.reverse hγ₁.reverse (by simpa using hγ₂1) (by simpa using hγ₂0)
        (by simpa using hγ₁1) (by simpa using hγ₁0)

/-- **General midpoint separation lower bound**: in a geodesic $(R, D)$-thin metric space, if a
point $q$ projects into the $3R$-collars of a metric segment $b$ of length $L \ge 10R$, then
$d(q, b(L/2)) \ge \min(d(q, b(0)), d(q, b(L))) + L/2 - 10R$. -/
theorem IsThinSpace.dist_midpoint_ge_of_metricProj_subset_collars [TauCeti.IsGeodesicSpace X]
    {R D L : ℝ} (hX : IsThinSpace R D X) {b : ℝ → X} {q : X} (hb : IsMetricSegment b L)
    (hL : 10 * R ≤ L)
    (hproj : metricProj (b '' Set.Icc 0 L) q ⊆
      b '' Set.Icc 0 (3 * R) ∪ b '' Set.Icc (L - 3 * R) L) :
    min (dist q (b 0)) (dist q (b L)) + L / 2 - 10 * R ≤ dist q (b (L / 2)) := by
  have hD := hX.D_pos; have h20 := hX.twenty_mul_le; have hR := hX.R_pos
  obtain ⟨η, hη, hη0, hη1⟩ := exists_isMetricSegment_endpoints (b (L / 2)) q
  let Lη : ℝ := dist (b (L / 2)) q
  have hη_net : ∀ u ∈ Set.Icc 0 R ∪ Set.Icc (L - R) L, b u ∈ metricProj (b '' Set.Icc 0 L) q →
      ∃ s ∈ Set.Icc 0 Lη, ∃ e : X, (e = b 0 ∨ e = b L) ∧ dist (η s) e ≤ 3 * R + 7 * D :=
    fun u hu hbu ↦ (hX.metricProjImage_net_segment_of_boundary hb (by linarith) hη.nonneg
      hη.continuousOn hu (by rw [hη0]; exact mem_metricProj_self ⟨L / 2, ⟨by linarith, by linarith⟩,
        rfl⟩) (by rwa [hη1])).elim
      (fun hl ↦ let ⟨_, ⟨s, hs, rfl⟩, hd⟩ := hX.exists_close_left_of_net hb hL (by linarith) hl
        ⟨s, hs, b 0, Or.inl rfl, by rw [dist_comm]; linarith⟩)
      (fun hr ↦ let ⟨_, ⟨s, hs, rfl⟩, hd⟩ := hX.exists_close_right_of_net hb hL (by linarith) hr
        ⟨s, hs, b L, Or.inr rfl, by rw [dist_comm]; linarith⟩)
  obtain ⟨s, hs, e, he, hclose⟩ : ∃ s ∈ Set.Icc 0 Lη,
      ∃ e : X, (e = b 0 ∨ e = b L) ∧ dist (η s) e ≤ 3 * R + 7 * D := by
    obtain ⟨_, hy⟩ := hb.nonempty_metricProj q
    rcases hproj hy with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · rcases le_or_gt u R with h | h; · exact hη_net u (Or.inl ⟨hu.1, h⟩) hy
      have hdu := hX.dist_lt_of_mem_metricProj_segment hb (by linarith) ⟨h, by linarith [hu.2]⟩ hy
      have ht := dist_triangle q (b u) (b 0)
      rw [dist_comm (b u), hb.dist_eq_sub ⟨le_rfl, hb.nonneg⟩ ⟨hu.1, by linarith [hu.2]⟩ hu.1] at ht
      exact ⟨Lη, ⟨hη.nonneg, le_rfl⟩, b 0, Or.inl rfl, by rw [hη1]; linarith [hu.2]⟩
    · rcases le_or_gt (L - R) u with h | h; · exact hη_net u (Or.inr ⟨h, hu.2⟩) hy
      have hdu := hX.dist_lt_of_mem_metricProj_segment hb (by linarith) ⟨by linarith [hu.1], h⟩ hy
      have ht := dist_triangle q (b u) (b L)
      rw [hb.dist_eq_sub ⟨by linarith [hu.1], hu.2⟩ ⟨hb.nonneg, le_rfl⟩ hu.2] at ht
      exact ⟨Lη, ⟨hη.nonneg, le_rfl⟩, b L, Or.inr rfl, by rw [hη1]; linarith [hu.1]⟩
  have hsplit : dist q (b (L / 2)) = dist (b (L / 2)) (η s) + dist (η s) q := by
    rw [dist_comm q (b _), ← hη0, ← hη1, hη.dist_eq_sub ⟨le_rfl, hη.nonneg⟩ hs hs.1,
      hη.dist_eq_sub hs ⟨hη.nonneg, le_rfl⟩ hs.2, hη0, hη1]; ring
  have hmid : dist (b (L / 2)) e = L / 2 :=
    he.elim (fun h ↦ h ▸ hb.dist_midpoint_endpoints.1) (fun h ↦ h ▸ hb.dist_midpoint_endpoints.2)
  have hmin_le : min (dist q (b 0)) (dist q (b L)) ≤ dist q e :=
    he.elim (fun h ↦ h ▸ min_le_left _ _) (fun h ↦ h ▸ min_le_right _ _)
  have ht2 := dist_triangle q (η s) e; rw [dist_comm q (η s)] at ht2
  linarith [dist_triangle (b (L / 2)) (η s) e]

/-- **Vertex-to-midpoint separation for maximal geodesic triangles**: in a geodesic $(R, D)$-thin
metric space, for any cyclic side $b_i$ of a maximal geodesic triangle $(l, \gamma_1, \gamma_2)$
with $L_0, d(p, l) \ge 10R$, the opposite vertex $b_{i+2}(0)$ lies at distance at least
$\min(L(b_{i+1}), L(b_{i+2})) + L(b_i)/2 - 10R$ from the midpoint $b_i(L(b_i)/2)$. -/
theorem IsThinSpace.dist_vertex_midpoint_ge_of_maximal_triangle [TauCeti.IsGeodesicSpace X]
    {R D L₀ L₁ L₂ : ℝ} (hX : IsThinSpace R D X) {l γ₁ γ₂ : ℝ → X} {p : X}
    (hl : IsMetricSegment l L₀) (hmax : ∀ x y : X, dist x y ≤ L₀) (hL₀ : 10 * R ≤ L₀)
    (hp : 10 * R ≤ Metric.infDist p (l '' Set.Icc 0 L₀))
    (hγ₁ : IsMetricSegment γ₁ L₁) (hγ₂ : IsMetricSegment γ₂ L₂)
    (hγ₁0 : γ₁ 0 = l L₀) (hγ₁1 : γ₁ L₁ = p) (hγ₂0 : γ₂ 0 = p) (hγ₂1 : γ₂ L₂ = l 0) :
    let b : Fin 3 → ℝ → X := ![l, γ₁, γ₂]; let Lb : Fin 3 → ℝ := ![L₀, L₁, L₂]
    ∀ i : Fin 3, min (Lb (i + 1)) (Lb (i + 2)) + Lb i / 2 - 10 * R ≤
      dist (b (i + 2) 0) (b i (Lb i / 2)) := by
  intro b Lb i
  have hcoll := hX.metricProjImage_subset_collars_of_maximal_triangle hl hmax hL₀ hp
    hγ₁ hγ₂ hγ₁0 hγ₁1 hγ₂0 hγ₂1
  have hL₁_ge := side_len_ge_of_infDist ⟨hl.nonneg, le_rfl⟩ hγ₁ hp (Or.inl ⟨hγ₁0, hγ₁1⟩)
  have hL₂_ge := side_len_ge_of_infDist ⟨le_rfl, hl.nonneg⟩ hγ₂ hp (Or.inr ⟨hγ₂0, hγ₂1⟩)
  have hseg : ∀ k : Fin 3, IsMetricSegment (b k) (Lb k) := fun k ↦ by fin_cases k <;> assumption
  have hsep := hX.dist_midpoint_ge_of_metricProj_subset_collars (hseg i)
    (by fin_cases i <;> assumption : 10 * R ≤ Lb i) fun y hy ↦
    hcoll i (i + 2) (by fin_cases i <;> decide)
      (mem_metricProjImage_iff.2 ⟨b (i + 2) 0, ⟨0, ⟨le_rfl, (hseg (i + 2)).nonneg⟩, rfl⟩, hy⟩)
  have hcyc : ∀ k : Fin 3, b k (Lb k) = b (k + 1) 0 := fun k ↦ by
    fin_cases k; exacts [hγ₁0.symm, hγ₁1.trans hγ₂0.symm, hγ₂1]
  have hd0 : dist (b (i + 2) 0) (b i 0) = Lb (i + 2) := by
    have he := hcyc (i + 2); rw [show i + 2 + 1 = i by fin_cases i <;> rfl] at he
    rw [← he]; exact (hseg (i + 2)).dist_endpoints
  have hdL : dist (b (i + 2) 0) (b i (Lb i)) = Lb (i + 1) := by
    have he := hcyc (i + 1); rw [show i + 1 + 1 = i + 2 by fin_cases i <;> rfl] at he
    rw [hcyc i, ← he, dist_comm]; exact (hseg (i + 1)).dist_endpoints
  rwa [hd0, hdL, min_comm] at hsep

/-- **Midpoint-to-midpoint separation for maximal geodesic triangles**: in a geodesic $(R, D)$-thin
metric space, for any distinct sides $b_i, b_j$ ($i \neq j$) of a maximal geodesic triangle
$(l, \gamma_1, \gamma_2)$ with $L_0, d(p, l) \ge 10R$,
$d(b_i(L(b_i)/2), b_j(L(b_j)/2)) \ge L(b_i)/2 + L(b_j)/2 - 10R$. -/
theorem IsThinSpace.dist_midpoint_midpoint_ge_of_maximal_triangle [TauCeti.IsGeodesicSpace X]
    {R D L₀ L₁ L₂ : ℝ} (hX : IsThinSpace R D X) {l γ₁ γ₂ : ℝ → X} {p : X}
    (hl : IsMetricSegment l L₀) (hmax : ∀ x y : X, dist x y ≤ L₀) (hL₀ : 10 * R ≤ L₀)
    (hp : 10 * R ≤ Metric.infDist p (l '' Set.Icc 0 L₀))
    (hγ₁ : IsMetricSegment γ₁ L₁) (hγ₂ : IsMetricSegment γ₂ L₂)
    (hγ₁0 : γ₁ 0 = l L₀) (hγ₁1 : γ₁ L₁ = p) (hγ₂0 : γ₂ 0 = p) (hγ₂1 : γ₂ L₂ = l 0) :
    let b : Fin 3 → ℝ → X := ![l, γ₁, γ₂]; let Lb : Fin 3 → ℝ := ![L₀, L₁, L₂]
    ∀ i j : Fin 3, i ≠ j →
      Lb i / 2 + Lb j / 2 - 10 * R ≤ dist (b i (Lb i / 2)) (b j (Lb j / 2)) := by
  intro b Lb i j hij
  have hcoll := hX.metricProjImage_subset_collars_of_maximal_triangle hl hmax hL₀ hp
    hγ₁ hγ₂ hγ₁0 hγ₁1 hγ₂0 hγ₂1
  have hvsep := hX.dist_vertex_midpoint_ge_of_maximal_triangle hl hmax hL₀ hp
    hγ₁ hγ₂ hγ₁0 hγ₁1 hγ₂0 hγ₂1
  have hL₁_ge := side_len_ge_of_infDist ⟨hl.nonneg, le_rfl⟩ hγ₁ hp (Or.inl ⟨hγ₁0, hγ₁1⟩)
  have hL₂_ge := side_len_ge_of_infDist ⟨le_rfl, hl.nonneg⟩ hγ₂ hp (Or.inr ⟨hγ₂0, hγ₂1⟩)
  have hLge : ∀ k : Fin 3, 10 * R ≤ Lb k := fun k ↦ by fin_cases k <;> assumption
  have hseg : ∀ k : Fin 3, IsMetricSegment (b k) (Lb k) := fun k ↦ by fin_cases k <;> assumption
  have hR := hX.R_pos
  have hsep := hX.dist_midpoint_ge_of_metricProj_subset_collars (hseg j) (hLge j) fun y hy ↦
    hcoll j i hij.symm (mem_metricProjImage_iff.2 ⟨b i (Lb i / 2),
      ⟨Lb i / 2, ⟨by linarith [hLge i], by linarith [hLge i]⟩, rfl⟩, hy⟩)
  have hcyc : ∀ k : Fin 3, b k (Lb k) = b (k + 1) 0 := fun k ↦ by
    fin_cases k; exacts [hγ₁0.symm, hγ₁1.trans hγ₂0.symm, hγ₂1]
  have hvs : Lb i / 2 ≤ dist (b (i + 2) 0) (b i (Lb i / 2)) := by
    linarith [hvsep i, le_min (hLge (i + 1)) (hLge (i + 2))]
  have hmin : Lb i / 2 ≤
      min (dist (b i (Lb i / 2)) (b j 0)) (dist (b i (Lb i / 2)) (b j (Lb j))) := by
    rcases (by revert hij; fin_cases i <;> fin_cases j <;> decide : j = i + 1 ∨ j = i + 2)
      with rfl | rfl
    · refine le_min (by rw [← hcyc i, (hseg i).dist_midpoint_endpoints.2]) ?_
      rw [hcyc (i + 1), show i + 1 + 1 = i + 2 by fin_cases i <;> rfl, dist_comm]; exact hvs
    · refine le_min (by rw [dist_comm]; exact hvs) ?_
      rw [hcyc (i + 2), show i + 2 + 1 = i by fin_cases i <;> rfl,
        (hseg i).dist_midpoint_endpoints.1]
  linarith

/-! ### Compact thin space structure and isometric circles -/

private noncomputable abbrev midSeg (b : ℝ → X) (L R : ℝ) : Set X :=
  b '' Set.Icc (L / 2 - 5 * R) (L / 2 + 5 * R)

private abbrev HitsMid (b : ℝ → X) (L R : ℝ) (x : X) : Prop :=
  (metricProj (b '' Set.Icc 0 L) x ∩ midSeg b L R).Nonempty

private abbrev IsMinLoop (R : ℝ) (b : Fin 3 → ℝ → X) (Lb : Fin 3 → ℝ) (T : ℝ) : Prop :=
  ∀ (S : ℝ) (ψ : ℝ → X), 0 ≤ S → LipschitzOnWith 1 ψ (Set.Icc 0 S) → ψ 0 = ψ S →
    (∀ i : Fin 3, ∃ u ∈ Set.Icc 0 S, HitsMid (b i) (Lb i) R (ψ u)) → T ≤ S

private abbrev ThinTri (R : ℝ) (b : Fin 3 → ℝ → X) (Lb : Fin 3 → ℝ) : Prop :=
  (∀ i, IsMetricSegment (b i) (Lb i)) ∧ (∀ i, 200 * R ≤ Lb i) ∧
  (∀ i, b i (Lb i) = b (i + 1) 0) ∧
  (∀ i j : Fin 3, i ≠ j → metricProjImage (b i '' Set.Icc 0 (Lb i)) (b j '' Set.Icc 0 (Lb j)) ⊆
      b i '' Set.Icc 0 (3 * R) ∪ b i '' Set.Icc (Lb i - 3 * R) (Lb i)) ∧
  (∀ i, min (Lb (i + 1)) (Lb (i + 2)) + Lb i / 2 - 10 * R ≤ dist (b (i + 2) 0) (b i (Lb i / 2))) ∧
  (∀ i j : Fin 3, i ≠ j → Lb i / 2 + Lb j / 2 - 10 * R ≤ dist (b i (Lb i / 2)) (b j (Lb j / 2)))

private lemma fin3_add2 (i : Fin 3) : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl

private lemma fin3_add3 (i : Fin 3) : i + 2 + 1 = i := by fin_cases i <;> rfl

private lemma fin3_ne_succ (i : Fin 3) : i ≠ i + 1 := by fin_cases i <;> decide

private lemma addCircle_coe_add_period {T : ℝ} (t : ℝ) :
    ((t + T : ℝ) : AddCircle T) = (t : AddCircle T) := by
  rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]

private lemma addCircle_exists_Ico {T : ℝ} (hT : 0 < T) (x : AddCircle T) :
    ∃ u ∈ Set.Ico 0 T, (u : AddCircle T) = x := by
  let _ : Fact (0 < T) := ⟨hT⟩
  exact ⟨_, by simpa using (AddCircle.equivIco T 0 x).2, AddCircle.coe_equivIco⟩

private lemma addCircle_coe_injOn_Ico {T u v : ℝ} (hT : 0 < T) (hu : u ∈ Set.Ico 0 T)
    (hv : v ∈ Set.Ico 0 T) (h : (u : AddCircle T) = (v : AddCircle T)) : u = v := by
  let _ : Fact (0 < T) := ⟨hT⟩
  simpa [AddCircle.equivIco_coe_eq (p := T) (a := 0), zero_add, hu, hv] using
    congrArg (fun z ↦ (AddCircle.equivIco T 0 z : ℝ)) h

private lemma IsMetricSegment.dist_shift_sub {f : ℝ → X} {a b : ℝ}
    (hf : IsMetricSegment (fun s ↦ f (a + s)) (b - a)) (u v : ℝ)
    (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) (huv : u ≤ v) : dist (f u) (f v) = v - u := by
  simpa only [add_sub_cancel, sub_sub_sub_cancel_right] using
    hf.dist_eq_sub ⟨sub_nonneg.2 hu.1, sub_le_sub_right hu.2 a⟩
      ⟨sub_nonneg.2 hv.1, sub_le_sub_right hv.2 a⟩ (sub_le_sub_right huv a)

private lemma continuousOn_glue {f₁ f₂ : ℝ → X} {a c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d)
    (hf₁ : ContinuousOn f₁ (Set.Icc a c)) (hf₂ : ContinuousOn f₂ (Set.Icc c d))
    (hglue : f₁ c = f₂ c) :
    ContinuousOn (fun t ↦ if t ≤ c then f₁ t else f₂ t) (Set.Icc a d) := by
  rw [← Icc_union_Icc_eq_Icc hac hcd]
  exact (hf₁.congr fun _ ht ↦ by simp [ht.2]).union_of_isClosed (hf₂.congr fun t ht ↦ by
    by_cases h : t ≤ c; · rw [le_antisymm h ht.1]; simp [hglue]
    simp [h]) isClosed_Icc isClosed_Icc

private lemma ball_hit_middle {R D L : ℝ} (hX : IsThinSpace R D X) {b : ℝ → X} {y : X}
    (hb : IsMetricSegment b L) (hL : 200 * R ≤ L) (hy : dist y (b (L / 2)) < 2 * R + 4 * D) :
    HitsMid b L R y := by
  have hD := hX.D_pos; have h20 := hX.twenty_mul_le; have hR := hX.R_pos
  obtain ⟨_, hz⟩ := hb.nonempty_metricProj y; obtain ⟨u, hu, rfl⟩ := metricProj_subset _ _ hz
  have hlt := abs_lt.1 (hb.dist_proj_param_lt ⟨by linarith, by linarith⟩ hu hz hy)
  exact ⟨b u, hz, ⟨u, ⟨by linarith [hlt.1], by linarith [hlt.2]⟩, rfl⟩⟩

private lemma dist_mid_lt_of_hit {R D L : ℝ} (hX : IsThinSpace R D X) {b : ℝ → X} {y : X}
    (hb : IsMetricSegment b L) (hL : 200 * R ≤ L) (hh : HitsMid b L R y) :
    dist y (b (L / 2)) < 5 * R + D := by
  have hD := hX.D_pos; have h20 := hX.twenty_mul_le; have hR := hX.R_pos
  obtain ⟨_, hp, ⟨w, hw, rfl⟩⟩ := hh
  have hd1 := hX.dist_lt_of_mem_metricProj_segment hb (by linarith)
    ⟨by linarith [hw.1], by linarith [hw.2]⟩ hp
  have hd2 : dist (b w) (b (L / 2)) ≤ 5 * R := by
    rw [hb.dist_eq ⟨by linarith [hw.1], by linarith [hw.2]⟩ ⟨by linarith, by linarith⟩, abs_le]
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  linarith [dist_triangle y (b w) (b (L / 2))]

private lemma lip1_dist_le {f : ℝ → X} {a b u v : ℝ} (hf : LipschitzOnWith 1 f (Set.Icc a b))
    (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) (huv : u ≤ v) : dist (f u) (f v) ≤ v - u := by
  have h := hf.dist_le_mul u hu v hv
  rwa [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv)] at h

private lemma lipschitzOnWith_one_glue {f₁ f₂ : ℝ → X} {a c d : ℝ}
    (hf₁ : LipschitzOnWith 1 f₁ (Set.Icc a c)) (hf₂ : LipschitzOnWith 1 f₂ (Set.Icc c d))
    (hglue : f₁ c = f₂ c) :
    LipschitzOnWith 1 (fun t ↦ if t ≤ c then f₁ t else f₂ t) (Set.Icc a d) :=
  LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, abs_sub_comm]; exact this t ht s hs (le_of_not_ge hst)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
    by_cases htc : t ≤ c
    · simp only [hst.trans htc, htc, ↓reduceIte]
      exact lip1_dist_le hf₁ ⟨hs.1, hst.trans htc⟩ ⟨ht.1, htc⟩ hst
    push Not at htc; by_cases hsc : s ≤ c
    · simp only [hsc, not_le.2 htc, ↓reduceIte]
      have ha := lip1_dist_le hf₁ ⟨hs.1, hsc⟩ ⟨hs.1.trans hsc, le_rfl⟩ hsc
      have hb := lip1_dist_le hf₂ ⟨le_rfl, htc.le.trans ht.2⟩ ⟨htc.le, ht.2⟩ htc.le
      linarith [dist_triangle (f₁ s) (f₁ c) (f₂ t), hglue.symm ▸ hb]
    simp only [hsc, not_le.2 htc, ↓reduceIte]
    exact lip1_dist_le hf₂ ⟨le_of_not_ge hsc, hs.2⟩ ⟨htc.le, ht.2⟩ hst

private lemma addCircle_dist_eq_min {T u v : ℝ} (hT : 0 < T) (huv : u ≤ v) (hvu : v - u ≤ T) :
    dist (u : AddCircle T) (v : AddCircle T) = min (v - u) (T - (v - u)) := by
  rw [dist_eq_norm, norm_sub_rev, ← QuotientAddGroup.mk_sub]
  rcases le_or_gt (v - u) (T / 2) with hle | hgt
  · rw [(AddCircle.norm_coe_eq_abs_iff T hT.ne').2 (by
      rw [abs_of_pos hT, abs_of_nonneg (sub_nonneg.2 huv)]; exact hle),
      abs_of_nonneg (sub_nonneg.2 huv), min_eq_left (by linarith)]
  have hcoe : ((v - u : ℝ) : AddCircle T) = ((v - u - T : ℝ) : AddCircle T) := by
    rw [← addCircle_coe_add_period (T := T) (v - u - T), sub_add_cancel]
  rw [hcoe, (AddCircle.norm_coe_eq_abs_iff T hT.ne').2 (by
    rw [abs_of_pos hT, abs_of_nonpos (by linarith)]; linarith),
    abs_of_nonpos (by linarith), neg_sub, min_eq_right (by linarith)]

private lemma addCircle_dist_le_abs {T u v : ℝ} (hT : 0 < T) :
    dist (u : AddCircle T) (v : AddCircle T) ≤ |u - v| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq]
  have h0 := round_le (T⁻¹ * (u - v)) 0; rw [Int.cast_zero, sub_zero] at h0
  have hmul := mul_le_mul_of_nonneg_left h0 (abs_nonneg T)
  rwa [← abs_mul, ← abs_mul, mul_sub, mul_inv_cancel_left₀ hT.ne', mul_comm T (round _ : ℝ)] at hmul

private lemma exists_minimal_admissible_loop [CompactSpace X] {R D : ℝ} (hX : IsThinSpace R D X)
    {b : Fin 3 → ℝ → X} {Lb : Fin 3 → ℝ} (htri : ThinTri R b Lb) :
    ∃ T : ℝ, 500 * R < T ∧ ∃ φ : AddCircle T → X,
      (∀ x y : AddCircle T, dist (φ x) (φ y) ≤ dist x y) ∧ IsMinLoop R b Lb T ∧
      ∃ s : Fin 3 → ℝ, ∀ i : Fin 3, HitsMid (b i) (Lb i) R (φ (s i : AddCircle T)) := by
  obtain ⟨hb, hLb, hcyc, -, -, hmid_sep⟩ := htri
  have hD := hX.D_pos; have h20 := hX.twenty_mul_le; have hR := hX.R_pos
  let M₀ : ℝ := Lb 0 + Lb 1 + Lb 2
  have hM₀ : 0 < M₀ := by dsimp [M₀]; linarith [hLb 0, hLb 1, hLb 2]
  let Adm : Set (ℝ → X) := {ψ | LipschitzOnWith 1 ψ (Set.Icc 0 M₀) ∧ ψ 0 = ψ M₀ ∧
    ∀ i, ∃ t ∈ Set.Icc 0 M₀, HitsMid (b i) (Lb i) R (ψ t)}
  have hAdm_ne : Adm.Nonempty := by
    let ψ₀ : ℝ → X := fun t ↦ if t ≤ Lb 0 then b 0 t
      else if t ≤ Lb 0 + Lb 1 then b 1 (t - Lb 0) else b 2 (t - (Lb 0 + Lb 1))
    have hsh : ∀ {r : ℝ → X} {L c : ℝ}, IsMetricSegment r L →
        LipschitzOnWith 1 (fun t ↦ r (t - c)) (Set.Icc c (c + L)) := fun hr ↦
      LipschitzOnWith.of_dist_le_mul fun _ hs _ ht ↦ by
        rw [hr.dist_eq ⟨by linarith [hs.1], by linarith [hs.2]⟩
          ⟨by linarith [ht.1], by linarith [ht.2]⟩, sub_sub_sub_cancel_right, NNReal.coe_one,
          one_mul, Real.dist_eq]
    have hmid : ∀ k : Fin 3, HitsMid (b k) (Lb k) R (b k (Lb k / 2)) := fun k ↦
      ball_hit_middle hX (hb k) (hLb k) (by rw [dist_self]; linarith)
    refine ⟨ψ₀, lipschitzOnWith_one_glue (hb 0).lipschitzOnWith
        (lipschitzOnWith_one_glue (hsh (c := Lb 0) (hb 1)) (hsh (c := Lb 0 + Lb 1) (hb 2))
          (by rw [add_sub_cancel_left, sub_self]; exact hcyc 1))
        (by split_ifs <;> first | linarith [hLb 1] | (rw [sub_self]; exact hcyc 0)),
      (by dsimp [ψ₀, M₀]; split_ifs <;>
        first | linarith [hLb 0, hLb 1, hLb 2] | (rw [add_sub_cancel_left]; exact (hcyc 2).symm)),
      fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨Lb 0 / 2, ⟨by linarith [hLb 0], by dsimp [M₀]; linarith [hLb 0, hLb 1, hLb 2]⟩,
        by dsimp [ψ₀]; split_ifs <;> first | linarith [hLb 0] | exact hmid 0⟩
    · exact ⟨Lb 0 + Lb 1 / 2, ⟨by linarith [hLb 0, hLb 1], by dsimp [M₀]; linarith [hLb 1, hLb 2]⟩,
        (by dsimp [ψ₀]; split_ifs <;>
          first | linarith [hLb 1] | (rw [add_sub_cancel_left]; exact hmid 1))⟩
    · exact ⟨Lb 0 + Lb 1 + Lb 2 / 2, ⟨by linarith [hLb 0, hLb 1, hLb 2],
        by dsimp [M₀]; linarith [hLb 2]⟩, (by dsimp [ψ₀]; split_ifs <;>
          first | linarith [hLb 1, hLb 2] | (rw [add_sub_cancel_left]; exact hmid 2))⟩
  have hlip_var : ∀ {S : ℝ} {η : ℝ → X}, 0 ≤ S → LipschitzOnWith 1 η (Set.Icc 0 S) →
      eVariationOn η (Set.Icc 0 S) ≤ ENNReal.ofReal S := fun _ hη ↦ by
    simpa [eVariationOn_id_Icc] using hη.comp_eVariationOn_le (mapsTo_id (Set.Icc 0 _))
  set E : ℝ≥0∞ := sInf ((fun ψ ↦ eVariationOn ψ (Set.Icc 0 M₀)) '' Adm)
  have hE_le : E ≤ ENNReal.ofReal M₀ :=
    let ⟨_, h⟩ := hAdm_ne; (sInf_le (mem_image_of_mem _ h)).trans (hlip_var hM₀.le h.1)
  have hE_ne_top : E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE_le
  choose ψseq hψseq_adm hψseq_var using fun n : ℕ ↦ show ∃ ψ ∈ Adm,
      eVariationOn ψ (Set.Icc 0 M₀) ≤ E + (1 : ℝ≥0∞) / (n + 1 : ℕ) from
    let ⟨_, ⟨ψ, hψ, rfl⟩, hle⟩ := sInf_lt_iff.1 (ENNReal.lt_add_right hE_ne_top
      (ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top (n + 1 : ℕ))).ne')
    ⟨ψ, hψ, hle.le⟩
  obtain ⟨σ, hσ_mono, u, hu_tend, hu_edist⟩ := TauCeti.tendsto_subseq_of_limsup_edist_le
    (T := Set.Icc (0 : ℝ) M₀) (X := X) (l := nhds) (v := fun k t ↦ ψseq k t.1)
    (K := fun _ ↦ Set.univ) (ω := fun s t ↦ edist s t)
    (fun _ _ _ _ hv hw ↦ ge_of_eq (hv.edist hw).liminf_eq) (fun _ _ ↦ mem_univ _)
    (fun _ _ hw ↦ let ⟨y, _, φ, hφ, hy⟩ := isCompact_univ.tendsto_subseq hw; ⟨y, φ, hφ, hy⟩)
    (fun s t ↦ limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun k ↦ by
      simpa [Subtype.edist_eq] using (hψseq_adm k).1 s.2 t.2))
    (fun t ↦ by simpa only [id_eq, edist_self] using
      ((continuous_const (y := t)).edist continuous_id).continuousAt (x := t) |>.tendsto)
  let ψ_lim : ℝ → X := fun t ↦ u (Set.projIcc 0 M₀ hM₀.le t)
  have hψ_tend : ∀ t ∈ Set.Icc 0 M₀, Tendsto (fun n ↦ ψseq (σ n) t) atTop (𝓝 (ψ_lim t)) :=
    fun t ht ↦ by simpa [ψ_lim, Set.projIcc_of_mem hM₀.le ht] using hu_tend ⟨t, ht⟩
  have hψ_lip : LipschitzOnWith 1 ψ_lim (Set.Icc 0 M₀) := fun s hs t ht ↦ by
    simpa only [ENNReal.coe_one, one_mul, ψ_lim, Set.projIcc_of_mem hM₀.le hs,
      Set.projIcc_of_mem hM₀.le ht, Subtype.edist_eq] using hu_edist ⟨s, hs⟩ ⟨t, ht⟩
  have hψ_cl : ψ_lim 0 = ψ_lim M₀ := tendsto_nhds_unique (hψ_tend 0 ⟨le_rfl, hM₀.le⟩)
    ((hψ_tend M₀ ⟨hM₀.le, le_rfl⟩).congr fun n ↦ ((hψseq_adm (σ n)).2.1).symm)
  have hψ_hits : ∀ i : Fin 3, ∃ t ∈ Set.Icc 0 M₀, HitsMid (b i) (Lb i) R (ψ_lim t) := fun i ↦ by
    choose tseq ht_Icc ht_hit using fun n ↦ (hψseq_adm (σ n)).2.2 i
    obtain ⟨t_lim, ht_lim, ρ, hρ_mono, htρ⟩ := isCompact_Icc.tendsto_subseq ht_Icc
    have hval : Tendsto (fun k ↦ ψseq (σ (ρ k)) (tseq (ρ k))) atTop (𝓝 (ψ_lim t_lim)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [Metric.tendsto_nhds.1 htρ (ε / 2) (half_pos hε), Metric.tendsto_nhds.1
        ((hψ_tend t_lim ht_lim).comp hρ_mono.tendsto_atTop) (ε / 2) (half_pos hε)] with k hk1 hk2
      have hlip := (hψseq_adm (σ (ρ k))).1.dist_le_mul _ (ht_Icc (ρ k)) t_lim ht_lim
      rw [NNReal.coe_one, one_mul] at hlip; simp only [Function.comp_apply] at hk1 hk2
      linarith [dist_triangle (ψseq (σ (ρ k)) (tseq (ρ k))) (ψseq (σ (ρ k)) t_lim) (ψ_lim t_lim)]
    have hsub := Icc_subset_Icc (show 0 ≤ Lb i / 2 - 5 * R by linarith [hLb i])
      (show Lb i / 2 + 5 * R ≤ Lb i by linarith [hLb i])
    exact ⟨t_lim, ht_lim, (isClosed_setOf_nonempty_metricProj_inter_of_isCompact
      (isCompact_Icc.image_of_continuousOn ((hb i).continuousOn.mono hsub))
      (image_mono hsub)).mem_of_tendsto hval (Eventually.of_forall fun k ↦ ht_hit (ρ k))⟩
  have hψ_var : eVariationOn ψ_lim (Set.Icc 0 M₀) = E := by
    have hlim : Tendsto (fun n : ℕ ↦ E + (1 : ℝ≥0∞) / (σ n + 1 : ℕ)) atTop (𝓝 E) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := E)).add
        (((ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).comp
          hσ_mono.tendsto_atTop).congr fun n ↦ by simp [one_div])
    exact le_antisymm ((TauCeti.eVariationOn_le_liminf_of_eventually_le
      (Eventually.of_forall fun n ↦ hψseq_var (σ n)) hψ_tend).trans hlim.liminf_eq.le)
      (sInf_le (mem_image_of_mem _ ⟨hψ_lip, hψ_cl, hψ_hits⟩))
  have hBV : BoundedVariationOn ψ_lim (Set.Icc 0 M₀) := by
    rw [BoundedVariationOn, hψ_var]; exact hE_ne_top
  let T : ℝ := (eVariationOn ψ_lim (Set.Icc 0 M₀)).toReal
  have hT_le_M₀ : T ≤ M₀ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hψ_var.symm ▸ hE_le)).trans_eq (ENNReal.toReal_ofReal hM₀.le)
  obtain ⟨g, hg_lip, hg_fac, -⟩ := hBV.exists_arclength_factorization hψ_lip.continuousOn hM₀.le
  have hg_cl : g 0 = g T := by
    have h0 : g 0 = ψ_lim 0 := by
      simpa only [Function.comp_apply, variationOnFromTo.self] using hg_fac (left_mem_Icc.2 hM₀.le)
    have hT : g T = ψ_lim M₀ := by
      simpa only [Function.comp_apply, variationOnFromTo.eq_of_le _ _ hM₀.le, inter_self, T]
        using hg_fac (right_mem_Icc.2 hM₀.le)
    exact h0.trans (hψ_cl.trans hT.symm)
  choose t_hit ht_Icc ht_hit using hψ_hits
  let s : Fin 3 → ℝ := fun i ↦ variationOnFromTo ψ_lim (Set.Icc 0 M₀) 0 (t_hit i)
  have hs_Icc : ∀ i, s i ∈ Set.Icc 0 T := fun i ↦
    (hBV.image_variationOnFromTo_Icc hψ_lip.continuousOn hM₀.le) ▸ mem_image_of_mem _ (ht_Icc i)
  have hgs_hit : ∀ i, HitsMid (b i) (Lb i) R (g (s i)) := fun i ↦ by
    have heq : g (s i) = ψ_lim (t_hit i) := hg_fac (ht_Icc i)
    rw [heq]; exact ht_hit i
  have hgs_sep : ∀ i j : Fin 3, i ≠ j → 179 * R < dist (g (s i)) (g (s j)) := fun i j hij ↦ by
    have htri := dist_triangle4 (b i (Lb i / 2)) (g (s i)) (g (s j)) (b j (Lb j / 2))
    rw [dist_comm (b i _) (g _)] at htri
    linarith [dist_mid_lt_of_hit hX (hb i) (hLb i) (hgs_hit i),
      dist_mid_lt_of_hit hX (hb j) (hLb j) (hgs_hit j), hmid_sep i j hij, hLb i, hLb j]
  have hg_circ : ∀ {u v : ℝ}, u ∈ Set.Icc 0 T → v ∈ Set.Icc 0 T → u ≤ v →
      dist (g u) (g v) ≤ min (v - u) (T - (v - u)) := fun {u v} hu hv huv ↦ by
    have hT0 : 0 ≤ T := ENNReal.toReal_nonneg
    refine le_min (lip1_dist_le hg_lip hu hv huv) ?_
    have h1 := lip1_dist_le hg_lip ⟨le_rfl, hT0⟩ hu hu.1
    have h2 := lip1_dist_le hg_lip hv ⟨hT0, le_rfl⟩ hv.2
    rw [dist_comm] at h1; rw [dist_comm, ← hg_cl] at h2; linarith [dist_triangle (g u) (g 0) (g v)]
  have hT_gt : 500 * R < T := by
    have hp : ∀ {i j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k → s i ≤ s j → s j ≤ s k → 500 * R < T :=
      fun {i j k} hij hjk hik h1 h2 ↦ by
        linarith [hgs_sep i j hij, hgs_sep j k hjk, hgs_sep i k hik,
          (hg_circ (hs_Icc i) (hs_Icc j) h1).trans (min_le_left _ _),
          (hg_circ (hs_Icc j) (hs_Icc k) h2).trans (min_le_left _ _),
          (hg_circ (hs_Icc i) (hs_Icc k) (h1.trans h2)).trans (min_le_right _ _)]
    rcases le_total (s 0) (s 1) with a | a <;> rcases le_total (s 1) (s 2) with b | b <;>
      rcases le_total (s 0) (s 2) with c | c
    all_goals first
      | exact hp (by decide) (by decide) (by decide) a b
      | exact hp (by decide) (by decide) (by decide) c b
      | exact hp (by decide) (by decide) (by decide) c a
      | exact hp (by decide) (by decide) (by decide) a c
      | exact hp (by decide) (by decide) (by decide) b c
      | exact hp (by decide) (by decide) (by decide) b a
  have hT_pos : 0 < T := by linarith
  let _ : Fact (0 < T) := ⟨hT_pos⟩; let φ : AddCircle T → X := AddCircle.liftIco T 0 g
  have hφ_Icc : ∀ t ∈ Set.Icc 0 T, φ (t : AddCircle T) = g t := fun t ht ↦
    (lt_or_eq_of_le ht.2).elim
      (fun hlt ↦ AddCircle.liftIco_coe_apply (p := T) (a := 0) (f := g) ⟨ht.1, by rwa [zero_add]⟩)
      (fun heq ↦ by rw [heq, AddCircle.coe_period, ← QuotientAddGroup.mk_zero, ← hg_cl]
                    exact AddCircle.liftIco_coe_apply (p := T) (a := 0) ⟨le_rfl, by rwa [zero_add]⟩)
  have hφ_lip : ∀ x y : AddCircle T, dist (φ x) (φ y) ≤ dist x y := fun x y ↦ by
    obtain ⟨u, hu, rfl⟩ := addCircle_exists_Ico hT_pos x
    obtain ⟨v, hv, rfl⟩ := addCircle_exists_Ico hT_pos y
    wlog huv : u ≤ v generalizing u v
    · rw [dist_comm, dist_comm (u : AddCircle T)]; exact this v hv u hu (le_of_not_ge huv)
    rw [hφ_Icc u ⟨hu.1, hu.2.le⟩, hφ_Icc v ⟨hv.1, hv.2.le⟩,
      addCircle_dist_eq_min hT_pos huv (by linarith [hu.1, hv.2])]
    exact hg_circ ⟨hu.1, hu.2.le⟩ ⟨hv.1, hv.2.le⟩ huv
  have hmin : IsMinLoop R b Lb T := fun S η hS hη_lip hη_cl hη_hits ↦ by
    rcases le_or_gt M₀ S with hMS | hSM; · exact hT_le_M₀.trans hMS
    let η' : ℝ → X := fun t ↦ η (min t S)
    have hη'_adm : η' ∈ Adm := ⟨LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ by
        have h := hη_lip.dist_le_mul _ ⟨le_min ht₁.1 hS, min_le_right _ _⟩
          _ ⟨le_min ht₂.1 hS, min_le_right _ _⟩
        rw [NNReal.coe_one, one_mul, Real.dist_eq] at h ⊢
        exact h.trans ((abs_min_sub_min_le_max t₁ S t₂ S).trans (by simp)),
      by dsimp [η']; rw [min_eq_left hS, min_eq_right hSM.le]; exact hη_cl, fun i ↦
        let ⟨u, hu, hhit⟩ := hη_hits i
        ⟨u, ⟨hu.1, hu.2.trans hSM.le⟩, by simpa [η', min_eq_left hu.2] using hhit⟩⟩
    have hvar_η' : eVariationOn η' (Set.Icc 0 M₀) ≤ ENNReal.ofReal S := by
      have h1 := eVariationOn.Icc_add_Icc η' (s := Set.univ) hS hSM.le (mem_univ S)
      have hc : eVariationOn η' (Set.Icc S M₀) = 0 :=
        eVariationOn.constant_on fun _ ⟨_, hx, e1⟩ _ ⟨_, hy, e2⟩ ↦ by
          rw [← e1, ← e2]; simp [η', min_eq_right hx.1, min_eq_right hy.1]
      simp only [univ_inter] at h1
      rw [← h1, hc, add_zero, eVariationOn.eq_of_eqOn (f' := η) fun t ht ↦ by
        simp [η', min_eq_left ht.2]]
      exact hlip_var hS hη_lip
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top <|
      hψ_var.symm ▸ (sInf_le (mem_image_of_mem _ hη'_adm)).trans hvar_η').trans_eq
      (ENNReal.toReal_ofReal hS)
  exact ⟨T, hT_gt, φ, hφ_lip, hmin, s, fun i ↦ by rw [hφ_Icc (s i) (hs_Icc i)]; exact hgs_hit i⟩

private lemma shortcut_loop_length_ge {R T a b Lη : ℝ} {φ : AddCircle T → X} {η : ℝ → X}
    {b_seg : Fin 3 → ℝ → X} {Lb : Fin 3 → ℝ} (hT : 0 < T)
    (hφ_lip : ∀ x y : AddCircle T, dist (φ x) (φ y) ≤ dist x y) (hmin : IsMinLoop R b_seg Lb T)
    (hab : a ≤ b) (hba : b - a ≤ T) (hLη : 0 ≤ Lη) (hη_lip : LipschitzOnWith 1 η (Set.Icc 0 Lη))
    (hη0 : η 0 = φ (a : AddCircle T)) (hη1 : η Lη = φ (b : AddCircle T)) :
    ((∀ i : Fin 3, ∃ x ∈ η '' Set.Icc 0 Lη ∪ (fun t : ℝ ↦ φ (t : AddCircle T)) '' Set.Icc b (a + T),
        HitsMid (b_seg i) (Lb i) R x) → b - a ≤ Lη) ∧
    ((∀ i : Fin 3, ∃ x ∈ η '' Set.Icc 0 Lη ∪ (fun t : ℝ ↦ φ (t : AddCircle T)) '' Set.Icc a b,
        HitsMid (b_seg i) (Lb i) R x) → T - (b - a) ≤ Lη) := by
  have hglue : ∀ (sg L₂ : ℝ), (sg = 1 ∨ sg = -1) → 0 ≤ L₂ →
      φ ((b + sg * L₂ : ℝ) : AddCircle T) = φ (a : AddCircle T) →
      (∀ i : Fin 3, ∃ x ∈ η '' Set.Icc 0 Lη ∪
          (fun u : ℝ ↦ φ ((b + sg * u : ℝ) : AddCircle T)) '' Set.Icc 0 L₂,
        HitsMid (b_seg i) (Lb i) R x) → T ≤ Lη + L₂ := fun sg L₂ hsg hL₂ hend hhit ↦ by
    let ψ : ℝ → X := fun t ↦ if t ≤ Lη then η t else φ ((b + sg * (t - Lη) : ℝ) : AddCircle T)
    refine hmin (Lη + L₂) ψ (by linarith) (lipschitzOnWith_one_glue hη_lip
      (LipschitzOnWith.of_dist_le_mul fun s _ t _ ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq]
        refine (hφ_lip _ _).trans <| (addCircle_dist_le_abs hT).trans ?_
        rw [show b + sg * (s - Lη) - (b + sg * (t - Lη)) = sg * (s - t) by ring, abs_mul]
        rcases hsg with rfl | rfl <;> simp) (by rw [sub_self, mul_zero, add_zero]; exact hη1)) ?_
      fun i ↦ by
        obtain ⟨x, ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩, hp⟩ := hhit i
        · exact ⟨u, ⟨hu.1, by linarith [hu.2]⟩, by simpa [ψ, hu.2] using hp⟩
        · rcases eq_or_lt_of_le hu.1 with rfl | hupos
          · exact ⟨Lη, ⟨hLη, by linarith⟩, by simpa [ψ, le_rfl, hη1] using hp⟩
          · exact ⟨Lη + u, ⟨by linarith, by linarith [hu.2]⟩,
              by simpa [ψ, not_le.2 (show Lη < Lη + u by linarith)] using hp⟩
    dsimp [ψ]; simp only [hLη, ↓reduceIte]
    rcases eq_or_lt_of_le hL₂ with rfl | hpos
    · simp only [add_zero, le_rfl, ↓reduceIte, hη0, hη1]; simpa using hend.symm
    · simp only [not_le.2 (show Lη < Lη + L₂ by linarith), ↓reduceIte, add_sub_cancel_left, hη0]
      rw [← QuotientAddGroup.mk_add, hend]
  exact ⟨fun hhit ↦ by
      linarith [hglue 1 (a + T - b) (Or.inl rfl) (by linarith)
        (by rw [one_mul, show b + (a + T - b) = a + T by ring, addCircle_coe_add_period]) fun i ↦
          let ⟨x, hx, hp⟩ := hhit i; hx.elim (fun h ↦ ⟨x, Or.inl h, hp⟩) fun ⟨t, ht, h⟩ ↦
            ⟨x, Or.inr ⟨t - b, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp [← h]⟩, hp⟩],
    fun hhit ↦ by
      linarith [hglue (-1) (b - a) (Or.inr rfl) (by linarith)
        (by rw [show b + -1 * (b - a) = a by ring]) fun i ↦
          let ⟨x, hx, hp⟩ := hhit i; hx.elim (fun h ↦ ⟨x, Or.inl h, hp⟩) fun ⟨t, ht, h⟩ ↦
            ⟨x, Or.inr ⟨b - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by ring_nf; exact h⟩, hp⟩]⟩

private lemma isMetricSegment_of_addCircle_ge {T a b : ℝ} {φ : AddCircle T → X} (hT : 0 < T)
    (hφ_lip : ∀ x y : AddCircle T, dist (φ x) (φ y) ≤ dist x y) (hab : a ≤ b)
    (hge : b - a ≤ dist (φ (a : AddCircle T)) (φ (b : AddCircle T))) :
    IsMetricSegment (fun s ↦ φ ((a + s : ℝ) : AddCircle T)) (b - a) :=
  isMetricSegment_iff.2 ⟨sub_nonneg.2 hab, fun s hs t ht ↦ by
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, abs_sub_comm]; exact this t ht s hs (le_of_not_ge hst)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
    have hle : ∀ u v : ℝ, u ≤ v → dist (φ ((a + u : ℝ) : AddCircle T))
        (φ ((a + v : ℝ) : AddCircle T)) ≤ v - u := fun u v huv ↦ (hφ_lip _ _).trans <|
      (addCircle_dist_le_abs hT).trans <| by
        rw [add_sub_add_left_eq_sub, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv)]
    have h1 := hle 0 s hs.1; rw [add_zero, sub_zero] at h1
    have h3 := hle t (b - a) ht.2; rw [add_sub_cancel] at h3
    linarith [hle s t hst, dist_triangle4 (φ (a : AddCircle T)) (φ ((a + s : ℝ) : AddCircle T))
      (φ ((a + t : ℝ) : AddCircle T)) (φ (b : AddCircle T))]⟩

private lemma orient_minimal_loop {T : ℝ} {φ : AddCircle T → X} {s : Fin 3 → ℝ} (hT : 0 < T)
    (hdist_pos : ∀ i j : Fin 3, i ≠ j → 0 < dist (φ (s i : AddCircle T)) (φ (s j : AddCircle T))) :
    ∃ (e : AddCircle T ≃ᵢ AddCircle T) (t₁ t₂ : ℝ), 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < T ∧
      φ (e (0 : AddCircle T)) = φ (s 0 : AddCircle T) ∧
      φ (e (t₁ : AddCircle T)) = φ (s 1 : AddCircle T) ∧
      φ (e (t₂ : AddCircle T)) = φ (s 2 : AddCircle T) := by
  let shift : AddCircle T ≃ᵢ AddCircle T := IsometryEquiv.addRight (s 0 : AddCircle T)
  choose u hu_Ico hu_coe using
    fun i : Fin 3 ↦ addCircle_exists_Ico hT ((s i - s 0 : ℝ) : AddCircle T)
  have hu_eq : ∀ i, shift (u i : AddCircle T) = (s i : AddCircle T) := fun i ↦ by
    simp only [shift, IsometryEquiv.addRight_apply, hu_coe, ← QuotientAddGroup.mk_add,
      sub_add_cancel]
  have hpos : ∀ {i : Fin 3}, (0 : Fin 3) ≠ i → 0 < u i := fun {i} hne ↦
    lt_of_le_of_ne (hu_Ico i).1 fun h0 ↦ (lt_irrefl (0 : ℝ)) <| by
      have h := hdist_pos 0 i hne
      rwa [show (s i : AddCircle T) = (s 0 : AddCircle T) by rw [← hu_eq i, ← h0]; simp [shift],
        dist_self] at h
  have hu_ne : u 1 ≠ u 2 := fun h12 ↦ (lt_irrefl (0 : ℝ)) <| by
    have h := hdist_pos 1 2 (by decide)
    rwa [show (s 1 : AddCircle T) = (s 2 : AddCircle T) by rw [← hu_eq 1, h12, hu_eq 2],
      dist_self] at h
  have hneg : ∀ x : ℝ, -((T - x : ℝ) : AddCircle T) = (x : AddCircle T) := fun x ↦ by
    rw [← QuotientAddGroup.mk_neg, show -(T - x) = x + (-T) by ring, QuotientAddGroup.mk_add,
      QuotientAddGroup.mk_neg, AddCircle.coe_period, neg_zero, add_zero]
  rcases lt_or_gt_of_ne hu_ne with h12 | h21
  · exact ⟨shift, u 1, u 2, hpos (by decide), h12, (hu_Ico 2).2, by simp [shift],
      congrArg φ (hu_eq 1), congrArg φ (hu_eq 2)⟩
  · exact ⟨(IsometryEquiv.neg (AddCircle T)).trans shift, T - u 1, T - u 2,
      sub_pos.2 (hu_Ico 1).2, by linarith, by linarith [hpos (i := 2) (by decide)], by simp [shift],
      by simp only [IsometryEquiv.trans_apply, IsometryEquiv.neg_apply, hneg, hu_eq],
      by simp only [IsometryEquiv.trans_apply, IsometryEquiv.neg_apply, hneg, hu_eq]⟩

private noncomputable abbrev arcSeg {T : ℝ} (φ : AddCircle T → X) (t₁ t₂ : ℝ) (i : Fin 3) :
    ℝ → X := fun u ↦ φ ((![0, t₁, t₂] i + u : ℝ) : AddCircle T)

private noncomputable abbrev arcLen (T t₁ t₂ : ℝ) (i : Fin 3) : ℝ := ![t₁, t₂, T] i - ![0, t₁, t₂] i

private lemma fin3_tn_eq {T t₁ t₂ : ℝ} (i : Fin 3) :
    ((![t₁, t₂, T] i : ℝ) : AddCircle T) = ((![0, t₁, t₂] (i + 1) : ℝ) : AddCircle T) := by
  fin_cases i <;> simp [AddCircle.coe_period]

private lemma fin3_sum_arc {T t₁ t₂ : ℝ} (i : Fin 3) :
    arcLen T t₁ t₂ i + arcLen T t₁ t₂ (i + 1) + arcLen T t₁ t₂ (i + 2) = T := by
  fin_cases i <;> dsimp [arcLen] <;> ring

private lemma minimal_loop_step1 [TauCeti.IsGeodesicSpace X] {R D T t₁ t₂ : ℝ}
    (hX : IsThinSpace R D X) {b : Fin 3 → ℝ → X} {Lb : Fin 3 → ℝ} (htri : ThinTri R b Lb)
    (hT : 500 * R < T) {φ : AddCircle T → X}
    (hφ_lip : ∀ x y : AddCircle T, dist (φ x) (φ y) ≤ dist x y) (hmin : IsMinLoop R b Lb T)
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ < T)
    (hhit : ∀ i : Fin 3, HitsMid (b i) (Lb i) R (φ ((![0, t₁, t₂] i : ℝ) : AddCircle T))) :
    ∃ w : Fin 3 → ℝ,
      (∀ i, w i ∈ Set.Icc (Lb i / 2 - 5 * R) (Lb i / 2 + 5 * R) ∧
        b i (w i) ∈ metricProj (b i '' Set.Icc 0 (Lb i)) (φ ((![0, t₁, t₂] i : ℝ) : AddCircle T))) ∧
      (∀ i, IsMetricSegment (arcSeg φ t₁ t₂ i) (arcLen T t₁ t₂ i)) ∧
      (∀ i, IsNet (b i) (Lb i) (w i) (Lb i - R) D
        (arcSeg φ t₁ t₂ i '' Set.Icc 0 (arcLen T t₁ t₂ i))) ∧
      (∀ i, IsNet (b (i + 1)) (Lb (i + 1)) R (w (i + 1)) D
        (arcSeg φ t₁ t₂ i '' Set.Icc 0 (arcLen T t₁ t₂ i))) := by
  obtain ⟨hb, hLb, hcyc, hcoll, hvsep, -⟩ := htri
  let tc : Fin 3 → ℝ := ![0, t₁, t₂]; let tn : Fin 3 → ℝ := ![t₁, t₂, T]
  let Φ : ℝ → X := fun t ↦ φ (t : AddCircle T)
  have hD := hX.D_pos; have h20 := hX.twenty_mul_le; have hR := hX.R_pos
  have hT_pos : 0 < T := by linarith
  have htn : ∀ k, (tn k : AddCircle T) = (tc (k + 1) : AddCircle T) := fin3_tn_eq
  have htc_lt : ∀ i, tc i < tn i := fun i ↦ by fin_cases i <;> dsimp [tc, tn] <;> linarith
  have htn_le : ∀ i, tn i - tc i ≤ T := fun i ↦ by fin_cases i <;> dsimp [tc, tn] <;> linarith
  choose w hw_Icc hw_proj using fun i : Fin 3 ↦ let ⟨_, hp, ⟨w, hw, e⟩⟩ := hhit i
    (⟨w, hw, e ▸ hp⟩ : ∃ w ∈ Set.Icc (Lb i / 2 - 5 * R) (Lb i / 2 + 5 * R),
      b i w ∈ metricProj (b i '' Set.Icc 0 (Lb i)) (Φ (tc i)))
  have hcm : ∀ i, dist (Φ (tc i)) (b i (Lb i / 2)) < 5 * R + D := fun i ↦
    dist_mid_lt_of_hit hX (hb i) (hLb i) (hhit i)
  have harc_seg : ∀ i, IsMetricSegment (arcSeg φ t₁ t₂ i) (arcLen T t₁ t₂ i) := fun i ↦ by
    obtain ⟨η, hη, hη0, hη1⟩ := exists_isMetricSegment_endpoints (Φ (tc i)) (Φ (tn i))
    refine isMetricSegment_of_addCircle_ge hT_pos hφ_lip (htc_lt i).le
      ((shortcut_loop_length_ge hT_pos hφ_lip hmin (htc_lt i).le (htn_le i)
        dist_nonneg hη.lipschitzOnWith hη0 hη1).1 fun j ↦ ?_)
    by_cases hle : tn i ≤ tc j
    · refine ⟨Φ (tc j), Or.inr ⟨tc j, ⟨hle, ?_⟩, rfl⟩, hhit j⟩
      fin_cases i <;> fin_cases j <;> dsimp [tc, tn] at hle ⊢ <;> linarith
    · refine ⟨Φ (tc j + T), Or.inr ⟨tc j + T, ⟨?_, ?_⟩, rfl⟩,
        by dsimp [Φ]; rw [AddCircle.coe_period, add_zero]; exact hhit j⟩ <;>
        fin_cases i <;> fin_cases j <;> dsimp [tc, tn] at hle ⊢ <;> linarith
  have hinf_ge : ∀ i j : Fin 3, i ≠ j →
      D ≤ Metric.infDist (Φ (tc j)) (b i '' Set.Icc 0 (Lb i)) := fun i j hij ↦ by
    by_contra hlt; push Not at hlt
    obtain ⟨_, ⟨u, hu, rfl⟩, hdu⟩ := (Metric.infDist_lt_iff (s := b i '' Set.Icc 0 (Lb i))
      ⟨b i 0, ⟨0, ⟨le_rfl, (hb i).nonneg⟩, rfl⟩⟩).1 hlt
    have hdwj := hX.dist_lt_of_mem_metricProj_segment (hb j) (by linarith [hLb j])
      ⟨by linarith [(hw_Icc j).1, hLb j], by linarith [(hw_Icc j).2, hLb j]⟩ (hw_proj j)
    obtain ⟨z, hz⟩ := (hb i).nonempty_metricProj (b j (w j))
    have hdz1 := (mem_metricProj_iff.1 hz).2.le.trans (infDist_le_dist_of_mem ⟨u, hu, rfl⟩)
    have hdz2 := dist_triangle (b j (w j)) (Φ (tc j)) (b i u)
    rw [dist_comm (b j (w j)) (Φ _)] at hdz2
    have hzd1 : dist (b j (Lb j / 2)) (b j (w j)) ≤ 5 * R := by
      rw [(hb j).dist_eq ⟨by linarith [hLb j], by linarith [hLb j]⟩
        ⟨by linarith [(hw_Icc j).1, hLb j], by linarith [(hw_Icc j).2, hLb j]⟩, abs_le]
      exact ⟨by linarith [(hw_Icc j).2], by linarith [(hw_Icc j).1]⟩
    have hzd2 := dist_triangle (b j (Lb j / 2)) (b j (w j)) z
    have hv_far : ∀ e, (e = b i 0 ∨ e = b i (Lb i)) → 100 * R ≤ dist (b j (Lb j / 2)) e := by
      have hvs : 290 * R ≤ dist (b j (Lb j / 2)) (b (j + 2) 0) := by
        rw [dist_comm]; linarith [hvsep j, le_min (hLb (j + 1)) (hLb (j + 2)), hLb j]
      rintro e he
      rcases (by revert hij; fin_cases i <;> fin_cases j <;> decide : i = j + 1 ∨ i = j + 2)
        with rfl | rfl <;> rcases he with rfl | rfl
      · rw [← hcyc j, (hb j).dist_midpoint_endpoints.2]; linarith [hLb j]
      · rw [hcyc (j + 1), fin3_add2]; linarith
      · linarith
      · rw [hcyc (j + 2), fin3_add3, (hb j).dist_midpoint_endpoints.1]; linarith [hLb j]
    rcases hcoll i j hij (mem_metricProjImage_iff.2 ⟨b j (w j),
        ⟨w j, ⟨by linarith [(hw_Icc j).1, hLb j], by linarith [(hw_Icc j).2, hLb j]⟩, rfl⟩, hz⟩)
      with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · have ht0 := (hb i).dist_eq_sub ⟨le_rfl, (hb i).nonneg⟩ ⟨ht.1, by linarith [ht.2, hLb i]⟩ ht.1
      rw [dist_comm] at ht0
      linarith [dist_triangle (b j (Lb j / 2)) (b i t) (b i 0), hv_far _ (Or.inl rfl), ht.2]
    · have htL := (hb i).dist_eq_sub ⟨by linarith [ht.1, hLb i], ht.2⟩ ⟨(hb i).nonneg, le_rfl⟩ ht.2
      linarith [dist_triangle (b j (Lb j / 2)) (b i t) (b i (Lb i)), hv_far _ (Or.inr rfl), ht.1]
  have harc_ub : ∀ i, tn i - tc i < Lb i / 2 + Lb (i + 1) / 2 + 10 * R + 2 * D := fun i ↦ by
    have heq : tn i - tc i = dist (Φ (tc i)) (Φ (tc (i + 1))) := by
      simpa [arcSeg, arcLen, Φ, tc, tn, htn i] using (harc_seg i).dist_endpoints.symm
    have ht1 := dist_triangle4 (Φ (tc i)) (b i (Lb i / 2)) (b i (Lb i)) (b (i + 1) (Lb (i + 1) / 2))
    have ht2 := dist_triangle (Φ (tc i)) (b (i + 1) (Lb (i + 1) / 2)) (Φ (tc (i + 1)))
    rw [(hb i).dist_midpoint_endpoints.2, hcyc i, dist_comm (b (i + 1) 0),
      (hb (i + 1)).dist_midpoint_endpoints.1] at ht1
    rw [dist_comm (b (i + 1) _)] at ht2; linarith [hcm i, hcm (i + 1)]
  have hno_opp : ∀ (i : Fin 3) {v : ℝ} {e : X}, v ∈ Set.Icc 0 (tn i - tc i) →
      dist e (Φ (tc i + v)) < R + 7 * D → Lb i / 2 + Lb (i + 1) / 2 + 190 * R ≤
        dist (b i (Lb i / 2)) e + dist e (b (i + 1) (Lb (i + 1) / 2)) → False :=
    fun i {v e} hv hde hsum_e ↦ by
      have h1 := (harc_seg i).dist_eq_sub ⟨le_rfl, (harc_seg i).nonneg⟩ hv hv.1
      have h2 := (harc_seg i).dist_eq_sub hv ⟨(harc_seg i).nonneg, le_rfl⟩ hv.2
      simp only [arcSeg, arcLen, add_zero, add_sub_cancel] at h1 h2
      rw [show ((![t₁, t₂, T] i : ℝ) : AddCircle T) = (tc (i + 1) : AddCircle T) from htn i] at h2
      have ht1 := dist_triangle4 (b i (Lb i / 2)) (Φ (tc i)) (Φ (tc i + v)) e
      have ht2 := dist_triangle4 e (Φ (tc i + v)) (Φ (tc (i + 1))) (b (i + 1) (Lb (i + 1) / 2))
      rw [dist_comm (b i _) (Φ _), dist_comm (Φ (tc i + v)) e] at ht1
      linarith [hcm i, hcm (i + 1), harc_ub i]
  have hcol_pt : ∀ {i j : Fin 3}, i ≠ j → ∃ u ∈ Set.Icc 0 R ∪ Set.Icc (Lb i - R) (Lb i),
      b i u ∈ metricProj (b i '' Set.Icc 0 (Lb i)) (Φ (tc j)) := fun {i j} hij ↦
    let ⟨_, hq⟩ := (hb i).nonempty_metricProj (Φ (tc j))
    (hX.metricProj_segment_subset_of_le_infDist (hb i) (by linarith [hLb i]) (hinf_ge i j hij)
      hq).elim (fun ⟨u, hu, e⟩ ↦ ⟨u, Or.inl hu, e ▸ hq⟩) (fun ⟨u, hu, e⟩ ↦ ⟨u, Or.inr hu, e ▸ hq⟩)
  refine ⟨w, fun i ↦ ⟨hw_Icc i, hw_proj i⟩, harc_seg, fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨u, hu_mem, hu_proj⟩ := hcol_pt (fin3_ne_succ i)
    rcases hX.metricProjImage_net_segment_of_boundary (hb i) (by linarith [hLb i])
      (sub_nonneg.2 (htc_lt i).le) (harc_seg i).continuousOn hu_mem
      (by simpa [arcSeg, tc, Φ] using hw_proj i)
      (by simpa [arcSeg, arcLen, tc, tn, Φ, htn i] using hu_proj) with hleft | hright
    · obtain ⟨_, ⟨v, hv, rfl⟩, hd0⟩ := hX.exists_close_left_of_net (hb i) (by linarith [hLb i])
        (by linarith [(hw_Icc i).1, hLb i]) hleft
      have hvs := hvsep (i + 1); rw [show i + 1 + 2 = i by fin_cases i <;> rfl] at hvs
      exact (hno_opp i hv hd0 <| by
        linarith [(hb i).dist_midpoint_endpoints.1, le_min (hLb (i + 1 + 1)) (hLb i)]).elim
    · exact hright
  · obtain ⟨u, hu_mem, hu_proj⟩ := hcol_pt (fin3_ne_succ i).symm
    have hrev := (harc_seg i).reverse
    rcases hX.metricProjImage_net_segment_of_boundary (hb (i + 1)) (by linarith [hLb (i + 1)])
      hrev.nonneg hrev.continuousOn hu_mem
      (by simpa [arcSeg, arcLen, tc, tn, Φ, htn i] using hw_proj (i + 1))
      (by simpa [arcSeg, arcLen, Φ, sub_self] using hu_proj) with hleft | hright
    · simpa only [image_Icc_reverse_eq (r := arcSeg φ t₁ t₂ i)] using hleft
    · obtain ⟨_, ⟨v, hv, rfl⟩, hdL⟩ := hX.exists_close_right_of_net (hb (i + 1))
        (by linarith [hLb (i + 1)]) (by linarith [(hw_Icc (i + 1)).2, hLb (i + 1)]) hright
      refine (hno_opp i ⟨by linarith [hv.2], by linarith [hv.1]⟩ hdL ?_).elim
      have h1 : dist (b i (Lb i / 2)) (b (i + 1) (Lb (i + 1))) =
          dist (b (i + 2) 0) (b i (Lb i / 2)) := by rw [dist_comm, hcyc (i + 1), fin3_add2]
      rw [h1, dist_comm (b (i + 1) (Lb (i + 1))), (hb (i + 1)).dist_midpoint_endpoints.2]
      linarith [hvsep i, le_min (hLb (i + 1)) (hLb (i + 2))]

private lemma minimal_loop_step2 [TauCeti.IsGeodesicSpace X] {R D T t₁ t₂ : ℝ}
    (hX : IsThinSpace R D X) {b : Fin 3 → ℝ → X} {Lb w : Fin 3 → ℝ} (htri : ThinTri R b Lb)
    (hT : 500 * R < T) {φ : AddCircle T → X}
    (hφ_lip : ∀ x y : AddCircle T, dist (φ x) (φ y) ≤ dist x y) (hmin : IsMinLoop R b Lb T)
    (hclose : ∀ i, dist (φ ((![0, t₁, t₂] i : ℝ) : AddCircle T)) (b i (Lb i / 2)) < 4 * D)
    (harc_seg : ∀ i, IsMetricSegment (arcSeg φ t₁ t₂ i) (arcLen T t₁ t₂ i))
    (hnetR : ∀ i, IsNet (b i) (Lb i) (w i) (Lb i - R) D
      (arcSeg φ t₁ t₂ i '' Set.Icc 0 (arcLen T t₁ t₂ i)))
    (hnetL : ∀ i, IsNet (b (i + 1)) (Lb (i + 1)) R (w (i + 1)) D
      (arcSeg φ t₁ t₂ i '' Set.Icc 0 (arcLen T t₁ t₂ i)))
    (harc_gt : ∀ i, 189 * R < arcLen T t₁ t₂ i) (hw_close : ∀ i, |w i - Lb i / 2| < 8 * D)
    (i : Fin 3) :
    φ ((![t₁, t₂, T] i : ℝ) : AddCircle T) ∈
      metricProj (arcSeg φ t₁ t₂ i '' Set.Icc 0 (arcLen T t₁ t₂ i))
        (φ (((![t₁, t₂, T] i : ℝ) + 3 * R : ℝ) : AddCircle T)) := by
  obtain ⟨hb, hLb, -, -, -, -⟩ := htri
  have hD := hX.D_pos; have h20 := hX.twenty_mul_le; have hR := hX.R_pos
  have hT_pos : 0 < T := by linarith
  let Φ : ℝ → X := fun t ↦ φ (t : AddCircle T)
  let tc : Fin 3 → ℝ := ![0, t₁, t₂]; let tn : Fin 3 → ℝ := ![t₁, t₂, T]
  let a := tc i; let c := tn i; let d := c + (tn (i + 1) - tc (i + 1))
  have htn : ∀ k, (tn k : AddCircle T) = (tc (k + 1) : AddCircle T) := fin3_tn_eq
  have hm_eq : ((d : ℝ) : AddCircle T) = (tc (i + 2) : AddCircle T) := by
    dsimp [d, c]; rw [htn i, htn (i + 1), fin3_add2]; abel
  have hL1 := hLb (i + 1); have hw1 := abs_lt.1 (hw_close (i + 1))
  have hd_lt : d < a + T := by
    linarith [fin3_sum_arc (T := T) (t₁ := t₁) (t₂ := t₂) i, harc_gt (i + 2)]
  have hc_shift : ∀ s : ℝ, Φ (c + s) = Φ (tc (i + 1) + s) := fun s ↦ by
    simp only [Φ, c, QuotientAddGroup.mk_add, htn i]
  obtain ⟨_, ⟨u₁, hu₁, rfl⟩, hdu₁⟩ := hX.exists_close_of_net (hb (i + 1)) (by linarith)
    (Lb (i + 1) / 2 - 20 * R) ⟨by linarith, by linarith⟩ (hnetL i)
    ⟨Lb (i + 1) / 2 - 20 * R, ⟨by linarith, by linarith⟩, rfl⟩
  obtain ⟨_, ⟨u₂, hu₂, rfl⟩, hdu₂⟩ := hX.exists_close_of_net (hb (i + 1)) (by linarith)
    (Lb (i + 1) / 2 + 20 * R) ⟨by linarith, by linarith⟩ (hnetR (i + 1))
    ⟨Lb (i + 1) / 2 + 20 * R, ⟨by linarith, by linarith⟩, rfl⟩
  let tm := a + u₁; let tp := c + u₂
  have hdu₂' : dist (b (i + 1) (Lb (i + 1) / 2 + 20 * R)) (Φ tp) < 4 * D := by
    simpa only [tp, hc_shift] using hdu₂
  have hcc : dist (Φ c) (b (i + 1) (Lb (i + 1) / 2)) < 4 * D := by
    simpa [Φ, c, htn i] using hclose (i + 1)
  have hcm_gt : 19 * R < c - tm := by
    have h1 := (harc_seg i).dist_shift_sub (f := Φ) tm c ⟨by dsimp [tm]; linarith [hu₁.1],
      by dsimp [tm, a, c]; linarith [hu₁.2]⟩ ⟨by dsimp [a, c]; linarith [harc_gt i], le_rfl⟩
      (by dsimp [tm, a, c]; linarith [hu₁.2])
    have h2 := (hb (i + 1)).dist_eq_sub ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith : Lb (i + 1) / 2 - 20 * R ≤ Lb (i + 1) / 2)
    linarith [dist_triangle4 (b (i + 1) (Lb (i + 1) / 2 - 20 * R)) (Φ tm) (Φ c)
      (b (i + 1) (Lb (i + 1) / 2))]
  have hpc_gt : 19 * R < tp - c := by
    have h1 := (harc_seg (i + 1)).dist_shift_sub (f := Φ) (tc (i + 1)) (tc (i + 1) + u₂)
      ⟨le_rfl, by linarith [harc_gt (i + 1)]⟩ ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩
      (by linarith [hu₂.1])
    have h2 := (hb (i + 1)).dist_eq_sub ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith : Lb (i + 1) / 2 ≤ Lb (i + 1) / 2 + 20 * R)
    have ht := dist_triangle4 (b (i + 1) (Lb (i + 1) / 2)) (Φ c) (Φ tp)
      (b (i + 1) (Lb (i + 1) / 2 + 20 * R))
    rw [dist_comm (b (i + 1) _) (Φ c), dist_comm (Φ tp) (b (i + 1) _), show dist (Φ c) (Φ tp) = u₂
      by dsimp [tp]; rw [show Φ c = Φ (tc (i + 1)) by simpa using hc_shift 0, hc_shift]; linarith]
      at ht; dsimp [tp]; linarith
  obtain ⟨η, hη, hη0, hη1⟩ := exists_isMetricSegment_endpoints (Φ tm) (Φ tp)
  let Lη := dist (Φ tm) (Φ tp)
  have hLη_lt : Lη < 41 * R := by
    have hsp := (hb (i + 1)).dist_eq_sub ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith : Lb (i + 1) / 2 - 20 * R ≤ Lb (i + 1) / 2 + 20 * R)
    have ht := dist_triangle4 (Φ tm) (b (i + 1) (Lb (i + 1) / 2 - 20 * R))
      (b (i + 1) (Lb (i + 1) / 2 + 20 * R)) (Φ tp)
    rw [dist_comm (Φ tm) (b (i + 1) _)] at ht; linarith
  have hη_hit : ∃ x ∈ η '' Set.Icc 0 Lη, HitsMid (b (i + 1)) (Lb (i + 1)) R x := by
    obtain ⟨_, hy₁⟩ := (hb (i + 1)).nonempty_metricProj (η 0)
    obtain ⟨v₁, hv₁, rfl⟩ := metricProj_subset _ _ hy₁
    obtain ⟨_, hy₂⟩ := (hb (i + 1)).nonempty_metricProj (η Lη)
    obtain ⟨v₂, hv₂, rfl⟩ := metricProj_subset _ _ hy₂
    have hv1 := abs_lt.1 ((hb (i + 1)).dist_proj_param_lt (s := Lb (i + 1) / 2 - 20 * R)
      ⟨by linarith, by linarith⟩ hv₁ hy₁ (by rw [hη0, dist_comm]; exact hdu₁))
    have hv2 := abs_lt.1 ((hb (i + 1)).dist_proj_param_lt (s := Lb (i + 1) / 2 + 20 * R)
      ⟨by linarith, by linarith⟩ hv₂ hy₂ (by rw [hη1, dist_comm]; exact hdu₂'))
    rcases hX.metricProjImage_net_segment_of_interior (hb (i + 1)) (by linarith) hη.nonneg
      hη.continuousOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hy₁ hy₂
      with hinner | houter
    · obtain ⟨x, hx, hdx⟩ := hX.exists_close_of_net (hb (i + 1)) (by linarith) (Lb (i + 1) / 2)
        ⟨by linarith, by linarith⟩ hinner ⟨Lb (i + 1) / 2, ⟨by linarith, by linarith⟩, rfl⟩
      exact ⟨x, hx, ball_hit_middle hX (hb (i + 1)) hL1 (by rw [dist_comm]; linarith)⟩
    · obtain ⟨_, ⟨r₁, hr₁, rfl⟩, hdr₁⟩ := hX.exists_close_left_of_net (hb (i + 1)) (by linarith)
        (by linarith) fun y hy ↦ houter y (Or.inl hy)
      obtain ⟨_, ⟨r₂, hr₂, rfl⟩, hdr₂⟩ := hX.exists_close_right_of_net (hb (i + 1)) (by linarith)
        (by linarith) fun y hy ↦ houter y (Or.inr hy)
      have hr12 : dist (η r₁) (η r₂) ≤ Lη := by
        rw [hη.dist_eq hr₁ hr₂, abs_le]
        exact ⟨by linarith [hr₁.1, hr₂.2], by linarith [hr₁.2, hr₂.1]⟩
      have ht := dist_triangle4 (b (i + 1) 0) (η r₁) (η r₂) (b (i + 1) (Lb (i + 1)))
      rw [(hb (i + 1)).dist_endpoints, dist_comm (η r₂)] at ht; linarith
  have hge := (shortcut_loop_length_ge hT_pos hφ_lip hmin
    (by dsimp [tm, tp, a, c]; linarith [hu₁.2, hu₂.1])
    (by dsimp [tm, tp, a, c]; linarith [hu₁.1, hu₂.2, hd_lt])
    dist_nonneg hη.lipschitzOnWith hη0 hη1).1 fun j ↦ by
      rcases (by fin_cases i <;> fin_cases j <;> decide : j = i ∨ j = i + 1 ∨ j = i + 2)
        with rfl | rfl | rfl
      · refine ⟨Φ (a + T), Or.inr ⟨a + T, ⟨by dsimp [tp, d] at hd_lt ⊢; linarith [hu₂.2],
          by dsimp [tm]; linarith [hu₁.1]⟩, rfl⟩, ?_⟩
        simpa [Φ, a, addCircle_coe_add_period] using
          ball_hit_middle hX (hb j) (hLb j) (by linarith [hclose j])
      · exact let ⟨x, hx, hp⟩ := hη_hit; ⟨x, Or.inl hx, hp⟩
      · refine ⟨Φ d, Or.inr ⟨d, ⟨by dsimp [d, tp]; linarith [hu₂.2],
          by dsimp [tm]; linarith [hu₁.1, hd_lt]⟩, rfl⟩, ?_⟩
        simpa [Φ, hm_eq] using
          ball_hit_middle hX (hb (i + 2)) (hLb (i + 2)) (by linarith [hclose (i + 2)])
  have hseg_ov := isMetricSegment_of_addCircle_ge hT_pos hφ_lip
    (by dsimp [tm, tp, a, c]; linarith [hu₁.2, hu₂.1]) hge
  have h3R : dist (Φ (c + 3 * R)) (Φ c) = 3 * R := by
    rw [dist_comm, hseg_ov.dist_shift_sub (f := Φ) c (c + 3 * R) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)]; ring
  have hc_mem : Φ c ∈ arcSeg φ t₁ t₂ i '' Set.Icc 0 (arcLen T t₁ t₂ i) :=
    ⟨c - a, ⟨(harc_seg i).nonneg, le_rfl⟩, by dsimp [arcSeg, Φ, a, c]; rw [add_sub_cancel]⟩
  refine mem_metricProj_iff.2 ⟨hc_mem, le_antisymm ((le_infDist ⟨Φ c, hc_mem⟩).2 ?_)
    (infDist_le_dist_of_mem hc_mem)⟩
  rintro _ ⟨u, hu, rfl⟩; have hu2 : u ≤ c - a := hu.2
  change dist (Φ (c + 3 * R)) (Φ c) ≤ dist (Φ (c + 3 * R)) (Φ (a + u))
  rcases le_or_gt tm (a + u) with hge_tm | hlt_tm
  · have h := hseg_ov.dist_shift_sub (f := Φ) (a + u) (c + 3 * R)
      ⟨hge_tm, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    rw [dist_comm] at h; linarith
  · have hd1 := (harc_seg i).dist_shift_sub (f := Φ) (a + u) c ⟨by linarith [hu.1], by linarith⟩
      ⟨by linarith [harc_gt i], le_rfl⟩ (by linarith)
    have ht := dist_triangle (Φ c) (Φ (c + 3 * R)) (Φ (a + u))
    rw [dist_comm (Φ c) (Φ (a + u)), dist_comm (Φ c) (Φ (c + 3 * R))] at ht; linarith

private lemma minimal_loop_isometry [TauCeti.IsGeodesicSpace X] {R D T : ℝ}
    (hX : IsThinSpace R D X) {b : Fin 3 → ℝ → X} {Lb : Fin 3 → ℝ} (htri : ThinTri R b Lb)
    (hT : 500 * R < T) {φ₀ : AddCircle T → X}
    (hφ₀_lip : ∀ x y : AddCircle T, dist (φ₀ x) (φ₀ y) ≤ dist x y) (hmin : IsMinLoop R b Lb T)
    {s₀ : Fin 3 → ℝ} (hs₀ : ∀ i : Fin 3, HitsMid (b i) (Lb i) R (φ₀ (s₀ i : AddCircle T))) :
    ∃ φ : AddCircle T → X, Isometry φ := by
  have ⟨hb, hLb, hcyc, _, _, hmid_sep⟩ := htri
  have hD := hX.D_pos; have h20 := hX.twenty_mul_le; have hR := hX.R_pos
  have hT_pos : 0 < T := by linarith
  have hsep : ∀ {p : Fin 3 → X} {c : ℝ}, c < 10 * R → (∀ k, dist (p k) (b k (Lb k / 2)) < c) →
      ∀ i j, i ≠ j → 0 < dist (p i) (p j) := fun {p c} hc hp i j hij ↦ by
    have ht := dist_triangle4 (b i (Lb i / 2)) (p i) (p j) (b j (Lb j / 2))
    rw [dist_comm (b i _) (p i)] at ht; linarith [hp i, hp j, hmid_sep i j hij, hLb i, hLb j]
  obtain ⟨e₁, u₁, u₂, hu₁, hu₁₂, hu₂, he₁0, he₁1, he₁2⟩ := orient_minimal_loop hT_pos
    (hsep (c := 5 * R + D) (by linarith) fun k ↦ dist_mid_lt_of_hit hX (hb k) (hLb k) (hs₀ k))
  let φ₁ : AddCircle T → X := φ₀ ∘ e₁
  have hφ₁_lip : ∀ x y : AddCircle T, dist (φ₁ x) (φ₁ y) ≤ dist x y := fun x y ↦
    (hφ₀_lip _ _).trans_eq (e₁.dist_eq x y)
  obtain ⟨w₁, -, -, hnet₁R, hnet₁L⟩ := minimal_loop_step1 hX htri hT hφ₁_lip hmin hu₁ hu₁₂ hu₂
    fun i ↦ by
      fin_cases i
      exacts [by simpa [φ₁, he₁0] using hs₀ 0, by simpa [φ₁, he₁1] using hs₀ 1,
        by simpa [φ₁, he₁2] using hs₀ 2]
  choose s' hs'_close using fun i : Fin 3 ↦ show ∃ t : ℝ,
      dist (φ₁ (t : AddCircle T)) (b i (Lb i / 2)) < 4 * D from by
    have hm : Lb i / 2 ∈ Set.Icc (R + 3 * D) (Lb i - R - 3 * D) :=
      ⟨by linarith [hLb i], by linarith [hLb i]⟩
    rcases le_or_gt (w₁ i) (Lb i / 2) with hle | hgt
    · obtain ⟨_, ⟨v, _, rfl⟩, hdv⟩ := hX.exists_close_of_net (hb i) (by linarith [hLb i])
        (Lb i / 2) hm (hnet₁R i) ⟨Lb i / 2, ⟨hle, by linarith [hLb i]⟩, rfl⟩
      exact ⟨![0, u₁, u₂] i + v, by rwa [dist_comm]⟩
    · have hnet := hnet₁L (i + 2); rw [fin3_add3] at hnet
      obtain ⟨_, ⟨v, _, rfl⟩, hdv⟩ := hX.exists_close_of_net (hb i) (by linarith [hLb i])
        (Lb i / 2) hm hnet ⟨Lb i / 2, ⟨by linarith [hLb i], hgt.le⟩, rfl⟩
      exact ⟨![0, u₁, u₂] (i + 2) + v, by rwa [dist_comm]⟩
  obtain ⟨e₂, t₁, t₂, ht₁, ht₁₂, ht₂, he₂0, he₂1, he₂2⟩ :=
    orient_minimal_loop hT_pos (hsep (c := 4 * D) (by linarith) hs'_close)
  let φ : AddCircle T → X := φ₁ ∘ e₂; let Φ : ℝ → X := fun t ↦ φ (t : AddCircle T)
  let tc : Fin 3 → ℝ := ![0, t₁, t₂]; let tn : Fin 3 → ℝ := ![t₁, t₂, T]
  have htn : ∀ k, (tn k : AddCircle T) = (tc (k + 1) : AddCircle T) := fin3_tn_eq
  have hm_eq : ∀ i, ((tn i + (tn (i + 1) - tc (i + 1)) : ℝ) : AddCircle T) =
      (tc (i + 2) : AddCircle T) := fun i ↦ by
    rw [QuotientAddGroup.mk_add, htn i, ← QuotientAddGroup.mk_add, add_sub_cancel,
      htn (i + 1), fin3_add2]
  have hφ_lip : ∀ x y : AddCircle T, dist (φ x) (φ y) ≤ dist x y := fun x y ↦
    (hφ₁_lip _ _).trans_eq (e₂.dist_eq x y)
  have hΦ_lip : ∀ u v : ℝ, dist (Φ u) (Φ v) ≤ |u - v| := fun u v ↦
    (hφ_lip _ _).trans (addCircle_dist_le_abs hT_pos)
  have htc_lt : ∀ i, tc i < tn i := fun i ↦ by fin_cases i <;> dsimp [tc, tn] <;> linarith
  have hclose : ∀ i : Fin 3, dist (Φ (tc i)) (b i (Lb i / 2)) < 4 * D := fun i ↦ by
    fin_cases i; exacts [by simpa [Φ, φ, tc, he₂0] using hs'_close 0,
      by simpa [Φ, φ, tc, he₂1] using hs'_close 1, by simpa [Φ, φ, tc, he₂2] using hs'_close 2]
  obtain ⟨w, hw, harc_seg, hnetR, hnetL⟩ := minimal_loop_step1 hX htri hT hφ_lip hmin ht₁ ht₁₂ ht₂
    (fun i ↦ ball_hit_middle hX (hb i) (hLb i) (by linarith [hclose i]))
  have hd_ij : ∀ j k : Fin 3, j ≠ k →
      Lb j / 2 + Lb k / 2 - 10 * R - 8 * D < dist (Φ (tc j)) (Φ (tc k)) := fun j k hjk ↦ by
    have ht := dist_triangle4 (b j (Lb j / 2)) (Φ (tc j)) (Φ (tc k)) (b k (Lb k / 2))
    rw [dist_comm (b j _) (Φ _)] at ht; linarith [hmid_sep j k hjk, hclose j, hclose k]
  have harc_bounds : ∀ i : Fin 3,
      Lb i / 2 + Lb (i + 1) / 2 - 10 * R - 8 * D < tn i - tc i ∧
        tn i - tc i < Lb i / 2 + Lb (i + 1) / 2 + 8 * D := fun i ↦ by
    have heq : tn i - tc i = dist (Φ (tc i)) (Φ (tc (i + 1))) := by
      simpa [arcSeg, arcLen, Φ, tc, tn, htn i] using (harc_seg i).dist_endpoints.symm
    have ht1 := dist_triangle4 (Φ (tc i)) (b i (Lb i / 2)) (b i (Lb i)) (b (i + 1) (Lb (i + 1) / 2))
    have ht2 := dist_triangle (Φ (tc i)) (b (i + 1) (Lb (i + 1) / 2)) (Φ (tc (i + 1)))
    rw [(hb i).dist_midpoint_endpoints.2, hcyc i, dist_comm (b (i + 1) 0),
      (hb (i + 1)).dist_midpoint_endpoints.1] at ht1
    rw [dist_comm (b (i + 1) _) (Φ _)] at ht2
    exact ⟨heq ▸ hd_ij i (i + 1) (fin3_ne_succ i), by linarith [hclose i, hclose (i + 1)]⟩
  have harc_gt : ∀ i, 189 * R < arcLen T t₁ t₂ i := fun i ↦ by
    linarith [(harc_bounds i).1, hLb i, hLb (i + 1)]
  have hw_close : ∀ i, |w i - Lb i / 2| < 8 * D := fun i ↦ by
    linarith [(hb i).dist_proj_param_lt ⟨by linarith [hLb i], by linarith [hLb i]⟩
      ⟨by linarith [(hw i).1.1, hLb i], by linarith [(hw i).1.2, hLb i]⟩ (hw i).2 (hclose i)]
  have hstep2 : ∀ i : Fin 3, Φ (tn i) ∈
      metricProj (arcSeg φ t₁ t₂ i '' Set.Icc 0 (arcLen T t₁ t₂ i)) (Φ (tn i + 3 * R)) :=
    minimal_loop_step2 hX htri hT hφ_lip hmin hclose harc_seg hnetR hnetL harc_gt hw_close
  have hnonadj : ∀ i : Fin 3, ∀ s ∈ Set.Icc (tc (i + 1)) (tn (i + 1)),
      2 * R ≤ dist (Φ s) (Φ (tc i)) := fun i s hs ↦ by
    by_contra hlt; push Not at hlt
    have h1 := (harc_seg (i + 1)).dist_shift_sub (f := Φ) (tc (i + 1)) s
      ⟨le_rfl, (htc_lt (i + 1)).le⟩ hs hs.1
    have h2 := (harc_seg (i + 1)).dist_shift_sub (f := Φ) s (tn (i + 1))
      hs ⟨(htc_lt (i + 1)).le, le_rfl⟩ hs.2
    rw [show Φ (tn (i + 1)) = Φ (tc (i + 2)) by simp [Φ, htn (i + 1), fin3_add2]] at h2
    have ht1 := dist_triangle (Φ (tc (i + 1))) (Φ s) (Φ (tc i))
    have ht2 := dist_triangle (Φ (tc i)) (Φ s) (Φ (tc (i + 2)))
    rw [dist_comm (Φ (tc i)) (Φ s)] at ht2; have hbu := (harc_bounds (i + 1)).2
    rw [fin3_add2] at hbu
    linarith [hd_ij (i + 1) i (fin3_ne_succ i).symm, hd_ij i (i + 2) (by fin_cases i <;> decide),
      hbu, hLb i]
  have hstep3 : ∀ (i : Fin 3) {Lα p_in p_out : ℝ} {α : ℝ → X}, 0 ≤ Lα →
      ContinuousOn α (Set.Icc 0 Lα) → p_in ∈ Set.Icc (tc i + 2 * R) (tn i - 2 * R) →
      p_out ∈ Set.Icc (tn i + 2 * R) (tc i + T - 2 * R) → α 0 = Φ p_in → α Lα = Φ p_out →
      (∀ u ∈ Set.Icc 0 Lα, 2 * R ≤ dist (α u) (Φ (tc i)) ∧ 2 * R ≤ dist (α u) (Φ (tn i))) →
      False := fun i {Lα p_in p_out α} hLα hα_cont hpin hpout hα0 hα1 hα_far ↦ by
    let a := tc i; let c := tn i; let L := c - a
    have hL_gt := harc_gt i; have hsum := fin3_sum_arc (T := T) (t₁ := t₁) (t₂ := t₂) i
    have hc_out_far : ∀ t ∈ Set.Icc (c + 2 * R) (a + T - 2 * R),
        2 * R ≤ dist (Φ t) (Φ a) ∧ 2 * R ≤ dist (Φ t) (Φ c) := fun t ht ↦ by
      let m := c + (tn (i + 1) - tc (i + 1))
      rcases le_or_gt t m with htm | hmt
      · have h1 : Φ t = Φ (tc (i + 1) + (t - c)) := by dsimp [Φ, c]; congr 1; rw [← htn i]; abel
        have h2 := (harc_seg (i + 1)).dist_shift_sub (f := Φ) (tc (i + 1)) (tc (i + 1) + (t - c))
          ⟨le_rfl, by linarith [harc_gt (i + 1)]⟩
          ⟨by linarith [ht.1], by dsimp [m] at htm; linarith⟩ (by linarith [ht.1])
        rw [show Φ (tc (i + 1)) = Φ c by simp [Φ, c, htn i], ← h1, dist_comm] at h2
        exact ⟨h1 ▸ hnonadj i _ ⟨by linarith [ht.1], by dsimp [m] at htm; linarith⟩,
          by linarith [ht.1]⟩
      · have h1 : Φ t = Φ (tc (i + 2) + (t - m)) := by
          dsimp [Φ, m, c]; congr 1; have hm := hm_eq i
          simp only [QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub] at hm; rw [← hm]; abel
        have ht_le : tc (i + 2) + (t - m) ≤ tn (i + 2) := by
          dsimp [a, c, m] at ht ⊢; linarith [hsum, ht.2]
        have h2 := (harc_seg (i + 2)).dist_shift_sub (f := Φ) (tc (i + 2) + (t - m)) (tn (i + 2))
          ⟨by linarith, ht_le⟩ ⟨by linarith [harc_gt (i + 2)], le_rfl⟩ ht_le
        have ha_eq : Φ (tn (i + 2)) = Φ a := by dsimp [Φ, a]; congr 1; rw [htn (i + 2), fin3_add3]
        rw [← h1, ha_eq] at h2; refine ⟨by dsimp [a, c, m] at ht ⊢; linarith [hsum, ht.2], ?_⟩
        rw [h1, show Φ c = Φ (tc (i + 1)) by simp [Φ, c, htn i]]
        exact hnonadj (i + 1) _ ⟨by rw [fin3_add2]; linarith, by rw [fin3_add2]; exact ht_le⟩
    let β₁₂ : ℝ → X := fun t ↦ if t ≤ 1 then Φ ((1 - t) * (a + 3 * R) + t * p_in)
      else α ((t - 1) * Lα)
    let β : ℝ → X := fun t ↦ if t ≤ 2 then β₁₂ t else Φ ((3 - t) * p_out + (t - 2) * (c + 3 * R))
    have hΦ_cont : Continuous Φ := (LipschitzWith.of_dist_le_mul (K := 1) fun _ _ ↦ by
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using hΦ_lip _ _).continuous
    have hβ_cont : ContinuousOn β (Set.Icc 0 3) := continuousOn_glue (by norm_num) (by norm_num)
      (continuousOn_glue zero_le_one (by norm_num) (hΦ_cont.comp (by fun_prop)).continuousOn
        (hα_cont.comp (by fun_prop : Continuous fun t : ℝ ↦ (t - 1) * Lα).continuousOn
          fun _ ht ↦ ⟨mul_nonneg (by linarith [ht.1]) hLα, by nlinarith [ht.2]⟩)
        (by simp [Φ, hα0])) (hΦ_cont.comp (by fun_prop)).continuousOn
      (by dsimp [β₁₂]; norm_num [hα1])
    have hβ_far : ∀ t ∈ Set.Icc (0 : ℝ) 3, 2 * R ≤ dist (β t) (Φ a) ∧ 2 * R ≤ dist (β t) (Φ c) := by
      intro t ht; dsimp [β, β₁₂]; split_ifs with h2t h1t
      · let q := (1 - t) * (a + 3 * R) + t * p_in
        have hq : q ∈ Set.Icc (a + 2 * R) (c - 2 * R) :=
          ⟨by nlinarith [ht.1, h1t, hpin.1], by nlinarith [ht.1, h1t, hpin.2]⟩
        have hd1 := (harc_seg i).dist_shift_sub (f := Φ) a q ⟨le_rfl, by linarith⟩
          ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by linarith [hq.1])
        have hd2 := (harc_seg i).dist_shift_sub (f := Φ) q c
          ⟨by linarith [hq.1], by linarith [hq.2]⟩ ⟨by linarith, le_rfl⟩ (by linarith [hq.2])
        rw [dist_comm] at hd1; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
      · exact hα_far _ ⟨mul_nonneg (by linarith) hLα, by nlinarith⟩
      · have hc3 : c + 3 * R ∈ Set.Icc (c + 2 * R) (a + T - 2 * R) :=
          ⟨by linarith, by dsimp [a, c]; linarith [harc_gt (i + 1), harc_gt (i + 2)]⟩
        exact hc_out_far _
          ⟨by nlinarith [ht.2, hpout.1, hc3.1], by nlinarith [ht.2, hpout.2, hc3.2]⟩
    rcases hX.metricProjImage_net_segment_of_boundary (harc_seg i) (by linarith) (by norm_num)
      hβ_cont (Or.inr ⟨by dsimp [L]; linarith, le_rfl⟩ : L ∈ Set.Icc 0 R ∪ Set.Icc (L - R) L)
      (by have h0 : β 0 = arcSeg φ t₁ t₂ i (3 * R) := by dsimp [β, β₁₂, arcSeg, Φ, a, tc]; norm_num
          rw [h0]; exact mem_metricProj_self ⟨3 * R, ⟨by linarith, by linarith⟩, rfl⟩)
      (by have h3 : β 3 = Φ (tn i + 3 * R) := by dsimp [β, c]; norm_num
          rw [h3]; dsimp [arcSeg, arcLen, a, c, L]; rw [add_sub_cancel]; exact hstep2 i)
      with hleft | hright
    · obtain ⟨_, ⟨t, ht, rfl⟩, hd⟩ := hX.exists_close_left_of_net (harc_seg i) (by linarith)
        (by linarith) hleft
      simp only [arcSeg, add_zero] at hd; rw [dist_comm] at hd; linarith [(hβ_far t ht).1]
    · obtain ⟨_, ⟨t, ht, rfl⟩, hd⟩ := hX.exists_close_right_of_net (harc_seg i) (by linarith)
        (by linarith) hright
      simp only [arcSeg, arcLen, add_sub_cancel] at hd; rw [dist_comm] at hd
      linarith [(hβ_far t ht).2]
  refine ⟨φ, isometry_iff_dist_eq.2 fun x y ↦ le_antisymm (hφ_lip x y) ?_⟩
  by_contra hlt; push Not at hlt
  suffices hpair : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v < T →
      ¬ dist (Φ u) (Φ v) < dist (u : AddCircle T) (v : AddCircle T) by
    obtain ⟨u, hu, hx⟩ := addCircle_exists_Ico hT_pos x
    obtain ⟨v, hv, hy⟩ := addCircle_exists_Ico hT_pos y
    rcases le_total u v with huv | hvu
    · exact hpair u v hu.1 huv hv.2 (by dsimp [Φ]; rwa [hx, hy])
    · exact hpair v u hv.1 hvu hu.2 (by dsimp [Φ]; rwa [hx, hy, dist_comm, dist_comm y x])
  intro u v hu0 huv hvT hlt_uv; rw [addCircle_dist_eq_min hT_pos huv (by linarith)] at hlt_uv
  obtain ⟨η, hη, hη0, hη1⟩ := exists_isMetricSegment_endpoints (Φ u) (Φ v)
  let Lη := dist (Φ u) (Φ v)
  have hsh := shortcut_loop_length_ge hT_pos hφ_lip hmin huv (by linarith) dist_nonneg
    hη.lipschitzOnWith hη0 hη1
  have hmiss : ∀ {A : Set X}, (¬ ∀ i : Fin 3, ∃ z ∈ A, HitsMid (b i) (Lb i) R z) →
      ∃ i : Fin 3, ∀ z ∈ A, 2 * R ≤ dist z (Φ (tc i)) := fun hnot ↦ by
    push Not at hnot; obtain ⟨i, hi⟩ := hnot
    exact ⟨i, fun z hz ↦ le_of_not_gt fun h2R ↦ (not_nonempty_iff_eq_empty.2 (hi z hz))
      (ball_hit_middle hX (hb i) (hLb i)
        (by linarith [dist_triangle z (Φ (tc i)) (b i (Lb i / 2)), hclose i]))⟩
  obtain ⟨i₁, hfar₁⟩ := hmiss fun hall ↦ not_le.2 (hlt_uv.trans_le (min_le_left _ _)) (hsh.1 hall)
  obtain ⟨i₂, hfar₂⟩ := hmiss fun hall ↦ not_le.2 (hlt_uv.trans_le (min_le_right _ _)) (hsh.2 hall)
  obtain ⟨d₁, hd₁_Ico, hd₁⟩ := addCircle_exists_Ico hT_pos ((tc i₁ - u : ℝ) : AddCircle T)
  obtain ⟨d₂, hd₂_Ico, hd₂⟩ := addCircle_exists_Ico hT_pos ((tc i₂ - u : ℝ) : AddCircle T)
  let r₁ := u + d₁; let r₂ := u + d₂
  have hr₁_eq : (r₁ : AddCircle T) = (tc i₁ : AddCircle T) := by
    dsimp [r₁]; rw [hd₁, QuotientAddGroup.mk_sub, add_sub_cancel]
  have hr₂_eq : (r₂ : AddCircle T) = (tc i₂ : AddCircle T) := by
    dsimp [r₂]; rw [hd₂, QuotientAddGroup.mk_sub, add_sub_cancel]
  have hr₁_lt : r₁ < v := lt_of_not_ge fun hge ↦ by
    have h := hfar₁ (Φ r₁) (Or.inr ⟨r₁, ⟨hge, by linarith [hd₁_Ico.2]⟩, rfl⟩)
    rw [show Φ r₁ = Φ (tc i₁) by simp [Φ, hr₁_eq], dist_self] at h; linarith
  have hr₂_gt : v < r₂ := lt_of_not_ge fun hle ↦ by
    have h := hfar₂ (Φ r₂) (Or.inr ⟨r₂, ⟨by linarith [hd₂_Ico.1], hle⟩, rfl⟩)
    rw [show Φ r₂ = Φ (tc i₂) by simp [Φ, hr₂_eq], dist_self] at h; linarith
  have hgap : ∀ {s t : ℝ} {k : Fin 3}, 2 * R ≤ dist (Φ s) (Φ (tc k)) →
      (t : AddCircle T) = (tc k : AddCircle T) → 2 * R ≤ |s - t| := fun {s t k} hd heq ↦
    hd.trans <| by rw [show Φ (tc k) = Φ t by simp [Φ, heq]]; exact hΦ_lip s t
  have hu_r1 := abs_of_nonneg (show 0 ≤ r₁ - u by dsimp [r₁]; linarith [hd₁_Ico.1]) ▸
    abs_sub_comm u r₁ ▸ hgap (hη0 ▸ hfar₁ _ (Or.inl ⟨0, ⟨le_rfl, hη.nonneg⟩, rfl⟩)) hr₁_eq
  have hr1_v := abs_of_nonneg (sub_nonneg.2 hr₁_lt.le) ▸
    hgap (hη1 ▸ hfar₁ _ (Or.inl ⟨Lη, ⟨hη.nonneg, le_rfl⟩, rfl⟩)) hr₁_eq
  have hv_r2 := abs_of_nonneg (sub_nonneg.2 hr₂_gt.le) ▸
    abs_sub_comm v r₂ ▸ hgap (hη1 ▸ hfar₂ _ (Or.inl ⟨Lη, ⟨hη.nonneg, le_rfl⟩, rfl⟩)) hr₂_eq
  have hr2_uT : 2 * R ≤ u + T - r₂ := by
    have h0 : 2 * R ≤ dist (Φ (u + T)) (Φ (tc i₂)) := by
      simpa [Φ, addCircle_coe_add_period, ← hη0] using
        hfar₂ (η 0) (Or.inl ⟨0, ⟨le_rfl, hη.nonneg⟩, rfl⟩)
    have h := hgap h0 hr₂_eq
    rwa [abs_of_nonneg (show 0 ≤ u + T - r₂ by dsimp [r₂]; linarith [hd₂_Ico.2])] at h
  have hne12 : i₁ ≠ i₂ := fun heq ↦ by
    have := addCircle_coe_injOn_Ico hT_pos hd₁_Ico hd₂_Ico (by rw [hd₁, hd₂, heq])
    dsimp [r₁, r₂] at hr₁_lt hr₂_gt; linarith
  have hboom : ∀ (k : Fin 3) {r_a r_b : ℝ} (p₁ p₂ : ℝ) {γ : ℝ → X},
      (r_a : AddCircle T) = (tc k : AddCircle T) → (r_b : AddCircle T) = (tn k : AddCircle T) →
      r_b - r_a ∈ Set.Ico 0 T → p₁ ∈ Set.Icc (r_a + 2 * R) (r_b - 2 * R) →
      p₂ ∈ Set.Icc (r_b + 2 * R) (r_a + T - 2 * R) → ContinuousOn γ (Set.Icc 0 Lη) →
      γ 0 = Φ p₁ → γ Lη = Φ p₂ → (∀ s ∈ Set.Icc 0 Lη, γ s ∈ η '' Set.Icc 0 Lη) →
      (∀ z ∈ η '' Set.Icc 0 Lη, 2 * R ≤ dist z (Φ (tc k)) ∧ 2 * R ≤ dist z (Φ (tn k))) →
      False := fun k {r_a r_b} p₁ p₂ {γ} hra hrb hrab hp₁ hp₂ hγc hγ0 hγ1 hγm hfar ↦ by
    have hdiff : r_b - r_a = tn k - tc k := addCircle_coe_injOn_Ico hT_pos hrab
      ⟨by linarith [htc_lt k], by
        linarith [fin3_sum_arc (T := T) (t₁ := t₁) (t₂ := t₂) k, harc_gt (k + 1), harc_gt (k + 2)]⟩
      (by simp only [QuotientAddGroup.mk_sub, hra, hrb])
    let δ := tc k - r_a
    have hδ : ∀ t : ℝ, Φ (t + δ) = Φ t := fun t ↦ by
      simp [Φ, QuotientAddGroup.mk_add, show (δ : AddCircle T) = 0 by
        simp [δ, QuotientAddGroup.mk_sub, hra]]
    exact hstep3 k (p_in := p₁ + δ) (p_out := p₂ + δ) hη.nonneg hγc
      ⟨by dsimp [δ]; linarith [hp₁.1], by dsimp [δ]; linarith [hp₁.2]⟩
      ⟨by dsimp [δ]; linarith [hp₂.1], by dsimp [δ]; linarith [hp₂.2]⟩
      (by rw [hδ]; exact hγ0) (by rw [hδ]; exact hγ1) fun s hs ↦ hfar (γ s) (hγm s hs)
  rcases (by revert hne12; fin_cases i₁ <;> fin_cases i₂ <;> decide : i₂ = i₁ + 1 ∨ i₁ = i₂ + 1)
    with rfl | rfl
  · exact hboom i₁ v (u + T) hr₁_eq (hr₂_eq.trans (htn i₁).symm)
      ⟨by linarith, by dsimp [r₁, r₂]; linarith [hd₁_Ico.1, hd₂_Ico.2]⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hη.reverse.continuousOn
      (by simpa using hη1) (by simpa [Lη, Φ, addCircle_coe_add_period] using hη0)
      (fun s hs ↦ ⟨Lη - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩)
      fun z hz ↦ ⟨hfar₁ z (Or.inl hz), by
        rw [show Φ (tn i₁) = Φ (tc (i₁ + 1)) by simp [Φ, htn i₁]]; exact hfar₂ z (Or.inl hz)⟩
  · exact hboom i₂ (u + T) (v + T) hr₂_eq (by rw [addCircle_coe_add_period, hr₁_eq, htn i₂])
      ⟨by dsimp [r₁, r₂]; linarith [hd₁_Ico.1, hd₂_Ico.2], by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hη.continuousOn (by simpa [Φ, addCircle_coe_add_period] using hη0)
      (by simpa [Φ, addCircle_coe_add_period] using hη1) (fun s hs ↦ ⟨s, hs, rfl⟩)
      fun z hz ↦ ⟨hfar₂ z (Or.inl hz), by
        rw [show Φ (tn i₂) = Φ (tc (i₂ + 1)) by simp [Φ, htn i₂]]; exact hfar₁ z (Or.inl hz)⟩

/-- **Compact thin space structure theorem (maximal-segment form)**: in a compact geodesic
$(R, D)$-thin metric space $X$ with a maximal-length metric segment $l$ of length $L_0$, either $X$
lies in the open $200R$-neighborhood of $l([0, L_0])$, or $L_0 \ge 200R$ and there exist
$P \ge 100\pi R$ and an isometric embedding $\phi : \mathrm{AddCircle}(P) \to X$ whose open
$D$-neighborhood covers $X$. -/
theorem IsThinSpace.infDist_maximal_segment_lt_or_exists_isometry_addCircle [CompactSpace X]
    [TauCeti.IsGeodesicSpace X] {R D L₀ : ℝ} (hX : IsThinSpace R D X) {l : ℝ → X}
    (hl : IsMetricSegment l L₀) (hmax : ∀ x y : X, dist x y ≤ L₀) :
    (∀ x : X, Metric.infDist x (l '' Set.Icc 0 L₀) < 200 * R) ∨
      (200 * R ≤ L₀ ∧ ∃ P : ℝ, 100 * Real.pi * R ≤ P ∧ ∃ φ : AddCircle P → X,
        Isometry φ ∧ ∀ x : X, Metric.infDist x (Set.range φ) < D) := by
  by_cases hall : ∀ x : X, Metric.infDist x (l '' Set.Icc 0 L₀) < 200 * R; · exact Or.inl hall
  push Not at hall; obtain ⟨p, hp⟩ := hall; have hR := hX.R_pos
  have hL₂ : 200 * R ≤ dist p (l 0) :=
    hp.trans (infDist_le_dist_of_mem (s := l '' Set.Icc 0 L₀) ⟨0, ⟨le_rfl, hl.nonneg⟩, rfl⟩)
  have hL₁ : 200 * R ≤ dist (l L₀) p := by
    rw [dist_comm]
    exact hp.trans (infDist_le_dist_of_mem (s := l '' Set.Icc 0 L₀) ⟨L₀, ⟨hl.nonneg, le_rfl⟩, rfl⟩)
  have hL₀ : 200 * R ≤ L₀ := hL₂.trans (hmax p (l 0))
  obtain ⟨γ₁, hγ₁, hγ₁0, hγ₁1⟩ := exists_isMetricSegment_endpoints (l L₀) p
  obtain ⟨γ₂, hγ₂, hγ₂0, hγ₂1⟩ := exists_isMetricSegment_endpoints p (l 0)
  have htri : ThinTri R ![l, γ₁, γ₂] ![L₀, dist (l L₀) p, dist p (l 0)] :=
    ⟨fun i ↦ by fin_cases i <;> assumption, fun i ↦ by fin_cases i <;> assumption,
     fun i ↦ by fin_cases i; exacts [hγ₁0.symm, hγ₁1.trans hγ₂0.symm, hγ₂1],
     hX.metricProjImage_subset_collars_of_maximal_triangle hl hmax (by linarith) (by linarith)
       hγ₁ hγ₂ hγ₁0 hγ₁1 hγ₂0 hγ₂1,
     hX.dist_vertex_midpoint_ge_of_maximal_triangle hl hmax (by linarith) (by linarith)
       hγ₁ hγ₂ hγ₁0 hγ₁1 hγ₂0 hγ₂1,
     hX.dist_midpoint_midpoint_ge_of_maximal_triangle hl hmax (by linarith) (by linarith)
       hγ₁ hγ₂ hγ₁0 hγ₁1 hγ₂0 hγ₂1⟩
  obtain ⟨T, hT, φ₀, hφ₀_lip, hmin, s₀, hs₀⟩ := exists_minimal_admissible_loop hX htri
  obtain ⟨φ, hφ_iso⟩ := minimal_loop_isometry hX htri hT hφ₀_lip hmin hs₀
  have hpi : 100 * Real.pi * R ≤ T := by nlinarith [Real.pi_lt_four]
  exact Or.inr ⟨hL₀, T, hpi, φ, hφ_iso,
    hX.infDist_range_lt_of_isometry_addCircle (by linarith) hφ_iso⟩

/-- **Compact thin space structure theorem**: every nonempty compact geodesic $(R, D)$-thin metric
space $X$ either lies in the open $200R$-neighborhood of a metric segment of length
$\mathrm{diam}(X)$, or admits an isometric embedding $\phi : \mathrm{AddCircle}(P) \to X$ with
$P \ge 100\pi R$ whose open $D$-neighborhood covers $X$. -/
theorem IsThinSpace.exists_isMetricSegment_or_isometry_addCircle_of_compactSpace [CompactSpace X]
    [Nonempty X] [TauCeti.IsGeodesicSpace X] {R D : ℝ} (hX : IsThinSpace R D X) :
    (∃ L ≥ 0, ∃ l : ℝ → X, IsMetricSegment l L ∧
      ∀ x : X, Metric.infDist x (l '' Set.Icc 0 L) < 200 * R) ∨
      (∃ P : ℝ, 100 * Real.pi * R ≤ P ∧ ∃ φ : AddCircle P → X,
        Isometry φ ∧ ∀ x : X, Metric.infDist x (Set.range φ) < D) := by
  obtain ⟨l, hl⟩ := exists_maximal_isMetricSegment (X := X)
  rcases hX.infDist_maximal_segment_lt_or_exists_isometry_addCircle hl (fun x y ↦
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y))
    with hseg | ⟨-, hcirc⟩
  · exact Or.inl ⟨_, hl.nonneg, l, hl, hseg⟩
  · exact Or.inr hcirc
end CompactThin
/-! ### Non-vacuity `[Nontrivial]` witnesses -/
section Witnesses
/-- Every nonempty closed interval `[a, b]` in `ℝ` is a geodesic metric space. -/
theorem isGeodesicSpace_Icc {a b : ℝ} (hab : a ≤ b) : TauCeti.IsGeodesicSpace (Set.Icc a b) :=
  ⟨fun x y ↦ ⟨fun t ↦ Set.projIcc a b hab ((1 - t) * x.1 + t * y.1),
    by simp [Set.projIcc_of_mem hab x.2], by simp [Set.projIcc_of_mem hab y.2], fun s hs t ht ↦ by
      have hm : ∀ u ∈ Set.Icc (0 : ℝ) 1, (1 - u) * x.1 + u * y.1 ∈ Set.Icc a b := fun u hu ↦
        ⟨by nlinarith [hu.1, hu.2, x.2.1, y.2.1], by nlinarith [hu.1, hu.2, x.2.2, y.2.2]⟩
      rw [Subtype.dist_eq, Set.projIcc_of_mem hab (hm s hs), Set.projIcc_of_mem hab (hm t ht),
        Real.dist_eq, Subtype.dist_eq, Real.dist_eq, ← abs_mul, ← abs_neg]; congr 1; ring⟩⟩

/-- Every closed interval `[a, b]` in `ℝ` is `(R, D)`-thin whenever `0 < D` and `20 * D ≤ R`. -/
theorem isThinSpace_Icc {a b R D : ℝ} (hD : 0 < D) (h20 : 20 * D ≤ R) :
    IsThinSpace R D (Set.Icc a b) := by
  have hX := isThinSpace_real hD h20
  refine isThinSpace_iff.2 ⟨hD, h20, fun r L hr hL t ht y hy ↦ ?_⟩
  have ht_Icc : t ∈ Set.Icc 0 L := ⟨by linarith [ht.1, hX.R_pos], by linarith [ht.2, hX.R_pos]⟩
  have hmem := mem_metricProj_iff.1 (mem_metricProjPreimage_iff.1 hy)
  let r' : ℝ → ℝ := fun s ↦ (r s).1
  have hinf_eq : Metric.infDist y.1 (r' '' Set.Icc 0 L) = Metric.infDist y (r '' Set.Icc 0 L) :=
    le_antisymm
      (by rw [← hmem.2, Subtype.dist_eq]; exact infDist_le_dist_of_mem ⟨t, ht_Icc, rfl⟩)
      ((le_infDist (s := r' '' Set.Icc 0 L) ⟨r' t, ⟨t, ht_Icc, rfl⟩⟩).2 fun _ ⟨s, hs, hse⟩ ↦ by
        rw [← hse, ← Subtype.dist_eq]; exact infDist_le_dist_of_mem ⟨s, hs, rfl⟩)
  have hlt := hX.dist_lt_of_mem_metricProj_segment (r := r') (isMetricSegment_iff.2
    ⟨hr.nonneg, fun _ hs _ hu ↦ by simpa [r', Subtype.dist_eq] using hr.dist_eq hs hu⟩) hL ht
    (mem_metricProj_iff.2 ⟨⟨t, ht_Icc, rfl⟩, by rw [← Subtype.dist_eq, hinf_eq, hmem.2]⟩)
  rw [← Subtype.dist_eq] at hlt; exact hmem.2 ▸ hlt

/-- `[Nontrivial]` segment-case witness: the compact geodesic `(1, 1 / 20)`-thin interval
`Set.Icc (0 : ℝ) 1`. -/
example : Nontrivial (Set.Icc (0 : ℝ) 1) ∧ CompactSpace (Set.Icc (0 : ℝ) 1) ∧
    TauCeti.IsGeodesicSpace (Set.Icc (0 : ℝ) 1) ∧ IsThinSpace 1 (1 / 20) (Set.Icc (0 : ℝ) 1) :=
  ⟨⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, ⟨1, ⟨zero_le_one, le_rfl⟩⟩, by simp⟩,
   isCompact_iff_compactSpace.1 isCompact_Icc, isGeodesicSpace_Icc zero_le_one,
   isThinSpace_Icc (by norm_num) (by norm_num)⟩

end Witnesses

end Metric
