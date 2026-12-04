module

public import PaperLib.Geometry.Packing.CirclePackingUnivalence

/-!
# Interstice Component Structure and Full Triangulation Disk Packing Realization

Completes the realization of a developing circle packing `(c, r)` (satisfying `hs_outer` and
`hs_sum`) as:
1. `isOrientedTriangulationDiskPacking_of_isDevelopingPacking`: proves `interstice_adj`,
   `interstice_boundary`, and combines with `diskCirclePacking_of_isDevelopingPacking` and
   `respectsPlanarMapOrientation_of_isDevelopingPacking`.
2. `isRootedTriangulationPacking_of_isDevelopingPacking`: when `¬ onOuter M d_out ρ` and
   `c ρ = 0`, proves the half-plane interstice separation property `interstice_halfPlane` and
   assembles `IsRootedTriangulationPacking` (and `IsOrientedRootedTriangulationPacking`).
-/

public section

open Equiv Equiv.Perm PlanarPacking

namespace PaperLib.CirclePacking

section IntersticeComponents

/-- Every inner triangle lies strictly inside a closed disk of radius `< 1` around `0`, hence its
closure is disjoint from `unitCircle`. -/
lemma closure_openTri_disjoint_unitCircle {V : Type*} {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart} (_hT : IsTriangulationWithBoundary M d_out)
    {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    {q : Quotient (Perm.SameCycle.setoid M.facePerm)} (hq : q ≠ Quotient.mk _ d_out) :
    Disjoint (closure (openTri M c q)) unitCircle := by
  have he : ¬ M.SameFace q.out d_out := fun hsf ↦
    hq (by rw [← Quotient.out_eq q]; exact Quotient.sound hsf)
  have hpos : IsPosOrientedTriple (c q.out.snd) (c q.out.fst) (c (M.facePerm q.out).snd) :=
    pos_inner_facePerm hdev he
  set R := max (max ‖c q.out.snd‖ ‖c q.out.fst‖) ‖c (M.facePerm q.out).snd‖
  have hlt : ∀ v : V, ‖c v‖ < 1 := fun v ↦ by linarith [hdev.r_pos v, hdev.norm_add_r_le_one v]
  have hR_lt : R < 1 := max_lt (max_lt (hlt _) (hlt _)) (hlt _)
  have hsub : openTri M c q ⊆ Metric.closedBall (0 : ℂ) R := by
    intro z hz
    rw [openTri_def, openTriOfDart_def] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_max_of_mem_openTri hpos hz.1 hz.2.1 hz.2.2
  have hcl_sub : closure (openTri M c q) ⊆ Metric.closedBall (0 : ℂ) R :=
    closure_minimal hsub Metric.isClosed_closedBall
  rw [Set.disjoint_left]
  intro p hp hpc
  have h1 : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hcl_sub hp
  have h2 : ‖p‖ = 1 := mem_unitCircle.mp hpc
  linarith

/-- Any connected component of `packingIntersticeComplement c r` containing a point of an inner
triangle `openTri M c q` is wholly contained in `openTri M c q`. -/
lemma connectedComponentIn_interstice_subset_openTri {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out) {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0)
    (hs_sum : ∀ v, ¬ SimpleGraph.onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi)
    {z : ℂ} (hz : z ∈ packingIntersticeComplement c r)
    {q : Quotient (Perm.SameCycle.setoid M.facePerm)} (hq : q ≠ Quotient.mk _ d_out)
    (hzq : z ∈ openTri M c q) :
    connectedComponentIn (packingIntersticeComplement c r) z ⊆ openTri M c q := by
  have hskel_closed : IsClosed (packingSkeleton M d_out c) := by
    let _ : Finite G.Dart := M.finite_dart
    rw [packingSkeleton_def]
    exact (isClosed_iUnion_of_finite fun _ ↦ isClosed_segment_complex _ _).union
      (isClosed_iUnion_of_finite fun _ ↦ isClosed_segment_complex _ _)
  set U := openTri M c q ∩ (packingSkeleton M d_out c)ᶜ
  set W := ((⋃ q' ∈ {q' : Quotient (Perm.SameCycle.setoid M.facePerm) |
      q' ≠ Quotient.mk _ d_out ∧ q' ≠ q}, openTri M c q') ∪
    (⋃ e ∈ {e : G.Dart | M.SameFace d_out e}, openCap c e)) ∩ (packingSkeleton M d_out c)ᶜ
  have hU_open : IsOpen U := (isOpen_openTri M c q).inter hskel_closed.isOpen_compl
  have hW_open : IsOpen W :=
    ((isOpen_biUnion fun _ _ ↦ isOpen_openTri M c _).union
      (isOpen_biUnion fun _ _ ↦ isOpen_openCap c _)).inter hskel_closed.isOpen_compl
  have hdisj : Disjoint U W := by
    rw [Set.disjoint_left]
    intro p ⟨hp_q, hp_ns⟩ ⟨hp_w, _⟩
    have hp_disk : p ∈ unitDisk := openTri_subset_unitDisk hT hdev hq hp_q
    have hun := mem_unique_region_of_mem_unitDisk_diff_skeleton hT hdev hs_outer hs_sum
      hp_disk hp_ns
    rcases hp_w with h1 | h2
    · rw [Set.mem_iUnion₂] at h1
      obtain ⟨q', ⟨hq', hne⟩, hp_q'⟩ := h1
      exact hne (hun.2.1 q' q hq' hq hp_q' hp_q)
    · rw [Set.mem_iUnion₂] at h2
      obtain ⟨e, he, hp_e⟩ := h2
      exact hun.2.2.2 q e hq he hp_q hp_e
  have hsub_union : connectedComponentIn (packingIntersticeComplement c r) z ⊆ U ∪ W := by
    intro p hp
    have hp_int : p ∈ packingIntersticeComplement c r := connectedComponentIn_subset _ _ hp
    have ⟨hp_disk, hp_ns⟩ := packingIntersticeComplement_subset_diff_skeleton hdev hs_outer hp_int
    have hun := mem_unique_region_of_mem_unitDisk_diff_skeleton hT hdev hs_outer hs_sum
      hp_disk hp_ns
    rcases hun.1 with ⟨q', hq', hp_q'⟩ | ⟨e, he, hp_e⟩
    · by_cases hqq' : q' = q
      · exact Or.inl ⟨hqq' ▸ hp_q', hp_ns⟩
      · exact Or.inr ⟨Or.inl (Set.mem_biUnion ⟨hq', hqq'⟩ hp_q'), hp_ns⟩
    · exact Or.inr ⟨Or.inr (Set.mem_biUnion he hp_e), hp_ns⟩
  have hne : (connectedComponentIn (packingIntersticeComplement c r) z ∩ U).Nonempty := by
    have ⟨_, hz_ns⟩ := packingIntersticeComplement_subset_diff_skeleton hdev hs_outer hz
    exact ⟨z, mem_connectedComponentIn hz, hzq, hz_ns⟩
  have hconn := isPreconnected_connectedComponentIn (F := packingIntersticeComplement c r) (x := z)
  exact (hconn.subset_left_of_subset_union hU_open hW_open hdisj hsub_union hne).trans
    Set.inter_subset_left

/-- Any connected component of `packingIntersticeComplement c r` containing a point of an outer
cap `openCap c e` is wholly contained in `openCap c e`. -/
lemma connectedComponentIn_interstice_subset_openCap {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out) {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0)
    (hs_sum : ∀ v, ¬ SimpleGraph.onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi)
    {z : ℂ} (hz : z ∈ packingIntersticeComplement c r)
    {e : G.Dart} (he : M.SameFace d_out e) (hze : z ∈ openCap c e) :
    connectedComponentIn (packingIntersticeComplement c r) z ⊆ openCap c e := by
  have hskel_closed : IsClosed (packingSkeleton M d_out c) := by
    let _ : Finite G.Dart := M.finite_dart
    rw [packingSkeleton_def]
    exact (isClosed_iUnion_of_finite fun _ ↦ isClosed_segment_complex _ _).union
      (isClosed_iUnion_of_finite fun _ ↦ isClosed_segment_complex _ _)
  set U := openCap c e ∩ (packingSkeleton M d_out c)ᶜ
  set W := ((⋃ q ∈ {q : Quotient (Perm.SameCycle.setoid M.facePerm) |
      q ≠ Quotient.mk _ d_out}, openTri M c q) ∪
    (⋃ e' ∈ {e' : G.Dart | M.SameFace d_out e' ∧ e' ≠ e}, openCap c e')) ∩
      (packingSkeleton M d_out c)ᶜ
  have hU_open : IsOpen U := (isOpen_openCap c e).inter hskel_closed.isOpen_compl
  have hW_open : IsOpen W :=
    ((isOpen_biUnion fun _ _ ↦ isOpen_openTri M c _).union
      (isOpen_biUnion fun _ _ ↦ isOpen_openCap c _)).inter hskel_closed.isOpen_compl
  have hdisj : Disjoint U W := by
    rw [Set.disjoint_left]
    intro p ⟨hp_e, hp_ns⟩ ⟨hp_w, _⟩
    have hp_disk : p ∈ unitDisk := openCap_subset_unitDisk c e hp_e
    have hun := mem_unique_region_of_mem_unitDisk_diff_skeleton hT hdev hs_outer hs_sum
      hp_disk hp_ns
    rcases hp_w with h1 | h2
    · rw [Set.mem_iUnion₂] at h1
      obtain ⟨q, hq, hp_q⟩ := h1
      exact hun.2.2.2 q e hq he hp_q hp_e
    · rw [Set.mem_iUnion₂] at h2
      obtain ⟨e', ⟨he', hne⟩, hp_e'⟩ := h2
      exact hne (hun.2.2.1 e' e he' he hp_e' hp_e)
  have hsub_union : connectedComponentIn (packingIntersticeComplement c r) z ⊆ U ∪ W := by
    intro p hp
    have hp_int : p ∈ packingIntersticeComplement c r := connectedComponentIn_subset _ _ hp
    have ⟨hp_disk, hp_ns⟩ := packingIntersticeComplement_subset_diff_skeleton hdev hs_outer hp_int
    have hun := mem_unique_region_of_mem_unitDisk_diff_skeleton hT hdev hs_outer hs_sum
      hp_disk hp_ns
    rcases hun.1 with ⟨q, hq, hp_q⟩ | ⟨e', he', hp_e'⟩
    · exact Or.inr ⟨Or.inl (Set.mem_biUnion hq hp_q), hp_ns⟩
    · by_cases hee' : e' = e
      · exact Or.inl ⟨hee' ▸ hp_e', hp_ns⟩
      · exact Or.inr ⟨Or.inr (Set.mem_biUnion ⟨he', hee'⟩ hp_e'), hp_ns⟩
  have hne : (connectedComponentIn (packingIntersticeComplement c r) z ∩ U).Nonempty := by
    have ⟨_, hz_ns⟩ := packingIntersticeComplement_subset_diff_skeleton hdev hs_outer hz
    exact ⟨z, mem_connectedComponentIn hz, hze, hz_ns⟩
  have hconn := isPreconnected_connectedComponentIn (F := packingIntersticeComplement c r) (x := z)
  exact (hconn.subset_left_of_subset_union hU_open hW_open hdisj hsub_union hne).trans
    Set.inter_subset_left

/-- In a `DiskCirclePacking`, if two closed balls `closedBall (c u) (r u)` and
`closedBall (c w') (r w')` (`u ≠ w`, `w' ≠ w`) both meet `closedBall (c w) (r w)` at the same
point `p`, then `u = w'`. -/
private lemma eq_of_tangent_at_same_point {V : Type*} {G : SimpleGraph V} {B : Set V}
    {c : V → ℂ} {r : V → ℝ} (hdcp : DiskCirclePacking G B c r)
    {w u w' : V} (huw : u ≠ w) (hw'w : w' ≠ w) {p : ℂ}
    (hpw : p ∈ Metric.closedBall (c w) (r w))
    (hpu : p ∈ Metric.closedBall (c u) (r u))
    (hpw' : p ∈ Metric.closedBall (c w') (r w')) : u = w' := by
  have hcol : ∀ {x : V}, x ≠ w → p ∈ Metric.closedBall (c x) (r x) →
      c x - p = ((r x / r w : ℝ) : ℂ) * (p - c w) := by
    intro x hxw hpx
    have hrx := hdcp.r_pos x
    have hrw := hdcp.r_pos w
    have hge : r x + r w ≤ dist (c x) (c w) := hdcp.add_r_le_dist hxw
    have hpx_le : dist p (c x) ≤ r x := Metric.mem_closedBall.mp hpx
    have hpw_le : dist p (c w) ≤ r w := Metric.mem_closedBall.mp hpw
    have htri : dist (c x) (c w) ≤ dist (c x) p + dist p (c w) := dist_triangle _ _ _
    rw [dist_comm (c x) p] at htri
    have hpx_eq : dist p (c x) = r x := by linarith
    have hpw_eq : dist p (c w) = r w := by linarith
    have hdxw : dist (c x) (c w) = r x + r w := by linarith
    set a := p - c w
    set b := c x - p
    have hna : ‖a‖ = r w := by rw [← dist_eq_norm]; exact hpw_eq
    have hnb : ‖b‖ = r x := by rw [← dist_eq_norm, dist_comm]; exact hpx_eq
    have hnab : ‖a + b‖ = r w + r x := by
      rw [show a + b = c x - c w by ring, ← dist_eq_norm]; linarith
    have hsq : ‖((r x : ℝ) : ℂ) * a - ((r w : ℝ) : ℂ) * b‖ ^ 2 = 0 := by
      have h1 : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (starRingEnd ℂ a * b).re + ‖b‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      have hdot : (starRingEnd ℂ a * b).re = r w * r x := by
        rw [hna, hnb, hnab] at h1; linarith
      rw [← Complex.normSq_eq_norm_sq]
      have hexp : Complex.normSq (((r x : ℝ) : ℂ) * a - ((r w : ℝ) : ℂ) * b) =
          r x ^ 2 * Complex.normSq a - 2 * r w * r x * (starRingEnd ℂ a * b).re +
            r w ^ 2 * Complex.normSq b := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
          Complex.conj_im]; ring
      rw [hexp, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hna, hnb, hdot]; ring
    have hzero : ((r x : ℝ) : ℂ) * a - ((r w : ℝ) : ℂ) * b = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hrw_ne : (r w : ℂ) ≠ 0 := by exact_mod_cast hrw.ne'
    calc b = (((r w : ℝ) : ℂ) * b) / (r w : ℂ) := by field_simp [hrw_ne]
      _ = (((r x : ℝ) : ℂ) * a) / (r w : ℂ) := by rw [sub_eq_zero.mp hzero]
      _ = ((r x / r w : ℝ) : ℂ) * a := by push_cast; ring
  have h1 := hcol huw hpu
  have h2 := hcol hw'w hpw'
  have hrw := hdcp.r_pos w
  have hru := hdcp.r_pos u
  have hrw' := hdcp.r_pos w'
  have hpw_eq : dist p (c w) = r w := by
    have hge : r u + r w ≤ dist (c u) (c w) := hdcp.add_r_le_dist huw
    have htri := dist_triangle (c u) p (c w)
    rw [dist_comm (c u) p] at htri
    linarith [Metric.mem_closedBall.mp hpu, Metric.mem_closedBall.mp hpw]
  by_contra hne
  set ε := min (r u / 2) (r w' / 2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  set q := p + ((ε / r w : ℝ) : ℂ) * (p - c w)
  have hqu : q ∈ Metric.ball (c u) (r u) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : q - c u = -(((r u / r w - ε / r w : ℝ) : ℂ) * (p - c w)) := by
      dsimp only [q]; rw [show q - c u = (p + ((ε / r w : ℝ) : ℂ) * (p - c w) - p) - (c u - p)
        by ring, h1]; push_cast; ring
    have hpos' : 0 ≤ r u / r w - ε / r w := by
      rw [← sub_div]; exact div_nonneg (by linarith [min_le_left (r u / 2) (r w' / 2)]) hrw.le
    rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos',
      show ‖p - c w‖ = r w by rw [← dist_eq_norm]; exact hpw_eq, ← sub_div,
      div_mul_cancel₀ _ hrw.ne']
    linarith
  have hqw' : q ∈ Metric.ball (c w') (r w') := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : q - c w' = -(((r w' / r w - ε / r w : ℝ) : ℂ) * (p - c w)) := by
      dsimp only [q]; rw [show q - c w' = (p + ((ε / r w : ℝ) : ℂ) * (p - c w) - p) - (c w' - p)
        by ring, h2]; push_cast; ring
    have hpos' : 0 ≤ r w' / r w - ε / r w := by
      rw [← sub_div]; exact div_nonneg (by linarith [min_le_right (r u / 2) (r w' / 2)]) hrw.le
    rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos',
      show ‖p - c w‖ = r w by rw [← dist_eq_norm]; exact hpw_eq, ← sub_div,
      div_mul_cancel₀ _ hrw.ne']
    linarith
  exact Set.disjoint_left.mp (hdcp.disjoint_ball hne) hqu hqw'

/-- If a closed packing disk `closedBall (c u) (r u)` meets a closed edge `segment ℝ (c a) (c b)`
of two adjacent vertices `a, b` and `p ∉ Metric.ball (c u) (r u)`, then `u = a ∨ u = b`. -/
private lemma eq_of_closedBall_inter_adj_segment {V : Type*} {G : SimpleGraph V} {B : Set V}
    {c : V → ℂ} {r : V → ℝ} (hdcp : DiskCirclePacking G B c r)
    {a b u : V} (hadj : G.Adj a b) {p : ℂ}
    (hp_seg : p ∈ segment ℝ (c a) (c b)) (hpu : p ∈ Metric.closedBall (c u) (r u)) :
    u = a ∨ u = b := by
  by_contra hneither
  push Not at hneither
  obtain ⟨hua, hub⟩ := hneither
  obtain ⟨t, ht0, ht1, hEq⟩ := (mem_segment_iff_complex (c a) (c b) p).mp hp_seg
  have hab : dist (c a) (c b) = r a + r b := (hdcp.adj_iff_tangent (G.ne_of_adj hadj)).mp hadj
  have hnorm_ab : ‖c b - c a‖ = r a + r b := by rw [← dist_eq_norm, dist_comm]; exact hab
  have hda : dist p (c a) = t * (r a + r b) := by
    rw [dist_eq_norm, hEq,
      show ((1 - t : ℝ) : ℂ) * c a + (t : ℂ) * c b - c a = (t : ℂ) * (c b - c a) by
        push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0, hnorm_ab]
  have hdb : dist p (c b) = (1 - t) * (r a + r b) := by
    rw [dist_eq_norm, hEq,
      show ((1 - t : ℝ) : ℂ) * c a + (t : ℂ) * c b - c b =
        -(((1 - t : ℝ) : ℂ) * (c b - c a)) by push_cast; ring,
      norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht1), hnorm_ab]
  have hsum : dist p (c a) + dist p (c b) = r a + r b := by rw [hda, hdb]; ring
  have hda_ge : r a ≤ dist p (c a) := by
    have hge := hdcp.add_r_le_dist hua
    have htri := dist_triangle (c u) p (c a)
    rw [dist_comm (c u) p] at htri
    linarith [Metric.mem_closedBall.mp hpu]
  have hdb_ge : r b ≤ dist p (c b) := by
    have hge := hdcp.add_r_le_dist hub
    have htri := dist_triangle (c u) p (c b)
    rw [dist_comm (c u) p] at htri
    linarith [Metric.mem_closedBall.mp hpu]
  have hpa : p ∈ Metric.closedBall (c a) (r a) := Metric.mem_closedBall.mpr (by linarith)
  have hpb : p ∈ Metric.closedBall (c b) (r b) := Metric.mem_closedBall.mpr (by linarith)
  exact hub (eq_of_tangent_at_same_point hdcp hua (G.ne_of_adj hadj).symm hpa hpu hpb)

/-- Any closed disk meeting `closure (openTri M c q)` for an inner face `q ≠ ⟦d_out⟧` must belong
to one of the three vertices of `q`. -/
lemma isTriIncident_of_closure_inter_closedBall_nonempty {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out) {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0)
    (hs_sum : ∀ v, ¬ SimpleGraph.onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi)
    {q : Quotient (Perm.SameCycle.setoid M.facePerm)} (hq : q ≠ Quotient.mk _ d_out) {u : V}
    (hne : (closure (openTri M c q) ∩ Metric.closedBall (c u) (r u)).Nonempty) :
    isTriIncident M u q := by
  by_contra hni
  obtain ⟨p, hp_cl, hp_ball⟩ := hne
  have hdcp := diskCirclePacking_of_isDevelopingPacking hT hdev hs_outer hs_sum
  have hopen_star := isOpen_starRegion hT hdev hs_outer hs_sum u
  have hdisj_open := (starRegion_disjoint_nonincident hT hdev hs_outer hs_sum u).1 q hq hni
  have hdisj_cl : Disjoint (starRegion M d_out c u) (closure (openTri M c q)) :=
    hdisj_open.closure_right hopen_star
  have hp_not_tri : p ∉ openTri M c q := by
    intro hpt
    have hp_cl_ball : p ∈ closure (Metric.ball (c u) (r u)) := by
      rwa [closure_ball (c u) (hdev.r_pos u).ne']
    obtain ⟨z, hzt, hzb⟩ := mem_closure_iff.mp hp_cl_ball (openTri M c q) (isOpen_openTri M c q) hpt
    exact Set.disjoint_left.mp hdisj_open
      (ball_subset_starRegion hT hdev hs_outer hs_sum u hzb) hzt
  set e₀ := q.out
  have he0 : ¬ M.SameFace e₀ d_out := fun hsf ↦
    hq (by rw [← Quotient.out_eq q]; exact Quotient.sound hsf)
  have hpos : IsPosOrientedTriple (c e₀.snd) (c e₀.fst) (c (M.facePerm e₀).snd) :=
    pos_inner_facePerm hdev he0
  rw [openTri_def] at hp_cl hp_not_tri
  have hle := closure_openTriOfDart_subset M c e₀ hp_cl
  rw [openTriOfDart_def] at hp_not_tri
  have hbd := mem_tri_boundary_of_closure_diff hpos hle.1 hle.2.1 hle.2.2 hp_not_tri
  have hinc_fst : isTriIncident M e₀.fst q := ⟨e₀, rfl, Quotient.out_eq q⟩
  have hinc_snd : isTriIncident M e₀.snd q :=
    ⟨M.facePerm e₀, M.facePerm_fst e₀, (Quotient.sound (s := Perm.SameCycle.setoid M.facePerm)
      ⟨-1, by rw [zpow_neg_one, Perm.inv_def]; exact M.facePerm.symm_apply_apply _⟩).trans
      (Quotient.out_eq q)⟩
  have hinc_thd : isTriIncident M (M.facePerm e₀).snd q :=
    ⟨M.facePerm (M.facePerm e₀), M.facePerm_fst _,
      (Quotient.sound (s := Perm.SameCycle.setoid M.facePerm) ⟨-2, by
        have h2 : (M.facePerm ^ (-2 : ℤ)) (M.facePerm (M.facePerm e₀)) =
            M.facePerm⁻¹ (M.facePerm⁻¹ (M.facePerm (M.facePerm e₀))) := by
          rw [show (-2 : ℤ) = -1 - 1 by norm_num, zpow_sub_one, zpow_neg_one]; rfl
        rw [h2, Perm.inv_def, M.facePerm.symm_apply_apply, M.facePerm.symm_apply_apply]⟩).trans
      (Quotient.out_eq q)⟩
  have ⟨hadj1, hadj2⟩ := tri_vertices_adj_of_incident hT he0
  have hadj3 : G.Adj e₀.snd (M.facePerm e₀).snd := by
    have := (M.facePerm e₀).adj; rwa [M.facePerm_fst] at this
  rcases hbd with (hs1 | hs2) | hs3
  · rcases eq_of_closedBall_inter_adj_segment hdcp hadj1.symm hs1 hp_ball with rfl | rfl
    · exact hni hinc_snd
    · exact hni hinc_fst
  · rcases eq_of_closedBall_inter_adj_segment hdcp hadj2 hs2 hp_ball with rfl | rfl
    · exact hni hinc_fst
    · exact hni hinc_thd
  · rcases eq_of_closedBall_inter_adj_segment hdcp hadj3.symm hs3 hp_ball with rfl | rfl
    · exact hni hinc_thd
    · exact hni hinc_snd

/-- Any point of `unitCircle` lying in `closure (openCap c e)` for an outer dart `e` cannot be
`unitDir (c u)` for an outer vertex `u ∉ {e.fst, e.snd}`. -/
private lemma unitDir_not_mem_closure_openCap {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out) {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0)
    (hs_sum : ∀ v, ¬ SimpleGraph.onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi)
    {e : G.Dart} (he : M.SameFace d_out e) {u : V} (hu_out : SimpleGraph.onOuter M d_out u)
    (hni : ¬ isCapIncident u e) :
    unitDir (c u) ∉ closure (openCap c e) := by
  obtain ⟨horient, hc_ne0, hu_inj⟩ :=
    respectsPlanarMapOrientation_of_isDevelopingPacking hT hdev hs_outer hs_sum
  obtain ⟨d_u, hdu_sf, hdu_fst⟩ := hu_out
  have hsf_fp : M.SameFace d_out (M.facePerm e) := he.trans ⟨1, by simp⟩
  have hdu_ne_e : d_u ≠ e := fun h ↦ hni (Or.inl (h ▸ hdu_fst))
  have hdu_ne_fp : d_u ≠ M.facePerm e := fun h ↦ by
    apply hni; right
    have := M.facePerm_fst e; rw [← h, hdu_fst] at this; exact this.symm
  have hlt_ang : ccwAngle (unitDir (c e.fst)) (unitDir (c e.snd)) <
      ccwAngle (unitDir (c e.fst)) (unitDir (c u)) := by
    have h := horient.outer_ccw he hdu_sf hdu_ne_e hdu_ne_fp
    rwa [M.facePerm_fst, hdu_fst] at h
  set u₀ := unitDir (c e.fst)
  set u₁ := unitDir (c e.snd)
  set u_u := unitDir (c u)
  set φ := ccwAngle u₀ u₁
  set ψ := ccwAngle u₀ u_u
  have hc0 : c e.fst ≠ 0 := hc_ne0 e he
  have hc1 : c e.snd ≠ 0 := by simpa only [M.facePerm_fst] using hc_ne0 (M.facePerm e) hsf_fp
  have hcu : c u ≠ 0 := hdu_fst ▸ hc_ne0 d_u hdu_sf
  have ha0 : 0 < ‖c e.fst‖ := norm_pos_iff.mpr hc0
  have hb0 : 0 < ‖c e.snd‖ := norm_pos_iff.mpr hc1
  have ha1 : ‖c e.fst‖ < 1 := by linarith [hdev.r_pos e.fst, hdev.norm_add_r_le_one e.fst]
  have hb1 : ‖c e.snd‖ < 1 := by linarith [hdev.r_pos e.snd, hdev.norm_add_r_le_one e.snd]
  have hu_ne : u₀ ≠ u₁ := by
    intro hEq
    dsimp only [u₀, u₁] at hEq
    rw [← M.facePerm_fst e] at hEq
    exact facePerm_ne_self M e (hu_inj he hsf_fp hEq).symm
  have hφ_pos : 0 < φ := by
    rcases eq_or_lt_of_le (ccwAngle_nonneg u₀ u₁) with h0 | hgt
    · exfalso; apply hu_ne
      have := unitDir_div_eq_exp_ccwAngle (unitDir_ne_zero (c e.fst)) (unitDir_ne_zero (c e.snd))
      rw [← h0] at this
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, unitDir_unitDir] at this
      exact (div_eq_one_iff_eq (unitDir_ne_zero _)).mp this |>.symm
    · exact hgt
  have hψ_lt : ψ < 2 * Real.pi := ccwAngle_lt_two_pi u₀ u_u
  have hcr_u0_uu : cross2 u₀ u_u = Real.sin ψ := cross2_unitDir_eq_sin (c e.fst) (c u)
  have hsub_ang : ccwAngle u₁ u_u = ψ - φ :=
    ccwAngle_sub_of_le (unitDir_ne_zero _) (unitDir_ne_zero _) (unitDir_ne_zero _) hφ_pos hlt_ang.le
  have hcr_uu_u1 : cross2 u_u u₁ = -Real.sin (ψ - φ) := by
    rw [cross2_anticomm]
    have := cross2_unitDir_eq_sin (c e.snd) (c u)
    change cross2 u₁ u_u = Real.sin (ccwAngle u₁ u_u) at this
    rw [hsub_ang] at this
    linarith
  intro hmem
  rw [openCap_def] at hmem
  dsimp only at hmem
  split_ifs at hmem with hlt_pi heq_pi
  · have hcl1 : 0 ≤ cross2 u₀ u_u := by
      have hsub : {z ∈ unitDisk | IsPosOrientedTriple (c e.snd) (c e.fst) z ∧
          IsPosOrientedTriple 0 u₀ z ∧ IsPosOrientedTriple 0 z u₁} ⊆ {z : ℂ | 0 ≤ cross2 u₀ z} := by
        intro z hz; have := (isPosOrientedTriple_iff_cross2 _ _ _).mp hz.2.2.1
        rw [sub_zero, sub_zero] at this; exact this.le
      have hclosed : IsClosed {z : ℂ | 0 ≤ cross2 u₀ z} :=
        isClosed_le continuous_const ((continuous_cross2_right 0 u₀).congr fun z ↦ by
          simp only [sub_zero])
      exact closure_minimal hsub hclosed hmem
    have hcl2 : 0 ≤ cross2 u_u u₁ := by
      have hsub : {z ∈ unitDisk | IsPosOrientedTriple (c e.snd) (c e.fst) z ∧
          IsPosOrientedTriple 0 u₀ z ∧ IsPosOrientedTriple 0 z u₁} ⊆ {z : ℂ | 0 ≤ cross2 z u₁} := by
        intro z hz; have := (isPosOrientedTriple_iff_cross2 _ _ _).mp hz.2.2.2
        rw [sub_zero, sub_zero] at this; exact this.le
      have hclosed : IsClosed {z : ℂ | 0 ≤ cross2 z u₁} := by
        have hcont : Continuous (fun z : ℂ ↦ cross2 z u₁) :=
          (continuous_cross2_right 0 u₁).neg.congr fun z ↦ by
            rw [Pi.neg_apply, sub_zero, sub_zero, cross2_anticomm]; ring
        exact isClosed_le continuous_const hcont
      exact closure_minimal hsub hclosed hmem
    rw [hcr_u0_uu] at hcl1
    rw [hcr_uu_u1] at hcl2
    by_cases hψ_gt : Real.pi < ψ
    · linarith [sin_neg_of_pi_lt_of_lt_two_pi hψ_gt hψ_lt]
    · push Not at hψ_gt
      have hsin_pos : 0 < Real.sin (ψ - φ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith
  · have hcl : 0 ≤ cross2 (c e.fst - c e.snd) (u_u - c e.snd) := by
      have hsub : {z ∈ unitDisk | IsPosOrientedTriple (c e.snd) (c e.fst) z} ⊆
          {z : ℂ | 0 ≤ cross2 (c e.fst - c e.snd) (z - c e.snd)} := fun z hz ↦
        ((isPosOrientedTriple_iff_cross2 _ _ _).mp hz.2).le
      have hclosed : IsClosed {z : ℂ | 0 ≤ cross2 (c e.fst - c e.snd) (z - c e.snd)} :=
        isClosed_le continuous_const (continuous_cross2_right _ _)
      exact closure_minimal hsub hclosed hmem
    have hca : c e.fst = ((‖c e.fst‖ : ℝ) : ℂ) * u₀ := (mul_unitDir_eq_self (c e.fst)).symm
    have hcb : c e.snd = ((‖c e.snd‖ : ℝ) : ℂ) * u₁ := (mul_unitDir_eq_self (c e.snd)).symm
    have hu1_neg : u₁ = -u₀ := unitDir_eq_neg_of_ccwAngle_eq_pi (c e.fst) (c e.snd) heq_pi
    have hpi_cr : cross2 (c e.fst - c e.snd) (u_u - c e.snd) =
        (‖c e.fst‖ + ‖c e.snd‖) * cross2 u₀ u_u := by
      conv_lhs => rw [hca, hcb, hu1_neg]
      exact openCap_cross2_edge_pi ‖c e.fst‖ ‖c e.snd‖ u₀ u_u
    rw [hpi_cr, hcr_u0_uu] at hcl
    have hsin_neg : Real.sin ψ < 0 :=
      sin_neg_of_pi_lt_of_lt_two_pi (by linarith) hψ_lt
    nlinarith
  · have hφ_gt : Real.pi < φ := lt_of_le_of_ne (not_lt.mp hlt_pi) (Ne.symm heq_pi)
    have hneg1 : cross2 u₀ u_u < 0 := by
      rw [hcr_u0_uu]; exact sin_neg_of_pi_lt_of_lt_two_pi (by linarith) hψ_lt
    have hneg2 : cross2 u_u u₁ < 0 := by
      rw [hcr_uu_u1]
      have hsin_pos : 0 < Real.sin (ψ - φ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith
    have hsin_φ_neg : Real.sin φ < 0 :=
      sin_neg_of_pi_lt_of_lt_two_pi hφ_gt (ccwAngle_lt_two_pi u₀ u₁)
    have hcr_u0_u1 : cross2 u₀ u₁ = Real.sin φ := cross2_unitDir_eq_sin (c e.fst) (c e.snd)
    set α := cross2 u_u u₁ / cross2 u₀ u₁
    set β := cross2 u₀ u_u / cross2 u₀ u₁
    have hα_pos : 0 < α := div_pos_of_neg_of_neg hneg2 (by linarith)
    have hβ_pos : 0 < β := div_pos_of_neg_of_neg hneg1 (by linarith)
    have huu_combo : u_u = ((α : ℝ) : ℂ) * u₀ + ((β : ℝ) : ℂ) * u₁ := by
      have hc := barycentric_combo (0 : ℂ) u₀ u₁ u_u
      simp only [sub_zero, zero_sub, mul_zero, zero_add] at hc
      have hc1' : cross2 (u₁ - u₀) (u_u - u₀) + cross2 (-u₁) (u_u - u₁) + cross2 u₀ u_u =
          cross2 u₀ u₁ := by
        have := barycentric_sum (0 : ℂ) u₀ u₁ u_u
        simpa only [sub_zero, zero_sub] using this
      have hc2' : cross2 (-u₁) (u_u - u₁) = cross2 u_u u₁ := by
        simp only [cross2_expand, Complex.neg_re, Complex.neg_im, Complex.sub_re,
          Complex.sub_im]; ring
      rw [hc2'] at hc
      have hne0 : (cross2 u₀ u₁ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : cross2 u₀ u₁ ≠ 0)
      calc u_u = ((cross2 u₀ u₁ : ℂ) * u_u) / (cross2 u₀ u₁ : ℂ) := by field_simp [hne0]
        _ = (((cross2 u_u u₁ : ℝ) : ℂ) * u₀ + ((cross2 u₀ u_u : ℝ) : ℂ) * u₁) /
              (cross2 u₀ u₁ : ℂ) := by rw [hc]
        _ = ((α : ℝ) : ℂ) * u₀ + ((β : ℝ) : ℂ) * u₁ := by dsimp only [α, β]; push_cast; ring
    have hαβ_ge : 1 ≤ α + β := by
      have h1 : ‖u_u‖ ≤ ‖((α : ℝ) : ℂ) * u₀‖ + ‖((β : ℝ) : ℂ) * u₁‖ := by
        rw [huu_combo]; exact norm_add_le _ _
      rw [norm_unitDir, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        norm_unitDir, norm_unitDir, mul_one, mul_one,
        Real.norm_of_nonneg hα_pos.le, Real.norm_of_nonneg hβ_pos.le] at h1
      exact h1
    have hneg3 : cross2 (c e.fst - c e.snd) (u_u - c e.snd) < 0 := by
      set na := ‖c e.fst‖
      set nb := ‖c e.snd‖
      have hca : c e.fst = (na : ℂ) * u₀ := (mul_unitDir_eq_self (c e.fst)).symm
      have hcb : c e.snd = (nb : ℂ) * u₁ := (mul_unitDir_eq_self (c e.snd)).symm
      have hEq : cross2 (c e.fst - c e.snd) (u_u - c e.snd) =
          (na * β + nb * α - na * nb) * cross2 u₀ u₁ := by
        rw [hca, hcb, huu_combo]
        simp only [cross2_expand, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      have hpos_coeff : 0 < na * β + nb * α - na * nb := by
        have hid : na * β + nb * α - na * nb =
            na * (1 - nb) * β + nb * (1 - na) * α + na * nb * (α + β - 1) := by ring
        rw [hid]
        have t1 : 0 < na * (1 - nb) * β := mul_pos (mul_pos ha0 (sub_pos.mpr hb1)) hβ_pos
        have t2 : 0 < nb * (1 - na) * α := mul_pos (mul_pos hb0 (sub_pos.mpr ha1)) hα_pos
        have t3 : 0 ≤ na * nb * (α + β - 1) :=
          mul_nonneg (mul_nonneg ha0.le hb0.le) (sub_nonneg.mpr hαβ_ge)
        linarith
      rw [hEq, hcr_u0_u1]; nlinarith
    have hopen_neg : IsOpen {z : ℂ | cross2 (c e.fst - c e.snd) (z - c e.snd) < 0 ∧
        cross2 u₀ z < 0 ∧ cross2 z u₁ < 0} := by
      have h1 : IsOpen {z : ℂ | cross2 (c e.fst - c e.snd) (z - c e.snd) < 0} :=
        isOpen_lt (continuous_cross2_right _ _) continuous_const
      have h2 : IsOpen {z : ℂ | cross2 u₀ z < 0} :=
        isOpen_lt ((continuous_cross2_right 0 u₀).congr fun z ↦ by simp only [sub_zero])
          continuous_const
      have h3 : IsOpen {z : ℂ | cross2 z u₁ < 0} :=
        isOpen_lt ((continuous_cross2_right 0 u₁).neg.congr fun z ↦ by
          rw [Pi.neg_apply, sub_zero, sub_zero, cross2_anticomm]; ring) continuous_const
      exact h1.inter (h2.inter h3)
    obtain ⟨z, ⟨hz1, hz2, hz3⟩, hzc⟩ := mem_closure_iff.mp hmem _ hopen_neg ⟨hneg3, hneg1, hneg2⟩
    rcases hzc.2 with h | h | h
    · linarith [(isPosOrientedTriple_iff_cross2 _ _ _).mp h]
    · have := (isPosOrientedTriple_iff_cross2 _ _ _).mp h
      rw [sub_zero, sub_zero] at this; linarith
    · have := (isPosOrientedTriple_iff_cross2 _ _ _).mp h
      rw [sub_zero, sub_zero] at this; linarith

/-- Any closed disk meeting `closure (openCap c e)` for an outer dart `e` must belong to one of
the two endpoints `e.fst`, `e.snd` of `e`. -/
lemma isCapIncident_of_closure_inter_closedBall_nonempty {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out) {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0)
    (hs_sum : ∀ v, ¬ SimpleGraph.onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi)
    {e : G.Dart} (he : M.SameFace d_out e) {u : V}
    (hne : (closure (openCap c e) ∩ Metric.closedBall (c u) (r u)).Nonempty) :
    isCapIncident u e := by
  by_contra hni
  obtain ⟨p, hp_cl, hp_ball⟩ := hne
  have hdcp := diskCirclePacking_of_isDevelopingPacking hT hdev hs_outer hs_sum
  obtain ⟨_, hc_ne0, hu_inj⟩ :=
    respectsPlanarMapOrientation_of_isDevelopingPacking hT hdev hs_outer hs_sum
  have hsf_fp : M.SameFace d_out (M.facePerm e) := he.trans ⟨1, by simp⟩
  have hopen_star := isOpen_starRegion hT hdev hs_outer hs_sum u
  have hdisj_open := (starRegion_disjoint_nonincident hT hdev hs_outer hs_sum u).2 e he hni
  have hp_not_cap : p ∉ openCap c e := by
    intro hpc
    have hp_cl_ball : p ∈ closure (Metric.ball (c u) (r u)) := by
      rwa [closure_ball (c u) (hdev.r_pos u).ne']
    obtain ⟨z, hzc, hzb⟩ := mem_closure_iff.mp hp_cl_ball (openCap c e) (isOpen_openCap c e) hpc
    exact Set.disjoint_left.mp hdisj_open
      (ball_subset_starRegion hT hdev hs_outer hs_sum u hzb) hzc
  have hp_le1 : ‖p‖ ≤ 1 := by
    have hsub : openCap c e ⊆ Metric.closedBall (0 : ℂ) 1 := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (mem_unitDisk.mp (openCap_subset_unitDisk c e hz)).le
    simpa [Metric.mem_closedBall, dist_zero_right] using
      closure_minimal hsub Metric.isClosed_closedBall hp_cl
  rcases eq_or_lt_of_le hp_le1 with hp_eq1 | hp_lt1
  · have hcu_r_ge : 1 ≤ ‖c u‖ + r u := by
      have h1 : ‖p‖ ≤ ‖c u‖ + ‖p - c u‖ := by
        simpa [add_sub_cancel] using norm_add_le (c u) (p - c u)
      have h2 : ‖p - c u‖ ≤ r u := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp_ball
      linarith
    have hu_out : SimpleGraph.onOuter M d_out u := by
      by_contra hnot
      linarith [norm_add_r_lt_one_of_not_onOuter hdev hs_sum hnot]
    have hcu_ne : c u ≠ 0 := by
      obtain ⟨d_u, hdu_sf, hdu_fst⟩ := hu_out
      exact hdu_fst ▸ hc_ne0 d_u hdu_sf
    have hpu_eq : p = unitDir (c u) := by
      have hcu_r : ‖c u‖ + r u = 1 := norm_add_r_eq_one_of_onOuter hdev hs_outer hu_out
      have hru := hdev.r_pos u
      have hnorm_p_cu : ‖p - c u‖ = r u := by
        have h1 : ‖p‖ ≤ ‖c u‖ + ‖p - c u‖ := by
          simpa [add_sub_cancel] using norm_add_le (c u) (p - c u)
        have h2 : ‖p - c u‖ ≤ r u := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp_ball
        linarith
      have hsq : ‖p - unitDir (c u)‖ ^ 2 = 0 := by
        have hcu_u : c u = ((‖c u‖ : ℝ) : ℂ) * unitDir (c u) := (mul_unitDir_eq_self (c u)).symm
        have hdot : (starRingEnd ℂ (c u) * p).re = ‖c u‖ := by
          have h1 : ‖p - c u‖ ^ 2 = ‖p‖ ^ 2 - 2 * (starRingEnd ℂ (c u) * p).re + ‖c u‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
              ← Complex.normSq_eq_norm_sq]
            simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
              Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
          rw [hnorm_p_cu, hp_eq1] at h1
          nlinarith
        have hdot_u : (starRingEnd ℂ (unitDir (c u)) * p).re = 1 := by
          have h1 : (starRingEnd ℂ (c u) * p).re =
              ‖c u‖ * (starRingEnd ℂ (unitDir (c u)) * p).re := by
            conv_lhs => rw [hcu_u]
            simp only [map_mul, Complex.conj_ofReal, mul_assoc, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          have hpos_cu : 0 < ‖c u‖ := norm_pos_iff.mpr hcu_ne
          nlinarith
        rw [← Complex.normSq_eq_norm_sq]
        have hexp : Complex.normSq (p - unitDir (c u)) =
            Complex.normSq p - 2 * (starRingEnd ℂ (unitDir (c u)) * p).re +
              Complex.normSq (unitDir (c u)) := by
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
            Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
        rw [hexp, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hp_eq1, norm_unitDir,
          hdot_u]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    exact unitDir_not_mem_closure_openCap hT hdev hs_outer hs_sum he hu_out hni (hpu_eq ▸ hp_cl)
  · have hc0 : c e.fst ≠ 0 := hc_ne0 e he
    have hc1 : c e.snd ≠ 0 := by simpa only [M.facePerm_fst] using hc_ne0 (M.facePerm e) hsf_fp
    have hlt1 : ∀ v : V, ‖c v‖ < 1 := fun v ↦ by linarith [hdev.r_pos v, hdev.norm_add_r_le_one v]
    have hu_ne : unitDir (c e.fst) ≠ unitDir (c e.snd) := by
      intro hEq
      rw [← M.facePerm_fst e] at hEq
      exact facePerm_ne_self M e (hu_inj he hsf_fp hEq).symm
    have hbd := mem_cap_boundary_of_closure_diff hc0 hc1 (hlt1 e.fst) (hlt1 e.snd) hu_ne
      (mem_unitDisk.mpr hp_lt1) hp_cl hp_not_cap
    rcases hbd with (hs1 | hs2) | hs3
    · rcases eq_of_closedBall_inter_adj_segment hdcp e.adj hs1 hp_ball with rfl | rfl
      · exact hni (Or.inl rfl)
      · exact hni (Or.inr rfl)
    · have hb0 := norm_add_r_eq_one_of_onOuter hdev hs_outer ⟨e, he, rfl⟩
      obtain ⟨t, ht0, ht1, hEq⟩ := (mem_segment_iff_complex _ _ p).mp hs2
      have ht_lt1 : t < 1 := by
        rcases eq_or_lt_of_le ht1 with rfl | hlt
        · exfalso; rw [hEq] at hp_lt1; simp [norm_unitDir] at hp_lt1
        · exact hlt
      have hp_in_ball : p ∈ Metric.ball (c e.fst) (r e.fst) := by
        rw [Metric.mem_ball, dist_eq_norm, hEq]
        set u0 := unitDir (c e.fst)
        set na := ‖c e.fst‖
        have hsub : ((1 - t : ℝ) : ℂ) * c e.fst + (t : ℂ) * u0 - c e.fst =
            ((t * r e.fst : ℝ) : ℂ) * u0 := by
          have hca : c e.fst = (na : ℂ) * u0 := (mul_unitDir_eq_self (c e.fst)).symm
          have hr : (1 - na : ℂ) = (r e.fst : ℂ) := by
            exact_mod_cast (by linarith : 1 - na = r e.fst)
          rw [hca]
          push_cast; rw [show ((1 - (t : ℂ)) * ((na : ℂ) * u0) + (t : ℂ) * u0 - (na : ℂ) * u0) =
            (t : ℂ) * (1 - (na : ℂ)) * u0 by ring, hr]
        rw [hsub, norm_mul, Complex.norm_real, norm_unitDir, mul_one,
          Real.norm_of_nonneg (mul_nonneg ht0 (hdev.r_pos e.fst).le)]
        nlinarith [hdev.r_pos e.fst]
      have hge := hdcp.add_r_le_dist (fun h ↦ hni (Or.inl h))
      have htri := dist_triangle (c u) p (c e.fst)
      rw [dist_comm (c u) p, dist_comm (c u) (c e.fst)] at htri
      linarith [Metric.mem_closedBall.mp hp_ball, Metric.mem_ball.mp hp_in_ball]
    · have hb1 := norm_add_r_eq_one_of_onOuter hdev hs_outer
        ⟨M.facePerm e, hsf_fp, M.facePerm_fst e⟩
      obtain ⟨t, ht0, ht1, hEq⟩ := (mem_segment_iff_complex _ _ p).mp hs3
      have ht_lt1 : t < 1 := by
        rcases eq_or_lt_of_le ht1 with rfl | hlt
        · exfalso; rw [hEq] at hp_lt1; simp [norm_unitDir] at hp_lt1
        · exact hlt
      have hp_in_ball : p ∈ Metric.ball (c e.snd) (r e.snd) := by
        rw [Metric.mem_ball, dist_eq_norm, hEq]
        set u1 := unitDir (c e.snd)
        set nb := ‖c e.snd‖
        have hsub : ((1 - t : ℝ) : ℂ) * c e.snd + (t : ℂ) * u1 - c e.snd =
            ((t * r e.snd : ℝ) : ℂ) * u1 := by
          have hcb : c e.snd = (nb : ℂ) * u1 := (mul_unitDir_eq_self (c e.snd)).symm
          have hr : (1 - nb : ℂ) = (r e.snd : ℂ) := by
            exact_mod_cast (by linarith : 1 - nb = r e.snd)
          rw [hcb]
          push_cast; rw [show ((1 - (t : ℂ)) * ((nb : ℂ) * u1) + (t : ℂ) * u1 - (nb : ℂ) * u1) =
            (t : ℂ) * (1 - (nb : ℂ)) * u1 by ring, hr]
        rw [hsub, norm_mul, Complex.norm_real, norm_unitDir, mul_one,
          Real.norm_of_nonneg (mul_nonneg ht0 (hdev.r_pos e.snd).le)]
        nlinarith [hdev.r_pos e.snd]
      have hge := hdcp.add_r_le_dist (fun h ↦ hni (Or.inr h))
      have htri := dist_triangle (c u) p (c e.snd)
      rw [dist_comm (c u) p, dist_comm (c u) (c e.snd)] at htri
      linarith [Metric.mem_closedBall.mp hp_ball, Metric.mem_ball.mp hp_in_ball]

/-- **Main Realization Theorem (Oriented Triangulation Disk Packing)**: every developing circle
packing of `(M, d_out)` satisfying `hs_outer` and `hs_sum` is an
`IsOrientedTriangulationDiskPacking`. -/
theorem isOrientedTriangulationDiskPacking_of_isDevelopingPacking {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out) {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0)
    (hs_sum : ∀ v, ¬ SimpleGraph.onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi) :
    IsOrientedTriangulationDiskPacking M d_out c r := by
  have hdcp := diskCirclePacking_of_isDevelopingPacking hT hdev hs_outer hs_sum
  have horient := (respectsPlanarMapOrientation_of_isDevelopingPacking hT hdev hs_outer hs_sum).1
  refine
    { toDiskCirclePacking := hdcp
      interstice_adj := fun z hz u v huv hne_u hne_v ↦ ?_
      interstice_boundary := fun z hz hne_bd u hne_u ↦ ?_
      rot_ccw := horient.rot_ccw
      outer_ccw := horient.outer_ccw }
  · have ⟨hz_disk, hz_ns⟩ := packingIntersticeComplement_subset_diff_skeleton hdev hs_outer hz
    have hun := mem_unique_region_of_mem_unitDisk_diff_skeleton hT hdev hs_outer hs_sum
      hz_disk hz_ns
    rcases hun.1 with ⟨q, hq, hzq⟩ | ⟨e, he, hze⟩
    · have hsub := connectedComponentIn_interstice_subset_openTri hT hdev hs_outer hs_sum hz hq hzq
      have hiu := isTriIncident_of_closure_inter_closedBall_nonempty hT hdev hs_outer hs_sum hq
        (hne_u.mono (Set.inter_subset_inter_left _ (closure_mono hsub)))
      have hiv := isTriIncident_of_closure_inter_closedBall_nonempty hT hdev hs_outer hs_sum hq
        (hne_v.mono (Set.inter_subset_inter_left _ (closure_mono hsub)))
      obtain ⟨du, hdu_fst, hdu_q⟩ := hiu
      obtain ⟨dv, hdv_fst, hdv_q⟩ := hiv
      have hdu_in : ¬ M.SameFace du d_out := fun hsf ↦
        hq (by rw [← hdu_q]; exact Quotient.sound hsf)
      have hsame : M.SameFace du dv :=
        @Quotient.exact _ (Perm.SameCycle.setoid M.facePerm) du dv (hdu_q.trans hdv_q.symm)
      have hdv_in3 := sameFace_inner_tri_cases hT hdu_in hsame
      have ⟨ha1, ha2⟩ := tri_vertices_adj_of_incident hT hdu_in
      rcases hdv_in3 with rfl | rfl | rfl
      · exact absurd (hdu_fst.symm.trans hdv_fst) huv
      · rw [M.facePerm_fst] at hdv_fst; rwa [← hdu_fst, ← hdv_fst]
      · rw [M.facePerm_fst] at hdv_fst; rwa [← hdu_fst, ← hdv_fst]
    · have hsub := connectedComponentIn_interstice_subset_openCap hT hdev hs_outer hs_sum hz he hze
      have hiu := isCapIncident_of_closure_inter_closedBall_nonempty hT hdev hs_outer hs_sum he
        (hne_u.mono (Set.inter_subset_inter_left _ (closure_mono hsub)))
      have hiv := isCapIncident_of_closure_inter_closedBall_nonempty hT hdev hs_outer hs_sum he
        (hne_v.mono (Set.inter_subset_inter_left _ (closure_mono hsub)))
      rcases hiu with h1 | h1 <;> rcases hiv with h2 | h2
      · exact absurd (h1.symm.trans h2) huv
      · rw [← h1, ← h2]; exact e.adj
      · rw [← h1, ← h2]; exact e.adj.symm
      · exact absurd (h1.symm.trans h2) huv
  · have ⟨hz_disk, hz_ns⟩ := packingIntersticeComplement_subset_diff_skeleton hdev hs_outer hz
    have hun := mem_unique_region_of_mem_unitDisk_diff_skeleton hT hdev hs_outer hs_sum
      hz_disk hz_ns
    rcases hun.1 with ⟨q, hq, hzq⟩ | ⟨e, he, hze⟩
    · exfalso
      have hsub := connectedComponentIn_interstice_subset_openTri hT hdev hs_outer hs_sum hz hq hzq
      obtain ⟨p, hp1, hp2⟩ := hne_bd
      exact Set.disjoint_left.mp (closure_openTri_disjoint_unitCircle hT hdev hq)
        (closure_mono hsub hp1) hp2
    · have hsub := connectedComponentIn_interstice_subset_openCap hT hdev hs_outer hs_sum hz he hze
      have hiu := isCapIncident_of_closure_inter_closedBall_nonempty hT hdev hs_outer hs_sum he
        (hne_u.mono (Set.inter_subset_inter_left _ (closure_mono hsub)))
      rcases hiu with h1 | h2
      · exact ⟨e, he, h1⟩
      · exact ⟨M.facePerm e, he.trans ⟨1, by simp⟩, by rw [M.facePerm_fst, h2]⟩

end IntersticeComponents

section RootedHalfPlane

/-- Helper: `(p / w).re > 0` iff `(starRingEnd ℂ w * p).re > 0` for `w ≠ 0`. -/
private lemma div_re_pos_iff {p w : ℂ} (hw : w ≠ 0) :
    0 < (p / w).re ↔ 0 < (starRingEnd ℂ w * p).re := by
  rw [Complex.div_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have hns : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  have heq : p.re * w.re / Complex.normSq w + p.im * w.im / Complex.normSq w =
      (w.re * p.re - -w.im * p.im) / Complex.normSq w := by ring
  rw [heq, div_pos_iff_of_pos_right hns]

/-- **Rooted Triangulation Packing Realization**: if `(c, r)` is a developing circle packing of
`(M, d_out)` satisfying `hs_outer` and `hs_sum`, and `ρ` is an interior vertex with `c ρ = 0`,
then `(c, r)` satisfies `IsRootedTriangulationPacking` (including `interstice_halfPlane`). -/
theorem isRootedTriangulationPacking_of_isDevelopingPacking {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out) {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0)
    (hs_sum : ∀ v, ¬ SimpleGraph.onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi)
    {ρ : V} (hρ_int : ¬ SimpleGraph.onOuter M d_out ρ) (hcρ : c ρ = 0) :
    IsRootedTriangulationPacking G {v | SimpleGraph.onOuter M d_out v} ρ c r := by
  have hotdp := isOrientedTriangulationDiskPacking_of_isDevelopingPacking hT hdev hs_outer hs_sum
  refine
    { toIsTriangulationDiskPacking := hotdp.toIsTriangulationDiskPacking
      root_not_mem_boundary := hρ_int
      center_root := hcρ
      interstice_halfPlane := fun z hz ↦ ?_ }
  have ⟨hz_disk, hz_ns⟩ := packingIntersticeComplement_subset_diff_skeleton hdev hs_outer hz
  have hun := mem_unique_region_of_mem_unitDisk_diff_skeleton hT hdev hs_outer hs_sum hz_disk hz_ns
  have hp_ne_zero : ∀ p ∈ closure (connectedComponentIn (packingIntersticeComplement c r) z),
      p ≠ 0 := by
    intro p hp hp0
    have hsub : connectedComponentIn (packingIntersticeComplement c r) z ⊆
        (Metric.ball (c ρ) (r ρ))ᶜ := fun x hx hxb ↦ by
      have hx_int := connectedComponentIn_subset _ _ hx
      have hgt := (mem_packingIntersticeComplement.mp hx_int).2 ρ
      linarith [Metric.mem_ball.mp hxb]
    have hmem_c := closure_minimal hsub Metric.isOpen_ball.isClosed_compl hp
    exact hmem_c (by rw [hp0, hcρ]; exact Metric.mem_ball_self (hdev.r_pos ρ))
  rcases hun.1 with ⟨q, hq, hzq⟩ | ⟨e, he, hze⟩
  · have hsub_q := connectedComponentIn_interstice_subset_openTri hT hdev hs_outer hs_sum hz hq hzq
    by_cases hρ_inc : isTriIncident M ρ q
    · obtain ⟨d, hd_fst, hd_q⟩ := hρ_inc
      have hd_in : ¬ M.SameFace d d_out := fun hsf ↦
        hq (by rw [← hd_q]; exact Quotient.sound hsf)
      have hpos : IsPosOrientedTriple (c d.snd) (c d.fst) (c (M.facePerm d).snd) :=
        pos_inner_facePerm hdev hd_in
      set b := c d.snd
      set a := c (M.facePerm d).snd
      have hcd : c d.fst = 0 := hd_fst ▸ hcρ
      have hcr_pos : 0 < cross2 a b := by
        have h := (isPosOrientedTriple_iff_cross2 _ _ _).mp hpos
        rw [hcd] at h
        have heq : cross2 (0 - b) (a - b) = cross2 a b := by
          simp only [cross2_expand, Complex.sub_re, Complex.sub_im, Complex.zero_re,
            Complex.zero_im]; ring
        linarith
      have hb_ne : b ≠ 0 := by
        intro h; rw [h] at hcr_pos; simp only [cross2_expand, Complex.zero_re, Complex.zero_im]
          at hcr_pos; linarith
      have ha_ne : a ≠ 0 := by
        intro h; rw [h] at hcr_pos; simp only [cross2_expand, Complex.zero_re, Complex.zero_im]
          at hcr_pos; linarith
      set u₁ := unitDir a
      set u₂ := unitDir b
      set w := u₁ + u₂
      have hu_not_neg : u₁ ≠ -u₂ := by
        intro hEq
        have ha' : a = ((‖a‖ : ℝ) : ℂ) * u₁ := (mul_unitDir_eq_self a).symm
        have hb' : b = ((‖b‖ : ℝ) : ℂ) * u₂ := (mul_unitDir_eq_self b).symm
        rw [ha', hb', hEq, cross2_smul_left, cross2_smul_right] at hcr_pos
        simp only [cross2_expand, Complex.neg_re, Complex.neg_im] at hcr_pos
        linarith
      have hw_ne : w ≠ 0 := fun h0 ↦ hu_not_neg (eq_neg_of_add_eq_zero_left h0)
      have hdot_u : 0 < (starRingEnd ℂ w * u₁).re ∧ 0 < (starRingEnd ℂ w * u₂).re := by
        have hnorm_pos : 0 < ‖u₁ + u₂‖ ^ 2 := by positivity
        have h1 : ‖u₁ + u₂‖ ^ 2 = 2 * (starRingEnd ℂ w * u₁).re := by
          rw [← Complex.normSq_eq_norm_sq]
          have hn1 : Complex.normSq u₁ = 1 := by
            rw [Complex.normSq_eq_norm_sq, norm_unitDir]; norm_num
          have hn2 : Complex.normSq u₂ = 1 := by
            rw [Complex.normSq_eq_norm_sq, norm_unitDir]; norm_num
          have hexp : Complex.normSq (u₁ + u₂) = Complex.normSq u₁ +
              2 * (u₁.re * u₂.re + u₁.im * u₂.im) + Complex.normSq u₂ := by
            simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
          have hexp2 : (starRingEnd ℂ w * u₁).re =
              Complex.normSq u₁ + (u₁.re * u₂.re + u₁.im * u₂.im) := by
            simp only [w, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
              Complex.add_re, Complex.add_im]; ring
          rw [hexp, hexp2, hn1, hn2]; ring
        have h2 : ‖u₁ + u₂‖ ^ 2 = 2 * (starRingEnd ℂ w * u₂).re := by
          rw [← Complex.normSq_eq_norm_sq]
          have hn1 : Complex.normSq u₁ = 1 := by
            rw [Complex.normSq_eq_norm_sq, norm_unitDir]; norm_num
          have hn2 : Complex.normSq u₂ = 1 := by
            rw [Complex.normSq_eq_norm_sq, norm_unitDir]; norm_num
          have hexp : Complex.normSq (u₁ + u₂) = Complex.normSq u₁ +
              2 * (u₁.re * u₂.re + u₁.im * u₂.im) + Complex.normSq u₂ := by
            simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
          have hexp2 : (starRingEnd ℂ w * u₂).re =
              Complex.normSq u₂ + (u₁.re * u₂.re + u₁.im * u₂.im) := by
            simp only [w, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
              Complex.add_re, Complex.add_im]; ring
          rw [hexp, hexp2, hn1, hn2]; ring
        exact ⟨by linarith, by linarith⟩
      have hdot_a : 0 < (starRingEnd ℂ w * a).re := by
        have ha' : a = ((‖a‖ : ℝ) : ℂ) * u₁ := (mul_unitDir_eq_self a).symm
        rw [ha', show starRingEnd ℂ w * (((‖a‖ : ℝ) : ℂ) * u₁) =
          ((‖a‖ : ℝ) : ℂ) * (starRingEnd ℂ w * u₁) by ring, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_pos (norm_pos_iff.mpr ha_ne) hdot_u.1
      have hdot_b : 0 < (starRingEnd ℂ w * b).re := by
        have hb' : b = ((‖b‖ : ℝ) : ℂ) * u₂ := (mul_unitDir_eq_self b).symm
        rw [hb', show starRingEnd ℂ w * (((‖b‖ : ℝ) : ℂ) * u₂) =
          ((‖b‖ : ℝ) : ℂ) * (starRingEnd ℂ w * u₂) by ring, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_pos (norm_pos_iff.mpr hb_ne) hdot_u.2
      refine ⟨w, hw_ne, fun p hp ↦ ?_, fun u huρ hne_u ↦ ?_⟩
      · rw [div_re_pos_iff hw_ne]
        have hp_cl : p ∈ closure (openTriOfDart M c d) := by
          rw [← openTri_eq_openTriOfDart hT c hd_in, hd_q]; exact closure_mono hsub_q hp
        have hcl_sub := closure_openTriOfDart_subset M c d hp_cl
        have hl1 : 0 ≤ cross2 a p := by
          have := hcl_sub.2.1; rw [hcd, sub_zero, sub_zero] at this; exact this
        have hl2 : 0 ≤ cross2 p b := by
          have := hcl_sub.1; rw [hcd] at this
          have heq : cross2 (0 - b) (p - b) = cross2 p b := by
            simp only [cross2_expand, Complex.sub_re, Complex.sub_im, Complex.zero_re,
              Complex.zero_im]; ring
          linarith
        have hcombo : ((cross2 a b : ℝ) : ℂ) * p =
            ((cross2 p b : ℝ) : ℂ) * a + ((cross2 a p : ℝ) : ℂ) * b := by
          have hc := barycentric_combo (0 : ℂ) a b p
          simp only [sub_zero, zero_sub, mul_zero, zero_add] at hc
          have heq : cross2 (-b) (p - b) = cross2 p b := by
            simp only [cross2_expand, Complex.neg_re, Complex.neg_im, Complex.sub_re,
              Complex.sub_im]; ring
          rw [heq] at hc; exact hc.symm
        have hnot_both : ¬ (cross2 p b = 0 ∧ cross2 a p = 0) := by
          rintro ⟨h1, h2⟩
          rw [h1, h2] at hcombo
          simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_eq_zero] at hcombo
          rcases hcombo with h | h
          · exact (by linarith : cross2 a b ≠ 0) (Complex.ofReal_eq_zero.mp h)
          · exact hp_ne_zero p hp h
        have hmul_dot : cross2 a b * (starRingEnd ℂ w * p).re =
            cross2 p b * (starRingEnd ℂ w * a).re + cross2 a p * (starRingEnd ℂ w * b).re := by
          have h1 := congrArg (fun x : ℂ ↦ (starRingEnd ℂ w * x).re) hcombo
          rw [show starRingEnd ℂ w * (((cross2 a b : ℝ) : ℂ) * p) =
              ((cross2 a b : ℝ) : ℂ) * (starRingEnd ℂ w * p) by ring,
            mul_add,
            show starRingEnd ℂ w * (((cross2 p b : ℝ) : ℂ) * a) =
              ((cross2 p b : ℝ) : ℂ) * (starRingEnd ℂ w * a) by ring,
            show starRingEnd ℂ w * (((cross2 a p : ℝ) : ℂ) * b) =
              ((cross2 a p : ℝ) : ℂ) * (starRingEnd ℂ w * b) by ring] at h1
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero] at h1
          simpa only [Complex.mul_re] using h1
        have hrhs_pos : 0 < cross2 p b * (starRingEnd ℂ w * a).re +
            cross2 a p * (starRingEnd ℂ w * b).re := by
          rcases eq_or_lt_of_le hl2 with h0 | hgt
          · have hl1_pos : 0 < cross2 a p :=
              lt_of_le_of_ne hl1 fun h ↦ hnot_both ⟨h0.symm, h.symm⟩
            nlinarith
          · nlinarith
        nlinarith
      · rw [div_re_pos_iff hw_ne]
        have hiu := isTriIncident_of_closure_inter_closedBall_nonempty hT hdev hs_outer hs_sum hq
          (hne_u.mono (Set.inter_subset_inter_left _ (closure_mono hsub_q)))
        obtain ⟨du, hdu_fst, hdu_q⟩ := hiu
        have hsame : M.SameFace d du :=
          @Quotient.exact _ (Perm.SameCycle.setoid M.facePerm) d du (hd_q.trans hdu_q.symm)
        have hdu_in3 := sameFace_inner_tri_cases hT hd_in hsame
        rcases hdu_in3 with rfl | rfl | rfl
        · exact absurd (hdu_fst.symm.trans hd_fst) huρ
        · rw [M.facePerm_fst] at hdu_fst; rwa [← hdu_fst]
        · rw [M.facePerm_fst] at hdu_fst; rwa [← hdu_fst]
    · set e₀ := q.out
      have he0 : ¬ M.SameFace e₀ d_out := fun hsf ↦
        hq (by rw [← Quotient.out_eq q]; exact Quotient.sound hsf)
      have hpos : IsPosOrientedTriple (c e₀.snd) (c e₀.fst) (c (M.facePerm e₀).snd) :=
        pos_inner_facePerm hdev he0
      set a := c e₀.snd
      set b := c e₀.fst
      set d' := c (M.facePerm e₀).snd
      set K : Set ℂ := {x | 0 ≤ cross2 (b - a) (x - a) ∧ 0 ≤ cross2 (d' - b) (x - b) ∧
        0 ≤ cross2 (a - d') (x - d')}
      have hK_closed : IsClosed K := by
        refine (isClosed_le continuous_const (continuous_cross2_right _ _)).inter
          ((isClosed_le continuous_const (continuous_cross2_right _ _)).inter
            (isClosed_le continuous_const (continuous_cross2_right _ _)))
      have hcl_sub_K : closure (openTri M c q) ⊆ K := by
        rw [openTri_def]; exact closure_openTriOfDart_subset M c e₀
      have hK_eq_cl : K ⊆ closure (openTri M c q) := by
        intro x hx
        have hcent : ((1 / 3 : ℝ) : ℂ) * a + ((1 / 3 : ℝ) : ℂ) * b + ((1 / 3 : ℝ) : ℂ) * d' ∈
            openTri M c q := by
          rw [openTri_def, openTriOfDart_def]
          have hA := (isPosOrientedTriple_iff_cross2 a b d').mp hpos
          refine ⟨?_, ?_, ?_⟩
          · rw [isPosOrientedTriple_iff_cross2]
            have : cross2 (b - a) (((1 / 3 : ℝ) : ℂ) * a + ((1 / 3 : ℝ) : ℂ) * b +
                ((1 / 3 : ℝ) : ℂ) * d' - a) = (1 / 3) * cross2 (b - a) (d' - a) := by
              simp only [cross2_expand, Complex.sub_re, Complex.sub_im, Complex.add_re,
                Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im]; ring
            linarith
          · rw [isPosOrientedTriple_iff_cross2]
            have : cross2 (d' - b) (((1 / 3 : ℝ) : ℂ) * a + ((1 / 3 : ℝ) : ℂ) * b +
                ((1 / 3 : ℝ) : ℂ) * d' - b) = (1 / 3) * cross2 (b - a) (d' - a) := by
              simp only [cross2_expand, Complex.sub_re, Complex.sub_im, Complex.add_re,
                Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im]; ring
            linarith
          · rw [isPosOrientedTriple_iff_cross2]
            have : cross2 (a - d') (((1 / 3 : ℝ) : ℂ) * a + ((1 / 3 : ℝ) : ℂ) * b +
                ((1 / 3 : ℝ) : ℂ) * d' - d') = (1 / 3) * cross2 (b - a) (d' - a) := by
              simp only [cross2_expand, Complex.sub_re, Complex.sub_im, Complex.add_re,
                Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im]; ring
            linarith
        set m := ((1 / 3 : ℝ) : ℂ) * a + ((1 / 3 : ℝ) : ℂ) * b + ((1 / 3 : ℝ) : ℂ) * d'
        rw [Metric.mem_closure_iff]
        intro ε hε
        set δ := min (1 / 2) (ε / (2 * (‖m - x‖ + 1)))
        have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
        have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        refine ⟨((1 - δ : ℝ) : ℂ) * x + (δ : ℂ) * m, ?_, ?_⟩
        · rw [openTri_def, openTriOfDart_def] at hcent ⊢
          have h1m := (isPosOrientedTriple_iff_cross2 _ _ _).mp hcent.1
          have h2m := (isPosOrientedTriple_iff_cross2 _ _ _).mp hcent.2.1
          have h3m := (isPosOrientedTriple_iff_cross2 _ _ _).mp hcent.2.2
          have hlin : ∀ u v : ℂ, cross2 u (((1 - δ : ℝ) : ℂ) * x + (δ : ℂ) * m - v) =
              (1 - δ) * cross2 u (x - v) + δ * cross2 u (m - v) := fun u v ↦ by
            simp only [cross2_expand, Complex.sub_re, Complex.sub_im, Complex.add_re,
              Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im]; ring
          refine ⟨(isPosOrientedTriple_iff_cross2 _ _ _).mpr ?_,
            (isPosOrientedTriple_iff_cross2 _ _ _).mpr ?_,
            (isPosOrientedTriple_iff_cross2 _ _ _).mpr ?_⟩
          · rw [hlin]; nlinarith [hx.1]
          · rw [hlin]; nlinarith [hx.2.1]
          · rw [hlin]; nlinarith [hx.2.2]
        · rw [dist_eq_norm, show x - (((1 - δ : ℝ) : ℂ) * x + (δ : ℂ) * m) =
              -((δ : ℂ) * (m - x)) by push_cast; ring, norm_neg, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hδ0.le]
          have hδ_le : δ ≤ ε / (2 * (‖m - x‖ + 1)) := min_le_right _ _
          have hpos_d : 0 < ‖m - x‖ + 1 := by positivity
          calc δ * ‖m - x‖ ≤ (ε / (2 * (‖m - x‖ + 1))) * ‖m - x‖ :=
                mul_le_mul_of_nonneg_right hδ_le (norm_nonneg _)
            _ < (ε / (2 * (‖m - x‖ + 1))) * (2 * (‖m - x‖ + 1)) :=
                mul_lt_mul_of_pos_left (by linarith [norm_nonneg (m - x)])
                  (div_pos hε (by linarith))
            _ = ε := div_mul_cancel₀ ε (by linarith)
      have hK_compact : IsCompact K := by
        have hbdd : K ⊆ Metric.closedBall (0 : ℂ) 1 := fun x hx ↦ by
          have h1 := hK_eq_cl hx
          have hsub : openTri M c q ⊆ Metric.closedBall (0 : ℂ) 1 := fun y hy ↦ by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact (mem_unitDisk.mp (openTri_subset_unitDisk hT hdev hq hy)).le
          exact closure_minimal hsub Metric.isClosed_closedBall h1
        exact (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hK_closed hbdd
      have hK_seg : ∀ x ∈ K, ∀ y ∈ K, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          ((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y ∈ K := by
        intro x hx y hy t ht0 ht1
        have hlin : ∀ u v : ℂ, cross2 u (((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y - v) =
            (1 - t) * cross2 u (x - v) + t * cross2 u (y - v) := fun u v ↦ by
          simp only [cross2_expand, Complex.sub_re, Complex.sub_im, Complex.add_re,
            Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im]; ring
        exact ⟨by rw [hlin]; nlinarith [hx.1, hy.1],
          by rw [hlin]; nlinarith [hx.2.1, hy.2.1],
          by rw [hlin]; nlinarith [hx.2.2, hy.2.2]⟩
      have hK_nonempty : K.Nonempty := ⟨z, hcl_sub_K (subset_closure hzq)⟩
      obtain ⟨w, hwK, hw_min⟩ := hK_compact.exists_isMinOn hK_nonempty
        (continuous_norm.pow 2).continuousOn
      have h0_not_K : (0 : ℂ) ∉ K := by
        intro h0K
        have h0_cl := hK_eq_cl h0K
        have hdisj := (starRegion_disjoint_nonincident hT hdev hs_outer hs_sum ρ).1 q hq hρ_inc
        have hdisj_cl := hdisj.closure_right (isOpen_starRegion hT hdev hs_outer hs_sum ρ)
        have h0_star : (0 : ℂ) ∈ starRegion M d_out c ρ := by
          rw [← hcρ, starRegion_def]; left; left; right; rfl
        exact Set.disjoint_left.mp hdisj_cl h0_star h0_cl
      have hw_ne : w ≠ 0 := fun h0 ↦ h0_not_K (h0 ▸ hwK)
      have hdot_K : ∀ x ∈ K, 0 < (starRingEnd ℂ w * x).re := by
        intro x hxK
        have hle : ‖w‖ ^ 2 ≤ (starRingEnd ℂ w * x).re := by
          by_contra hlt
          push Not at hlt
          set d := (starRingEnd ℂ w * (x - w)).re
          have hd_neg : d < 0 := by
            have heq : d = (starRingEnd ℂ w * x).re - ‖w‖ ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq]
              simp only [d, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
                Complex.conj_im, Complex.sub_re, Complex.sub_im]; ring
            linarith
          set t := min (1 : ℝ) (-d / (‖x - w‖ ^ 2 + 1))
          have ht0 : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
          have ht1 : t ≤ 1 := min_le_left _ _
          have hmem_t : ((1 - t : ℝ) : ℂ) * w + (t : ℂ) * x ∈ K :=
            hK_seg w hwK x hxK t ht0.le ht1
          have hmin_t : ‖w‖ ^ 2 ≤ ‖((1 - t : ℝ) : ℂ) * w + (t : ℂ) * x‖ ^ 2 := hw_min hmem_t
          have hexp : ‖((1 - t : ℝ) : ℂ) * w + (t : ℂ) * x‖ ^ 2 =
              ‖w‖ ^ 2 + 2 * t * d + t ^ 2 * ‖x - w‖ ^ 2 := by
            have hsub : ((1 - t : ℝ) : ℂ) * w + (t : ℂ) * x = w + ((t : ℝ) : ℂ) * (x - w) := by
              push_cast; ring
            rw [hsub, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
              ← Complex.normSq_eq_norm_sq]
            simp only [d, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
              Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
              Complex.conj_im, Complex.sub_re, Complex.sub_im]; ring
          have ht_le : t ≤ -d / (‖x - w‖ ^ 2 + 1) := min_le_right _ _
          have hmul : t * (‖x - w‖ ^ 2 + 1) ≤ -d :=
            (le_div_iff₀ (by positivity)).mp ht_le
          have hquad : 2 * t * d + t ^ 2 * ‖x - w‖ ^ 2 < 0 := by nlinarith
          linarith
        have hpos_w : 0 < ‖w‖ ^ 2 := by positivity
        linarith
      refine ⟨w, hw_ne,
        fun p hp ↦ (div_re_pos_iff hw_ne).mpr (hdot_K p (hcl_sub_K (closure_mono hsub_q hp))),
        fun u _ hne_u ↦ (div_re_pos_iff hw_ne).mpr ?_⟩
      have hiu := isTriIncident_of_closure_inter_closedBall_nonempty hT hdev hs_outer hs_sum hq
        (hne_u.mono (Set.inter_subset_inter_left _ (closure_mono hsub_q)))
      obtain ⟨du, hdu_fst, hdu_q⟩ := hiu
      have hsame : M.SameFace e₀ du :=
        @Quotient.exact _ (Perm.SameCycle.setoid M.facePerm) e₀ du
          ((Quotient.out_eq q).trans hdu_q.symm)
      have hdu_in3 := sameFace_inner_tri_cases hT he0 hsame
      have hcz : ∀ z : ℂ, 0 ≤ cross2 z 0 := fun z ↦ by
        simp only [cross2_expand, Complex.zero_re, Complex.zero_im, mul_zero, sub_zero, le_refl]
      have haK : a ∈ K := by
        refine ⟨by rw [sub_self]; exact hcz _, ?_, by rw [cross2_self]⟩
        have h := (isPosOrientedTriple_iff_cross2 a b d').mp hpos
        have heq : cross2 (d' - b) (a - b) = cross2 (b - a) (d' - a) := by
          simp only [cross2_expand, Complex.sub_re, Complex.sub_im]; ring
        linarith
      have hbK : b ∈ K := by
        refine ⟨by rw [cross2_self], by rw [sub_self]; exact hcz _, ?_⟩
        have h := (isPosOrientedTriple_iff_cross2 a b d').mp hpos
        have heq : cross2 (a - d') (b - d') = cross2 (b - a) (d' - a) := by
          simp only [cross2_expand, Complex.sub_re, Complex.sub_im]; ring
        linarith
      have hdK : d' ∈ K := by
        refine ⟨((isPosOrientedTriple_iff_cross2 a b d').mp hpos).le,
          by rw [cross2_self], by rw [sub_self]; exact hcz _⟩
      rcases hdu_in3 with rfl | rfl | rfl
      · have hcu : c u = b := by rw [← hdu_fst]
        exact hdot_K (c u) (hcu ▸ hbK)
      · rw [M.facePerm_fst] at hdu_fst
        have hcu : c u = a := by rw [← hdu_fst]
        exact hdot_K (c u) (hcu ▸ haK)
      · rw [M.facePerm_fst] at hdu_fst
        have hcu : c u = d' := by rw [← hdu_fst]
        exact hdot_K (c u) (hcu ▸ hdK)
  · have hsub_e := connectedComponentIn_interstice_subset_openCap hT hdev hs_outer hs_sum hz he hze
    obtain ⟨_, hc_ne0, hu_inj⟩ :=
      respectsPlanarMapOrientation_of_isDevelopingPacking hT hdev hs_outer hs_sum
    have hsf_fp : M.SameFace d_out (M.facePerm e) := he.trans ⟨1, by simp⟩
    have hc0 : c e.fst ≠ 0 := hc_ne0 e he
    have hc1 : c e.snd ≠ 0 := by simpa only [M.facePerm_fst] using hc_ne0 (M.facePerm e) hsf_fp
    set u₀ := unitDir (c e.fst)
    set u₁ := unitDir (c e.snd)
    set φ := ccwAngle u₀ u₁
    have hu_ne : u₀ ≠ u₁ := by
      intro hEq
      dsimp only [u₀, u₁] at hEq
      rw [← M.facePerm_fst e] at hEq
      exact facePerm_ne_self M e (hu_inj he hsf_fp hEq).symm
    have hφ_pos : 0 < φ := by
      rcases eq_or_lt_of_le (ccwAngle_nonneg u₀ u₁) with h0 | hgt
      · exfalso; apply hu_ne
        have := unitDir_div_eq_exp_ccwAngle (unitDir_ne_zero (c e.fst)) (unitDir_ne_zero (c e.snd))
        rw [← h0] at this
        simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, unitDir_unitDir] at this
        exact (div_eq_one_iff_eq (unitDir_ne_zero _)).mp this |>.symm
      · exact hgt
    have hρ_not_inc : ¬ isCapIncident ρ e := by
      rintro (h1 | h2)
      · exact hρ_int ⟨e, he, h1⟩
      · exact hρ_int ⟨M.facePerm e, hsf_fp, by rw [M.facePerm_fst, h2]⟩
    have h0_not_cl : (0 : ℂ) ∉ closure (openCap c e) := by
      have hdisj := (starRegion_disjoint_nonincident hT hdev hs_outer hs_sum ρ).2 e he hρ_not_inc
      have hdisj_cl := hdisj.closure_right (isOpen_starRegion hT hdev hs_outer hs_sum ρ)
      have h0_star : (0 : ℂ) ∈ starRegion M d_out c ρ := by
        rw [← hcρ, starRegion_def]; left; left; right; rfl
      exact fun h0 ↦ Set.disjoint_left.mp hdisj_cl h0_star h0
    have hφ_lt_pi : φ < Real.pi := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with hpi | hgt
      · apply h0_not_cl
        have hu1_neg : u₁ = -u₀ := unitDir_eq_neg_of_ccwAngle_eq_pi (c e.fst) (c e.snd) hpi.symm
        have hca : c e.fst = ((‖c e.fst‖ : ℝ) : ℂ) * u₀ := (mul_unitDir_eq_self (c e.fst)).symm
        have hcb : c e.snd = ((‖c e.snd‖ : ℝ) : ℂ) * u₁ := (mul_unitDir_eq_self (c e.snd)).symm
        have h0_seg : (0 : ℂ) ∈ openSegment ℝ (c e.fst) (c e.snd) := by
          rw [mem_openSegment_iff_complex]
          have ha0 : 0 < ‖c e.fst‖ := norm_pos_iff.mpr hc0
          have hb0 : 0 < ‖c e.snd‖ := norm_pos_iff.mpr hc1
          set na := ‖c e.fst‖
          set nb := ‖c e.snd‖
          refine ⟨na / (na + nb), div_pos ha0 (by linarith),
            (div_lt_one (by linarith)).mpr (by linarith), ?_⟩
          rw [hca, hcb, hu1_neg]
          have hne : (na : ℂ) + (nb : ℂ) ≠ 0 := by exact_mod_cast (by linarith : na + nb ≠ 0)
          push_cast; field_simp [hne]; ring
        have hev := eventually_mem_openCap_openSegment_edge hc0 hc1 hu_ne
          (by rw [mem_unitDisk]; simp) h0_seg
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨δ, hδ, hsub_d⟩ := Metric.eventually_nhds_iff.mp hev
        set t := min (ε / 2) (δ / 2)
        have ht : 0 < t := lt_min (by linarith) (by linarith)
        set q := ((t : ℝ) : ℂ) * (Complex.I * u₀)
        have hq_dist : dist q 0 < δ := by
          rw [dist_zero_right, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, norm_unitDir,
            one_mul, mul_one, Real.norm_of_nonneg ht.le]
          exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have hq_cap : q ∈ openCap c e := by
          rw [hsub_d hq_dist, isPosOrientedTriple_iff_cross2]
          have hpi_cr : cross2 (c e.fst - c e.snd) (q - c e.snd) =
              (‖c e.fst‖ + ‖c e.snd‖) * cross2 u₀ q := by
            conv_lhs => rw [hca, hcb, hu1_neg]
            exact openCap_cross2_edge_pi ‖c e.fst‖ ‖c e.snd‖ u₀ q
          rw [hpi_cr]
          have hcr_q : cross2 u₀ q = t := by
            dsimp only [q]
            rw [cross2_smul_right]
            have hI : cross2 u₀ (Complex.I * u₀) = 1 := by
              have hn : u₀.re * u₀.re + u₀.im * u₀.im = 1 := by
                have := Complex.normSq_eq_norm_sq u₀
                rw [norm_unitDir, one_pow, Complex.normSq_apply] at this; exact this
              simp only [cross2_expand, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
                zero_mul, one_mul, zero_sub, zero_add]; linarith
            rw [hI, mul_one]
          rw [hcr_q]; nlinarith [norm_pos_iff.mpr hc0, norm_pos_iff.mpr hc1]
        refine ⟨q, hq_cap, ?_⟩
        rw [dist_zero_left, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, norm_unitDir,
          one_mul, mul_one, Real.norm_of_nonneg ht.le]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      · apply h0_not_cl
        apply subset_closure
        rw [openCap_def]; dsimp only
        have hnot1 : ¬ ccwAngle (unitDir (c e.fst)) (unitDir (c e.snd)) < Real.pi :=
          not_lt.mpr hgt.le
        have hnot2 : ccwAngle (unitDir (c e.fst)) (unitDir (c e.snd)) ≠ Real.pi := hgt.ne'
        simp only [hnot1, hnot2, ↓reduceIte]
        refine ⟨by rw [mem_unitDisk]; simp, Or.inl ?_⟩
        rw [isPosOrientedTriple_iff_cross2]
        set na := ‖c e.fst‖
        set nb := ‖c e.snd‖
        have hca : c e.fst = (na : ℂ) * u₀ := (mul_unitDir_eq_self (c e.fst)).symm
        have hcb : c e.snd = (nb : ℂ) * u₁ := (mul_unitDir_eq_self (c e.snd)).symm
        have heq : cross2 (c e.fst - c e.snd) (0 - c e.snd) =
            -na * nb * Real.sin φ := by
          have h1 : cross2 (c e.fst - c e.snd) (0 - c e.snd) = -cross2 (c e.fst) (c e.snd) := by
            simp only [cross2_expand, Complex.sub_re, Complex.sub_im, Complex.zero_re,
              Complex.zero_im]; ring
          rw [h1, hca, hcb, cross2_smul_left, cross2_smul_right,
            cross2_unitDir_eq_sin (c e.fst) (c e.snd)]; ring
        rw [heq]
        have hsin_neg := sin_neg_of_pi_lt_of_lt_two_pi hgt (ccwAngle_lt_two_pi u₀ u₁)
        have hna : 0 < na := norm_pos_iff.mpr hc0
        have hnb : 0 < nb := norm_pos_iff.mpr hc1
        nlinarith [mul_pos hna hnb]
    set w := u₀ + u₁
    have hcr_pos : 0 < cross2 u₀ u₁ := by
      rw [cross2_unitDir_eq_sin (c e.fst) (c e.snd)]
      exact Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt_pi
    have hu_not_neg : u₀ ≠ -u₁ := by
      intro hEq; rw [hEq] at hcr_pos
      simp only [cross2_expand, Complex.neg_re, Complex.neg_im] at hcr_pos; linarith
    have hw_ne : w ≠ 0 := fun h0 ↦ hu_not_neg (eq_neg_of_add_eq_zero_left h0)
    have hdot_u : 0 < (starRingEnd ℂ w * u₀).re ∧ 0 < (starRingEnd ℂ w * u₁).re := by
      have hnorm_pos : 0 < ‖u₀ + u₁‖ ^ 2 := by positivity
      have hn0 : Complex.normSq u₀ = 1 := by rw [Complex.normSq_eq_norm_sq, norm_unitDir]; norm_num
      have hn1 : Complex.normSq u₁ = 1 := by rw [Complex.normSq_eq_norm_sq, norm_unitDir]; norm_num
      have h1 : ‖u₀ + u₁‖ ^ 2 = 2 * (starRingEnd ℂ w * u₀).re := by
        rw [← Complex.normSq_eq_norm_sq]
        have hexp : Complex.normSq (u₀ + u₁) = Complex.normSq u₀ +
            2 * (u₀.re * u₁.re + u₀.im * u₁.im) + Complex.normSq u₁ := by
          simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
        have hexp2 : (starRingEnd ℂ w * u₀).re =
            Complex.normSq u₀ + (u₀.re * u₁.re + u₀.im * u₁.im) := by
          simp only [w, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
            Complex.add_re, Complex.add_im]; ring
        rw [hexp, hexp2, hn0, hn1]; ring
      have h2 : ‖u₀ + u₁‖ ^ 2 = 2 * (starRingEnd ℂ w * u₁).re := by
        rw [← Complex.normSq_eq_norm_sq]
        have hexp : Complex.normSq (u₀ + u₁) = Complex.normSq u₀ +
            2 * (u₀.re * u₁.re + u₀.im * u₁.im) + Complex.normSq u₁ := by
          simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
        have hexp2 : (starRingEnd ℂ w * u₁).re =
            Complex.normSq u₁ + (u₀.re * u₁.re + u₀.im * u₁.im) := by
          simp only [w, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
            Complex.add_re, Complex.add_im]; ring
        rw [hexp, hexp2, hn0, hn1]; ring
      exact ⟨by linarith, by linarith⟩
    refine ⟨w, hw_ne, fun p hp ↦ ?_, fun u _ hne_u ↦ ?_⟩
    · rw [div_re_pos_iff hw_ne]
      have hp_cl : p ∈ closure (openCap c e) := closure_mono hsub_e hp
      have hφ_lt_pi' : ccwAngle (unitDir (c e.fst)) (unitDir (c e.snd)) < Real.pi := hφ_lt_pi
      have hcl1 : 0 ≤ cross2 u₀ p := by
        have hsub : openCap c e ⊆ {x : ℂ | 0 ≤ cross2 u₀ x} := by
          intro x hx; rw [openCap_def] at hx; dsimp only at hx
          simp only [hφ_lt_pi', ↓reduceIte] at hx
          have := (isPosOrientedTriple_iff_cross2 _ _ _).mp hx.2.2.1
          rw [sub_zero, sub_zero] at this; exact this.le
        have hclosed : IsClosed {x : ℂ | 0 ≤ cross2 u₀ x} :=
          isClosed_le continuous_const ((continuous_cross2_right 0 u₀).congr fun x ↦ by
            simp only [sub_zero])
        exact closure_minimal hsub hclosed hp_cl
      have hcl2 : 0 ≤ cross2 p u₁ := by
        have hsub : openCap c e ⊆ {x : ℂ | 0 ≤ cross2 x u₁} := by
          intro x hx; rw [openCap_def] at hx; dsimp only at hx
          simp only [hφ_lt_pi', ↓reduceIte] at hx
          have := (isPosOrientedTriple_iff_cross2 _ _ _).mp hx.2.2.2
          rw [sub_zero, sub_zero] at this; exact this.le
        have hclosed : IsClosed {x : ℂ | 0 ≤ cross2 x u₁} :=
          isClosed_le continuous_const ((continuous_cross2_right 0 u₁).neg.congr fun x ↦ by
            rw [Pi.neg_apply, sub_zero, sub_zero, cross2_anticomm]; ring)
        exact closure_minimal hsub hclosed hp_cl
      have hcombo : ((cross2 u₀ u₁ : ℝ) : ℂ) * p =
          ((cross2 p u₁ : ℝ) : ℂ) * u₀ + ((cross2 u₀ p : ℝ) : ℂ) * u₁ := by
        have hc := barycentric_combo (0 : ℂ) u₀ u₁ p
        simp only [sub_zero, zero_sub, mul_zero, zero_add] at hc
        have heq : cross2 (-u₁) (p - u₁) = cross2 p u₁ := by
          simp only [cross2_expand, Complex.neg_re, Complex.neg_im, Complex.sub_re,
            Complex.sub_im]; ring
        rw [heq] at hc; exact hc.symm
      have hnot_both : ¬ (cross2 p u₁ = 0 ∧ cross2 u₀ p = 0) := by
        rintro ⟨h1, h2⟩
        rw [h1, h2] at hcombo
        simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_eq_zero] at hcombo
        rcases hcombo with h | h
        · exact hcr_pos.ne' (Complex.ofReal_eq_zero.mp h)
        · exact hp_ne_zero p hp h
      have hmul_dot : cross2 u₀ u₁ * (starRingEnd ℂ w * p).re =
          cross2 p u₁ * (starRingEnd ℂ w * u₀).re + cross2 u₀ p * (starRingEnd ℂ w * u₁).re := by
        have h1 := congrArg (fun x : ℂ ↦ (starRingEnd ℂ w * x).re) hcombo
        rw [show starRingEnd ℂ w * (((cross2 u₀ u₁ : ℝ) : ℂ) * p) =
            ((cross2 u₀ u₁ : ℝ) : ℂ) * (starRingEnd ℂ w * p) by ring,
          mul_add,
          show starRingEnd ℂ w * (((cross2 p u₁ : ℝ) : ℂ) * u₀) =
            ((cross2 p u₁ : ℝ) : ℂ) * (starRingEnd ℂ w * u₀) by ring,
          show starRingEnd ℂ w * (((cross2 u₀ p : ℝ) : ℂ) * u₁) =
            ((cross2 u₀ p : ℝ) : ℂ) * (starRingEnd ℂ w * u₁) by ring] at h1
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero] at h1
        simpa only [Complex.mul_re] using h1
      have hrhs_pos : 0 < cross2 p u₁ * (starRingEnd ℂ w * u₀).re +
          cross2 u₀ p * (starRingEnd ℂ w * u₁).re := by
        rcases eq_or_lt_of_le hcl2 with h0 | hgt
        · have hcl1_pos : 0 < cross2 u₀ p :=
            lt_of_le_of_ne hcl1 fun h ↦ hnot_both ⟨h0.symm, h.symm⟩
          nlinarith
        · nlinarith
      nlinarith
    · rw [div_re_pos_iff hw_ne]
      have hiu := isCapIncident_of_closure_inter_closedBall_nonempty hT hdev hs_outer hs_sum he
        (hne_u.mono (Set.inter_subset_inter_left _ (closure_mono hsub_e)))
      rcases hiu with rfl | rfl
      · have hca : c e.fst = ((‖c e.fst‖ : ℝ) : ℂ) * u₀ := (mul_unitDir_eq_self (c e.fst)).symm
        rw [hca, show starRingEnd ℂ w * (((‖c e.fst‖ : ℝ) : ℂ) * u₀) =
          ((‖c e.fst‖ : ℝ) : ℂ) * (starRingEnd ℂ w * u₀) by ring, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_pos (norm_pos_iff.mpr hc0) hdot_u.1
      · have hcb : c e.snd = ((‖c e.snd‖ : ℝ) : ℂ) * u₁ := (mul_unitDir_eq_self (c e.snd)).symm
        rw [hcb, show starRingEnd ℂ w * (((‖c e.snd‖ : ℝ) : ℂ) * u₁) =
          ((‖c e.snd‖ : ℝ) : ℂ) * (starRingEnd ℂ w * u₁) by ring, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_pos (norm_pos_iff.mpr hc1) hdot_u.2

end RootedHalfPlane

end PaperLib.CirclePacking
