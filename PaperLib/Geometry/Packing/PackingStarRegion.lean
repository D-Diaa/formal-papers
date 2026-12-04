module

public import PaperLib.Geometry.Packing.PackingCoverCount

/-!
# Global Univalence and Disk Circle Packing Realization

Derives the global `DiskCirclePacking` structure (pairwise disjoint open disks, exact tangency
iff graph adjacency, boundary tangency to `∂𝔻`, and strict interior containment) for any
developing circle packing satisfying the boundary and `2π` interior angle-sum conditions.

The key geometric step constructs the open star neighborhood `starRegion M d_out c v` of each
vertex `v` from its incident inner triangles, outer boundary caps, and incident skeleton segments.
Using `mem_unique_region_of_mem_unitDisk_diff_skeleton`, `starRegion` is open and disjoint from
all non-incident regions, while its frontier inside `unitDisk` lies inside the union of closed
neighbor disks, which is disjoint from `Metric.ball (c v) (r v)`. By connectedness of
`Metric.ball (c v) (r v)`, every open packing disk lies inside its own `starRegion`, forcing
pairwise disjointness of open disks and exact tangency characterization of graph edges.
-/

public section

open Equiv Equiv.Perm PlanarPacking

namespace PaperLib.CirclePacking

section AngleAndDiskHelpers

/-- If `0 < ccwAngle a b ≤ ccwAngle a x` for nonzero complex numbers, then
`ccwAngle b x = ccwAngle a x - ccwAngle a b`. -/
lemma ccwAngle_sub_of_le {a b x : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0)
    (hpos : 0 < ccwAngle a b) (hle : ccwAngle a b ≤ ccwAngle a x) :
    ccwAngle b x = ccwAngle a x - ccwAngle a b := by
  have h1 := unitDir_div_eq_exp_ccwAngle ha hb
  have h2 := unitDir_div_eq_exp_ccwAngle ha hx
  have hua : unitDir a ≠ 0 := unitDir_ne_zero a
  have hub : unitDir b ≠ 0 := unitDir_ne_zero b
  refine ccwAngle_eq_of_exp_eq hb hx (by linarith) (by linarith [ccwAngle_lt_two_pi a x]) ?_
  have hdiv : unitDir x / unitDir b =
      (unitDir x / unitDir a) / (unitDir b / unitDir a) := by
    field_simp [hua, hub]
  rw [hdiv, h2, h1, ← Complex.exp_sub]
  congr 1; push_cast; ring

/-- If `0 < ccwAngle a b < π` for nonzero `a, b : ℂ`, then `0 < cross2 a b`. -/
lemma cross2_pos_of_ccwAngle_lt_pi {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : 0 < ccwAngle a b) (hpi : ccwAngle a b < Real.pi) : 0 < cross2 a b := by
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have ha' : a = ((‖a‖ : ℝ) : ℂ) * unitDir a := (mul_unitDir_eq_self a).symm
  have hb' : b = ((‖b‖ : ℝ) : ℂ) * unitDir b := (mul_unitDir_eq_self b).symm
  have hcr : cross2 a b = ‖a‖ * (‖b‖ * Real.sin (ccwAngle a b)) := by
    conv_lhs => rw [ha', hb']
    rw [cross2_smul_left, cross2_smul_right, cross2_unitDir_eq_sin a b,
      ccwAngle_unitDir_left ha, ccwAngle_unitDir_right hb]
  rw [hcr]
  exact mul_pos hna (mul_pos hnb (Real.sin_pos_of_pos_of_lt_pi h0 hpi))

/-- If `0 < cross2 a b`, then `0 < ccwAngle a b` and `ccwAngle a b < π`. -/
lemma ccwAngle_pos_and_lt_pi_of_cross2_pos {a b : ℂ} (hpos : 0 < cross2 a b) :
    0 < ccwAngle a b ∧ ccwAngle a b < Real.pi := by
  have ha : a ≠ 0 := by
    intro h; rw [h] at hpos; simp only [cross2_expand, Complex.zero_re, Complex.zero_im] at hpos
    linarith
  have hb : b ≠ 0 := by
    intro h; rw [h] at hpos; simp only [cross2_expand, Complex.zero_re, Complex.zero_im] at hpos
    linarith
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have ha' : a = ((‖a‖ : ℝ) : ℂ) * unitDir a := (mul_unitDir_eq_self a).symm
  have hb' : b = ((‖b‖ : ℝ) : ℂ) * unitDir b := (mul_unitDir_eq_self b).symm
  have hsin : 0 < Real.sin (ccwAngle a b) := by
    have hmul : 0 < ‖a‖ * (‖b‖ * Real.sin (ccwAngle a b)) := by
      have hcr : cross2 a b = ‖a‖ * (‖b‖ * Real.sin (ccwAngle a b)) := by
        conv_lhs => rw [ha', hb']
        rw [cross2_smul_left, cross2_smul_right, cross2_unitDir_eq_sin a b,
          ccwAngle_unitDir_left ha, ccwAngle_unitDir_right hb]
      linarith
    nlinarith [mul_pos hna hnb]
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le (ccwAngle_nonneg a b) with h0 | hgt
    · rw [← h0, Real.sin_zero] at hsin; linarith
    · exact hgt
  · by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with hpi | hgt
    · rw [← hpi, Real.sin_pi] at hsin; linarith
    · linarith [sin_neg_of_pi_lt_of_lt_two_pi hgt (ccwAngle_lt_two_pi a b)]

/-- `|cross2 u v| ≤ ‖u‖ * ‖v‖` for all `u, v : ℂ`. -/
lemma abs_cross2_le_norm_mul (u v : ℂ) : |cross2 u v| ≤ ‖u‖ * ‖v‖ := by
  rw [cross2_def]
  calc |(starRingEnd ℂ u * v).im|
      ≤ ‖starRingEnd ℂ u * v‖ := Complex.abs_im_le_norm _
    _ = ‖u‖ * ‖v‖ := by rw [norm_mul, Complex.norm_conj]

/-- Every boundary vertex of a developing packing satisfying `hs_outer` has `‖c v‖ + r v = 1`. -/
lemma norm_add_r_eq_one_of_onOuter {V : Type*} {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0)
    {v : V} (hv : SimpleGraph.onOuter M d_out v) : ‖c v‖ + r v = 1 :=
  (diskParam_eq_zero_iff (hdev.r_pos v) (hdev.norm_add_r_le_one v)).mp
    (by rw [hdev.param_eq v]; exact hs_outer v hv)

/-- Every interior vertex of a developing packing satisfying `hs_sum` has `‖c v‖ + r v < 1`. -/
lemma norm_add_r_lt_one_of_not_onOuter {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_sum : ∀ v, ¬ SimpleGraph.onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi)
    {v : V} (hv : ¬ SimpleGraph.onOuter M d_out v) : ‖c v‖ + r v < 1 := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype G.Dart
  by_contra hge
  push Not at hge
  have hs0 : s v = 0 := by
    rw [← hdev.param_eq v]
    exact (diskParam_eq_zero_iff (hdev.r_pos v) (hdev.norm_add_r_le_one v)).mpr
      (le_antisymm (hdev.norm_add_r_le_one v) hge)
  have hsum0 : vertexAngleSum M s v = 0 := by
    rw [vertexAngleSum_def, tsum_fintype]
    exact Finset.sum_eq_zero fun d _ ↦ by rw [hs0]; exact hypAngle_zero_left _ _
  linarith [hs_sum v hv, Real.pi_pos]

/-- For adjacent vertices in a developing packing, the closed segment `[c u, c v]` lies inside the
union of their closed disks. -/
lemma segment_adj_subset_union_closedBall {V : Type*} {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    {u v : V} (hadj : G.Adj u v) :
    segment ℝ (c u) (c v) ⊆ Metric.closedBall (c u) (r u) ∪ Metric.closedBall (c v) (r v) := by
  intro z hz
  obtain ⟨t, ht0, ht1, hEq⟩ := (mem_segment_iff_complex (c u) (c v) z).mp hz
  have hdist : ‖c v - c u‖ = r u + r v := by
    rw [← dist_eq_norm, dist_comm]; exact hdev.tangent hadj
  have hdu : dist z (c u) = t * (r u + r v) := by
    rw [dist_eq_norm, hEq]
    have hsub : ((1 - t : ℝ) : ℂ) * c u + (t : ℂ) * c v - c u = (t : ℂ) * (c v - c u) := by
      push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0, hdist]
  have hdv : dist z (c v) = (1 - t) * (r u + r v) := by
    rw [dist_eq_norm, hEq]
    have hsub : ((1 - t : ℝ) : ℂ) * c u + (t : ℂ) * c v - c v =
        -(((1 - t : ℝ) : ℂ) * (c v - c u)) := by push_cast; ring
    rw [hsub, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr ht1), hdist]
  by_cases hle : t * (r u + r v) ≤ r u
  · left; exact Metric.mem_closedBall.mpr (by linarith)
  · right; exact Metric.mem_closedBall.mpr (by nlinarith)

/-- For an outer vertex `v` (`‖c v‖ + r v = 1`), the radial segment `[c v, unitDir (c v)]` lies
inside `Metric.closedBall (c v) (r v)`. -/
lemma segment_outer_ray_subset_closedBall {a : ℂ} {r : ℝ} (hr : 0 < r) (hb : ‖a‖ + r = 1) :
    segment ℝ a (unitDir a) ⊆ Metric.closedBall a r := by
  intro z hz
  obtain ⟨t, ht0, ht1, hEq⟩ := (mem_segment_iff_complex a (unitDir a) z).mp hz
  rw [Metric.mem_closedBall, dist_eq_norm, hEq]
  set u := unitDir a
  set na := ‖a‖
  have ha' : a = (na : ℂ) * u := (mul_unitDir_eq_self a).symm
  have hsub : ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * u - a =
      ((t * (1 - na) : ℝ) : ℂ) * u := by
    rw [ha']; push_cast; ring
  rw [hsub, norm_mul, Complex.norm_real, norm_unitDir, mul_one,
    Real.norm_of_nonneg (mul_nonneg ht0 (by linarith))]
  nlinarith

/-- The entire `packingSkeleton` is contained in the union of the closed packing disks. -/
lemma packingSkeleton_subset_union_closedBall {V : Type*} {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0) :
    packingSkeleton M d_out c ⊆ ⋃ v : V, Metric.closedBall (c v) (r v) := by
  intro z hz
  rw [packingSkeleton_def] at hz
  rcases hz with h | h
  · rw [Set.mem_iUnion] at h
    obtain ⟨d, hd⟩ := h
    rcases segment_adj_subset_union_closedBall hdev d.adj hd with h1 | h2
    · exact Set.mem_iUnion.mpr ⟨d.fst, h1⟩
    · exact Set.mem_iUnion.mpr ⟨d.snd, h2⟩
  · rw [Set.mem_iUnion] at h
    obtain ⟨⟨e, he⟩, hseg⟩ := h
    have hb := norm_add_r_eq_one_of_onOuter hdev hs_outer ⟨e, he, rfl⟩
    exact Set.mem_iUnion.mpr ⟨e.fst, segment_outer_ray_subset_closedBall (hdev.r_pos e.fst) hb hseg⟩

/-- Every point of `packingIntersticeComplement c r` lies in `unitDisk \ packingSkeleton`. -/
lemma packingIntersticeComplement_subset_diff_skeleton {V : Type*} {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0) :
    packingIntersticeComplement c r ⊆ unitDisk \ packingSkeleton M d_out c := by
  intro z hz
  rw [packingIntersticeComplement_def] at hz
  exact ⟨hz.1, fun hs ↦ hz.2 (packingSkeleton_subset_union_closedBall hdev hs_outer hs)⟩

/-- Given finitely many affine lines `{z | cross2 v (z - a) = 0}` with `v ≠ 0`, every nonempty
open ball `Metric.ball x ρ` contains a point avoiding all of them. -/
lemma exists_mem_ball_avoiding_lines {x : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (L : Finset (ℂ × ℂ)) (hL : ∀ p ∈ L, p.2 ≠ 0) :
    ∃ z ∈ Metric.ball x ρ, ∀ p ∈ L, cross2 p.2 (z - p.1) ≠ 0 := by
  let γ : ℝ → ℂ := fun t ↦ x + (t : ℂ) + Complex.I * ((t ^ 2 : ℝ) : ℂ)
  have hfin_one : ∀ p ∈ L, Set.Finite {t : ℝ | cross2 p.2 (γ t - p.1) = 0} := by
    intro ⟨a, v⟩ hp
    have hv : v ≠ 0 := hL (a, v) hp
    by_contra hinf
    have hinf' : Set.Infinite {t : ℝ | cross2 v (γ t - a) = 0} := hinf
    obtain ⟨t₁, ht₁⟩ := hinf'.nonempty
    obtain ⟨t₂, ht₂, h21⟩ := (hinf'.sdiff (Set.finite_singleton t₁)).nonempty
    obtain ⟨t₃, ht₃, h312⟩ := (hinf'.sdiff (Set.finite_singleton t₁ |>.union
      (Set.finite_singleton t₂))).nonempty
    have hne12 : t₁ ≠ t₂ := Ne.symm (by simpa using h21)
    have hne13 : t₁ ≠ t₃ := Ne.symm (fun h ↦ h312 (Or.inl (by simpa using h)))
    have hne23 : t₂ ≠ t₃ := Ne.symm (fun h ↦ h312 (Or.inr (by simpa using h)))
    have hq : ∀ t : ℝ, cross2 v (γ t - a) = 0 →
        v.re * t ^ 2 - v.im * t + cross2 v (x - a) = 0 := by
      intro t ht
      simp only [γ, cross2_expand, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im] at ht ⊢
      linarith
    have e1 := hq t₁ ht₁
    have e2 := hq t₂ ht₂
    have e3 := hq t₃ ht₃
    have h12 : v.re * (t₁ + t₂) - v.im = 0 := by
      have : (t₁ - t₂) * (v.re * (t₁ + t₂) - v.im) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne12)
    have h13 : v.re * (t₁ + t₃) - v.im = 0 := by
      have : (t₁ - t₃) * (v.re * (t₁ + t₃) - v.im) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne13)
    have hre0 : v.re = 0 := by
      have : v.re * (t₂ - t₃) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne23)
    have him0 : v.im = 0 := by rw [hre0] at h12; linarith
    exact hv (Complex.ext hre0 him0)
  have hfin_all : Set.Finite (⋃ p ∈ L, {t : ℝ | cross2 p.2 (γ t - p.1) = 0}) :=
    L.finite_toSet.biUnion hfin_one
  set δ := min (ρ / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hIoo_inf : (Set.Ioo (0 : ℝ) δ).Infinite := Set.Ioo_infinite hδ
  obtain ⟨t, ⟨ht0, htδ⟩, hnot⟩ := (hIoo_inf.sdiff hfin_all).nonempty
  refine ⟨γ t, ?_, fun p hp h0 ↦ hnot (Set.mem_biUnion hp h0)⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hsub : γ t - x = (t : ℂ) + Complex.I * ((t ^ 2 : ℝ) : ℂ) := by dsimp only [γ]; ring
  rw [hsub]
  have ht_lt1 : t < 1 / 2 := lt_of_lt_of_le htδ (min_le_right _ _)
  have ht_ltρ : t < ρ / 2 := lt_of_lt_of_le htδ (min_le_left _ _)
  calc ‖(t : ℂ) + Complex.I * ((t ^ 2 : ℝ) : ℂ)‖
      ≤ ‖(t : ℂ)‖ + ‖Complex.I * ((t ^ 2 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = t + t ^ 2 := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ht0.le, Real.norm_of_nonneg (sq_nonneg t)]
    _ < t + t := by nlinarith
    _ < ρ := by linarith

/-- Every nonempty open ball contains a point outside `packingSkeleton M d_out c`. -/
lemma exists_mem_ball_not_mem_skeleton {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    {x : ℂ} {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z ∈ Metric.ball x ρ, z ∉ packingSkeleton M d_out c := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype G.Dart
  let L₁ : Finset (ℂ × ℂ) :=
    Finset.univ.image (fun d : G.Dart ↦ (c d.fst, c d.snd - c d.fst))
  let L₂ : Finset (ℂ × ℂ) :=
    (Finset.univ.filter (fun e : G.Dart ↦ M.SameFace d_out e)).image
      (fun e : G.Dart ↦ ((0 : ℂ), unitDir (c e.fst)))
  let L : Finset (ℂ × ℂ) := L₁ ∪ L₂
  have hL : ∀ p ∈ L, p.2 ≠ 0 := by
    intro p hp
    simp only [L, L₁, L₂, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨d, rfl⟩ | ⟨e, _, rfl⟩
    · intro h0
      dsimp only at h0
      have hdist := hdev.tangent d.adj
      rw [dist_eq_norm, show c d.fst - c d.snd = -(c d.snd - c d.fst) by ring, h0, neg_zero,
        norm_zero] at hdist
      linarith [hdev.r_pos d.fst, hdev.r_pos d.snd]
    · exact unitDir_ne_zero (c e.fst)
  obtain ⟨z, hz_ball, hz_avoid⟩ := exists_mem_ball_avoiding_lines hρ L hL
  refine ⟨z, hz_ball, ?_⟩
  rw [packingSkeleton_def]
  rintro (h | h)
  · rw [Set.mem_iUnion] at h
    obtain ⟨d, hd⟩ := h
    have hin : (c d.fst, c d.snd - c d.fst) ∈ L := by
      simp only [L, L₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl ⟨d, rfl⟩
    exact hz_avoid _ hin (cross2_eq_zero_of_mem_segment hd)
  · rw [Set.mem_iUnion] at h
    obtain ⟨⟨e, he⟩, hseg⟩ := h
    obtain ⟨u, _, _, hEq⟩ := (mem_segment_iff_complex _ _ z).mp hseg
    set u₀ := unitDir (c e.fst)
    have hca : c e.fst = ((‖c e.fst‖ : ℝ) : ℂ) * u₀ := (mul_unitDir_eq_self (c e.fst)).symm
    have h0 : cross2 u₀ (z - 0) = 0 := by
      rw [sub_zero, hEq, hca]
      have : ((1 - u : ℝ) : ℂ) * (((‖c e.fst‖ : ℝ) : ℂ) * u₀) + (u : ℂ) * u₀ =
          (((1 - u) * ‖c e.fst‖ + u : ℝ) : ℂ) * u₀ := by push_cast; ring
      rw [this, cross2_smul_right, cross2_self, mul_zero]
    have hin : ((0 : ℂ), u₀) ∈ L := by
      simp only [L, L₂, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact Or.inr ⟨e, he, rfl⟩
    exact hz_avoid _ hin h0

/-- For any inner dart `d`, `M.facePerm` applied 3 times returns `d`. -/
lemma inner_face_cube_eq {V : Type*} {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out)
    {d : G.Dart} (hd : ¬ M.SameFace d d_out) :
    M.facePerm (M.facePerm (M.facePerm d)) = d := by
  simpa only [pow_succ', pow_zero, Perm.mul_apply, Perm.one_apply] using
    hT.inner_face_triangle hd

/-- Positive orientation of an inner face triangle `(c e.snd, c e.fst, c (M.facePerm e).snd)` in
a developing packing. -/
lemma pos_inner_facePerm {V : Type*} {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    {e : G.Dart} (he : ¬ M.SameFace e d_out) :
    IsPosOrientedTriple (c e.snd) (c e.fst) (c (M.facePerm e).snd) := by
  have h := hdev.pos_inner e.symm (by simpa only [SimpleGraph.Dart.symm_symm] using he)
  have hfp : M.rot e.symm = M.facePerm e := by simp [SimpleGraph.PlanarMap.facePerm_def]
  change IsPosOrientedTriple (c e.snd) (c e.fst) (c (M.rot e.symm).snd) at h
  rwa [hfp] at h

/-- Any dart in the same inner face as `du` is one of `du`, `M.facePerm du`, or
`M.facePerm (M.facePerm du)`. -/
lemma sameFace_inner_tri_cases {V : Type*} {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out)
    {du dv : G.Dart} (hdu_in : ¬ M.SameFace du d_out) (hsame : M.SameFace du dv) :
    dv = du ∨ dv = M.facePerm du ∨ dv = M.facePerm (M.facePerm du) := by
  have hfp3 : M.facePerm (M.facePerm (M.facePerm du)) = du := inner_face_cube_eq hT hdu_in
  have hinv : M.facePerm⁻¹ du = M.facePerm (M.facePerm du) := by
    apply M.facePerm.injective
    exact (M.facePerm.apply_symm_apply du).trans hfp3.symm
  have hinv1 : M.facePerm⁻¹ (M.facePerm du) = du := M.facePerm.symm_apply_apply du
  have hinv2 : M.facePerm⁻¹ (M.facePerm (M.facePerm du)) = M.facePerm du :=
    M.facePerm.symm_apply_apply _
  obtain ⟨k, hk⟩ := hsame
  rw [← hk]
  refine Int.induction_on k (Or.inl rfl) (fun n ih ↦ ?_) (fun n ih ↦ ?_)
  · rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]
    rcases ih with h | h | h
    · exact Or.inr (Or.inl (by rw [h]))
    · exact Or.inr (Or.inr (by rw [h]))
    · exact Or.inl (by rw [h, hfp3])
  · rw [show -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
    rcases ih with h | h | h
    · exact Or.inr (Or.inr (by rw [h, hinv]))
    · exact Or.inl (by rw [h, hinv1])
    · exact Or.inr (Or.inl (by rw [h, hinv2]))

end AngleAndDiskHelpers

section StarRegion

/-- An inner face equivalence class `q` is incident to vertex `v` if it contains a dart starting
at `v`. -/
@[expose] def isTriIncident {V : Type*} {G : SimpleGraph V} (M : SimpleGraph.PlanarMap G)
    (v : V) (q : Quotient (Perm.SameCycle.setoid M.facePerm)) : Prop :=
  ∃ d : G.Dart, d.fst = v ∧ Quotient.mk (Perm.SameCycle.setoid M.facePerm) d = q

/-- An outer dart `e` (and its boundary cap `openCap c e`) is incident to `v` if `v` is one of
its endpoints. -/
@[expose] def isCapIncident {V : Type*} {G : SimpleGraph V} (v : V) (e : G.Dart) : Prop :=
  e.fst = v ∨ e.snd = v

/-- Union of all open inner triangles and open boundary caps incident to vertex `v`. -/
noncomputable def starOpen {V : Type*} {G : SimpleGraph V} (M : SimpleGraph.PlanarMap G)
    (d_out : G.Dart) (c : V → ℂ) (v : V) : Set ℂ :=
  (⋃ q ∈ {q : Quotient (Perm.SameCycle.setoid M.facePerm) |
      q ≠ Quotient.mk _ d_out ∧ isTriIncident M v q}, openTri M c q) ∪
  (⋃ e ∈ {e : G.Dart | M.SameFace d_out e ∧ isCapIncident v e}, openCap c e)

/-- Open star neighborhood of vertex `v` formed by `starOpen`, the center `c v`, and all open
skeleton segments incident to `v`. -/
noncomputable def starRegion {V : Type*} {G : SimpleGraph V} (M : SimpleGraph.PlanarMap G)
    (d_out : G.Dart) (c : V → ℂ) (v : V) : Set ℂ :=
  starOpen M d_out c v ∪ {c v} ∪
  (⋃ d ∈ {d : G.Dart | d.fst = v}, openSegment ℝ (c v) (c d.snd)) ∪
  {z | SimpleGraph.onOuter M d_out v ∧ z ∈ openSegment ℝ (c v) (unitDir (c v))}

lemma starOpen_def {V : Type*} {G : SimpleGraph V} (M : SimpleGraph.PlanarMap G)
    (d_out : G.Dart) (c : V → ℂ) (v : V) :
    starOpen M d_out c v =
      (⋃ q ∈ {q : Quotient (Perm.SameCycle.setoid M.facePerm) |
          q ≠ Quotient.mk _ d_out ∧ isTriIncident M v q}, openTri M c q) ∪
      (⋃ e ∈ {e : G.Dart | M.SameFace d_out e ∧ isCapIncident v e}, openCap c e) := by
  rw [starOpen]

lemma starRegion_def {V : Type*} {G : SimpleGraph V} (M : SimpleGraph.PlanarMap G)
    (d_out : G.Dart) (c : V → ℂ) (v : V) :
    starRegion M d_out c v =
      starOpen M d_out c v ∪ {c v} ∪
      (⋃ d ∈ {d : G.Dart | d.fst = v}, openSegment ℝ (c v) (c d.snd)) ∪
      {z | SimpleGraph.onOuter M d_out v ∧ z ∈ openSegment ℝ (c v) (unitDir (c v))} := by
  rw [starRegion]

@[simp] lemma mem_starRegion_center {V : Type*} {G : SimpleGraph V} (M : SimpleGraph.PlanarMap G)
    (d_out : G.Dart) (c : V → ℂ) (v : V) : c v ∈ starRegion M d_out c v := by
  rw [starRegion_def]; exact Or.inl (Or.inl (Or.inr rfl))

lemma isOpen_starOpen {V : Type*} {G : SimpleGraph V} (M : SimpleGraph.PlanarMap G)
    (d_out : G.Dart) (c : V → ℂ) (v : V) : IsOpen (starOpen M d_out c v) := by
  rw [starOpen_def]
  exact (isOpen_biUnion fun q _ ↦ isOpen_openTri M c q).union
    (isOpen_biUnion fun e _ ↦ isOpen_openCap c e)

/-- If a face `q` is incident to `v` via dart `d` (`d.fst = v`), then every vertex of `q` is
either `v` or adjacent to `v`. -/
lemma tri_vertices_adj_of_incident {V : Type*} {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart} (hT : IsTriangulationWithBoundary M d_out)
    {d : G.Dart} (hd_inner : ¬ M.SameFace d d_out) :
    G.Adj d.fst d.snd ∧ G.Adj d.fst (M.facePerm d).snd := by
  refine ⟨d.adj, ?_⟩
  have hfp3 : M.facePerm (M.facePerm (M.facePerm d)) = d := inner_face_cube_eq hT hd_inner
  have hfst : (M.facePerm (M.facePerm d)).fst = (M.facePerm d).snd := M.facePerm_fst (M.facePerm d)
  have hsnd : (M.facePerm (M.facePerm d)).snd = d.fst := by
    have := congrArg (fun x : G.Dart ↦ x.fst) hfp3
    rwa [M.facePerm_fst] at this
  have hadj := (M.facePerm (M.facePerm d)).adj
  rw [hfst, hsnd] at hadj
  exact hadj.symm

/-- Every inner triangle lies in `unitDisk` when all circle centers lie in `unitDisk`. -/
lemma openTri_subset_unitDisk {V : Type*} {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart} (_hT : IsTriangulationWithBoundary M d_out)
    {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    {q : Quotient (Perm.SameCycle.setoid M.facePerm)} (hq : q ≠ Quotient.mk _ d_out) :
    openTri M c q ⊆ unitDisk := by
  intro z hz
  rw [openTri_def] at hz
  have he : ¬ M.SameFace q.out d_out := fun hsf ↦
    hq (by rw [← Quotient.out_eq q]; exact Quotient.sound hsf)
  have hpos : IsPosOrientedTriple (c q.out.snd) (c q.out.fst) (c (M.facePerm q.out).snd) :=
    pos_inner_facePerm hdev he
  rw [openTriOfDart_def] at hz
  have hle := norm_le_max_of_mem_openTri hpos hz.1 hz.2.1 hz.2.2
  have hlt : ∀ v : V, ‖c v‖ < 1 := fun v ↦ by linarith [hdev.r_pos v, hdev.norm_add_r_le_one v]
  rw [mem_unitDisk]
  exact lt_of_le_of_lt hle (max_lt (max_lt (hlt _) (hlt _)) (hlt _))

/-- Local barycentric inclusion: if `z ∈ Metric.ball (c v) (r v)` lies strictly in the CCW wedge
from `c d.snd - c v` to `c (M.rot d).snd - c v` for a dart `d` (`d.fst = v`) whose opposite side
`d.symm` is an inner dart, then `z ∈ openTriOfDart M c d.symm`. -/
private lemma mem_openTriOfDart_of_wedge_in_ball {V : Type*} {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out)
    {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    {v : V} {d : G.Dart} (hd : d.fst = v) (hinner : ¬ M.SameFace d.symm d_out)
    {z : ℂ} (hz_ball : z ∈ Metric.ball (c v) (r v))
    (hcr1 : 0 < cross2 (c d.snd - c v) (z - c v))
    (hcr2 : 0 < cross2 (z - c v) (c (M.rot d).snd - c v)) :
    z ∈ openTriOfDart M c d.symm := by
  subst hd
  set a := c d.fst
  set b := c d.snd
  set w := c (M.rot d).snd
  have hfp_snd : (M.facePerm d.symm).snd = (M.rot d).snd := by
    change (M.rot d.symm.symm).snd = (M.rot d).snd
    rw [SimpleGraph.Dart.symm_symm]
  have hpos : IsPosOrientedTriple a b w := hdev.pos_inner d hinner
  rw [openTriOfDart_def]
  change IsPosOrientedTriple a b z ∧ IsPosOrientedTriple b (c (M.facePerm d.symm).snd) z ∧
    IsPosOrientedTriple (c (M.facePerm d.symm).snd) a z
  rw [hfp_snd]
  refine ⟨(isPosOrientedTriple_iff_cross2 _ _ _).mpr hcr1, ?_, ?_⟩
  · rw [isPosOrientedTriple_iff_cross2]
    set A := cross2 (b - a) (w - a)
    set l₀ := cross2 (w - b) (z - b)
    set l₁ := cross2 (a - w) (z - w)
    set l₂ := cross2 (b - a) (z - a)
    have hA_pos : 0 < A := (isPosOrientedTriple_iff_cross2 a b w).mp hpos
    have hl₁_pos : 0 < l₁ := by
      have : l₁ = cross2 (z - a) (w - a) := by
        simp only [l₁, cross2_expand, Complex.sub_re, Complex.sub_im]; ring
      rw [this]; exact hcr2
    have hl₂_pos : 0 < l₂ := hcr1
    have hsum : l₀ + l₁ + l₂ = A := by
      have hb := barycentric_sum a b w z
      simp only [l₀, l₁, l₂, A]
      linarith
    have hcombo : ((A : ℝ) : ℂ) * (z - a) = ((l₁ : ℝ) : ℂ) * (b - a) +
        ((l₂ : ℝ) : ℂ) * (w - a) := by
      have hc := barycentric_combo a b w z
      calc ((A : ℝ) : ℂ) * (z - a)
          = ((A : ℝ) : ℂ) * z - ((A : ℝ) : ℂ) * a := by ring
        _ = ((l₀ : ℝ) : ℂ) * a + ((l₁ : ℝ) : ℂ) * b + ((l₂ : ℝ) : ℂ) * w -
              ((l₀ + l₁ + l₂ : ℝ) : ℂ) * a := by rw [hc, hsum]
        _ = ((l₁ : ℝ) : ℂ) * (b - a) + ((l₂ : ℝ) : ℂ) * (w - a) := by push_cast; ring
    by_contra hle
    push Not at hle
    have hS_ge : A ≤ l₁ + l₂ := by linarith
    have hS_pos : 0 < l₁ + l₂ := lt_of_lt_of_le hA_pos hS_ge
    set S := l₁ + l₂
    set q := ((l₁ / S : ℝ) : ℂ) * b + ((l₂ / S : ℝ) : ℂ) * w
    have hq_seg : q ∈ segment ℝ b w := by
      rw [mem_segment_iff_complex]
      refine ⟨l₂ / S, div_nonneg hl₂_pos.le hS_pos.le,
        (div_le_one hS_pos).mpr (by linarith), ?_⟩
      have h1 : 1 - l₂ / S = l₁ / S := by field_simp [hS_pos.ne']; ring
      rw [h1]
    have hq_sub : q - a = ((A / S : ℝ) : ℂ) * (z - a) := by
      have hS_ne : (S : ℂ) ≠ 0 := by exact_mod_cast hS_pos.ne'
      have h1 : ((S : ℝ) : ℂ) * (q - a) =
          ((l₁ : ℝ) : ℂ) * (b - a) + ((l₂ : ℝ) : ℂ) * (w - a) := by
        dsimp only [q]
        have hS' : (S : ℂ) = (l₁ : ℂ) + (l₂ : ℂ) := by push_cast [S]; rfl
        push_cast; field_simp [hS_ne]
        rw [hS']; ring
      have h2 : ((S : ℝ) : ℂ) * (q - a) = ((A : ℝ) : ℂ) * (z - a) := h1.trans hcombo.symm
      calc q - a = (((S : ℝ) : ℂ) * (q - a)) / (S : ℂ) := by field_simp [hS_ne]
        _ = (((A : ℝ) : ℂ) * (z - a)) / (S : ℂ) := by rw [h2]
        _ = ((A / S : ℝ) : ℂ) * (z - a) := by push_cast; ring
    have hq_dist : dist q a < r d.fst := by
      rw [dist_eq_norm, hq_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hA_pos.le hS_pos.le)]
      have hratio : A / S ≤ 1 := (div_le_one hS_pos).mpr hS_ge
      have hz_lt : ‖z - a‖ < r d.fst := by simpa [Metric.mem_ball, dist_eq_norm, a] using hz_ball
      nlinarith [norm_nonneg (z - a)]
    have hadj_bw : G.Adj d.snd (M.rot d).snd := by
      have h := (tri_vertices_adj_of_incident hT hinner).2
      change G.Adj d.snd (M.facePerm d.symm).snd at h
      rwa [hfp_snd] at h
    rcases segment_adj_subset_union_closedBall hdev hadj_bw hq_seg with hqb | hqw
    · have hdb : dist q b ≤ r d.snd := Metric.mem_closedBall.mp hqb
      have htri : dist a b ≤ dist a q + dist q b := dist_triangle a q b
      have hab : dist a b = r d.fst + r d.snd := hdev.tangent d.adj
      rw [dist_comm a q] at htri
      linarith
    · have hdw : dist q w ≤ r (M.rot d).snd := Metric.mem_closedBall.mp hqw
      have htri : dist a w ≤ dist a q + dist q w := dist_triangle a q w
      have haw : dist a w = r d.fst + r (M.rot d).snd := by
        have hadj_aw : G.Adj d.fst (M.rot d).snd := by
          have := (M.rot d).adj; rwa [M.rot_fst] at this
        exact hdev.tangent hadj_aw
      rw [dist_comm a q] at htri
      linarith
  · rw [isPosOrientedTriple_iff_cross2]
    have hEq : cross2 (a - w) (z - w) = cross2 (z - a) (w - a) := by
      simp only [cross2_expand, Complex.sub_re, Complex.sub_im]; ring
    rw [hEq]; exact hcr2

/-- For an outer vertex `v` (`d_v.fst = v`, `M.SameFace d_out d_v`), a small ball around `c v`
satisfies: points in the CCW wedge from `unitDir (c v)` to `c d_v.snd - c v` lie in
`openCap c d_v`. -/
private lemma mem_openCap_of_wedge_u0 {V : Type*} {G : SimpleGraph V}
    {c : V → ℂ} {r : V → ℝ} {e : G.Dart}
    (hc0 : c e.fst ≠ 0) (hc1 : c e.snd ≠ 0)
    (_hr0 : 0 < r e.fst) (hb0 : ‖c e.fst‖ + r e.fst = 1)
    (hu_ne : unitDir (c e.fst) ≠ unitDir (c e.snd))
    {z : ℂ} (hz_ball : z ∈ Metric.ball (c e.fst) (r e.fst))
    (hε : ccwAngle (unitDir (c e.fst)) (unitDir (c e.snd)) < Real.pi →
      ‖z - c e.fst‖ < ‖c e.fst‖ * Real.sin (ccwAngle (unitDir (c e.fst)) (unitDir (c e.snd))))
    (hpos : 0 < ccwAngle (unitDir (c e.fst)) (z - c e.fst))
    (hlt : ccwAngle (unitDir (c e.fst)) (z - c e.fst) <
      ccwAngle (unitDir (c e.fst)) (c e.snd - c e.fst)) :
    z ∈ openCap c e := by
  set u₀ := unitDir (c e.fst)
  set u₁ := unitDir (c e.snd)
  set φ := ccwAngle u₀ u₁
  have hz_ne : z - c e.fst ≠ 0 := by
    intro h0; rw [h0, ccwAngle_def, zero_div, Complex.arg_zero] at hpos
    simp at hpos
  have he_ne : c e.snd - c e.fst ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hu_ne (congrArg unitDir h.symm))
  have hz_disk : z ∈ unitDisk := by
    rw [mem_unitDisk]
    have h1 : ‖z - c e.fst‖ < r e.fst := by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
    calc ‖z‖ = ‖c e.fst + (z - c e.fst)‖ := by ring_nf
      _ ≤ ‖c e.fst‖ + ‖z - c e.fst‖ := norm_add_le _ _
      _ < ‖c e.fst‖ + r e.fst := by linarith
      _ = 1 := hb0
  set na0 := ‖c e.fst‖
  set nb0 := ‖c e.snd‖
  have ha0 : 0 < na0 := norm_pos_iff.mpr hc0
  have hb1_pos : 0 < nb0 := norm_pos_iff.mpr hc1
  have hca : c e.fst = (na0 : ℂ) * u₀ := (mul_unitDir_eq_self (c e.fst)).symm
  have hcb : c e.snd = (nb0 : ℂ) * u₁ := (mul_unitDir_eq_self (c e.snd)).symm
  have hcr_u0 : cross2 u₀ z = cross2 u₀ (z - c e.fst) := by
    have h1 : z = (na0 : ℂ) * u₀ + (z - c e.fst) := by rw [← hca]; ring
    conv_lhs => rw [h1]
    rw [cross2_add_right, cross2_smul_right, cross2_self, mul_zero, zero_add]
  have hcr_edge : cross2 (c e.fst - c e.snd) (z - c e.snd) =
      cross2 (z - c e.fst) (c e.snd - c e.fst) := by
    simp only [cross2_expand, Complex.sub_re, Complex.sub_im]; ring
  have hcr_u0_edge : cross2 u₀ (c e.snd - c e.fst) = nb0 * Real.sin φ := by
    have h1 : c e.snd - c e.fst = (nb0 : ℂ) * u₁ + ((-na0 : ℝ) : ℂ) * u₀ := by
      rw [hca, hcb]; push_cast; ring
    rw [h1, cross2_add_right, cross2_smul_right, cross2_smul_right, cross2_self, mul_zero,
      add_zero, cross2_unitDir_eq_sin]
  have hφ_pos : 0 < φ := by
    rcases eq_or_lt_of_le (ccwAngle_nonneg u₀ u₁) with h0 | hgt
    · exfalso; apply hu_ne
      have := unitDir_div_eq_exp_ccwAngle (unitDir_ne_zero (c e.fst)) (unitDir_ne_zero (c e.snd))
      rw [← h0] at this
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        unitDir_unitDir] at this
      exact (div_eq_one_iff_eq (unitDir_ne_zero _)).mp this |>.symm
    · exact hgt
  rw [openCap_def]
  dsimp only
  split_ifs with hlt_pi heq_pi
  · have hcr_pos : 0 < cross2 u₀ (c e.snd - c e.fst) := by
      rw [hcr_u0_edge]; exact mul_pos hb1_pos (Real.sin_pos_of_pos_of_lt_pi hφ_pos hlt_pi)
    have hα_lt : ccwAngle u₀ (c e.snd - c e.fst) < Real.pi :=
      (ccwAngle_pos_and_lt_pi_of_cross2_pos hcr_pos).2
    refine ⟨hz_disk, ?_, ?_, ?_⟩
    · rw [isPosOrientedTriple_iff_cross2, hcr_edge]
      have hsub := ccwAngle_sub_of_le (unitDir_ne_zero _) hz_ne he_ne hpos hlt.le
      exact cross2_pos_of_ccwAngle_lt_pi hz_ne he_ne (by linarith) (by linarith)
    · rw [isPosOrientedTriple_iff_cross2, sub_zero, sub_zero, hcr_u0]
      exact cross2_pos_of_ccwAngle_lt_pi (unitDir_ne_zero _) hz_ne hpos (by linarith)
    · rw [isPosOrientedTriple_iff_cross2, sub_zero, sub_zero]
      have hsplit : cross2 z u₁ = cross2 (c e.fst) u₁ + cross2 (z - c e.fst) u₁ := by
        conv_lhs => rw [show z = c e.fst + (z - c e.fst) by ring]
        simp only [cross2_expand, Complex.add_re, Complex.add_im]; ring
      have hbase : cross2 (c e.fst) u₁ = na0 * Real.sin φ := by
        rw [hca, cross2_smul_left, cross2_unitDir_eq_sin]
      have habs : |cross2 (z - c e.fst) u₁| ≤ ‖z - c e.fst‖ := by
        have := abs_cross2_le_norm_mul (z - c e.fst) u₁
        rwa [norm_unitDir, mul_one] at this
      have hlt_eps := hε hlt_pi
      linarith [(abs_le.mp habs).1]
  · refine ⟨hz_disk, ?_⟩
    have hu1_neg : u₁ = -u₀ := unitDir_eq_neg_of_ccwAngle_eq_pi (c e.fst) (c e.snd) heq_pi
    have hedge_neg : c e.snd - c e.fst = ((-(nb0 + na0) : ℝ) : ℂ) * u₀ := by
      rw [hca, hcb, hu1_neg]; push_cast; ring
    have hα_pi : ccwAngle u₀ (c e.snd - c e.fst) = Real.pi := by
      apply ccwAngle_eq_pi_of_unitDir_eq_neg (unitDir_ne_zero _) he_ne
      rw [unitDir_unitDir]
      conv_lhs => rw [unitDir_def, ite_eq_right (fun h ↦ absurd h he_ne)]
      rw [hedge_neg, norm_mul, Complex.norm_real, norm_unitDir, mul_one,
        Real.norm_of_nonpos (by linarith)]
      have hpos_sum : (nb0 : ℂ) + (na0 : ℂ) ≠ 0 := by
        exact_mod_cast (by linarith : nb0 + na0 ≠ 0)
      change _ = -u₀
      push_cast; field_simp [hpos_sum]
    rw [isPosOrientedTriple_iff_cross2, hcr_edge, hedge_neg, cross2_smul_right, cross2_anticomm]
    have hcr_pos : 0 < cross2 u₀ (z - c e.fst) :=
      cross2_pos_of_ccwAngle_lt_pi (unitDir_ne_zero _) hz_ne hpos (by linarith)
    nlinarith
  · refine ⟨hz_disk, ?_⟩
    have hφ_gt : Real.pi < φ := lt_of_le_of_ne (not_lt.mp hlt_pi) (Ne.symm heq_pi)
    by_cases hlt_p : ccwAngle u₀ (z - c e.fst) < Real.pi
    · right; left
      rw [isPosOrientedTriple_iff_cross2, sub_zero, sub_zero, hcr_u0]
      exact cross2_pos_of_ccwAngle_lt_pi (unitDir_ne_zero _) hz_ne hpos hlt_p
    · left
      push Not at hlt_p
      rw [isPosOrientedTriple_iff_cross2, hcr_edge]
      have hsub := ccwAngle_sub_of_le (unitDir_ne_zero _) hz_ne he_ne hpos hlt.le
      have hlt2 : ccwAngle (z - c e.fst) (c e.snd - c e.fst) < Real.pi := by
        linarith [ccwAngle_lt_two_pi u₀ (c e.snd - c e.fst)]
      exact cross2_pos_of_ccwAngle_lt_pi hz_ne he_ne (by linarith) hlt2

/-- Symmetric version for the incoming outer dart `e_prev` (`e_prev.snd = v`): points in a small
ball around `c v` lying in the CCW wedge from `c e_prev.fst - c v` to `unitDir (c v)` lie in
`openCap c e_prev`. -/
private lemma mem_openCap_of_wedge_u1 {V : Type*} {G : SimpleGraph V}
    {c : V → ℂ} {r : V → ℝ} {e : G.Dart}
    (hc0 : c e.fst ≠ 0) (hc1 : c e.snd ≠ 0)
    (_hr1 : 0 < r e.snd) (hb1 : ‖c e.snd‖ + r e.snd = 1)
    (hu_ne : unitDir (c e.fst) ≠ unitDir (c e.snd))
    {z : ℂ} (hz_ball : z ∈ Metric.ball (c e.snd) (r e.snd))
    (hε : ccwAngle (unitDir (c e.fst)) (unitDir (c e.snd)) < Real.pi →
      ‖z - c e.snd‖ < ‖c e.snd‖ * Real.sin (ccwAngle (unitDir (c e.fst)) (unitDir (c e.snd))))
    (hpos : 0 < ccwAngle (c e.fst - c e.snd) (z - c e.snd))
    (hlt : ccwAngle (c e.fst - c e.snd) (z - c e.snd) <
      ccwAngle (c e.fst - c e.snd) (unitDir (c e.snd))) :
    z ∈ openCap c e := by
  set u₀ := unitDir (c e.fst)
  set u₁ := unitDir (c e.snd)
  set φ := ccwAngle u₀ u₁
  have hz_ne : z - c e.snd ≠ 0 := by
    intro h0; rw [h0, ccwAngle_def, zero_div, Complex.arg_zero] at hpos; simp at hpos
  have he_ne : c e.fst - c e.snd ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hu_ne (congrArg unitDir h))
  have hz_disk : z ∈ unitDisk := by
    rw [mem_unitDisk]
    have h1 : ‖z - c e.snd‖ < r e.snd := by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
    calc ‖z‖ = ‖c e.snd + (z - c e.snd)‖ := by ring_nf
      _ ≤ ‖c e.snd‖ + ‖z - c e.snd‖ := norm_add_le _ _
      _ < ‖c e.snd‖ + r e.snd := by linarith
      _ = 1 := hb1
  set na0 := ‖c e.fst‖
  set nb0 := ‖c e.snd‖
  have ha0 : 0 < na0 := norm_pos_iff.mpr hc0
  have hb0 : 0 < nb0 := norm_pos_iff.mpr hc1
  have hca : c e.fst = (na0 : ℂ) * u₀ := (mul_unitDir_eq_self (c e.fst)).symm
  have hcb : c e.snd = (nb0 : ℂ) * u₁ := (mul_unitDir_eq_self (c e.snd)).symm
  have hcr_u1 : cross2 z u₁ = cross2 (z - c e.snd) u₁ := by
    have h1 : z = (z - c e.snd) + (nb0 : ℂ) * u₁ := by rw [← hcb]; ring
    conv_lhs => rw [h1]
    simp only [cross2_expand, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hcr_edge_u1 : cross2 (c e.fst - c e.snd) u₁ = na0 * Real.sin φ := by
    have h1 : c e.fst - c e.snd = (na0 : ℂ) * u₀ + ((-nb0 : ℝ) : ℂ) * u₁ := by
      rw [hca, hcb]; push_cast; ring
    rw [h1]
    have h2 : cross2 ((na0 : ℂ) * u₀ + ((-nb0 : ℝ) : ℂ) * u₁) u₁ =
        na0 * cross2 u₀ u₁ := by
      simp only [cross2_expand, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [h2, cross2_unitDir_eq_sin]
  have hφ_pos : 0 < φ := by
    rcases eq_or_lt_of_le (ccwAngle_nonneg u₀ u₁) with h0 | hgt
    · exfalso; apply hu_ne
      have := unitDir_div_eq_exp_ccwAngle (unitDir_ne_zero (c e.fst)) (unitDir_ne_zero (c e.snd))
      rw [← h0] at this
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, unitDir_unitDir] at this
      exact (div_eq_one_iff_eq (unitDir_ne_zero _)).mp this |>.symm
    · exact hgt
  rw [openCap_def]
  dsimp only
  split_ifs with hlt_pi heq_pi
  · have hcr_pos : 0 < cross2 (c e.fst - c e.snd) u₁ := by
      rw [hcr_edge_u1]; exact mul_pos ha0 (Real.sin_pos_of_pos_of_lt_pi hφ_pos hlt_pi)
    have hα_lt : ccwAngle (c e.fst - c e.snd) u₁ < Real.pi :=
      (ccwAngle_pos_and_lt_pi_of_cross2_pos hcr_pos).2
    refine ⟨hz_disk, ?_, ?_, ?_⟩
    · rw [isPosOrientedTriple_iff_cross2]
      exact cross2_pos_of_ccwAngle_lt_pi he_ne hz_ne hpos (by linarith)
    · rw [isPosOrientedTriple_iff_cross2, sub_zero, sub_zero]
      have hsplit : cross2 u₀ z = cross2 u₀ (c e.snd) + cross2 u₀ (z - c e.snd) := by
        have h1 : z = c e.snd + (z - c e.snd) := by ring
        conv_lhs => rw [h1]
        exact cross2_add_right _ _ _
      have hbase : cross2 u₀ (c e.snd) = nb0 * Real.sin φ := by
        rw [hcb, cross2_smul_right, cross2_unitDir_eq_sin]
      have habs : |cross2 u₀ (z - c e.snd)| ≤ ‖z - c e.snd‖ := by
        have := abs_cross2_le_norm_mul u₀ (z - c e.snd)
        rwa [norm_unitDir, one_mul] at this
      have hlt_eps := hε hlt_pi
      linarith [(abs_le.mp habs).1]
    · rw [isPosOrientedTriple_iff_cross2, sub_zero, sub_zero, hcr_u1]
      have hsub := ccwAngle_sub_of_le he_ne hz_ne (unitDir_ne_zero _) hpos hlt.le
      exact cross2_pos_of_ccwAngle_lt_pi hz_ne (unitDir_ne_zero _) (by linarith) (by linarith)
  · refine ⟨hz_disk, ?_⟩
    have hu1_neg : u₁ = -u₀ := unitDir_eq_neg_of_ccwAngle_eq_pi (c e.fst) (c e.snd) heq_pi
    have hedge_neg : c e.fst - c e.snd = ((-(na0 + nb0) : ℝ) : ℂ) * u₁ := by
      rw [hca, hcb, show u₀ = -u₁ by rw [hu1_neg, neg_neg]]; push_cast; ring
    have hα_pi : ccwAngle (c e.fst - c e.snd) u₁ = Real.pi := by
      apply ccwAngle_eq_pi_of_unitDir_eq_neg he_ne (unitDir_ne_zero _)
      rw [unitDir_unitDir]
      conv_rhs => rw [unitDir_def, ite_eq_right (fun h ↦ absurd h he_ne)]
      rw [hedge_neg, norm_mul, Complex.norm_real, norm_unitDir, mul_one,
        Real.norm_of_nonpos (by linarith)]
      have hpos_sum : (na0 : ℂ) + (nb0 : ℂ) ≠ 0 := by
        exact_mod_cast (by linarith : na0 + nb0 ≠ 0)
      change u₁ = _
      push_cast; field_simp [hpos_sum]
    rw [isPosOrientedTriple_iff_cross2]
    exact cross2_pos_of_ccwAngle_lt_pi he_ne hz_ne hpos (by linarith)
  · refine ⟨hz_disk, ?_⟩
    by_cases hlt_p : ccwAngle (c e.fst - c e.snd) (z - c e.snd) < Real.pi
    · left
      rw [isPosOrientedTriple_iff_cross2]
      exact cross2_pos_of_ccwAngle_lt_pi he_ne hz_ne hpos hlt_p
    · right; right
      push Not at hlt_p
      rw [isPosOrientedTriple_iff_cross2, sub_zero, sub_zero, hcr_u1]
      have hsub := ccwAngle_sub_of_le he_ne hz_ne (unitDir_ne_zero _) hpos hlt.le
      have hlt2 : ccwAngle (z - c e.snd) u₁ < Real.pi := by
        linarith [ccwAngle_lt_two_pi (c e.fst - c e.snd) u₁]
      exact cross2_pos_of_ccwAngle_lt_pi hz_ne (unitDir_ne_zero _) (by linarith) hlt2

/-- Every vertex center `c v` admits an open ball `Metric.ball (c v) ε ⊆ starRegion M d_out c v`. -/
lemma exists_ball_subset_starRegion {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out) {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0)
    (hs_sum : ∀ v, ¬ SimpleGraph.onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi)
    (v : V) :
    ∃ ε > 0, Metric.ball (c v) ε ⊆ starRegion M d_out c v := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype G.Dart
  obtain ⟨_, hc_ne0, hu_inj⟩ :=
    respectsPlanarMapOrientation_of_isDevelopingPacking hT hdev hs_outer hs_sum
  have hsf_fp : ∀ e : G.Dart, M.SameFace d_out e → M.SameFace d_out (M.facePerm e) :=
    fun _ he ↦ he.trans ⟨1, by simp⟩
  have hne_adj : ∀ d : G.Dart, c d.snd - c d.fst ≠ 0 := by
    intro d h0
    have hdist := hdev.tangent d.adj
    rw [dist_eq_norm, show c d.fst - c d.snd = -(c d.snd - c d.fst) by ring, h0, neg_zero,
      norm_zero] at hdist
    linarith [hdev.r_pos d.fst, hdev.r_pos d.snd]
  have hlt1 : ∀ u : V, ‖c u‖ < 1 := fun u ↦ by linarith [hdev.r_pos u, hdev.norm_add_r_le_one u]
  by_cases hv : SimpleGraph.onOuter M d_out v
  · have hv_out : SimpleGraph.onOuter M d_out v := hv
    obtain ⟨d_v, hdv_sf, hdv_fst⟩ := hv
    set e_prev := M.facePerm⁻¹ d_v
    have heprev_sf : M.SameFace d_out e_prev :=
      hdv_sf.trans ⟨-1, by rw [zpow_neg_one]⟩
    have heprev_snd : e_prev.snd = v := by
      have h1 := M.facePerm_fst e_prev
      dsimp only [e_prev] at h1
      rw [Perm.inv_def, Equiv.apply_symm_apply] at h1
      exact h1.symm.trans hdv_fst
    have hcv_ne : c v ≠ 0 := by rw [← hdv_fst]; exact hc_ne0 d_v hdv_sf
    have hcdv_ne : c d_v.snd ≠ 0 := by
      simpa only [M.facePerm_fst] using hc_ne0 (M.facePerm d_v) (hsf_fp d_v hdv_sf)
    have hceprev_ne : c e_prev.fst ≠ 0 := hc_ne0 e_prev heprev_sf
    have hb_v : ‖c v‖ + r v = 1 := norm_add_r_eq_one_of_onOuter hdev hs_outer hv_out
    have hu_ne_dv : unitDir (c d_v.fst) ≠ unitDir (c d_v.snd) := by
      intro hEq
      rw [← M.facePerm_fst d_v] at hEq
      exact facePerm_ne_self M d_v (hu_inj hdv_sf (hsf_fp d_v hdv_sf) hEq).symm
    have hu_ne_ep : unitDir (c e_prev.fst) ≠ unitDir (c e_prev.snd) := by
      intro hEq
      rw [← M.facePerm_fst e_prev] at hEq
      exact facePerm_ne_self M e_prev (hu_inj heprev_sf (hsf_fp e_prev heprev_sf) hEq).symm
    set φ₁ := ccwAngle (unitDir (c d_v.fst)) (unitDir (c d_v.snd))
    set φ₂ := ccwAngle (unitDir (c e_prev.fst)) (unitDir (c e_prev.snd))
    have hφ₁_pos : 0 < φ₁ := by
      rcases eq_or_lt_of_le (ccwAngle_nonneg _ _) with h0 | hgt
      · exfalso; apply hu_ne_dv
        have := unitDir_div_eq_exp_ccwAngle (unitDir_ne_zero (c d_v.fst))
          (unitDir_ne_zero (c d_v.snd))
        rw [← h0] at this
        simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, unitDir_unitDir] at this
        exact (div_eq_one_iff_eq (unitDir_ne_zero _)).mp this |>.symm
      · exact hgt
    have hφ₂_pos : 0 < φ₂ := by
      rcases eq_or_lt_of_le (ccwAngle_nonneg _ _) with h0 | hgt
      · exfalso; apply hu_ne_ep
        have := unitDir_div_eq_exp_ccwAngle (unitDir_ne_zero (c e_prev.fst))
          (unitDir_ne_zero (c e_prev.snd))
        rw [← h0] at this
        simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, unitDir_unitDir] at this
        exact (div_eq_one_iff_eq (unitDir_ne_zero _)).mp this |>.symm
      · exact hgt
    set ε₁ := if h : φ₁ < Real.pi then ‖c v‖ * Real.sin φ₁ / 2 else r v
    set ε₂ := if h : φ₂ < Real.pi then ‖c v‖ * Real.sin φ₂ / 2 else r v
    have hε₁_pos : 0 < ε₁ := by
      dsimp only [ε₁]; split_ifs with h
      · exact div_pos (mul_pos (norm_pos_iff.mpr hcv_ne) (Real.sin_pos_of_pos_of_lt_pi hφ₁_pos h))
          (by norm_num)
      · exact hdev.r_pos v
    have hε₂_pos : 0 < ε₂ := by
      dsimp only [ε₂]; split_ifs with h
      · exact div_pos (mul_pos (norm_pos_iff.mpr hcv_ne) (Real.sin_pos_of_pos_of_lt_pi hφ₂_pos h))
          (by norm_num)
      · exact hdev.r_pos v
    set ε := min (r v) (min ε₁ ε₂)
    have hε_pos : 0 < ε := lt_min (hdev.r_pos v) (lt_min hε₁_pos hε₂_pos)
    refine ⟨ε, hε_pos, fun z hz ↦ ?_⟩
    have hz_ball_r : z ∈ Metric.ball (c v) (r v) :=
      Metric.ball_subset_ball (min_le_left _ _) hz
    by_cases hzv : z = c v
    · rw [starRegion_def]; left; left; right; exact hzv
    · have hzv_ne : z - c v ≠ 0 := sub_ne_zero.mpr hzv
      let ray : Option {d : G.Dart // d.fst = v} → ℂ
        | none => unitDir (c v)
        | some d => c d.1.snd - c v
      have hray_ne : ∀ o, ray o ≠ 0 := by
        rintro (_ | ⟨d, hd⟩)
        · exact unitDir_ne_zero (c v)
        · dsimp only [ray]; rw [← hd]; exact hne_adj d
      have hne_univ : (Finset.univ : Finset (Option {d : G.Dart // d.fst = v})).Nonempty :=
        ⟨none, Finset.mem_univ _⟩
      obtain ⟨o_min, _, ho_min⟩ :=
        Finset.exists_min_image Finset.univ (fun o ↦ ccwAngle (ray o) (z - c v)) hne_univ
      by_cases hmin0 : ccwAngle (ray o_min) (z - c v) = 0
      · have hu_eq : unitDir (z - c v) = unitDir (ray o_min) := by
          have := unitDir_div_eq_exp_ccwAngle (hray_ne o_min) hzv_ne
          rw [hmin0] at this
          simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at this
          exact (div_eq_one_iff_eq (unitDir_ne_zero _)).mp this
        rcases o_min with _ | ⟨d, hd⟩
        · rw [starRegion_def]; right; refine ⟨hv_out, ?_⟩
          rw [mem_openSegment_iff_complex]
          set nz := ‖z - c v‖
          set nc := ‖c v‖
          set uv := unitDir (c v)
          have hnorm_lt : nz < r v := by
            simpa [Metric.mem_ball, dist_eq_norm, nz] using hz_ball_r
          have hdiff : z - c v = (nz : ℂ) * uv := by
            have := (mul_unitDir_eq_self (z - c v)).symm
            rwa [hu_eq, show ray none = uv from rfl, unitDir_unitDir] at this
          refine ⟨nz / r v, div_pos (norm_pos_iff.mpr hzv_ne) (hdev.r_pos v),
            (div_lt_one (hdev.r_pos v)).mpr hnorm_lt, ?_⟩
          have hcv' : c v = (nc : ℂ) * uv := (mul_unitDir_eq_self (c v)).symm
          have hr_ne : (r v : ℂ) ≠ 0 := by exact_mod_cast (hdev.r_pos v).ne'
          have hcast : (r v : ℂ) = 1 - (nc : ℂ) := by
            exact_mod_cast (by linarith : r v = 1 - nc)
          calc z = c v + (z - c v) := by ring
            _ = (nc : ℂ) * uv + (nz : ℂ) * uv := by rw [hdiff, hcv']
            _ = ((1 - nz / r v : ℝ) : ℂ) * c v + ((nz / r v : ℝ) : ℂ) * uv := by
                rw [hcv']; push_cast; field_simp [hr_ne]; rw [hcast]; ring
        · rw [starRegion_def]; left; right
          refine Set.mem_iUnion₂.mpr ⟨d, hd, ?_⟩
          rw [mem_openSegment_iff_complex]
          set nz := ‖z - c v‖
          set nd := ‖c d.snd - c v‖
          set ud := unitDir (c d.snd - c v)
          have hnorm_lt : nz < r v := by
            simpa [Metric.mem_ball, dist_eq_norm, nz] using hz_ball_r
          have hnorm_d : nd = r v + r d.snd := by
            dsimp only [nd]; rw [← dist_eq_norm, dist_comm, ← hd]; exact hdev.tangent d.adj
          have hnorm_d_pos : 0 < nd := by linarith [hdev.r_pos v, hdev.r_pos d.snd]
          refine ⟨nz / nd, div_pos (norm_pos_iff.mpr hzv_ne) hnorm_d_pos,
            (div_lt_one hnorm_d_pos).mpr (by linarith [hdev.r_pos d.snd]), ?_⟩
          have h1 : z - c v = ((nz / nd : ℝ) : ℂ) * (c d.snd - c v) := by
            have hz' : z - c v = (nz : ℂ) * ud := by
              have := (mul_unitDir_eq_self (z - c v)).symm
              rwa [hu_eq] at this
            have hd' : c d.snd - c v = (nd : ℂ) * ud := (mul_unitDir_eq_self _).symm
            have hne' : (nd : ℂ) ≠ 0 := by exact_mod_cast hnorm_d_pos.ne'
            rw [hz', hd']; push_cast; field_simp [hne']
          calc z = c v + (z - c v) := by ring
            _ = c v + ((nz / nd : ℝ) : ℂ) * (c d.snd - c v) := by rw [h1]
            _ = ((1 - nz / nd : ℝ) : ℂ) * c v +
                ((nz / nd : ℝ) : ℂ) * c d.snd := by push_cast; ring
      · have hmin_pos : 0 < ccwAngle (ray o_min) (z - c v) :=
          lt_of_le_of_ne (ccwAngle_nonneg _ _) (Ne.symm hmin0)
        have hlt_next : ∀ o', 0 < ccwAngle (ray o_min) (ray o') →
            ccwAngle (ray o_min) (z - c v) < ccwAngle (ray o_min) (ray o') := by
          intro o' hpos'
          by_contra hge
          push Not at hge
          have hsub := ccwAngle_sub_of_le (hray_ne o_min) (hray_ne o') hzv_ne hpos' hge
          have hle_min := ho_min o' (Finset.mem_univ o')
          linarith
        have hangle_u_ne_edge : ∀ d : G.Dart, d.fst = v →
            unitDir (c d.snd - c v) ≠ unitDir (c v) := by
          intro d hd heq
          have hdist : ‖c d.snd - c v‖ = r v + r d.snd := by
            rw [← dist_eq_norm, dist_comm, ← hd]; exact hdev.tangent d.adj
          have hcd : c d.snd = ((‖c v‖ + r v + r d.snd : ℝ) : ℂ) * unitDir (c v) := by
            have h1 : c d.snd - c v = ((‖c d.snd - c v‖ : ℝ) : ℂ) * unitDir (c v) := by
              rw [← heq]; exact (mul_unitDir_eq_self _).symm
            have h2 : c v = ((‖c v‖ : ℝ) : ℂ) * unitDir (c v) := (mul_unitDir_eq_self _).symm
            calc c d.snd = c v + (c d.snd - c v) := by ring
              _ = ((‖c v‖ : ℝ) : ℂ) * unitDir (c v) +
                    ((r v + r d.snd : ℝ) : ℂ) * unitDir (c v) := by
                  rw [h1, hdist, ← h2]
              _ = ((‖c v‖ + r v + r d.snd : ℝ) : ℂ) * unitDir (c v) := by push_cast; ring
          have hn : ‖c d.snd‖ = ‖c v‖ + r v + r d.snd := by
            rw [hcd, norm_mul, Complex.norm_real, norm_unitDir, mul_one,
              Real.norm_of_nonneg (by linarith [norm_nonneg (c v), hdev.r_pos v, hdev.r_pos d.snd])]
          linarith [hlt1 d.snd, hdev.r_pos d.snd]
        rcases o_min with _ | ⟨d, hd⟩
        · have hpos_next : 0 < ccwAngle (ray none) (ray (some ⟨d_v, hdv_fst⟩)) := by
            rcases eq_or_lt_of_le (ccwAngle_nonneg _ _) with h0 | hgt
            · exfalso; apply hangle_u_ne_edge d_v hdv_fst
              have := unitDir_div_eq_exp_ccwAngle (hray_ne none)
                (hray_ne (some ⟨d_v, hdv_fst⟩))
              rw [← h0] at this
              simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at this
              have heq := (div_eq_one_iff_eq (unitDir_ne_zero _)).mp this
              simpa [ray, unitDir_unitDir] using heq
            · exact hgt
          have hlt' := hlt_next (some ⟨d_v, hdv_fst⟩) hpos_next
          have hz_eps : φ₁ < Real.pi → ‖z - c d_v.fst‖ < ‖c d_v.fst‖ * Real.sin φ₁ := by
            intro hlt_p
            have h1 : ‖z - c v‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hz
            have h2 : ε ≤ ε₁ := le_trans (min_le_right _ _) (min_le_left _ _)
            have h3 : ε₁ = ‖c v‖ * Real.sin φ₁ / 2 := by dsimp only [ε₁]; split_ifs; rfl
            have hsin : 0 < Real.sin φ₁ := Real.sin_pos_of_pos_of_lt_pi hφ₁_pos hlt_p
            rw [hdv_fst]; linarith [norm_pos_iff.mpr hcv_ne]
          have hcap : z ∈ openCap c d_v :=
            mem_openCap_of_wedge_u0 (by rwa [hdv_fst]) hcdv_ne (by rw [hdv_fst]; exact hdev.r_pos v)
              (by rw [hdv_fst]; exact hb_v) hu_ne_dv (by rwa [hdv_fst]) hz_eps
              (by rwa [hdv_fst]) (by rwa [hdv_fst])
          rw [starRegion_def]; left; left; left; rw [starOpen_def]; right
          exact Set.mem_biUnion ⟨hdv_sf, Or.inl hdv_fst⟩ hcap
        · by_cases hde : d = e_prev.symm
          · have hd_snd : d.snd = e_prev.fst := by rw [hde]; rfl
            have hpos_next : 0 < ccwAngle (ray (some ⟨d, hd⟩)) (ray none) := by
              rcases eq_or_lt_of_le (ccwAngle_nonneg _ _) with h0 | hgt
              · exfalso; apply hangle_u_ne_edge d hd
                have := unitDir_div_eq_exp_ccwAngle (hray_ne (some ⟨d, hd⟩)) (hray_ne none)
                rw [← h0] at this
                simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at this
                have heq := (div_eq_one_iff_eq (unitDir_ne_zero _)).mp this
                simpa [ray, unitDir_unitDir] using heq.symm
              · exact hgt
            have hlt' := hlt_next none hpos_next
            have hz_eps : φ₂ < Real.pi → ‖z - c e_prev.snd‖ < ‖c e_prev.snd‖ * Real.sin φ₂ := by
              intro hlt_p
              have h1 : ‖z - c v‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hz
              have h2 : ε ≤ ε₂ := le_trans (min_le_right _ _) (min_le_right _ _)
              have h3 : ε₂ = ‖c v‖ * Real.sin φ₂ / 2 := by dsimp only [ε₂]; split_ifs; rfl
              have hsin : 0 < Real.sin φ₂ := Real.sin_pos_of_pos_of_lt_pi hφ₂_pos hlt_p
              rw [heprev_snd]; linarith [norm_pos_iff.mpr hcv_ne]
            have hcap : z ∈ openCap c e_prev :=
              mem_openCap_of_wedge_u1 hceprev_ne (by rwa [heprev_snd])
                (by rw [heprev_snd]; exact hdev.r_pos v) (by rw [heprev_snd]; exact hb_v)
                hu_ne_ep (by rwa [heprev_snd]) hz_eps
                (by simpa [ray, hd_snd, heprev_snd] using hmin_pos)
                (by simpa [ray, hd_snd, heprev_snd] using hlt')
            rw [starRegion_def]; left; left; left; rw [starOpen_def]; right
            exact Set.mem_biUnion ⟨heprev_sf, Or.inr heprev_snd⟩ hcap
          · have hinner : ¬ M.SameFace d.symm d_out := by
              intro hsf
              have hfp_sf : M.SameFace d_out (M.facePerm d.symm) := hsf_fp d.symm hsf.symm
              have hfp_fst : (M.facePerm d.symm).fst = v := by rw [M.facePerm_fst]; exact hd
              have heq_fp : M.facePerm d.symm = d_v :=
                hu_inj hfp_sf hdv_sf (by rw [hfp_fst, hdv_fst])
              apply hde
              have hds : d.symm = e_prev := by
                dsimp only [e_prev]; rw [← heq_fp]; exact (M.facePerm.symm_apply_apply _).symm
              rw [← hds, SimpleGraph.Dart.symm_symm]
            have hpos_tri : 0 < cross2 (c d.snd - c v) (c (M.rot d).snd - c v) := by
              have h := hdev.pos_inner d hinner
              rw [isPosOrientedTriple_iff_cross2, hd] at h
              exact h
            have hα := ccwAngle_pos_and_lt_pi_of_cross2_pos hpos_tri
            have hrot_fst : (M.rot d).fst = v := by rw [M.rot_fst, hd]
            have hlt' := hlt_next (some ⟨M.rot d, hrot_fst⟩) hα.1
            have hcr1 : 0 < cross2 (c d.snd - c v) (z - c v) :=
              cross2_pos_of_ccwAngle_lt_pi (hray_ne (some ⟨d, hd⟩)) hzv_ne hmin_pos
                (lt_trans hlt' hα.2)
            have hcr2 : 0 < cross2 (z - c v) (c (M.rot d).snd - c v) := by
              have hsub := ccwAngle_sub_of_le (hray_ne (some ⟨d, hd⟩)) hzv_ne
                (hray_ne (some ⟨M.rot d, hrot_fst⟩)) hmin_pos hlt'.le
              exact cross2_pos_of_ccwAngle_lt_pi hzv_ne (hray_ne (some ⟨M.rot d, hrot_fst⟩))
                (by linarith) (by linarith)
            have htri := mem_openTriOfDart_of_wedge_in_ball hT hdev hd hinner hz_ball_r hcr1 hcr2
            rw [starRegion_def]; left; left; left; rw [starOpen_def]; left
            refine Set.mem_iUnion₂.mpr ⟨Quotient.mk (Perm.SameCycle.setoid M.facePerm) d.symm,
              ⟨?_, ?_⟩, ?_⟩
            · intro hq
              exact hinner (@Quotient.exact _ (Perm.SameCycle.setoid M.facePerm) d.symm d_out hq)
            · refine ⟨M.facePerm d.symm, by rw [M.facePerm_fst]; exact hd,
                Quotient.sound ⟨-1, by rw [zpow_neg_one]; exact M.facePerm.symm_apply_apply _⟩⟩
            · rwa [openTri_eq_openTriOfDart hT c hinner]
  · refine ⟨r v, hdev.r_pos v, fun z hz ↦ ?_⟩
    by_cases hzv : z = c v
    · rw [starRegion_def]; left; left; right; exact hzv
    · have hzv_ne : z - c v ≠ 0 := sub_ne_zero.mpr hzv
      obtain ⟨d₀, hd₀⟩ := exists_dart_of_fst hT v
      have hne_univ : (Finset.univ : Finset {d : G.Dart // d.fst = v}).Nonempty :=
        ⟨⟨d₀, hd₀⟩, Finset.mem_univ _⟩
      obtain ⟨⟨d, hd⟩, _, hd_min⟩ := Finset.exists_min_image Finset.univ
        (fun x : {d : G.Dart // d.fst = v} ↦ ccwAngle (c x.1.snd - c v) (z - c v)) hne_univ
      have hd_ne : c d.snd - c v ≠ 0 := by rw [← hd]; exact hne_adj d
      by_cases hmin0 : ccwAngle (c d.snd - c v) (z - c v) = 0
      · have hu_eq : unitDir (z - c v) = unitDir (c d.snd - c v) := by
          have := unitDir_div_eq_exp_ccwAngle hd_ne hzv_ne
          rw [hmin0] at this
          simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at this
          exact (div_eq_one_iff_eq (unitDir_ne_zero _)).mp this
        rw [starRegion_def]; left; right
        refine Set.mem_iUnion₂.mpr ⟨d, hd, ?_⟩
        rw [mem_openSegment_iff_complex]
        set nz := ‖z - c v‖
        set nd := ‖c d.snd - c v‖
        set ud := unitDir (c d.snd - c v)
        have hnorm_lt : nz < r v := by simpa [Metric.mem_ball, dist_eq_norm, nz] using hz
        have hnorm_d : nd = r v + r d.snd := by
          dsimp only [nd]; rw [← dist_eq_norm, dist_comm, ← hd]; exact hdev.tangent d.adj
        have hnorm_d_pos : 0 < nd := by linarith [hdev.r_pos v, hdev.r_pos d.snd]
        refine ⟨nz / nd, div_pos (norm_pos_iff.mpr hzv_ne) hnorm_d_pos,
          (div_lt_one hnorm_d_pos).mpr (by linarith [hdev.r_pos d.snd]), ?_⟩
        have h1 : z - c v = ((nz / nd : ℝ) : ℂ) * (c d.snd - c v) := by
          have hz' : z - c v = (nz : ℂ) * ud := by
            have := (mul_unitDir_eq_self (z - c v)).symm
            rwa [hu_eq] at this
          have hd' : c d.snd - c v = (nd : ℂ) * ud := (mul_unitDir_eq_self _).symm
          have hne' : (nd : ℂ) ≠ 0 := by exact_mod_cast hnorm_d_pos.ne'
          rw [hz', hd']; push_cast; field_simp [hne']
        calc z = c v + (z - c v) := by ring
          _ = c v + ((nz / nd : ℝ) : ℂ) * (c d.snd - c v) := by rw [h1]
          _ = ((1 - nz / nd : ℝ) : ℂ) * c v +
              ((nz / nd : ℝ) : ℂ) * c d.snd := by push_cast; ring
      · have hmin_pos : 0 < ccwAngle (c d.snd - c v) (z - c v) :=
          lt_of_le_of_ne (ccwAngle_nonneg _ _) (Ne.symm hmin0)
        have hinner : ¬ M.SameFace d.symm d_out := by
          intro hsf
          exact hv ⟨M.facePerm d.symm, hsf_fp d.symm hsf.symm, by rw [M.facePerm_fst]; exact hd⟩
        have hpos_tri : 0 < cross2 (c d.snd - c v) (c (M.rot d).snd - c v) := by
          have h := hdev.pos_inner d hinner
          rw [isPosOrientedTriple_iff_cross2, hd] at h
          exact h
        have hα := ccwAngle_pos_and_lt_pi_of_cross2_pos hpos_tri
        have hrot_fst : (M.rot d).fst = v := by rw [M.rot_fst, hd]
        have hrot_ne : c (M.rot d).snd - c v ≠ 0 := by rw [← hrot_fst]; exact hne_adj (M.rot d)
        have hlt' : ccwAngle (c d.snd - c v) (z - c v) <
            ccwAngle (c d.snd - c v) (c (M.rot d).snd - c v) := by
          by_contra hge
          push Not at hge
          have hsub := ccwAngle_sub_of_le hd_ne hrot_ne hzv_ne hα.1 hge
          have hle_min := hd_min ⟨M.rot d, hrot_fst⟩ (Finset.mem_univ _)
          linarith
        have hcr1 : 0 < cross2 (c d.snd - c v) (z - c v) :=
          cross2_pos_of_ccwAngle_lt_pi hd_ne hzv_ne hmin_pos (lt_trans hlt' hα.2)
        have hcr2 : 0 < cross2 (z - c v) (c (M.rot d).snd - c v) := by
          have hsub := ccwAngle_sub_of_le hd_ne hzv_ne hrot_ne hmin_pos hlt'.le
          exact cross2_pos_of_ccwAngle_lt_pi hzv_ne hrot_ne (by linarith) (by linarith)
        have htri := mem_openTriOfDart_of_wedge_in_ball hT hdev hd hinner hz hcr1 hcr2
        rw [starRegion_def]; left; left; left; rw [starOpen_def]; left
        refine Set.mem_iUnion₂.mpr ⟨Quotient.mk (Perm.SameCycle.setoid M.facePerm) d.symm,
          ⟨?_, ?_⟩, ?_⟩
        · intro hq
          exact hinner (@Quotient.exact _ (Perm.SameCycle.setoid M.facePerm) d.symm d_out hq)
        · refine ⟨M.facePerm d.symm, by rw [M.facePerm_fst]; exact hd,
            Quotient.sound ⟨-1, by rw [zpow_neg_one]; exact M.facePerm.symm_apply_apply _⟩⟩
        · rwa [openTri_eq_openTriOfDart hT c hinner]


end StarRegion

end PaperLib.CirclePacking

