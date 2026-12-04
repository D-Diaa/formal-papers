module

public import PaperLib.Geometry.Convex.PolygonWidth
public import PaperLib.Geometry.EuclideanConeSurface.ConvexPolyhedral

import PaperLib.Geometry.Polygon.Basic

/-!
# Geodesic Polygon Shortcut Bounds, Thales Width Inequality, and Two-Gap Antipodal Selection

This module proves three self-contained elementary lemmas under standard Lean axioms used in the
minimum-width perimeter lower bound for simple closed quasigeodesics on doubly-covered planar
convex polytopes:

1. **Geodesic polygon shortcut inequalities**: every `Metric.IsLocalGeodesicArc` of speed `L` is
   `L`-Lipschitz on `[0, 1]`, yielding both the 2-point shortcut bound
   `2 * dist z₀ z₁ ≤ G.perimeter` and the 3-point triangle shortcut bound
   `dist z₀ z₁ + dist z₁ z₂ + dist z₂ z₀ ≤ G.perimeter` for any points on `G.trace`.
2. **Antipodal and 3-point Thales width bounds**: for a planar convex body `K₂`, an antipodal pair
   of supporting points gives `2 * PaperLib.ConvexBody.minimumWidth K₂ ≤ 2 * dist x₀ x₁`, and a
   supporting triple at angles `φ, θ₁, θ₂` with `θ₁ < φ + π < θ₂` and `θ₂ - θ₁ ≤ π / 2` satisfies
   `2 * PaperLib.ConvexBody.minimumWidth K₂ ≤ dist x₀ x₁ + dist x₁ x₂ + dist x₂ x₀`.
3. **Discrete cyclic two-gap antipodal selection**: on a `2π`-periodic predicate `Supported` whose
   complement splits into `1`-labeled and `2`-labeled intervals each of total length at most `π`,
   there exists a supported angle `φ` whose antipode `φ + π` is either directly supported or
   bracketed by two supported angles at distance at most `π / 2`.

## Main results

* `PaperLib.PolyhedralSurface.geodesicPolygon_two_mul_dist_le_perimeter`
* `PaperLib.PolyhedralSurface.geodesicPolygon_triangle_le_perimeter`
* `PaperLib.PolyhedralSurface.two_mul_minimumWidth_le_of_antipodal`
* `PaperLib.PolyhedralSurface.two_mul_minimumWidth_le_of_thales_triple`
* `PaperLib.PolyhedralSurface.exists_supported_antipode_or_small_gap`
-/

public section

open Set Metric Topology EuclideanGeometry Complex
open scoped RealInnerProductSpace

namespace PaperLib

namespace PolyhedralSurface

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Polygonal 2-Point and 3-Point Shortcut Inequalities -/

private lemma isLocalGeodesicArc_dist_le_mul_sub {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {x y : X} {L : ℝ} (hγ : Metric.IsLocalGeodesicArc γ x y L)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    dist (γ a) (γ b) ≤ L * (b - a) := by
  rcases Metric.isLocalGeodesicArc_iff.mp hγ with ⟨_, _, _, hloc⟩
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  choose ε hε_pos hε_dist using fun t : Icc a b ↦
    hloc t.1 ⟨ha0.trans t.2.1, t.2.2.trans hb1⟩
  have hcov : (Icc a b : Set ℝ) ⊆
      ⋃ t : Icc a b, Ioo (t.1 - ε t / 2) (t.1 + ε t / 2) := fun u hu ↦
    mem_iUnion.mpr ⟨⟨u, hu⟩, by linarith [hε_pos ⟨u, hu⟩], by linarith [hε_pos ⟨u, hu⟩]⟩
  obtain ⟨F, hF_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Icc a b ↦ Ioo (t.1 - ε t / 2) (t.1 + ε t / 2))
    (fun _ ↦ isOpen_Ioo) hcov
  have hF_ne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := hF_cov (left_mem_Icc.mpr hab)
    simp [hemp] at h0
  let δ : ℝ := F.inf' hF_ne fun t ↦ ε t / 2
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hF_ne).mpr fun t _ ↦ half_pos (hε_pos t)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
  let N : ℕ := max N₀ 1
  have hN_pos_nat : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN_pos_nat
  let hstep : ℝ := (b - a) / N
  have hstep_pos : 0 < hstep := div_pos (sub_pos.mpr hab_lt) hN_pos
  have hstep_lt : hstep < δ := by
    have hgt : (b - a) / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 1)
    rw [div_lt_iff₀ hδ_pos] at hgt
    exact (div_lt_iff₀ hN_pos).mpr (by linarith)
  have hlocal_step : ∀ u v : ℝ, u ∈ Icc a b → v ∈ Icc a b → |v - u| < δ →
      dist (γ u) (γ v) = L * |v - u| := by
    intro u v hu hv hlt
    obtain ⟨t₀, ht₀F, hu_in⟩ := mem_iUnion₂.mp (hF_cov hu)
    have hδ_le : δ ≤ ε t₀ / 2 := Finset.inf'_le (fun t ↦ ε t / 2) ht₀F
    have hu_mem : u ∈ Icc (0 : ℝ) 1 ∩ Icc (t₀.1 - ε t₀) (t₀.1 + ε t₀) :=
      ⟨⟨ha0.trans hu.1, hu.2.trans hb1⟩,
        ⟨by linarith [hu_in.1, hε_pos t₀], by linarith [hu_in.2, hε_pos t₀]⟩⟩
    have hv_abs : -δ < v - u ∧ v - u < δ := abs_lt.mp hlt
    have hv_mem : v ∈ Icc (0 : ℝ) 1 ∩ Icc (t₀.1 - ε t₀) (t₀.1 + ε t₀) :=
      ⟨⟨ha0.trans hv.1, hv.2.trans hb1⟩,
        ⟨by linarith [hu_in.1, hv_abs.1, hδ_le], by linarith [hu_in.2, hv_abs.2, hδ_le]⟩⟩
    rw [hε_dist t₀ u hu_mem v hv_mem, abs_sub_comm]
  have hind : ∀ j : ℕ, j ≤ N →
      dist (γ a) (γ (a + (j : ℝ) * hstep)) ≤ L * ((j : ℝ) * hstep) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hjN
      have hj_le : j ≤ N := Nat.le_of_succ_le hjN
      let u : ℝ := a + (j : ℝ) * hstep
      let v : ℝ := a + ((j + 1 : ℕ) : ℝ) * hstep
      have hu_mem : u ∈ Icc a b := by
        have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        refine ⟨by nlinarith [hstep_pos, hj_nn], ?_⟩
        have h1 : (j : ℝ) * hstep ≤ (N : ℝ) * hstep :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hj_le) hstep_pos.le
        have h2 : (N : ℝ) * hstep = b - a := mul_div_cancel₀ (b - a) hN_pos.ne'
        linarith
      have hv_mem : v ∈ Icc a b := by
        have hj1_nn : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg (j + 1)
        refine ⟨by nlinarith [hstep_pos, hj1_nn], ?_⟩
        have h1 : ((j + 1 : ℕ) : ℝ) * hstep ≤ (N : ℝ) * hstep :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hjN) hstep_pos.le
        have h2 : (N : ℝ) * hstep = b - a := mul_div_cancel₀ (b - a) hN_pos.ne'
        linarith
      have hvu : v - u = hstep := by
        dsimp [u, v]
        push_cast
        ring
      have hstep_eq : dist (γ u) (γ v) = L * hstep := by
        rw [hlocal_step u v hu_mem hv_mem (by rw [hvu, abs_of_pos hstep_pos]; exact hstep_lt),
          hvu, abs_of_pos hstep_pos]
      have htri := dist_triangle (γ a) (γ u) (γ v)
      have hih := ih hj_le
      calc dist (γ a) (γ v) ≤ dist (γ a) (γ u) + dist (γ u) (γ v) := htri
        _ ≤ L * ((j : ℝ) * hstep) + L * hstep := add_le_add hih hstep_eq.le
        _ = L * (((j + 1 : ℕ) : ℝ) * hstep) := by push_cast; ring
  have hfinal := hind N le_rfl
  have hN_eq : a + (N : ℝ) * hstep = b := by
    dsimp [hstep]
    rw [mul_div_cancel₀ (b - a) hN_pos.ne']
    ring
  have hN_mul : (N : ℝ) * hstep = b - a := mul_div_cancel₀ (b - a) hN_pos.ne'
  rwa [hN_eq, hN_mul] at hfinal

private def arcPos {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    (G : _root_.PolyhedralSurface.GeodesicPolygon X k) (i : Fin k) (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < i.1), G.edgeLen j) + G.edgeLen i * t

private lemma finRotate_eq_succ_of_lt {k : ℕ} (i : Fin k) (hi : i.1 + 1 < k) :
    finRotate k i = ⟨i.1 + 1, hi⟩ := by
  apply Fin.ext
  have hc := Fin.coe_finRotate_eq_ite i
  have hne : i.1 + 1 ≠ k := by omega
  simpa [hne] using hc

private lemma finRotate_eq_zero_of_last {k : ℕ} (hk : 0 < k) (i : Fin k) (hi : i.1 + 1 = k) :
    finRotate k i = ⟨0, hk⟩ := by
  apply Fin.ext
  have hc := Fin.coe_finRotate_eq_ite i
  simpa [hi] using hc

private lemma geodesicPolygon_dist_corner_le_sum {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    (G : _root_.PolyhedralSurface.GeodesicPolygon X k) :
    ∀ {a b : ℕ} (hab : a ≤ b) (hb : b < k),
      dist (G.corner ⟨a, lt_of_le_of_lt hab hb⟩) (G.corner ⟨b, hb⟩) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ a ≤ j.1 ∧ j.1 < b), G.edgeLen j := by
  intro a b hab hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    have hemp : (Finset.univ.filter fun j : Fin k ↦ a ≤ j.1 ∧ j.1 < a + 0) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hemp]
    simp
  | succ d ih =>
    have had : a + d < k := by omega
    have had1 : a + d + 1 < k := by omega
    let jd : Fin k := ⟨a + d, had⟩
    have hrot : finRotate k jd = ⟨a + d + 1, had1⟩ :=
      finRotate_eq_succ_of_lt jd (by simpa [jd] using had1)
    have hstep : dist (G.corner jd) (G.corner ⟨a + (d + 1), hb⟩) ≤ G.edgeLen jd := by
      have hloc := G.isLocalGeodesicArc jd
      rcases Metric.isLocalGeodesicArc_iff.mp hloc with ⟨_, h0, h1, _⟩
      have hdist := isLocalGeodesicArc_dist_le_mul_sub hloc le_rfl zero_le_one le_rfl
      have hfin : (⟨a + d + 1, had1⟩ : Fin k) = ⟨a + (d + 1), hb⟩ :=
        Fin.ext (Nat.add_assoc a d 1)
      rw [h0, h1, hrot, hfin] at hdist
      simpa using hdist
    have hsplit :
        (Finset.univ.filter fun j : Fin k ↦ a ≤ j.1 ∧ j.1 < a + (d + 1)) =
          insert jd (Finset.univ.filter fun j : Fin k ↦ a ≤ j.1 ∧ j.1 < a + d) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, jd]
      omega
    have hnotmem : jd ∉ Finset.univ.filter (fun j : Fin k ↦ a ≤ j.1 ∧ j.1 < a + d) := by
      simp [jd]
    rw [hsplit, Finset.sum_insert hnotmem]
    have htri := dist_triangle (G.corner ⟨a, lt_of_le_of_lt (Nat.le_add_right a (d + 1)) hb⟩)
      (G.corner jd) (G.corner ⟨a + (d + 1), hb⟩)
    have hih := ih (Nat.le_add_right a d) had
    linarith

private lemma geodesicPolygon_dist_forward {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    (G : _root_.PolyhedralSurface.GeodesicPolygon X k)
    {i₁ i₂ : Fin k} {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1)
    (hle : i₁ < i₂ ∨ (i₁ = i₂ ∧ t₁ ≤ t₂)) :
    dist (G.edgeArc i₁ t₁) (G.edgeArc i₂ t₂) ≤ arcPos G i₂ t₂ - arcPos G i₁ t₁ := by
  rcases hle with hlt | ⟨rfl, ht12⟩
  · have hi1_lt : i₁.1 + 1 < k := by omega
    have hrot : finRotate k i₁ = ⟨i₁.1 + 1, hi1_lt⟩ := finRotate_eq_succ_of_lt i₁ hi1_lt
    have hloc1 := G.isLocalGeodesicArc i₁
    have hloc2 := G.isLocalGeodesicArc i₂
    rcases Metric.isLocalGeodesicArc_iff.mp hloc1 with ⟨_, _, h1_end, _⟩
    rcases Metric.isLocalGeodesicArc_iff.mp hloc2 with ⟨_, h2_start, _, _⟩
    have hd1 : dist (G.edgeArc i₁ t₁) (G.corner ⟨i₁.1 + 1, hi1_lt⟩) ≤ G.edgeLen i₁ * (1 - t₁) := by
      have h := isLocalGeodesicArc_dist_le_mul_sub hloc1 ht₁.1 ht₁.2 le_rfl
      rwa [h1_end, hrot] at h
    have hd2 : dist (G.corner ⟨i₁.1 + 1, hi1_lt⟩) (G.corner i₂) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i₁.1 + 1 ≤ j.1 ∧ j.1 < i₂.1), G.edgeLen j :=
      geodesicPolygon_dist_corner_le_sum G (Nat.succ_le_of_lt hlt) i₂.2
    have hd3 : dist (G.corner i₂) (G.edgeArc i₂ t₂) ≤ G.edgeLen i₂ * t₂ := by
      have h := isLocalGeodesicArc_dist_le_mul_sub hloc2 le_rfl ht₂.1 ht₂.2
      rw [h2_start] at h
      simpa using h
    have htri := dist_triangle4 (G.edgeArc i₁ t₁) (G.corner ⟨i₁.1 + 1, hi1_lt⟩)
      (G.corner i₂) (G.edgeArc i₂ t₂)
    have hsum_eq :
        (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < i₂.1), G.edgeLen j) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < i₁.1), G.edgeLen j) +
            G.edgeLen i₁ +
            ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i₁.1 + 1 ≤ j.1 ∧ j.1 < i₂.1),
              G.edgeLen j := by
      let S1 := Finset.univ.filter (fun j : Fin k ↦ j.1 < i₁.1)
      let S2 := Finset.univ.filter (fun j : Fin k ↦ i₁.1 + 1 ≤ j.1 ∧ j.1 < i₂.1)
      have hdisj : Disjoint (insert i₁ S1) S2 := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [S1, S2, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.ext_iff] at hj1 hj2
        omega
      have hnotmem : i₁ ∉ S1 := by simp [S1]
      have hunion : (Finset.univ.filter fun j : Fin k ↦ j.1 < i₂.1) = insert i₁ S1 ∪ S2 := by
        ext j
        simp only [S1, S2, Finset.mem_union, Finset.mem_insert, Finset.mem_filter,
          Finset.mem_univ, true_and, Fin.ext_iff]
        have : i₁.1 < i₂.1 := hlt
        omega
      rw [hunion, Finset.sum_union hdisj, Finset.sum_insert hnotmem]
      ring
    dsimp only [arcPos]
    linarith
  · have h := isLocalGeodesicArc_dist_le_mul_sub (G.isLocalGeodesicArc i₁) ht₁.1 ht12 ht₂.2
    dsimp only [arcPos]
    linarith

private lemma geodesicPolygon_dist_wrap {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    (G : _root_.PolyhedralSurface.GeodesicPolygon X k) (hk : 0 < k)
    (i₁ i₂ : Fin k) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) :
    dist (G.edgeArc i₂ t₂) (G.edgeArc i₁ t₁) ≤
      (G.perimeter - arcPos G i₂ t₂) + arcPos G i₁ t₁ := by
  let c0 : X := G.corner ⟨0, hk⟩
  have hto0 : dist (G.edgeArc i₂ t₂) c0 ≤ G.perimeter - arcPos G i₂ t₂ := by
    have hloc2 := G.isLocalGeodesicArc i₂
    rcases Metric.isLocalGeodesicArc_iff.mp hloc2 with ⟨_, _, h2_end, _⟩
    have hd_seg : dist (G.edgeArc i₂ t₂) (G.corner (finRotate k i₂)) ≤ G.edgeLen i₂ * (1 - t₂) := by
      have h := isLocalGeodesicArc_dist_le_mul_sub hloc2 ht₂.1 ht₂.2 le_rfl
      rwa [h2_end] at h
    have hrem : dist (G.corner (finRotate k i₂)) c0 ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i₂.1 + 1 ≤ j.1), G.edgeLen j := by
      by_cases hlast : i₂.1 + 1 < k
      · have hrot := finRotate_eq_succ_of_lt i₂ hlast
        have hkm1 : k - 1 < k := by omega
        let ilast : Fin k := ⟨k - 1, hkm1⟩
        have hrot_last : finRotate k ilast = ⟨0, hk⟩ :=
          finRotate_eq_zero_of_last hk ilast (by dsimp [ilast]; omega)
        have hmid : dist (G.corner ⟨i₂.1 + 1, hlast⟩) (G.corner ilast) ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i₂.1 + 1 ≤ j.1 ∧ j.1 < k - 1),
              G.edgeLen j :=
          geodesicPolygon_dist_corner_le_sum G (by omega) hkm1
        have hstep_last : dist (G.corner ilast) c0 ≤ G.edgeLen ilast := by
          have hlocL := G.isLocalGeodesicArc ilast
          rcases Metric.isLocalGeodesicArc_iff.mp hlocL with ⟨_, hL0, hL1, _⟩
          have h := isLocalGeodesicArc_dist_le_mul_sub hlocL le_rfl zero_le_one le_rfl
          rw [hL0, hL1, hrot_last] at h
          simpa [c0] using h
        have hsplit :
            (Finset.univ.filter fun j : Fin k ↦ i₂.1 + 1 ≤ j.1) =
              insert ilast
                (Finset.univ.filter fun j : Fin k ↦ i₂.1 + 1 ≤ j.1 ∧ j.1 < k - 1) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, ilast]
          have hj := j.2
          omega
        have hnotmem : ilast ∉
            Finset.univ.filter (fun j : Fin k ↦ i₂.1 + 1 ≤ j.1 ∧ j.1 < k - 1) := by
          simp [ilast]
        rw [hrot, hsplit, Finset.sum_insert hnotmem]
        exact (dist_triangle _ (G.corner ilast) c0).trans (by linarith)
      · have heq : i₂.1 + 1 = k := by omega
        rw [finRotate_eq_zero_of_last hk i₂ heq]
        have hnn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i₂.1 + 1 ≤ j.1), G.edgeLen j :=
          Finset.sum_nonneg fun j _ ↦
            (Metric.isLocalGeodesicArc_iff.mp (G.isLocalGeodesicArc j)).1
        simpa [c0] using hnn
    have hperim_split :
        G.perimeter =
          (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < i₂.1), G.edgeLen j) +
            G.edgeLen i₂ +
            ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i₂.1 + 1 ≤ j.1), G.edgeLen j := by
      let S1 := Finset.univ.filter (fun j : Fin k ↦ j.1 < i₂.1)
      let S2 := Finset.univ.filter (fun j : Fin k ↦ i₂.1 + 1 ≤ j.1)
      have hdisj : Disjoint (insert i₂ S1) S2 := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [S1, S2, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.ext_iff] at hj1 hj2
        omega
      have hnotmem : i₂ ∉ S1 := by simp [S1]
      have hunion : (Finset.univ : Finset (Fin k)) = insert i₂ S1 ∪ S2 := by
        ext j
        simp only [S1, S2, Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
          Finset.mem_filter, true_and, Fin.ext_iff, true_iff]
        omega
      rw [G.perimeter_def]
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hdisj, Finset.sum_insert hnotmem]
      ring
    have htri := dist_triangle (G.edgeArc i₂ t₂) (G.corner (finRotate k i₂)) c0
    dsimp only [arcPos]
    linarith
  have hfrom0 : dist c0 (G.edgeArc i₁ t₁) ≤ arcPos G i₁ t₁ := by
    have hloc1 := G.isLocalGeodesicArc i₁
    rcases Metric.isLocalGeodesicArc_iff.mp hloc1 with ⟨_, h1_start, _, _⟩
    have hc : dist c0 (G.corner i₁) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < i₁.1), G.edgeLen j := by
      have h := geodesicPolygon_dist_corner_le_sum G (Nat.zero_le i₁.1) i₁.2
      simpa [c0] using h
    have hs : dist (G.corner i₁) (G.edgeArc i₁ t₁) ≤ G.edgeLen i₁ * t₁ := by
      have h := isLocalGeodesicArc_dist_le_mul_sub hloc1 le_rfl ht₁.1 ht₁.2
      rw [h1_start] at h
      simpa using h
    have htri := dist_triangle c0 (G.corner i₁) (G.edgeArc i₁ t₁)
    dsimp only [arcPos]
    linarith
  exact (dist_triangle (G.edgeArc i₂ t₂) c0 (G.edgeArc i₁ t₁)).trans (add_le_add hto0 hfrom0)

/-- **Two-point shortcut inequality on a geodesic polygon**: for any two points on the trace of a
geodesic polygon `G`, twice their distance is at most `G.perimeter`. -/
theorem geodesicPolygon_two_mul_dist_le_perimeter {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    (G : _root_.PolyhedralSurface.GeodesicPolygon X k)
    {z₀ z₁ : X} (hz₀ : z₀ ∈ G.trace) (hz₁ : z₁ ∈ G.trace) :
    2 * dist z₀ z₁ ≤ G.perimeter := by
  rw [G.trace_def] at hz₀ hz₁
  rcases mem_iUnion.mp hz₀ with ⟨i₀, t₀, ht₀, rfl⟩
  rcases mem_iUnion.mp hz₁ with ⟨i₁, t₁, ht₁, rfl⟩
  have hk : 0 < k := Fin.pos i₀
  by_cases h : i₀ < i₁ ∨ (i₀ = i₁ ∧ t₀ ≤ t₁)
  · have h1 := geodesicPolygon_dist_forward G ht₀ ht₁ h
    have h2 := geodesicPolygon_dist_wrap G hk i₀ i₁ ht₀ ht₁
    rw [dist_comm] at h2
    linarith
  · have h' : i₁ < i₀ ∨ (i₁ = i₀ ∧ t₁ ≤ t₀) := by
      rcases lt_trichotomy i₀ i₁ with hlt | rfl | hgt
      · exact False.elim (h (Or.inl hlt))
      · right
        refine ⟨rfl, ?_⟩
        by_contra hnot
        exact h (Or.inr ⟨rfl, le_of_not_ge hnot⟩)
      · exact Or.inl hgt
    have h1 := geodesicPolygon_dist_forward G ht₁ ht₀ h'
    have h2 := geodesicPolygon_dist_wrap G hk i₁ i₀ ht₁ ht₀
    rw [dist_comm] at h1
    linarith

private lemma geodesicPolygon_triangle_le_of_ordered {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    (G : _root_.PolyhedralSurface.GeodesicPolygon X k)
    {i₀ i₁ i₂ : Fin k} {t₀ t₁ t₂ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1)
    (h01 : i₀ < i₁ ∨ (i₀ = i₁ ∧ t₀ ≤ t₁))
    (h12 : i₁ < i₂ ∨ (i₁ = i₂ ∧ t₁ ≤ t₂)) :
    dist (G.edgeArc i₀ t₀) (G.edgeArc i₁ t₁) +
      dist (G.edgeArc i₁ t₁) (G.edgeArc i₂ t₂) +
      dist (G.edgeArc i₂ t₂) (G.edgeArc i₀ t₀) ≤ G.perimeter := by
  have hk : 0 < k := Fin.pos i₀
  have h1 := geodesicPolygon_dist_forward G ht₀ ht₁ h01
  have h2 := geodesicPolygon_dist_forward G ht₁ ht₂ h12
  have h3 := geodesicPolygon_dist_wrap G hk i₀ i₂ ht₀ ht₂
  linarith

/-- **Three-point shortcut inequality on a geodesic polygon**: for any three points on the trace
of a geodesic polygon `G`, the triangle perimeter `dist z₀ z₁ + dist z₁ z₂ + dist z₂ z₀` is at
most `G.perimeter`. -/
theorem geodesicPolygon_triangle_le_perimeter {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    (G : _root_.PolyhedralSurface.GeodesicPolygon X k)
    {z₀ z₁ z₂ : X} (hz₀ : z₀ ∈ G.trace) (hz₁ : z₁ ∈ G.trace) (hz₂ : z₂ ∈ G.trace) :
    dist z₀ z₁ + dist z₁ z₂ + dist z₂ z₀ ≤ G.perimeter := by
  rw [G.trace_def] at hz₀ hz₁ hz₂
  rcases mem_iUnion.mp hz₀ with ⟨i₀, t₀, ht₀, rfl⟩
  rcases mem_iUnion.mp hz₁ with ⟨i₁, t₁, ht₁, rfl⟩
  rcases mem_iUnion.mp hz₂ with ⟨i₂, t₂, ht₂, rfl⟩
  let le : Fin k × ℝ → Fin k × ℝ → Prop := fun p q ↦ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)
  have htot : ∀ p q : Fin k × ℝ, le p q ∨ le q p := by
    intro p q
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total p.2 q.2 with hpq | hqp
      · exact Or.inl (Or.inr ⟨h, hpq⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hqp⟩)
    · exact Or.inr (Or.inl h)
  rcases htot (i₀, t₀) (i₁, t₁) with h01 | h10
  · rcases htot (i₁, t₁) (i₂, t₂) with h12 | h21
    · exact geodesicPolygon_triangle_le_of_ordered G ht₀ ht₁ ht₂ h01 h12
    · rcases htot (i₀, t₀) (i₂, t₂) with h02 | h20
      · have h := geodesicPolygon_triangle_le_of_ordered G ht₀ ht₂ ht₁ h02 h21
        linarith [dist_comm (G.edgeArc i₀ t₀) (G.edgeArc i₁ t₁),
          dist_comm (G.edgeArc i₁ t₁) (G.edgeArc i₂ t₂),
          dist_comm (G.edgeArc i₂ t₂) (G.edgeArc i₀ t₀)]
      · have h := geodesicPolygon_triangle_le_of_ordered G ht₂ ht₀ ht₁ h20 h01
        linarith [dist_comm (G.edgeArc i₀ t₀) (G.edgeArc i₁ t₁),
          dist_comm (G.edgeArc i₁ t₁) (G.edgeArc i₂ t₂),
          dist_comm (G.edgeArc i₂ t₂) (G.edgeArc i₀ t₀)]
  · rcases htot (i₀, t₀) (i₂, t₂) with h02 | h20
    · have h := geodesicPolygon_triangle_le_of_ordered G ht₁ ht₀ ht₂ h10 h02
      linarith [dist_comm (G.edgeArc i₀ t₀) (G.edgeArc i₁ t₁),
        dist_comm (G.edgeArc i₁ t₁) (G.edgeArc i₂ t₂),
        dist_comm (G.edgeArc i₂ t₂) (G.edgeArc i₀ t₀)]
    · rcases htot (i₁, t₁) (i₂, t₂) with h12 | h21
      · have h := geodesicPolygon_triangle_le_of_ordered G ht₁ ht₂ ht₀ h12 h20
        linarith [dist_comm (G.edgeArc i₀ t₀) (G.edgeArc i₁ t₁),
          dist_comm (G.edgeArc i₁ t₁) (G.edgeArc i₂ t₂),
          dist_comm (G.edgeArc i₂ t₂) (G.edgeArc i₀ t₀)]
      · have h := geodesicPolygon_triangle_le_of_ordered G ht₂ ht₁ ht₀ h21 h10
        linarith [dist_comm (G.edgeArc i₀ t₀) (G.edgeArc i₁ t₁),
          dist_comm (G.edgeArc i₁ t₁) (G.edgeArc i₂ t₂),
          dist_comm (G.edgeArc i₂ t₂) (G.edgeArc i₀ t₀)]

/-! ### 2. Unit Circle Vectors and Three-Point Thales Width Inequality -/

/-- Planar unit vector `(cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarUnitVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

theorem planarUnitVec_def (θ : ℝ) :
    planarUnitVec θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
  rfl

private lemma inner_planarUnitVec (θ₁ θ₂ : ℝ) :
    ⟪planarUnitVec θ₁, planarUnitVec θ₂⟫ = Real.cos (θ₁ - θ₂) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, planarUnitVec,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.cos_sub]
  ring

theorem norm_planarUnitVec (θ : ℝ) : ‖planarUnitVec θ‖ = 1 := by
  have hsq : ‖planarUnitVec θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_planarUnitVec, sub_self, Real.cos_zero]
  nlinarith [norm_nonneg (planarUnitVec θ)]

theorem planarUnitVec_add_two_pi (θ : ℝ) : planarUnitVec (θ + 2 * Real.pi) = planarUnitVec θ := by
  ext j
  fin_cases j <;> simp [planarUnitVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem planarUnitVec_add_pi (θ : ℝ) : planarUnitVec (θ + Real.pi) = -planarUnitVec θ := by
  ext j
  fin_cases j <;> simp [planarUnitVec, Real.cos_add_pi, Real.sin_add_pi]

/-- Exact sine-weight linear combination identity for planar unit vectors. -/
theorem planarUnitVec_sin_comb (θ₁ θ₂ ψ : ℝ) :
    Real.sin (θ₂ - ψ) • planarUnitVec θ₁ + Real.sin (ψ - θ₁) • planarUnitVec θ₂ =
      Real.sin (θ₂ - θ₁) • planarUnitVec ψ := by
  have hcos :
      Real.sin (θ₂ - ψ) * Real.cos θ₁ + Real.sin (ψ - θ₁) * Real.cos θ₂ =
        Real.sin (θ₂ - θ₁) * Real.cos ψ := by
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
    ring
  have hsin :
      Real.sin (θ₂ - ψ) * Real.sin θ₁ + Real.sin (ψ - θ₁) * Real.sin θ₂ =
        Real.sin (θ₂ - θ₁) * Real.sin ψ := by
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
    ring
  ext j
  fin_cases j
  · simpa [planarUnitVec] using hcos
  · simpa [planarUnitVec] using hsin

/-- **Antipodal minimum-width bound**: two points supporting opposite unit directions `φ` and
`φ + π` on `K₂` satisfy `2 * PaperLib.ConvexBody.minimumWidth K₂ ≤ 2 * dist x₀ x₁`. -/
theorem two_mul_minimumWidth_le_of_antipodal {K₂ : _root_.ConvexBody (EuclideanSpace ℝ (Fin 2))}
    {φ : ℝ} {x₀ x₁ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ K₂.supportFace (InnerProductSpace.toDual ℝ _ (planarUnitVec φ)))
    (hx₁ : x₁ ∈ K₂.supportFace (InnerProductSpace.toDual ℝ _ (planarUnitVec (φ + Real.pi)))) :
    2 * PaperLib.ConvexBody.minimumWidth K₂ ≤ 2 * dist x₀ x₁ := by
  let v := planarUnitVec φ
  let f := InnerProductSpace.toDual ℝ E2 v
  have hf_norm : ‖f‖ = 1 := by rw [LinearIsometryEquiv.norm_map, norm_planarUnitVec]
  have hneg_f : InnerProductSpace.toDual ℝ E2 (planarUnitVec (φ + Real.pi)) = -f := by
    rw [planarUnitVec_add_pi, map_neg]
  rw [hneg_f] at hx₁
  have hsup0 : K₂.supportFun f = ⟪v, x₀⟫ := (K₂.mem_supportFace.mp hx₀).2.symm
  have hsup1 : K₂.supportFun (-f) = -⟪v, x₁⟫ := by
    have h := (K₂.mem_supportFace.mp hx₁).2.symm
    simpa [f, InnerProductSpace.toDual_apply_apply] using h
  have hcs : ⟪v, x₀ - x₁⟫ ≤ dist x₀ x₁ := by
    calc ⟪v, x₀ - x₁⟫ ≤ ‖v‖ * ‖x₀ - x₁‖ := real_inner_le_norm v (x₀ - x₁)
      _ = dist x₀ x₁ := by rw [norm_planarUnitVec, one_mul, dist_eq_norm]
  calc 2 * PaperLib.ConvexBody.minimumWidth K₂ ≤ 2 * K₂.width f :=
        mul_le_mul_of_nonneg_left
          (PaperLib.ConvexBody.minimumWidth_le_width_of_norm_eq_one K₂ hf_norm) zero_le_two
    _ = 2 * (K₂.supportFun f + K₂.supportFun (-f)) := by rw [K₂.width_def]
    _ = 2 * ⟪v, x₀ - x₁⟫ := by rw [hsup0, hsup1, inner_sub_right]; ring
    _ ≤ 2 * dist x₀ x₁ := mul_le_mul_of_nonneg_left hcs zero_le_two

/-- **Three-point Thales minimum-width bound**: if `x₀, x₁, x₂` support `K₂` in directions
`φ, θ₁, θ₂` with `θ₁ < φ + π < θ₂` and `θ₂ - θ₁ ≤ π / 2`, then
`2 * PaperLib.ConvexBody.minimumWidth K₂ ≤ dist x₀ x₁ + dist x₁ x₂ + dist x₂ x₀`. -/
theorem two_mul_minimumWidth_le_of_thales_triple {K₂ : _root_.ConvexBody (EuclideanSpace ℝ (Fin 2))}
    {φ θ₁ θ₂ : ℝ} (h1 : θ₁ < φ + Real.pi) (h2 : φ + Real.pi < θ₂)
    (hspan : θ₂ - θ₁ ≤ Real.pi / 2)
    {x₀ x₁ x₂ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ K₂.supportFace (InnerProductSpace.toDual ℝ _ (planarUnitVec φ)))
    (hx₁ : x₁ ∈ K₂.supportFace (InnerProductSpace.toDual ℝ _ (planarUnitVec θ₁)))
    (hx₂ : x₂ ∈ K₂.supportFace (InnerProductSpace.toDual ℝ _ (planarUnitVec θ₂))) :
    2 * PaperLib.ConvexBody.minimumWidth K₂ ≤ dist x₀ x₁ + dist x₁ x₂ + dist x₂ x₀ := by
  let v := planarUnitVec φ
  let u₁ := planarUnitVec θ₁
  let u₂ := planarUnitVec θ₂
  let α : ℝ := φ + Real.pi - θ₁
  let β : ℝ := θ₂ - (φ + Real.pi)
  have hα_pos : 0 < α := sub_pos.mpr h1
  have hβ_pos : 0 < β := sub_pos.mpr h2
  have hsin_pos : 0 < Real.sin (θ₂ - θ₁) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin_α_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
  have hsin_β_pos : 0 < Real.sin β :=
    Real.sin_pos_of_pos_of_lt_pi hβ_pos (by linarith [Real.pi_pos])
  have hcos_nn : 0 ≤ Real.cos (θ₂ - θ₁) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hspan⟩
  let w₁ : ℝ := 2 * Real.sin β / Real.sin (θ₂ - θ₁)
  let w₂ : ℝ := 2 * Real.sin α / Real.sin (θ₂ - θ₁)
  have hw₁_pos : 0 < w₁ := div_pos (mul_pos two_pos hsin_β_pos) hsin_pos
  have hw₂_pos : 0 < w₂ := div_pos (mul_pos two_pos hsin_α_pos) hsin_pos
  have hcomb : w₁ • u₁ + w₂ • u₂ = (-2 : ℝ) • v := by
    have hraw := planarUnitVec_sin_comb θ₁ θ₂ (φ + Real.pi)
    rw [planarUnitVec_add_pi] at hraw
    have hscaled := congr_arg ((2 / Real.sin (θ₂ - θ₁)) • ·) hraw
    simp only [smul_add, smul_smul, smul_neg] at hscaled
    have hc1 : 2 / Real.sin (θ₂ - θ₁) * Real.sin (θ₂ - (φ + Real.pi)) = w₁ := by
      dsimp only [w₁, β]; ring
    have hc2 : 2 / Real.sin (θ₂ - θ₁) * Real.sin (φ + Real.pi - θ₁) = w₂ := by
      dsimp only [w₂, α]; ring
    have hc3 : 2 / Real.sin (θ₂ - θ₁) * Real.sin (θ₂ - θ₁) = 2 :=
      div_mul_cancel₀ 2 hsin_pos.ne'
    rw [hc1, hc2, hc3] at hscaled
    simpa [v, u₁, u₂, neg_smul] using hscaled
  let e : E2 := -v - w₁ • u₁
  have he_alt : e = v + w₂ • u₂ := by
    have h1 : w₁ • u₁ + w₂ • u₂ + (2 : ℝ) • v = 0 := by
      rw [hcomb, neg_smul, neg_add_cancel]
    have h2 : e - (v + w₂ • u₂) = -(w₁ • u₁ + w₂ • u₂ + (2 : ℝ) • v) := by
      dsimp only [e]
      rw [two_smul]
      abel
    rw [h1, neg_zero] at h2
    exact sub_eq_zero.mp h2
  have he_norm_le : ‖e‖ ≤ 1 := by
    have hsq : ‖e‖ ^ 2 ≤ 1 := by
      have hdiff_gen : ∀ x y : E2, ⟪x + y, x - y⟫ = ‖x‖ ^ 2 - ‖y‖ ^ 2 := fun x y ↦ by
        rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, real_inner_comm y x]
        ring
      have hdiff : ‖e‖ ^ 2 - 1 = ⟪e + v, e - v⟫ := by
        rw [hdiff_gen e v, norm_planarUnitVec, one_pow]
      have hepv : e + v = -(w₁ • u₁) := by dsimp only [e]; abel
      have hemv : e - v = w₂ • u₂ := by rw [he_alt]; abel
      rw [hepv, hemv, inner_neg_left, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        inner_planarUnitVec, show θ₁ - θ₂ = -(θ₂ - θ₁) by ring, Real.cos_neg] at hdiff
      have hnonpos : -(w₁ * (w₂ * Real.cos (θ₂ - θ₁))) ≤ 0 := by
        have : 0 ≤ w₁ * (w₂ * Real.cos (θ₂ - θ₁)) :=
          mul_nonneg hw₁_pos.le (mul_nonneg hw₂_pos.le hcos_nn)
        linarith
      linarith
    nlinarith [norm_nonneg e]
  have hcs1 : ⟪x₀ - x₁, v⟫ ≤ dist x₀ x₁ := by
    calc ⟪x₀ - x₁, v⟫ ≤ ‖x₀ - x₁‖ * ‖v‖ := real_inner_le_norm (x₀ - x₁) v
      _ = dist x₀ x₁ := by rw [norm_planarUnitVec, mul_one, dist_eq_norm]
  have hcs2 : ⟪x₁ - x₂, -e⟫ ≤ dist x₁ x₂ := by
    calc ⟪x₁ - x₂, -e⟫ ≤ ‖x₁ - x₂‖ * ‖-e‖ := real_inner_le_norm (x₁ - x₂) (-e)
      _ ≤ ‖x₁ - x₂‖ * 1 := by
        rw [norm_neg]
        exact mul_le_mul_of_nonneg_left he_norm_le (norm_nonneg _)
      _ = dist x₁ x₂ := by rw [mul_one, dist_eq_norm]
  have hcs3 : ⟪x₂ - x₀, -v⟫ ≤ dist x₂ x₀ := by
    calc ⟪x₂ - x₀, -v⟫ ≤ ‖x₂ - x₀‖ * ‖-v‖ := real_inner_le_norm (x₂ - x₀) (-v)
      _ = dist x₂ x₀ := by rw [norm_neg, norm_planarUnitVec, mul_one, dist_eq_norm]
  have hsum_id :
      ⟪x₀ - x₁, v⟫ + ⟪x₁ - x₂, -e⟫ + ⟪x₂ - x₀, -v⟫ =
        2 * ⟪v, x₀⟫ + w₁ * ⟪u₁, x₁⟫ + w₂ * ⟪u₂, x₂⟫ := by
    have he1 : ⟪x₁, -v - e⟫ = w₁ * ⟪u₁, x₁⟫ := by
      have h : -v - e = w₁ • u₁ := by dsimp only [e]; abel
      rw [h, inner_smul_right, real_inner_comm x₁ u₁]
    have he2 : ⟪x₂, e - v⟫ = w₂ * ⟪u₂, x₂⟫ := by
      have h : e - v = w₂ • u₂ := by rw [he_alt]; abel
      rw [h, inner_smul_right, real_inner_comm x₂ u₂]
    have hlin :
        ⟪x₀ - x₁, v⟫ + ⟪x₁ - x₂, -e⟫ + ⟪x₂ - x₀, -v⟫ =
          2 * ⟪x₀, v⟫ + ⟪x₁, -v - e⟫ + ⟪x₂, e - v⟫ := by
      simp only [inner_sub_left, inner_sub_right, inner_neg_right]
      ring
    rw [hlin, he1, he2, real_inner_comm x₀ v]
  let f := InnerProductSpace.toDual ℝ E2 v
  have hf_norm : ‖f‖ = 1 := by rw [LinearIsometryEquiv.norm_map, norm_planarUnitVec]
  obtain ⟨y, hy_face⟩ := K₂.exists_mem_supportFace (-f)
  have hyK : y ∈ (K₂ : Set E2) := (K₂.mem_supportFace.mp hy_face).1
  have hy_sup : K₂.supportFun (-f) = -⟪v, y⟫ := by
    have h := (K₂.mem_supportFace.mp hy_face).2.symm
    simpa [f, InnerProductSpace.toDual_apply_apply] using h
  have hx₀_eq : K₂.supportFun f = ⟪v, x₀⟫ := (K₂.mem_supportFace.mp hx₀).2.symm
  have hx₁_ge : ⟪u₁, y⟫ ≤ ⟪u₁, x₁⟫ := by
    have h1 := K₂.apply_le_supportFun (InnerProductSpace.toDual ℝ E2 u₁) hyK
    have h2 := (K₂.mem_supportFace.mp hx₁).2
    simpa [InnerProductSpace.toDual_apply_apply] using h1.trans h2.symm.le
  have hx₂_ge : ⟪u₂, y⟫ ≤ ⟪u₂, x₂⟫ := by
    have h1 := K₂.apply_le_supportFun (InnerProductSpace.toDual ℝ E2 u₂) hyK
    have h2 := (K₂.mem_supportFace.mp hx₂).2
    simpa [InnerProductSpace.toDual_apply_apply] using h1.trans h2.symm.le
  have hy_comb : w₁ * ⟪u₁, y⟫ + w₂ * ⟪u₂, y⟫ = -2 * ⟪v, y⟫ := by
    calc w₁ * ⟪u₁, y⟫ + w₂ * ⟪u₂, y⟫
      _ = ⟪w₁ • u₁ + w₂ • u₂, y⟫ := by rw [inner_add_left, inner_smul_left, inner_smul_left]; simp
      _ = ⟪(-2 : ℝ) • v, y⟫ := by rw [hcomb]
      _ = -2 * ⟪v, y⟫ := by rw [inner_smul_left]; simp
  calc 2 * PaperLib.ConvexBody.minimumWidth K₂ ≤ 2 * K₂.width f :=
        mul_le_mul_of_nonneg_left
          (PaperLib.ConvexBody.minimumWidth_le_width_of_norm_eq_one K₂ hf_norm) zero_le_two
    _ = 2 * (K₂.supportFun f + K₂.supportFun (-f)) := by rw [K₂.width_def]
    _ = 2 * ⟪v, x₀⟫ + (w₁ * ⟪u₁, y⟫ + w₂ * ⟪u₂, y⟫) := by rw [hx₀_eq, hy_sup, hy_comb]; ring
    _ ≤ 2 * ⟪v, x₀⟫ + w₁ * ⟪u₁, x₁⟫ + w₂ * ⟪u₂, x₂⟫ := by
        nlinarith [mul_le_mul_of_nonneg_left hx₁_ge hw₁_pos.le,
          mul_le_mul_of_nonneg_left hx₂_ge hw₂_pos.le]
    _ = ⟪x₀ - x₁, v⟫ + ⟪x₁ - x₂, -e⟫ + ⟪x₂ - x₀, -v⟫ := hsum_id.symm
    _ ≤ dist x₀ x₁ + dist x₁ x₂ + dist x₂ x₀ := add_le_add (add_le_add hcs1 hcs2) hcs3

/-! ### 3. Discrete Cyclic Two-Gap Antipodal Selection -/

private lemma exists_endpoint_antipode_outside_two_intervals {θ₀ a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : θ₀ ≤ a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ θ₀ + 2 * Real.pi)
    (hab₂ : a₂ < b₂) (hb₂ : b₂ ≤ θ₀ + 2 * Real.pi)
    (hdisj : b₁ ≤ a₂ ∨ b₂ ≤ a₁)
    (hlen₁ : b₁ - a₁ ≤ Real.pi) (hlen_ge : b₂ - a₂ ≤ b₁ - a₁) :
    let ant : ℝ → ℝ := fun φ ↦ if φ + Real.pi ≤ θ₀ + 2 * Real.pi then φ + Real.pi else φ - Real.pi
    ∃ φ, (φ = a₁ ∨ φ = b₁) ∧ ant φ ∉ Ioo a₁ b₁ ∧ ant φ ∉ Ioo a₂ b₂ := by
  intro ant
  have hnot1 : ∀ φ, (φ = a₁ ∨ φ = b₁) → ant φ ∉ Ioo a₁ b₁ := by
    rintro φ (rfl | rfl) hmem
    · dsimp only [ant] at hmem
      split_ifs at hmem with h
      · linarith [hmem.2]
      · linarith [hmem.1, Real.pi_pos]
    · dsimp only [ant] at hmem
      split_ifs at hmem with h
      · linarith [hmem.2, Real.pi_pos]
      · linarith [hmem.1]
  by_cases ha : ant a₁ ∉ Ioo a₂ b₂
  · exact ⟨a₁, Or.inl rfl, hnot1 a₁ (Or.inl rfl), ha⟩
  · push Not at ha
    refine ⟨b₁, Or.inr rfl, hnot1 b₁ (Or.inr rfl), fun hb ↦ ?_⟩
    rcases hdisj with h12 | h21
    · dsimp only [ant] at ha hb
      split_ifs at ha with ha_le
      · split_ifs at hb with hb_le
        · linarith [ha.1, hb.2]
        · linarith [hb.1]
      · linarith [ha.1]
    · dsimp only [ant] at ha hb
      split_ifs at ha with ha_le
      · linarith [ha.2]
      · split_ifs at hb with hb_le
        · linarith [hb.2]
        · linarith [ha.1, hb.2]

/-- **Discrete two-gap antipodal selection**: given a partition of `[θ₀, θ₀ + 2π]` into `m ≥ 3`
intervals of positive lengths `β k` summing to `2π` and labels in `{0, 1, 2}` such that the total
length of label `1` and the total length of label `2` are each at most `π`, if a `2π`-periodic
predicate `Supported` holds at `θ₀`, on every `0`-interval, and at every transition between
distinct labels, then some supported angle `φ` has antipode `φ + π` either directly supported or
bracketed by two supported angles at distance at most `π / 2`. -/
theorem exists_supported_antipode_or_small_gap
    {m : ℕ} (hm : 3 ≤ m) {β : Fin m → ℝ} {lbl : Fin m → Fin 3}
    {Supported : ℝ → Prop} {θ₀ : ℝ}
    (hβ_pos : ∀ k : Fin m, 0 < β k)
    (hβ_sum : ∑ k : Fin m, β k = 2 * Real.pi)
    (hsum1 : ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ lbl k = 1), β k ≤ Real.pi)
    (hsum2 : ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ lbl k = 2), β k ≤ Real.pi)
    (hper : ∀ θ : ℝ, Supported (θ + 2 * Real.pi) ↔ Supported θ)
    (hstart : Supported θ₀)
    (hzero : ∀ k : Fin m, lbl k = 0 →
      ∀ θ ∈ Icc (θ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k.1), β j)
        (θ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k.1 + 1), β j),
        Supported θ)
    (htrans : ∀ k : Fin m, (hk : k.1 + 1 < m) → lbl k ≠ lbl ⟨k.1 + 1, hk⟩ →
      Supported (θ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k.1 + 1), β j)) :
    ∃ φ : ℝ, Supported φ ∧
      (Supported (φ + Real.pi) ∨
        ∃ θ₁ θ₂ : ℝ, θ₁ < φ + Real.pi ∧ φ + Real.pi < θ₂ ∧
          θ₂ - θ₁ ≤ Real.pi / 2 ∧ Supported θ₁ ∧ Supported θ₂) := by
  classical
  let t : Fin (m + 1) → ℝ := fun r ↦
    θ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < r.1), β j
  have ht0 : t 0 = θ₀ := by simp [t]
  have htm : t ⟨m, Nat.lt_succ_self m⟩ = θ₀ + 2 * Real.pi := by
    simp [t, hβ_sum]
  have ht_sub : ∀ {a b : Fin m}, a ≤ b →
      t b.succ - t a.castSucc =
        ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ a.1 ≤ r.1 ∧ r.1 ≤ b.1), β r := by
    intro a b hab
    dsimp only [t]
    have hdisj : Disjoint
        (Finset.univ.filter fun r : Fin m ↦ r.1 < a.1)
        (Finset.univ.filter fun r : Fin m ↦ a.1 ≤ r.1 ∧ r.1 ≤ b.1) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
      omega
    have hunion :
        (Finset.univ.filter fun r : Fin m ↦ r.1 < b.1 + 1) =
          (Finset.univ.filter fun r : Fin m ↦ r.1 < a.1) ∪
            (Finset.univ.filter fun r : Fin m ↦ a.1 ≤ r.1 ∧ r.1 ≤ b.1) := by
      ext r
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have : a.1 ≤ b.1 := hab
      omega
    change (θ₀ + ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.1 < b.1 + 1), β r) -
      (θ₀ + ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.1 < a.1), β r) = _
    rw [hunion, Finset.sum_union hdisj]
    ring
  have ht_mono : Monotone t := by
    intro a b hab
    dsimp only [t]
    have hle : (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < a.1), β j) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < b.1), β j := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ ↦ (hβ_pos j).le
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_of_lt_of_le hj hab
    linarith
  have hsup_end : Supported (t ⟨m, Nat.lt_succ_self m⟩) := by
    rw [htm, hper]
    exact hstart
  let Lset (c : Fin 3) (k : Fin m) : Finset (Fin m) :=
    Finset.univ.filter fun j : Fin m ↦ j ≤ k ∧ ∀ r : Fin m, j ≤ r → r ≤ k → lbl r = c
  let Rset (c : Fin 3) (k : Fin m) : Finset (Fin m) :=
    Finset.univ.filter fun j : Fin m ↦ k ≤ j ∧ ∀ r : Fin m, k ≤ r → r ≤ j → lbl r = c
  have hLne : ∀ {c : Fin 3} {k : Fin m}, lbl k = c → (Lset c k).Nonempty := fun {c k} hk ↦
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl, fun r hr1 hr2 ↦ by
      rw [le_antisymm hr2 hr1]; exact hk⟩⟩
  have hRne : ∀ {c : Fin 3} {k : Fin m}, lbl k = c → (Rset c k).Nonempty := fun {c k} hk ↦
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl, fun r hr1 hr2 ↦ by
      rw [le_antisymm hr2 hr1]; exact hk⟩⟩
  let runL (c : Fin 3) (k : Fin m) (hk : lbl k = c) : Fin m := (Lset c k).min' (hLne hk)
  let runR (c : Fin 3) (k : Fin m) (hk : lbl k = c) : Fin m := (Rset c k).max' (hRne hk)
  have hrun_le : ∀ {c : Fin 3} {k : Fin m} (hk : lbl k = c),
      runL c k hk ≤ k ∧ k ≤ runR c k hk := by
    intro c k hk
    exact ⟨(Finset.mem_filter.mp (Finset.min'_mem (Lset c k) (hLne hk))).2.1,
      (Finset.mem_filter.mp (Finset.max'_mem (Rset c k) (hRne hk))).2.1⟩
  have hrun_lbl : ∀ {c : Fin 3} {k : Fin m} (hk : lbl k = c) (r : Fin m),
      runL c k hk ≤ r → r ≤ runR c k hk → lbl r = c := by
    intro c k hk r hrL hrR
    have hL := (Finset.mem_filter.mp (Finset.min'_mem (Lset c k) (hLne hk))).2.2
    have hR := (Finset.mem_filter.mp (Finset.max'_mem (Rset c k) (hRne hk))).2.2
    rcases le_total r k with hrk | hkr
    · exact hL r hrL hrk
    · exact hR r hkr hrR
  have hrun_supL : ∀ {c : Fin 3} {k : Fin m} (hk : lbl k = c),
      Supported (t (runL c k hk).castSucc) := by
    intro c k hk
    let L := runL c k hk
    by_cases hL0 : L.1 = 0
    · have : L.castSucc = 0 := Fin.ext hL0
      rw [this, ht0]
      exact hstart
    · have hprev_lt : L.1 - 1 < m := by omega
      let Lp : Fin m := ⟨L.1 - 1, hprev_lt⟩
      have hLp_succ : Lp.1 + 1 < m := by dsimp [Lp]; omega
      have hLp_eq : (⟨Lp.1 + 1, hLp_succ⟩ : Fin m) = L := Fin.ext (by dsimp [Lp]; omega)
      have hne : lbl Lp ≠ lbl ⟨Lp.1 + 1, hLp_succ⟩ := by
        rw [hLp_eq, hrun_lbl hk L le_rfl (le_trans (hrun_le hk).1 (hrun_le hk).2)]
        intro heq
        have hmem : Lp ∈ Lset c k := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ Lp,
            le_trans (show Lp ≤ L from Nat.sub_le L.1 1) (hrun_le hk).1, fun r hr1 hr2 ↦ ?_⟩
          by_cases hrL : L ≤ r
          · exact hrun_lbl hk r hrL (le_trans hr2 (hrun_le hk).2)
          · have hr_eq : r = Lp := Fin.ext (by
              have h1 : Lp.1 ≤ r.1 := hr1
              have h2 : ¬ L.1 ≤ r.1 := hrL
              dsimp [Lp] at h1 ⊢
              omega)
            rw [hr_eq]
            exact heq
        have hmin : L ≤ Lp := Finset.min'_le (Lset c k) Lp hmem
        have : L.1 ≤ L.1 - 1 := hmin
        omega
      have htr := htrans Lp hLp_succ hne
      have ht_eq : t L.castSucc =
          θ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < Lp.1 + 1), β j := by
        dsimp only [t, Lp]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change j.1 < L.1 ↔ j.1 < L.1 - 1 + 1
        omega
      rw [ht_eq]
      exact htr
  have hrun_supR : ∀ {c : Fin 3} {k : Fin m} (hk : lbl k = c),
      Supported (t (runR c k hk).succ) := by
    intro c k hk
    let R := runR c k hk
    by_cases hRm : R.1 + 1 < m
    · let Rn : Fin m := ⟨R.1 + 1, hRm⟩
      have hne : lbl R ≠ lbl Rn := by
        rw [hrun_lbl hk R (le_trans (hrun_le hk).1 (hrun_le hk).2) le_rfl]
        intro heq
        have hmem : Rn ∈ Rset c k := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ Rn,
            le_trans (hrun_le hk).2 (show R ≤ Rn from Nat.le_succ R.1), fun r hr1 hr2 ↦ ?_⟩
          by_cases hrR : r ≤ R
          · exact hrun_lbl hk r (le_trans (hrun_le hk).1 hr1) hrR
          · have hr_eq : r = Rn := Fin.ext (by
              have h1 : ¬ r.1 ≤ R.1 := hrR
              have h2 : r.1 ≤ R.1 + 1 := hr2
              dsimp [Rn]
              omega)
            rw [hr_eq]
            exact heq.symm
        have hmax : Rn ≤ R := Finset.le_max' (Rset c k) Rn hmem
        have : R.1 + 1 ≤ R.1 := hmax
        omega
      exact htrans R hRm hne
    · have hReq : R.succ = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by
        change R.1 + 1 = m
        have := R.2
        omega)
      rw [hReq]
      exact hsup_end
  have hrun_len_le : ∀ {c : Fin 3} {k : Fin m} (hk : lbl k = c),
      t (runR c k hk).succ - t (runL c k hk).castSucc ≤
        ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ lbl r = c), β r := by
    intro c k hk
    rw [ht_sub (le_trans (hrun_le hk).1 (hrun_le hk).2)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun r _ _ ↦ (hβ_pos r).le
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hrun_lbl hk r hr.1 hr.2
  have hrun_unique_big : ∀ {c : Fin 3} (hc : ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ lbl r = c),
      β r ≤ Real.pi) {k₁ k₂ : Fin m} (hk₁ : lbl k₁ = c) (hk₂ : lbl k₂ = c),
      Real.pi / 2 < t (runR c k₁ hk₁).succ - t (runL c k₁ hk₁).castSucc →
      Real.pi / 2 < t (runR c k₂ hk₂).succ - t (runL c k₂ hk₂).castSucc →
      runL c k₁ hk₁ = runL c k₂ hk₂ ∧ runR c k₁ hk₁ = runR c k₂ hk₂ := by
    intro c hc k₁ k₂ hk₁ hk₂ hbig1 hbig2
    let L₁ := runL c k₁ hk₁
    let R₁ := runR c k₁ hk₁
    let L₂ := runL c k₂ hk₂
    let R₂ := runR c k₂ hk₂
    have hoverlap : ¬ (R₁ < L₂ ∨ R₂ < L₁) := by
      intro hdisj_ord
      let S₁ := Finset.univ.filter (fun r : Fin m ↦ L₁.1 ≤ r.1 ∧ r.1 ≤ R₁.1)
      let S₂ := Finset.univ.filter (fun r : Fin m ↦ L₂.1 ≤ r.1 ∧ r.1 ≤ R₂.1)
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
        rcases hdisj_ord with h | h
        · have : R₁.1 < L₂.1 := h; omega
        · have : R₂.1 < L₁.1 := h; omega
      have hsub : S₁ ∪ S₂ ⊆ Finset.univ.filter (fun r : Fin m ↦ lbl r = c) := by
        intro r hr
        simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rcases hr with hr | hr
        · exact hrun_lbl hk₁ r hr.1 hr.2
        · exact hrun_lbl hk₂ r hr.1 hr.2
      have hsum_le : (∑ r ∈ S₁, β r) + (∑ r ∈ S₂, β r) ≤ Real.pi := by
        rw [← Finset.sum_union hdisj]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ (hβ_pos r).le).trans hc
      rw [ht_sub (le_trans (hrun_le hk₁).1 (hrun_le hk₁).2)] at hbig1
      rw [ht_sub (le_trans (hrun_le hk₂).1 (hrun_le hk₂).2)] at hbig2
      linarith
    push Not at hoverlap
    have hall : ∀ r : Fin m, min L₁ L₂ ≤ r → r ≤ max R₁ R₂ → lbl r = c := by
      intro r hr1 hr2
      by_cases h1 : L₁ ≤ r ∧ r ≤ R₁
      · exact hrun_lbl hk₁ r h1.1 h1.2
      · by_cases h2 : L₂ ≤ r ∧ r ≤ R₂
        · exact hrun_lbl hk₂ r h2.1 h2.2
        · exfalso
          have hrL : L₁ ≤ r ∨ L₂ ≤ r := min_le_iff.mp hr1
          have hrR : r ≤ R₁ ∨ r ≤ R₂ := le_max_iff.mp hr2
          rcases hrL with hL1 | hL2 <;> rcases hrR with hR1 | hR2
          · exact h1 ⟨hL1, hR1⟩
          · rcases le_total r R₁ with h | h
            · exact h1 ⟨hL1, h⟩
            · exact h2 ⟨le_trans hoverlap.1 h, hR2⟩
          · rcases le_total r R₂ with h | h
            · exact h2 ⟨hL2, h⟩
            · exact h1 ⟨le_trans hoverlap.2 h, hR1⟩
          · exact h2 ⟨hL2, hR2⟩
    have hL12 : L₁ = L₂ := le_antisymm
      ((Finset.min'_le (Lset c k₁) (min L₁ L₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        le_trans (min_le_left L₁ L₂) (hrun_le hk₁).1,
        fun r hr1 hr2 ↦ hall r hr1 (le_trans hr2 (le_trans (hrun_le hk₁).2 (le_max_left R₁ R₂)))⟩))
        |>.trans (min_le_right L₁ L₂))
      ((Finset.min'_le (Lset c k₂) (min L₁ L₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        le_trans (min_le_right L₁ L₂) (hrun_le hk₂).1,
        fun r hr1 hr2 ↦ hall r hr1 (le_trans hr2 (le_trans (hrun_le hk₂).2 (le_max_right R₁ R₂)))⟩))
        |>.trans (min_le_left L₁ L₂))
    have hR12 : R₁ = R₂ := le_antisymm
      ((le_max_left R₁ R₂).trans (Finset.le_max' (Rset c k₂) (max R₁ R₂)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          le_trans (hrun_le hk₂).2 (le_max_right R₁ R₂),
          fun r hr1 hr2 ↦ hall r (le_trans (min_le_right L₁ L₂) (le_trans (hrun_le hk₂).1 hr1))
            hr2⟩)))
      ((le_max_right R₁ R₂).trans (Finset.le_max' (Rset c k₁) (max R₁ R₂)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          le_trans (hrun_le hk₁).2 (le_max_left R₁ R₂),
          fun r hr1 hr2 ↦ hall r (le_trans (min_le_left L₁ L₂) (le_trans (hrun_le hk₁).1 hr1))
            hr2⟩)))
    exact ⟨hL12, hR12⟩
  let InSmallGap (ψ : ℝ) : Prop :=
    Supported ψ ∨
      ∃ θ₁ θ₂ : ℝ, θ₁ < ψ ∧ ψ < θ₂ ∧ θ₂ - θ₁ ≤ Real.pi / 2 ∧ Supported θ₁ ∧ Supported θ₂
  have hsmall_per : ∀ ψ : ℝ, InSmallGap (ψ + 2 * Real.pi) ↔ InSmallGap ψ := by
    intro ψ
    constructor
    · rintro (hs | ⟨θ₁, θ₂, h1, h2, hlen, hs1, hs2⟩)
      · exact Or.inl ((hper ψ).mp hs)
      · refine Or.inr ⟨θ₁ - 2 * Real.pi, θ₂ - 2 * Real.pi, by linarith, by linarith,
          by linarith, (hper _).mp (by simpa using hs1), (hper _).mp (by simpa using hs2)⟩
    · rintro (hs | ⟨θ₁, θ₂, h1, h2, hlen, hs1, hs2⟩)
      · exact Or.inl ((hper ψ).mpr hs)
      · refine Or.inr ⟨θ₁ + 2 * Real.pi, θ₂ + 2 * Real.pi, by linarith, by linarith,
          by linarith, (hper _).mpr hs1, (hper _).mpr hs2⟩
  have hmem_cover : ∀ ψ ∈ Icc θ₀ (θ₀ + 2 * Real.pi),
      InSmallGap ψ ∨
        ∃ (c : Fin 3) (k : Fin m) (hk : lbl k = c), (c = 1 ∨ c = 2) ∧
          Real.pi / 2 < t (runR c k hk).succ - t (runL c k hk).castSucc ∧
          ψ ∈ Ioo (t (runL c k hk).castSucc) (t (runR c k hk).succ) := by
    intro ψ hψ
    rcases eq_or_lt_of_le hψ.2 with rfl | hψ_lt
    · left; left; rw [← htm]; exact hsup_end
    · have hne : (Finset.univ.filter fun k : Fin m ↦ t k.castSucc ≤ ψ).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [ht0] using hψ.1⟩⟩
      let k := (Finset.univ.filter fun k : Fin m ↦ t k.castSucc ≤ ψ).max' hne
      have hk_le : t k.castSucc ≤ ψ :=
        (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
      have hk_lt : ψ < t k.succ := by
        by_contra hge
        push Not at hge
        by_cases hkn : k.1 + 1 < m
        · let kn : Fin m := ⟨k.1 + 1, hkn⟩
          have hkn_mem : kn ∈ Finset.univ.filter (fun j : Fin m ↦ t j.castSucc ≤ ψ) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ kn, ?_⟩
            have : kn.castSucc = k.succ := Fin.ext rfl
            rw [this]
            exact hge
          have hmax : kn ≤ k := Finset.le_max' _ kn hkn_mem
          have : k.1 + 1 ≤ k.1 := hmax
          omega
        · have hkeq : k.succ = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by
            change k.1 + 1 = m; have := k.2; omega)
          rw [hkeq, htm] at hge
          linarith
      by_cases h0 : lbl k = 0
      · left; left
        exact hzero k h0 ψ ⟨hk_le, hk_lt.le⟩
      · have hc12 : lbl k = 1 ∨ lbl k = 2 := by
          generalize hlbl : lbl k = x
          fin_cases x
          · exact False.elim (h0 hlbl)
          · exact Or.inl rfl
          · exact Or.inr rfl
        let c := lbl k
        have hL_le : t (runL c k rfl).castSucc ≤ ψ :=
          le_trans (ht_mono (Fin.castSucc_le_castSucc_iff.mpr (hrun_le rfl).1)) hk_le
        have hR_gt : ψ < t (runR c k rfl).succ :=
          lt_of_lt_of_le hk_lt (ht_mono (Fin.succ_le_succ_iff.mpr (hrun_le rfl).2))
        rcases eq_or_lt_of_le hL_le with hL_eq | hL_lt
        · left; left; rw [← hL_eq]; exact hrun_supL rfl
        · by_cases hlen : t (runR c k rfl).succ - t (runL c k rfl).castSucc ≤ Real.pi / 2
          · left; right
            exact ⟨t (runL c k rfl).castSucc, t (runR c k rfl).succ, hL_lt, hR_gt, hlen,
              hrun_supL rfl, hrun_supR rfl⟩
          · right
            exact ⟨c, k, rfl, hc12, lt_of_not_ge hlen, hL_lt, hR_gt⟩
  let ant : ℝ → ℝ := fun φ ↦
    if φ + Real.pi ≤ θ₀ + 2 * Real.pi then φ + Real.pi else φ - Real.pi
  have hant_mem : ∀ {φ : ℝ}, φ ∈ Icc θ₀ (θ₀ + 2 * Real.pi) →
      ant φ ∈ Icc θ₀ (θ₀ + 2 * Real.pi) := by
    intro φ hφ
    dsimp only [ant]
    split_ifs with h
    · exact ⟨by linarith [hφ.1, Real.pi_pos], h⟩
    · exact ⟨by linarith [Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩
  have hant_iff : ∀ φ : ℝ, InSmallGap (ant φ) ↔ InSmallGap (φ + Real.pi) := by
    intro φ
    dsimp only [ant]
    split_ifs with h
    · exact Iff.rfl
    · have heq : (φ - Real.pi) + 2 * Real.pi = φ + Real.pi := by ring
      simpa [heq] using (hsmall_per (φ - Real.pi)).symm
  by_cases hbig1 : ∃ (k : Fin m) (hk : lbl k = 1),
      Real.pi / 2 < t (runR 1 k hk).succ - t (runL 1 k hk).castSucc
  · rcases hbig1 with ⟨k₁, hk₁, hlen₁_gt⟩
    let a₁ := t (runL 1 k₁ hk₁).castSucc
    let b₁ := t (runR 1 k₁ hk₁).succ
    have hlen₁_le : b₁ - a₁ ≤ Real.pi := (hrun_len_le hk₁).trans hsum1
    have ha₁_mem : a₁ ∈ Icc θ₀ (θ₀ + 2 * Real.pi) :=
      ⟨by rw [← ht0]; exact ht_mono (Fin.zero_le _),
        by rw [← htm]; exact ht_mono (Nat.le_of_lt (runL 1 k₁ hk₁).2)⟩
    have hb₁_mem : b₁ ∈ Icc θ₀ (θ₀ + 2 * Real.pi) :=
      ⟨by rw [← ht0]; exact ht_mono (Fin.zero_le _),
        by rw [← htm]; exact ht_mono (Nat.le_of_lt_succ (runR 1 k₁ hk₁).succ.2)⟩
    by_cases hbig2 : ∃ (k : Fin m) (hk : lbl k = 2),
        Real.pi / 2 < t (runR 2 k hk).succ - t (runL 2 k hk).castSucc
    · rcases hbig2 with ⟨k₂, hk₂, hlen₂_gt⟩
      let a₂ := t (runL 2 k₂ hk₂).castSucc
      let b₂ := t (runR 2 k₂ hk₂).succ
      have hlen₂_le : b₂ - a₂ ≤ Real.pi := (hrun_len_le hk₂).trans hsum2
      have ha₂_mem : a₂ ∈ Icc θ₀ (θ₀ + 2 * Real.pi) :=
        ⟨by rw [← ht0]; exact ht_mono (Fin.zero_le _),
          by rw [← htm]; exact ht_mono (Nat.le_of_lt (runL 2 k₂ hk₂).2)⟩
      have hb₂_mem : b₂ ∈ Icc θ₀ (θ₀ + 2 * Real.pi) :=
        ⟨by rw [← ht0]; exact ht_mono (Fin.zero_le _),
          by rw [← htm]; exact ht_mono (Nat.le_of_lt_succ (runR 2 k₂ hk₂).succ.2)⟩
      have hdisj : b₁ ≤ a₂ ∨ b₂ ≤ a₁ := by
        by_contra hnot
        push Not at hnot
        have h1 : (runL 2 k₂ hk₂).1 < (runR 1 k₁ hk₁).1 + 1 := by
          by_contra hge
          have hle : (runR 1 k₁ hk₁).succ ≤ (runL 2 k₂ hk₂).castSucc := Nat.le_of_not_lt hge
          linarith [ht_mono hle]
        have h2 : (runL 1 k₁ hk₁).1 < (runR 2 k₂ hk₂).1 + 1 := by
          by_contra hge
          have hle : (runR 2 k₂ hk₂).succ ≤ (runL 1 k₁ hk₁).castSucc := Nat.le_of_not_lt hge
          linarith [ht_mono hle]
        let r : Fin m := max (runL 1 k₁ hk₁) (runL 2 k₂ hk₂)
        have hlbl1 : lbl r = 1 :=
          hrun_lbl hk₁ r (le_max_left _ _) (max_le (le_trans (hrun_le hk₁).1 (hrun_le hk₁).2)
            (Nat.le_of_lt_succ h1))
        have hlbl2 : lbl r = 2 :=
          hrun_lbl hk₂ r (le_max_right _ _) (max_le (Nat.le_of_lt_succ h2)
            (le_trans (hrun_le hk₂).1 (hrun_le hk₂).2))
        rw [hlbl1] at hlbl2
        exact absurd hlbl2 (by decide)
      have hfinish : ∀ φ, φ ∈ Icc θ₀ (θ₀ + 2 * Real.pi) → Supported φ →
          ant φ ∉ Ioo a₁ b₁ → ant φ ∉ Ioo a₂ b₂ →
          ∃ φ' : ℝ, Supported φ' ∧ InSmallGap (φ' + Real.pi) := by
        intro φ hφ hsup hno1 hno2
        refine ⟨φ, hsup, (hant_iff φ).mp ?_⟩
        rcases hmem_cover (ant φ) (hant_mem hφ) with hsm | ⟨c, k, hk, hc12, hbig, hin⟩
        · exact hsm
        · rcases hc12 with rfl | rfl
          · obtain ⟨hL, hR⟩ := hrun_unique_big hsum1 hk hk₁ hbig hlen₁_gt
            rw [hL, hR] at hin
            exact False.elim (hno1 hin)
          · obtain ⟨hL, hR⟩ := hrun_unique_big hsum2 hk hk₂ hbig hlen₂_gt
            rw [hL, hR] at hin
            exact False.elim (hno2 hin)
      rcases le_total (b₂ - a₂) (b₁ - a₁) with hge | hle
      · obtain ⟨φ, hφ_end, hno1, hno2⟩ := exists_endpoint_antipode_outside_two_intervals
          ha₁_mem.1 (by linarith [Real.pi_pos]) hb₁_mem.2
          (by linarith [Real.pi_pos]) hb₂_mem.2 hdisj hlen₁_le hge
        rcases hφ_end with rfl | rfl
        · exact hfinish a₁ ha₁_mem (hrun_supL hk₁) hno1 hno2
        · exact hfinish b₁ hb₁_mem (hrun_supR hk₁) hno1 hno2
      · obtain ⟨φ, hφ_end, hno2, hno1⟩ := exists_endpoint_antipode_outside_two_intervals
          ha₂_mem.1 (by linarith [Real.pi_pos]) hb₂_mem.2
          (by linarith [Real.pi_pos]) hb₁_mem.2 hdisj.symm hlen₂_le hle
        rcases hφ_end with rfl | rfl
        · exact hfinish a₂ ha₂_mem (hrun_supL hk₂) hno1 hno2
        · exact hfinish b₂ hb₂_mem (hrun_supR hk₂) hno1 hno2
    · refine ⟨a₁, hrun_supL hk₁, (hant_iff a₁).mp ?_⟩
      rcases hmem_cover (ant a₁) (hant_mem ha₁_mem) with hsm | ⟨c, k, hk, hc12, hbig, hin⟩
      · exact hsm
      · rcases hc12 with rfl | rfl
        · obtain ⟨hL, hR⟩ := hrun_unique_big hsum1 hk hk₁ hbig hlen₁_gt
          rw [hL, hR] at hin
          dsimp only [ant] at hin
          split_ifs at hin with h
          · linarith [hin.2, hlen₁_le]
          · linarith [hin.1, Real.pi_pos]
        · exact False.elim (hbig2 ⟨k, hk, hbig⟩)
  · by_cases hbig2 : ∃ (k : Fin m) (hk : lbl k = 2),
        Real.pi / 2 < t (runR 2 k hk).succ - t (runL 2 k hk).castSucc
    · rcases hbig2 with ⟨k₂, hk₂, hlen₂_gt⟩
      let a₂ := t (runL 2 k₂ hk₂).castSucc
      let b₂ := t (runR 2 k₂ hk₂).succ
      have hlen₂_le : b₂ - a₂ ≤ Real.pi := (hrun_len_le hk₂).trans hsum2
      have ha₂_mem : a₂ ∈ Icc θ₀ (θ₀ + 2 * Real.pi) :=
        ⟨by rw [← ht0]; exact ht_mono (Fin.zero_le _),
          by rw [← htm]; exact ht_mono (Nat.le_of_lt (runL 2 k₂ hk₂).2)⟩
      refine ⟨a₂, hrun_supL hk₂, (hant_iff a₂).mp ?_⟩
      rcases hmem_cover (ant a₂) (hant_mem ha₂_mem) with hsm | ⟨c, k, hk, hc12, hbig, hin⟩
      · exact hsm
      · rcases hc12 with rfl | rfl
        · exact False.elim (hbig1 ⟨k, hk, hbig⟩)
        · obtain ⟨hL, hR⟩ := hrun_unique_big hsum2 hk hk₂ hbig hlen₂_gt
          rw [hL, hR] at hin
          dsimp only [ant] at hin
          split_ifs at hin with h
          · linarith [hin.2, hlen₂_le]
          · linarith [hin.1, Real.pi_pos]
    · refine ⟨θ₀, hstart, (hant_iff θ₀).mp ?_⟩
      rcases hmem_cover (ant θ₀) (hant_mem ⟨le_rfl, by linarith [Real.pi_pos]⟩) with
        hsm | ⟨c, k, hk, hc12, hbig, _⟩
      · exact hsm
      · rcases hc12 with rfl | rfl
        · exact False.elim (hbig1 ⟨k, hk, hbig⟩)
        · exact False.elim (hbig2 ⟨k, hk, hbig⟩)

end PolyhedralSurface

end PaperLib
