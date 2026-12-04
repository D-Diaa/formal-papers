module

public import PaperLib.Topology.MetricSpace.GromovBoundary.QuasiGeodesicRay

/-!
# Slim Ideal Triangles and Boundary Neighborhood Ray Closeness

This module establishes slimness of ideal geodesic and quasi-geodesic triangles and boundary
neighborhood closeness for initial segments of $(1, 20\delta)$-quasi-geodesic rays in arbitrary
(possibly non-proper) Gromov $\delta$-hyperbolic geodesic pseudometric spaces:

- `Metric.IsRipsHyperbolic.isSlim_idealGeodesicTriangle_oneIdeal`,
  `Metric.IsRipsHyperbolic.isSlim_idealGeodesicTriangle_twoIdeal`,
  `Metric.IsRipsHyperbolic.isSlim_idealGeodesicTriangle_threeIdeal`: $5\delta$-slimness of
  ideal geodesic triangles with $1$, $2$, or $3$ ideal vertices.
- `Metric.IsGromovHyperbolicWith.isSlim_idealQuasiGeodesicTriangle_oneIdeal`,
  `Metric.IsGromovHyperbolicWith.isSlim_idealQuasiGeodesicTriangle_twoIdeal`,
  `Metric.IsGromovHyperbolicWith.isSlim_idealQuasiGeodesicTriangle_threeIdeal`: uniform slimness
  of generalized $(\lambda, c)$-quasi-geodesic ideal triangles.
- `Metric.IsGromovHyperbolicWith.exists_nhds_ray_initial_close`: neighborhood closeness of
  initial segments of $(1, 20\delta)$-quasi-geodesic rays.
-/

@[expose] public section

open Filter Set TauCeti Topology
open TauCeti.IsGeodesicSpace (exists_isGeodesicSegment)
open scoped ENNReal

namespace Metric

/-! ### Private Gromov-product and thin-triangle helpers -/

section Helpers

private lemma abs_gromovProduct_sub_basepoint_le {X : Type*} [PseudoMetricSpace X]
    (o₁ o₂ x y : X) : |gromovProduct o₁ x y - gromovProduct o₂ x y| ≤ dist o₁ o₂ := by
  rw [gromovProduct_eq, gromovProduct_eq, abs_le]
  have h1 := dist_triangle o₁ o₂ x; have h2 := dist_triangle o₁ o₂ y
  have h3 := dist_triangle o₂ o₁ x; have h4 := dist_triangle o₂ o₁ y
  rw [dist_comm o₂ o₁] at h3 h4; exact ⟨by linarith, by linarith⟩

private lemma gromovProduct_le_dist_mem_geodesic {X : Type*} [PseudoMetricSpace X]
    {x y : X} {σ : ℝ → X} (hσ : IsGeodesicSegment σ x y) (w : X)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : gromovProduct w x y ≤ dist w (σ t) := by
  have h1 := dist_triangle w (σ t) x; have h2 := dist_triangle w (σ t) y
  rw [dist_comm (σ t) x, hσ.dist_source_apply ht] at h1
  rw [hσ.dist_apply_target ht] at h2; rw [gromovProduct_eq]; linarith

private lemma dist_geodesic_mem_le_of_gromovProduct {X : Type*} [PseudoMetricSpace X]
    {x y : X} {σ : ℝ → X} (hσ : IsGeodesicSegment σ x y) (w : X)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : X} {r : ℝ}
    (hdp : dist p (σ t) ≤ r) (hgp : dist w p + r < gromovProduct w x y) : False :=
  absurd (gromovProduct_le_dist_mem_geodesic hσ w ht) (by linarith [dist_triangle w p (σ t)])

private lemma gromovSeqEquiv_change_basepoint {X : Type*} [PseudoMetricSpace X]
    {o₁ o₂ : X} {u v : ℕ → X} (huv : GromovSeqEquiv o₁ u v) :
    GromovSeqEquiv o₂ u v := fun M ↦
  let ⟨N, hN⟩ := huv (M + dist o₁ o₂)
  ⟨N, fun m hm n hn ↦ by
    have h := (abs_sub_le_iff.mp (abs_gromovProduct_sub_basepoint_le o₁ o₂ (u m) (v n))).1
    linarith [hN m hm n hn]⟩

private lemma isRipsHyperbolic_four_mul_of_isGromovHyperbolicWith {X : Type*} [PseudoMetricSpace X]
    {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X) : IsRipsHyperbolic X (4 * δ) :=
  ((isDeltaHyperbolic_iff.mpr (isGromovHyperbolicWith_iff.mp hδ)).isThinHyperbolic).isRipsHyperbolic

private lemma geodesic_mem_of_isRipsHyperbolic_avoid {X : Type*} [PseudoMetricSpace X]
    {δ : ℝ} (hrips : IsRipsHyperbolic X δ) {a b c : X} {σab σbc σac : ℝ → X}
    (hab : IsGeodesicSegment σab a b) (hbc : IsGeodesicSegment σbc b c)
    (hac : IsGeodesicSegment σac a c) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {w : X} (hgp : dist w (σab t) + δ < gromovProduct w b c) :
    ∃ r ∈ Icc (0 : ℝ) 1, dist (σab t) (σac r) ≤ δ := by
  obtain ⟨q, ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩, hq⟩ :=
    (hrips.2 a b c σab σbc σac hab hbc hac).2.1 t ht
  · exact ⟨r, hr, hq⟩
  · exact False.elim (dist_geodesic_mem_le_of_gromovProduct hbc w hr hq hgp)

end Helpers

/-! ### Slim ideal geodesic and quasi-geodesic triangles -/

section SlimIdealTriangles

private def NearGeodesicSeg {X : Type*} [PseudoMetricSpace X] (H : ℝ) (γ : ℝ → X)
    (a b : ℝ) (x y : X) : Prop :=
  ∃ σ : ℝ → X, IsGeodesicSegment σ x y ∧
    (∀ t ∈ Icc a b, ∃ u ∈ Icc (0 : ℝ) 1, dist (γ t) (σ u) ≤ H) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc a b, dist (σ u) (γ t) ≤ H)

private lemma nearGeodesicSeg_of_geodesicSegment {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {x y : X} (hγ : IsGeodesicSegment γ x y) : NearGeodesicSeg 0 γ 0 1 x y :=
  ⟨γ, hγ, fun t ht ↦ ⟨t, ht, by simp⟩, fun u hu ↦ ⟨u, hu, by simp⟩⟩

private lemma nearGeodesicSeg_of_geodesicRay {X : Type*} [PseudoMetricSpace X]
    {r : ℝ → X} (hr : IsGeodesicRay r) (T : ℕ) :
    NearGeodesicSeg 0 r 0 (T : ℝ) (r 0) (r (T : ℝ)) := by
  have hT : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  refine ⟨fun s ↦ r (0 + s * ((T : ℝ) - 0)), hr.isGeodesicSegment le_rfl hT, fun t ht ↦ ?_,
    fun u hu ↦ ⟨0 + u * ((T : ℝ) - 0), ⟨by nlinarith [hu.1, hT], by nlinarith [hu.2]⟩, by simp⟩⟩
  rcases hT.eq_or_lt with h0 | hpos
  · exact ⟨0, left_mem_Icc.mpr zero_le_one, by simp [show t = 0 by linarith [ht.1, ht.2]]⟩
  · exact ⟨t / (T : ℝ), ⟨div_nonneg ht.1 hpos.le, (div_le_one hpos).mpr ht.2⟩,
      by simp [div_mul_cancel₀ _ hpos.ne']⟩

private lemma nearGeodesicSeg_of_geodesicLine {X : Type*} [PseudoMetricSpace X]
    {ℓ : ℝ → X} (hℓ : IsGeodesicLine ℓ) (N : ℕ) :
    NearGeodesicSeg 0 ℓ (-(N : ℝ)) (N : ℝ) (ℓ (-(N : ℝ))) (ℓ (N : ℝ)) := by
  have hN : -(N : ℝ) ≤ (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hden : 0 ≤ (N : ℝ) - (-(N : ℝ)) := sub_nonneg.mpr hN
  refine ⟨fun s ↦ ℓ (-(N : ℝ) + s * ((N : ℝ) - (-(N : ℝ)))), hℓ.isGeodesicSegment hN,
    fun t ht ↦ ?_, fun u hu ↦ ⟨-(N : ℝ) + u * ((N : ℝ) - (-(N : ℝ))),
      ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, by simp⟩⟩
  rcases hden.eq_or_lt with h0 | hpos
  · exact ⟨0, left_mem_Icc.mpr zero_le_one,
      by simp [show t = -(N : ℝ) by linarith [ht.1, ht.2]]⟩
  · refine ⟨(t - (-(N : ℝ))) / ((N : ℝ) - (-(N : ℝ))), ⟨div_nonneg (sub_nonneg.mpr ht.1)
      hpos.le, (div_le_one hpos).mpr (by linarith [ht.2])⟩, ?_⟩
    dsimp only; rw [div_mul_cancel₀ _ hpos.ne']; ring_nf; simp

private lemma nearGeodesicSeg_of_qg {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {lam c H : ℝ}
    (hmorse : ∀ (a b : ℝ) (q σ : ℝ → X), IsQuasiGeodesic lam c q a b →
      IsGeodesicSegment σ (q a) (q b) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc a b, dist (σ t) (q s) ≤ H) ∧
      (∀ s ∈ Icc a b, ∃ t ∈ Icc (0 : ℝ) 1, dist (q s) (σ t) ≤ H))
    {γ : ℝ → X} {a b : ℝ} (hq : IsQuasiGeodesic lam c γ a b) :
    NearGeodesicSeg H γ a b (γ a) (γ b) := by
  obtain ⟨σ, hσ⟩ := exists_isGeodesicSegment (γ a) (γ b)
  obtain ⟨h1, h2⟩ := hmorse a b γ σ hq hσ; exact ⟨σ, hσ, h2, h1⟩

private lemma NearGeodesicSeg.rev {X : Type*} [PseudoMetricSpace X] {H : ℝ} {ℓ : ℝ → X} {N : ℕ}
    (h : NearGeodesicSeg H ℓ (-(N : ℝ)) (N : ℝ) (ℓ (-(N : ℝ))) (ℓ (N : ℝ))) :
    NearGeodesicSeg H (fun t ↦ ℓ (-t)) (-(N : ℝ)) (N : ℝ) (ℓ (-(-(N : ℝ)))) (ℓ (-(N : ℝ))) :=
  let ⟨σ, hσ, h1, h2⟩ := h
  ⟨fun u ↦ σ (1 - u), by simpa only [neg_neg] using hσ.reverse,
    fun t ht ↦ let ⟨u, hu, hd⟩ := h1 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      ⟨1 - u, ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩, by simpa only [sub_sub_cancel] using hd⟩,
    fun u hu ↦ let ⟨t, ht, hd⟩ := h2 (1 - u) ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
      ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa only [neg_neg] using hd⟩⟩

private lemma oneIdeal_core_segment_side {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {δ₀ H : ℝ} (hrips : IsRipsHyperbolic X δ₀)
    {x y : X} {γ r₁ r₂ : ℝ → X} {a b : ℝ} (hγ : NearGeodesicSeg H γ a b x y)
    (hr₁ : ∀ N : ℕ, NearGeodesicSeg H r₁ 0 (N : ℝ) x (r₁ (N : ℝ)))
    (hr₂ : ∀ N : ℕ, NearGeodesicSeg H r₂ 0 (N : ℝ) y (r₂ (N : ℝ)))
    (heq : GromovSeqEquiv x (fun n : ℕ ↦ r₁ (n : ℝ)) (fun n : ℕ ↦ r₂ (n : ℝ))) :
    ∀ t ∈ Icc a b,
      ∃ q ∈ r₁ '' Ici 0 ∪ r₂ '' Ici 0, dist (γ t) q ≤ 2 * H + 2 * δ₀ := by
  intro t ht; obtain ⟨N, hN⟩ := heq (dist x y + 2 * δ₀ + 1)
  have hgp_N := hN N le_rfl N le_rfl
  obtain ⟨σ₀, hσ₀, hγ_to_σ₀, _⟩ := hγ; obtain ⟨σ₁, hσ₁, _, hσ₁_to_r₁⟩ := hr₁ N
  obtain ⟨σ₂, hσ₂, _, hσ₂_to_r₂⟩ := hr₂ N
  obtain ⟨σ₁₂, hσ₁₂⟩ := exists_isGeodesicSegment x (r₂ (N : ℝ))
  obtain ⟨τ, hτ⟩ := exists_isGeodesicSegment (r₁ (N : ℝ)) (r₂ (N : ℝ))
  obtain ⟨u₀, hu₀, hdu₀⟩ := hγ_to_σ₀ t ht
  obtain ⟨q, ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩, hq⟩ :=
    (hrips.2 x y (r₂ (N : ℝ)) σ₀ σ₂ σ₁₂ hσ₀ hσ₂ hσ₁₂).2.1 u₀ hu₀
  · have htri : dist x (σ₁₂ s) + δ₀ < gromovProduct x (r₁ (N : ℝ)) (r₂ (N : ℝ)) := by
      have hdx : dist x (σ₀ u₀) ≤ dist x y := by
        rw [hσ₀.dist_source_apply hu₀]; exact mul_le_of_le_one_left dist_nonneg hu₀.2
      linarith [dist_triangle x (σ₀ u₀) (σ₁₂ s)]
    obtain ⟨r, hr, hdr⟩ := geodesic_mem_of_isRipsHyperbolic_avoid
      hrips hσ₁₂ hτ.reverse hσ₁ hs (by rw [gromovProduct_comm]; exact htri)
    obtain ⟨w, hw, hdw⟩ := hσ₁_to_r₁ r hr
    refine ⟨r₁ w, Or.inl ⟨w, hw.1, rfl⟩, ?_⟩
    linarith [dist_triangle4 (γ t) (σ₀ u₀) (σ₁₂ s) (σ₁ r), dist_triangle (γ t) (σ₁ r) (r₁ w)]
  · obtain ⟨w, hw, hdw⟩ := hσ₂_to_r₂ s hs
    refine ⟨r₂ w, Or.inr ⟨w, hw.1, rfl⟩, ?_⟩
    linarith [dist_triangle4 (γ t) (σ₀ u₀) (σ₂ s) (r₂ w), hrips.nonneg]

private lemma oneIdeal_core_ray_side {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {δ₀ H : ℝ} (hrips : IsRipsHyperbolic X δ₀)
    {x y : X} {γ r₁ r₂ : ℝ → X} {a b : ℝ} (hγ : NearGeodesicSeg H γ a b x y)
    (hr₁ : ∀ N : ℕ, NearGeodesicSeg H r₁ 0 (N : ℝ) x (r₁ (N : ℝ)))
    (hr₂ : ∀ N : ℕ, NearGeodesicSeg H r₂ 0 (N : ℝ) y (r₂ (N : ℝ)))
    (heq : GromovSeqEquiv x (fun n : ℕ ↦ r₁ (n : ℝ)) (fun n : ℕ ↦ r₂ (n : ℝ))) :
    ∀ t ≥ 0, ∃ q ∈ γ '' Icc a b ∪ r₂ '' Ici 0, dist (r₁ t) q ≤ 2 * H + 2 * δ₀ := by
  intro t ht; obtain ⟨N₁, hN₁⟩ := heq (dist x (r₁ t) + H + δ₀ + 1)
  let N : ℕ := max N₁ ⌈t⌉₊
  have htN : t ≤ (N : ℝ) := (Nat.le_ceil t).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hgp_N := hN₁ N (le_max_left _ _) N (le_max_left _ _)
  obtain ⟨σ₀, hσ₀, _, hσ₀_to_γ⟩ := hγ; obtain ⟨σ₁, hσ₁, hr₁_to_σ₁, _⟩ := hr₁ N
  obtain ⟨σ₂, hσ₂, _, hσ₂_to_r₂⟩ := hr₂ N
  obtain ⟨σ₁₂, hσ₁₂⟩ := exists_isGeodesicSegment x (r₂ (N : ℝ))
  obtain ⟨τ, hτ⟩ := exists_isGeodesicSegment (r₁ (N : ℝ)) (r₂ (N : ℝ))
  obtain ⟨u₁, hu₁, hdu₁⟩ := hr₁_to_σ₁ t ⟨ht, htN⟩
  have htri : dist x (σ₁ u₁) + δ₀ < gromovProduct x (r₁ (N : ℝ)) (r₂ (N : ℝ)) := by
    linarith [dist_triangle x (r₁ t) (σ₁ u₁)]
  obtain ⟨r, hr, hdr⟩ := geodesic_mem_of_isRipsHyperbolic_avoid hrips hσ₁ hτ hσ₁₂ hu₁ htri
  obtain ⟨q, ⟨s₀, hs₀, rfl⟩ | ⟨s₂, hs₂, rfl⟩, hdq⟩ :=
    (hrips.2 x y (r₂ (N : ℝ)) σ₀ σ₂ σ₁₂ hσ₀ hσ₂ hσ₁₂).2.2.2 r hr
  · obtain ⟨w, hw, hdw⟩ := hσ₀_to_γ s₀ hs₀
    refine ⟨γ w, Or.inl ⟨w, hw, rfl⟩, ?_⟩
    linarith [dist_triangle4 (r₁ t) (σ₁ u₁) (σ₁₂ r) (σ₀ s₀), dist_triangle (r₁ t) (σ₀ s₀) (γ w)]
  · obtain ⟨w, hw, hdw⟩ := hσ₂_to_r₂ s₂ hs₂
    refine ⟨r₂ w, Or.inr ⟨w, hw.1, rfl⟩, ?_⟩
    linarith [dist_triangle4 (r₁ t) (σ₁ u₁) (σ₁₂ r) (σ₂ s₂), dist_triangle (r₁ t) (σ₂ s₂) (r₂ w)]

private lemma twoIdeal_core_ray_side {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {δ₀ H : ℝ} (hrips : IsRipsHyperbolic X δ₀)
    {x : X} {r₁ r₂ ℓ : ℝ → X}
    (hr₁ : ∀ N : ℕ, NearGeodesicSeg H r₁ 0 (N : ℝ) x (r₁ (N : ℝ)))
    (hr₂ : ∀ N : ℕ, NearGeodesicSeg H r₂ 0 (N : ℝ) x (r₂ (N : ℝ)))
    (hℓ : ∀ N : ℕ, NearGeodesicSeg H ℓ (-(N : ℝ)) (N : ℝ) (ℓ (-(N : ℝ))) (ℓ (N : ℝ)))
    (heq1 : GromovSeqEquiv x (fun n : ℕ ↦ r₁ (n : ℝ)) (fun n : ℕ ↦ ℓ (0 - (n : ℝ))))
    (heq2 : GromovSeqEquiv x (fun n : ℕ ↦ r₂ (n : ℝ)) (fun n : ℕ ↦ ℓ (0 + (n : ℝ)))) :
    ∀ t ≥ 0, ∃ z ∈ r₂ '' Ici 0 ∪ range ℓ, dist (r₁ t) z ≤ 2 * H + 3 * δ₀ := by
  intro t ht
  obtain ⟨N₁, hN₁⟩ := heq1 (dist x (r₁ t) + H + δ₀ + 1)
  obtain ⟨N₂, hN₂⟩ := heq2 (dist x (r₁ t) + H + 3 * δ₀ + 1)
  let N : ℕ := max (max N₁ N₂) ⌈t⌉₊
  have htN : t ≤ (N : ℝ) := (Nat.le_ceil t).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hgp1 :
      dist x (r₁ t) + H + δ₀ + 1 ≤ gromovProduct x (r₁ (N : ℝ)) (ℓ (-(N : ℝ))) := by
    simpa only [zero_sub] using hN₁ N ((le_max_left _ _).trans (le_max_left _ _))
      N ((le_max_left _ _).trans (le_max_left _ _))
  have hgp2 :
      dist x (r₁ t) + H + 3 * δ₀ + 1 ≤ gromovProduct x (r₂ (N : ℝ)) (ℓ (N : ℝ)) := by
    simpa only [zero_add] using hN₂ N ((le_max_right _ _).trans (le_max_left _ _))
      N ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨σ₁, hσ₁, hr₁_to_σ₁, _⟩ := hr₁ N; obtain ⟨σ₂, hσ₂, _, hσ₂_to_r₂⟩ := hr₂ N
  obtain ⟨σ₀, hσ₀, _, hσ₀_to_ℓ⟩ := hℓ N
  obtain ⟨d₁, hd₁⟩ := exists_isGeodesicSegment x (ℓ (-(N : ℝ)))
  obtain ⟨d₂, hd₂⟩ := exists_isGeodesicSegment x (ℓ (N : ℝ))
  obtain ⟨τ₁, hτ₁⟩ := exists_isGeodesicSegment (r₁ (N : ℝ)) (ℓ (-(N : ℝ)))
  obtain ⟨τ₂, hτ₂⟩ := exists_isGeodesicSegment (r₂ (N : ℝ)) (ℓ (N : ℝ))
  obtain ⟨u₁, hu₁, hdu₁⟩ := hr₁_to_σ₁ t ⟨ht, htN⟩
  have htri1 : dist x (σ₁ u₁) + δ₀ < gromovProduct x (r₁ (N : ℝ)) (ℓ (-(N : ℝ))) := by
    linarith [dist_triangle x (r₁ t) (σ₁ u₁)]
  obtain ⟨r_d1, hr_d1, hdr_d1⟩ :=
    geodesic_mem_of_isRipsHyperbolic_avoid hrips hσ₁ hτ₁ hd₁ hu₁ htri1
  obtain ⟨q, ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩, hdq⟩ :=
    (hrips.2 x (ℓ (-(N : ℝ))) (ℓ (N : ℝ)) d₁ σ₀ d₂ hd₁ hσ₀ hd₂).2.1 r_d1 hr_d1
  · have htri2 : dist x (d₂ s) + δ₀ < gromovProduct x (r₂ (N : ℝ)) (ℓ (N : ℝ)) := by
      linarith [dist_triangle x (r₁ t) (σ₁ u₁), dist_triangle (σ₁ u₁) (d₁ r_d1) (d₂ s),
        dist_triangle x (σ₁ u₁) (d₂ s)]
    obtain ⟨r₂', hr₂', hdr₂'⟩ := geodesic_mem_of_isRipsHyperbolic_avoid
      hrips hd₂ hτ₂.reverse hσ₂ hs (by rw [gromovProduct_comm]; exact htri2)
    obtain ⟨w, hw, hdw⟩ := hσ₂_to_r₂ r₂' hr₂'
    refine ⟨r₂ w, Or.inl ⟨w, hw.1, rfl⟩, ?_⟩
    linarith [dist_triangle4 (r₁ t) (σ₁ u₁) (d₁ r_d1) (d₂ s),
      dist_triangle4 (r₁ t) (d₂ s) (σ₂ r₂') (r₂ w)]
  · obtain ⟨w, _, hdw⟩ := hσ₀_to_ℓ s hs
    refine ⟨ℓ w, Or.inr ⟨w, rfl⟩, ?_⟩
    linarith [dist_triangle4 (r₁ t) (σ₁ u₁) (d₁ r_d1) (σ₀ s),
      dist_triangle (r₁ t) (σ₀ s) (ℓ w), hrips.nonneg]

private lemma twoIdeal_core_line_side {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {δ₀ H : ℝ} (hrips : IsRipsHyperbolic X δ₀)
    {x : X} {r₁ r₂ ℓ : ℝ → X}
    (hr₁ : ∀ N : ℕ, NearGeodesicSeg H r₁ 0 (N : ℝ) x (r₁ (N : ℝ)))
    (hr₂ : ∀ N : ℕ, NearGeodesicSeg H r₂ 0 (N : ℝ) x (r₂ (N : ℝ)))
    (hℓ : ∀ N : ℕ, NearGeodesicSeg H ℓ (-(N : ℝ)) (N : ℝ) (ℓ (-(N : ℝ))) (ℓ (N : ℝ)))
    {o : X}
    (hr₁_lim : GromovSeqEquiv o (fun n : ℕ ↦ r₁ (n : ℝ)) (fun n : ℕ ↦ ℓ (0 - (n : ℝ))))
    (hr₂_lim : GromovSeqEquiv o (fun n : ℕ ↦ r₂ (n : ℝ)) (fun n : ℕ ↦ ℓ (0 + (n : ℝ)))) :
    ∀ t : ℝ, ∃ z ∈ r₁ '' Ici 0 ∪ r₂ '' Ici 0, dist (ℓ t) z ≤ 2 * H + 3 * δ₀ := by
  intro t
  obtain ⟨N₁, hN₁⟩ := gromovSeqEquiv_change_basepoint (o₂ := ℓ t) hr₁_lim (H + 2 * δ₀ + 1)
  obtain ⟨N₂, hN₂⟩ := gromovSeqEquiv_change_basepoint (o₂ := ℓ t) hr₂_lim (H + 2 * δ₀ + 1)
  let N : ℕ := max (max N₁ N₂) ⌈|t|⌉₊
  have ht_mem : t ∈ Icc (-(N : ℝ)) (N : ℝ) :=
    abs_le.mp ((Nat.le_ceil |t|).trans (Nat.cast_le.mpr (le_max_right _ _)))
  have hgp1 :
      H + 2 * δ₀ + 1 ≤ gromovProduct (ℓ t) (r₁ (N : ℝ)) (ℓ (-(N : ℝ))) := by
    simpa only [zero_sub] using hN₁ N ((le_max_left _ _).trans (le_max_left _ _))
      N ((le_max_left _ _).trans (le_max_left _ _))
  have hgp2 :
      H + 2 * δ₀ + 1 ≤ gromovProduct (ℓ t) (r₂ (N : ℝ)) (ℓ (N : ℝ)) := by
    simpa only [zero_add] using hN₂ N ((le_max_right _ _).trans (le_max_left _ _))
      N ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨σ₁, hσ₁, _, hσ₁_to_r₁⟩ := hr₁ N; obtain ⟨σ₂, hσ₂, _, hσ₂_to_r₂⟩ := hr₂ N
  obtain ⟨σ₀, hσ₀, hℓ_to_σ₀, _⟩ := hℓ N
  obtain ⟨d₁, hd₁⟩ := exists_isGeodesicSegment x (ℓ (-(N : ℝ)))
  obtain ⟨d₂, hd₂⟩ := exists_isGeodesicSegment x (ℓ (N : ℝ))
  obtain ⟨τ₁, hτ₁⟩ := exists_isGeodesicSegment (r₁ (N : ℝ)) (ℓ (-(N : ℝ)))
  obtain ⟨τ₂, hτ₂⟩ := exists_isGeodesicSegment (r₂ (N : ℝ)) (ℓ (N : ℝ))
  obtain ⟨u₀, hu₀, hdu₀⟩ := hℓ_to_σ₀ t ht_mem
  obtain ⟨q, ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩, hdq⟩ :=
    (hrips.2 x (ℓ (-(N : ℝ))) (ℓ (N : ℝ)) d₁ σ₀ d₂ hd₁ hσ₀ hd₂).2.2.1 u₀ hu₀
  · have htri1 :
        dist (ℓ t) (d₁ s) + δ₀ < gromovProduct (ℓ t) (r₁ (N : ℝ)) (ℓ (-(N : ℝ))) := by
      linarith [dist_triangle (ℓ t) (σ₀ u₀) (d₁ s)]
    obtain ⟨r, hr, hdr⟩ := geodesic_mem_of_isRipsHyperbolic_avoid
      hrips hd₁ hτ₁.reverse hσ₁ hs (by rw [gromovProduct_comm]; exact htri1)
    obtain ⟨w, hw, hdw⟩ := hσ₁_to_r₁ r hr
    refine ⟨r₁ w, Or.inl ⟨w, hw.1, rfl⟩, ?_⟩
    linarith [dist_triangle4 (ℓ t) (σ₀ u₀) (d₁ s) (σ₁ r),
      dist_triangle (ℓ t) (σ₁ r) (r₁ w), hrips.nonneg]
  · have htri2 :
        dist (ℓ t) (d₂ s) + δ₀ < gromovProduct (ℓ t) (r₂ (N : ℝ)) (ℓ (N : ℝ)) := by
      linarith [dist_triangle (ℓ t) (σ₀ u₀) (d₂ s)]
    obtain ⟨r, hr, hdr⟩ := geodesic_mem_of_isRipsHyperbolic_avoid
      hrips hd₂ hτ₂.reverse hσ₂ hs (by rw [gromovProduct_comm]; exact htri2)
    obtain ⟨w, hw, hdw⟩ := hσ₂_to_r₂ r hr
    refine ⟨r₂ w, Or.inr ⟨w, hw.1, rfl⟩, ?_⟩
    linarith [dist_triangle4 (ℓ t) (σ₀ u₀) (d₂ s) (σ₂ r),
      dist_triangle (ℓ t) (σ₂ r) (r₂ w), hrips.nonneg]

private lemma threeIdeal_core_side {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {δ₀ H : ℝ} (hrips : IsRipsHyperbolic X δ₀)
    {o : X} {ℓ₀ ℓ₁ ℓ₂ : ℝ → X}
    (hℓ₀ : ∀ N : ℕ, NearGeodesicSeg H ℓ₀ (-(N : ℝ)) (N : ℝ) (ℓ₀ (-(N : ℝ))) (ℓ₀ (N : ℝ)))
    (hℓ₁ : ∀ N : ℕ, NearGeodesicSeg H ℓ₁ (-(N : ℝ)) (N : ℝ) (ℓ₁ (-(N : ℝ))) (ℓ₁ (N : ℝ)))
    (hℓ₂ : ∀ N : ℕ, NearGeodesicSeg H ℓ₂ (-(N : ℝ)) (N : ℝ) (ℓ₂ (-(N : ℝ))) (ℓ₂ (N : ℝ)))
    (heq02 : GromovSeqEquiv o (fun n : ℕ ↦ ℓ₀ (0 - (n : ℝ))) (fun n : ℕ ↦ ℓ₂ (0 - (n : ℝ))))
    (heq01 : GromovSeqEquiv o (fun n : ℕ ↦ ℓ₀ (0 + (n : ℝ))) (fun n : ℕ ↦ ℓ₁ (0 - (n : ℝ))))
    (heq12 : GromovSeqEquiv o (fun n : ℕ ↦ ℓ₁ (0 + (n : ℝ))) (fun n : ℕ ↦ ℓ₂ (0 + (n : ℝ)))) :
    ∀ t₀ : ℝ, ∃ z ∈ range ℓ₁ ∪ range ℓ₂, dist (ℓ₀ t₀) z ≤ 2 * H + 4 * δ₀ := by
  intro t₀; let z : X := ℓ₀ t₀
  obtain ⟨N02, hN02⟩ := gromovSeqEquiv_change_basepoint (o₂ := z) heq02 (H + 4 * δ₀ + 1)
  obtain ⟨N01, hN01⟩ := gromovSeqEquiv_change_basepoint (o₂ := z) heq01 (H + 4 * δ₀ + 1)
  obtain ⟨N12, hN12⟩ := gromovSeqEquiv_change_basepoint (o₂ := z) heq12 (H + 4 * δ₀ + 1)
  let N : ℕ := max (max N02 (max N01 N12)) ⌈|t₀|⌉₊
  have ht₀_mem : t₀ ∈ Icc (-(N : ℝ)) (N : ℝ) :=
    abs_le.mp ((Nat.le_ceil |t₀|).trans (Nat.cast_le.mpr (le_max_right _ _)))
  have hgp02 :
      H + 4 * δ₀ + 1 ≤ gromovProduct z (ℓ₀ (-(N : ℝ))) (ℓ₂ (-(N : ℝ))) := by
    simpa only [zero_sub] using hN02 N ((le_max_left _ _).trans (le_max_left _ _))
      N ((le_max_left _ _).trans (le_max_left _ _))
  have hgp01 : H + 4 * δ₀ + 1 ≤ gromovProduct z (ℓ₀ (N : ℝ)) (ℓ₁ (-(N : ℝ))) := by
    simpa only [zero_add, zero_sub] using
      hN01 N ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
        N ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hgp12 : H + 4 * δ₀ + 1 ≤ gromovProduct z (ℓ₁ (N : ℝ)) (ℓ₂ (N : ℝ)) := by
    simpa only [zero_add] using
      hN12 N ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
        N ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  obtain ⟨σ₀, hσ₀, hℓ₀_to_σ₀, _⟩ := hℓ₀ N; obtain ⟨σ₁, hσ₁, _, hσ₁_to_ℓ₁⟩ := hℓ₁ N
  obtain ⟨σ₂, hσ₂, _, hσ₂_to_ℓ₂⟩ := hℓ₂ N
  obtain ⟨τ₀₁, hτ₀₁⟩ := exists_isGeodesicSegment (ℓ₀ (N : ℝ)) (ℓ₁ (-(N : ℝ)))
  obtain ⟨τ₁₂, hτ₁₂⟩ := exists_isGeodesicSegment (ℓ₁ (N : ℝ)) (ℓ₂ (N : ℝ))
  obtain ⟨τ₀₂, hτ₀₂⟩ := exists_isGeodesicSegment (ℓ₀ (-(N : ℝ))) (ℓ₂ (-(N : ℝ)))
  obtain ⟨da₁, hda₁⟩ := exists_isGeodesicSegment (ℓ₀ (-(N : ℝ))) (ℓ₁ (-(N : ℝ)))
  obtain ⟨da₂, hda₂⟩ := exists_isGeodesicSegment (ℓ₀ (-(N : ℝ))) (ℓ₁ (N : ℝ))
  obtain ⟨dc₂, hdc₂⟩ := exists_isGeodesicSegment (ℓ₀ (-(N : ℝ))) (ℓ₂ (N : ℝ))
  obtain ⟨s₀, hs₀, hds₀⟩ := hℓ₀_to_σ₀ t₀ ht₀_mem
  have htri1 :
      dist z (σ₀ s₀) + δ₀ < gromovProduct z (ℓ₀ (N : ℝ)) (ℓ₁ (-(N : ℝ))) := by
    change dist (ℓ₀ t₀) (σ₀ s₀) + δ₀ < _; linarith [hrips.nonneg]
  obtain ⟨r₁, hr₁, hdr₁⟩ :=
    geodesic_mem_of_isRipsHyperbolic_avoid hrips hσ₀ hτ₀₁ hda₁ hs₀ htri1
  obtain ⟨q, ⟨r₂, hr₂, rfl⟩ | ⟨r₂, hr₂, rfl⟩, hdq⟩ := (hrips.2 (ℓ₀ (-(N : ℝ)))
    (ℓ₁ (-(N : ℝ))) (ℓ₁ (N : ℝ)) da₁ σ₁ da₂ hda₁ hσ₁ hda₂).2.1 r₁ hr₁
  · have hdz2 : dist z (da₂ r₂) ≤ H + 2 * δ₀ := by
      change dist (ℓ₀ t₀) (da₂ r₂) ≤ H + 2 * δ₀
      linarith [dist_triangle4 (ℓ₀ t₀) (σ₀ s₀) (da₁ r₁) (da₂ r₂)]
    have htri2 :
        dist z (da₂ r₂) + δ₀ < gromovProduct z (ℓ₁ (N : ℝ)) (ℓ₂ (N : ℝ)) := by
      linarith [hrips.nonneg]
    obtain ⟨r₃, hr₃, hdr₃⟩ :=
      geodesic_mem_of_isRipsHyperbolic_avoid hrips hda₂ hτ₁₂ hdc₂ hr₂ htri2
    have hdz3 : dist z (dc₂ r₃) ≤ H + 3 * δ₀ := by
      linarith [dist_triangle z (da₂ r₂) (dc₂ r₃)]
    have htri3 :
        dist z (dc₂ r₃) + δ₀ < gromovProduct z (ℓ₀ (-(N : ℝ))) (ℓ₂ (-(N : ℝ))) := by
      linarith [hrips.nonneg]
    have hr₃' : 1 - r₃ ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr hr₃.2, sub_le_self _ hr₃.1⟩
    obtain ⟨r₄, hr₄, hdr₄⟩ := geodesic_mem_of_isRipsHyperbolic_avoid hrips hdc₂.reverse
      hτ₀₂ hσ₂.reverse hr₃' (by simpa only [sub_sub_cancel] using htri3)
    have h4 : dist (dc₂ r₃) (σ₂ (1 - r₄)) ≤ δ₀ := by
      simpa only [sub_sub_cancel] using hdr₄
    obtain ⟨w, _, hdw⟩ := hσ₂_to_ℓ₂ (1 - r₄) ⟨sub_nonneg.mpr hr₄.2, sub_le_self _ hr₄.1⟩
    refine ⟨ℓ₂ w, Or.inr ⟨w, rfl⟩, ?_⟩
    linarith [dist_triangle z (dc₂ r₃) (σ₂ (1 - r₄)),
      dist_triangle z (σ₂ (1 - r₄)) (ℓ₂ w), hrips.nonneg]
  · obtain ⟨w, _, hdw⟩ := hσ₁_to_ℓ₁ r₂ hr₂
    refine ⟨ℓ₁ w, Or.inl ⟨w, rfl⟩, ?_⟩
    linarith [dist_triangle4 z (σ₀ s₀) (da₁ r₁) (σ₁ r₂),
      dist_triangle z (σ₁ r₂) (ℓ₁ w), hrips.nonneg]

private lemma twoIdeal_core_all {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {δ₀ H : ℝ} (hrips : IsRipsHyperbolic X δ₀)
    {o x : X} {r₁ r₂ ℓ : ℝ → X}
    (hr₁ : ∀ N : ℕ, NearGeodesicSeg H r₁ 0 (N : ℝ) x (r₁ (N : ℝ)))
    (hr₂ : ∀ N : ℕ, NearGeodesicSeg H r₂ 0 (N : ℝ) x (r₂ (N : ℝ)))
    (hℓ : ∀ N : ℕ, NearGeodesicSeg H ℓ (-(N : ℝ)) (N : ℝ) (ℓ (-(N : ℝ))) (ℓ (N : ℝ)))
    (heq1 : GromovSeqEquiv o (fun n : ℕ ↦ r₁ (n : ℝ)) (fun n : ℕ ↦ ℓ (0 - (n : ℝ))))
    (heq2 : GromovSeqEquiv o (fun n : ℕ ↦ r₂ (n : ℝ)) (fun n : ℕ ↦ ℓ (0 + (n : ℝ)))) :
    (∀ t ≥ 0, ∃ z ∈ r₂ '' Ici 0 ∪ range ℓ, dist (r₁ t) z ≤ 2 * H + 3 * δ₀) ∧
    (∀ t ≥ 0, ∃ z ∈ r₁ '' Ici 0 ∪ range ℓ, dist (r₂ t) z ≤ 2 * H + 3 * δ₀) ∧
    (∀ t : ℝ, ∃ z ∈ r₁ '' Ici 0 ∪ r₂ '' Ici 0, dist (ℓ t) z ≤ 2 * H + 3 * δ₀) := by
  refine ⟨twoIdeal_core_ray_side hrips hr₁ hr₂ hℓ (gromovSeqEquiv_change_basepoint heq1)
      (gromovSeqEquiv_change_basepoint heq2), fun t ht ↦ ?_,
    twoIdeal_core_line_side hrips hr₁ hr₂ hℓ heq1 heq2⟩
  obtain ⟨z, hz | ⟨u, rfl⟩, hd⟩ := twoIdeal_core_ray_side hrips hr₂ hr₁ (fun N ↦ (hℓ N).rev)
    (gromovSeqEquiv_change_basepoint (by simpa only [zero_sub, neg_neg, zero_add] using heq2))
    (gromovSeqEquiv_change_basepoint (by simpa only [zero_add, ← zero_sub] using heq1)) t ht
  · exact ⟨z, Or.inl hz, hd⟩
  · exact ⟨ℓ (-u), Or.inr ⟨-u, rfl⟩, hd⟩

private lemma threeIdeal_core_all {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {δ₀ H : ℝ} (hrips : IsRipsHyperbolic X δ₀)
    {o : X} {ℓ₀ ℓ₁ ℓ₂ : ℝ → X}
    (hℓ₀ : ∀ N : ℕ, NearGeodesicSeg H ℓ₀ (-(N : ℝ)) (N : ℝ) (ℓ₀ (-(N : ℝ))) (ℓ₀ (N : ℝ)))
    (hℓ₁ : ∀ N : ℕ, NearGeodesicSeg H ℓ₁ (-(N : ℝ)) (N : ℝ) (ℓ₁ (-(N : ℝ))) (ℓ₁ (N : ℝ)))
    (hℓ₂ : ∀ N : ℕ, NearGeodesicSeg H ℓ₂ (-(N : ℝ)) (N : ℝ) (ℓ₂ (-(N : ℝ))) (ℓ₂ (N : ℝ)))
    (heq02 : GromovSeqEquiv o (fun n : ℕ ↦ ℓ₀ (0 - (n : ℝ))) (fun n : ℕ ↦ ℓ₂ (0 - (n : ℝ))))
    (heq01 : GromovSeqEquiv o (fun n : ℕ ↦ ℓ₀ (0 + (n : ℝ))) (fun n : ℕ ↦ ℓ₁ (0 - (n : ℝ))))
    (heq12 : GromovSeqEquiv o (fun n : ℕ ↦ ℓ₁ (0 + (n : ℝ))) (fun n : ℕ ↦ ℓ₂ (0 + (n : ℝ)))) :
    (∀ t : ℝ, ∃ z ∈ range ℓ₁ ∪ range ℓ₂, dist (ℓ₀ t) z ≤ 2 * H + 4 * δ₀) ∧
    (∀ t : ℝ, ∃ z ∈ range ℓ₀ ∪ range ℓ₂, dist (ℓ₁ t) z ≤ 2 * H + 4 * δ₀) ∧
    (∀ t : ℝ, ∃ z ∈ range ℓ₀ ∪ range ℓ₁, dist (ℓ₂ t) z ≤ 2 * H + 4 * δ₀) := by
  refine ⟨threeIdeal_core_side hrips hℓ₀ hℓ₁ hℓ₂ heq02 heq01 heq12, fun t ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨z, ⟨v, rfl⟩ | ⟨v, rfl⟩, hd⟩ := threeIdeal_core_side hrips hℓ₁
      (fun N ↦ (hℓ₂ N).rev) (fun N ↦ (hℓ₀ N).rev)
      (by simpa only [zero_sub, neg_neg, zero_add] using heq01.symm)
      (by simpa only [zero_add, zero_sub, neg_neg] using heq12)
      (by simpa only [zero_add, zero_sub] using heq02.symm) t
    · exact ⟨ℓ₂ (-v), Or.inr ⟨-v, rfl⟩, hd⟩
    · exact ⟨ℓ₀ (-v), Or.inl ⟨-v, rfl⟩, hd⟩
  · obtain ⟨z, ⟨v, rfl⟩ | hz, hd⟩ := threeIdeal_core_side hrips hℓ₂
      (fun N ↦ (hℓ₁ N).rev) hℓ₀ heq02.symm
      (by simpa only [zero_add, zero_sub, neg_neg] using heq12.symm)
      (by simpa only [zero_add, zero_sub] using heq01.symm) t
    · exact ⟨ℓ₁ (-v), Or.inr ⟨-v, rfl⟩, hd⟩
    · exact ⟨z, Or.inl hz, hd⟩

private lemma or_reverse_geodesicLine {X : Type*} [PseudoMetricSpace X] [IsGromovHyperbolic X]
    [TauCeti.IsGeodesicSpace X] {o : X} {p q : GromovBoundary o} {ℓ : ℝ → X}
    (hℓ : IsGeodesicLine ℓ)
    (h : (hℓ.isQuasiGeodesicLine.negLimit o = p ∧ hℓ.isQuasiGeodesicLine.posLimit o = q) ∨
      (hℓ.isQuasiGeodesicLine.posLimit o = p ∧ hℓ.isQuasiGeodesicLine.negLimit o = q)) :
    ∃ ℓ' : ℝ → X, range ℓ' = range ℓ ∧ ∃ hℓ' : IsGeodesicLine ℓ',
      hℓ'.isQuasiGeodesicLine.negLimit o = p ∧ hℓ'.isQuasiGeodesicLine.posLimit o = q := by
  rcases h with ⟨hn, hp⟩ | ⟨hp, hn⟩
  · exact ⟨ℓ, rfl, hℓ, hn, hp⟩
  · refine ⟨fun t ↦ ℓ (-t), ?_, hℓ.reverse, ?_, ?_⟩
    · ext x
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨-t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨-t, by simpa using ht⟩⟩
    · simpa only [IsQuasiGeodesicLine.negLimit_def, IsQuasiGeodesicLine.posLimit_def,
        zero_sub, zero_add, neg_neg] using hp
    · simpa only [IsQuasiGeodesicLine.posLimit_def, IsQuasiGeodesicLine.negLimit_def,
        zero_add, zero_sub] using hn

private lemma or_reverse_qgLine {X : Type*} [PseudoMetricSpace X] [IsGromovHyperbolic X]
    [TauCeti.IsGeodesicSpace X] {lam c : ℝ} {o : X} {p q : GromovBoundary o} {ℓ : ℝ → X}
    (hℓ : IsQuasiGeodesicLine lam c ℓ) (h : (hℓ.negLimit o = p ∧ hℓ.posLimit o = q) ∨
      (hℓ.posLimit o = p ∧ hℓ.negLimit o = q)) :
    ∃ ℓ' : ℝ → X, range ℓ' = range ℓ ∧ ∃ hℓ' : IsQuasiGeodesicLine lam c ℓ',
      hℓ'.negLimit o = p ∧ hℓ'.posLimit o = q := by
  rcases h with ⟨hn, hp⟩ | ⟨hp, hn⟩
  · exact ⟨ℓ, rfl, hℓ, hn, hp⟩
  · refine ⟨fun t ↦ ℓ (-t), ?_, hℓ.reverse, ?_, ?_⟩
    · ext x
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨-t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨-t, by simpa using ht⟩⟩
    · simpa only [IsQuasiGeodesicLine.negLimit_def, IsQuasiGeodesicLine.posLimit_def,
        zero_sub, zero_add, neg_neg] using hp
    · simpa only [IsQuasiGeodesicLine.posLimit_def, IsQuasiGeodesicLine.negLimit_def,
        zero_add, zero_sub] using hn

variable {X : Type*} [PseudoMetricSpace X] [IsGromovHyperbolic X] [TauCeti.IsGeodesicSpace X]

/-- Every geodesic triangle with one ideal vertex in a Rips $\delta$-hyperbolic geodesic space is
$(5\delta)$-slim. -/
theorem IsRipsHyperbolic.isSlim_idealGeodesicTriangle_oneIdeal
    {δ : ℝ} (hrips : IsRipsHyperbolic X δ) {o x y : X} {p : GromovBoundary o}
    {γ r₁ r₂ : ℝ → X} (hγ : IsGeodesicSegment γ x y) (hr₁ : IsGeodesicRay r₁)
    (hr₁0 : r₁ 0 = x) (hr₁_lim : hr₁.isQuasiGeodesicRay.limit o = p)
    (hr₂ : IsGeodesicRay r₂) (hr₂0 : r₂ 0 = y)
    (hr₂_lim : hr₂.isQuasiGeodesicRay.limit o = p) :
    (∀ t ∈ Icc (0 : ℝ) 1,
      ∃ q ∈ r₁ '' Ici 0 ∪ r₂ '' Ici 0, dist (γ t) q ≤ 5 * δ) ∧
    (∀ t ≥ 0, ∃ q ∈ γ '' Icc 0 1 ∪ r₂ '' Ici 0, dist (r₁ t) q ≤ 5 * δ) ∧
    (∀ t ≥ 0, ∃ q ∈ γ '' Icc 0 1 ∪ r₁ '' Ici 0, dist (r₂ t) q ≤ 5 * δ) := by
  have hδ := hrips.nonneg
  have h1 := fun N ↦ hr₁0 ▸ nearGeodesicSeg_of_geodesicRay hr₁ N
  have h2 := fun N ↦ hr₂0 ▸ nearGeodesicSeg_of_geodesicRay hr₂ N
  have heq : GromovSeqEquiv x (fun n : ℕ ↦ r₁ (n : ℝ)) (fun n : ℕ ↦ r₂ (n : ℝ)) :=
    gromovSeqEquiv_change_basepoint
      ((GromovBoundary.mk_eq_mk_iff _ _).mp (hr₁_lim.trans hr₂_lim.symm))
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨q, hq, hd⟩ :=
      oneIdeal_core_segment_side hrips (nearGeodesicSeg_of_geodesicSegment hγ) h1 h2 heq t ht
    exact ⟨q, hq, hd.trans (by linarith)⟩
  · obtain ⟨q, hq, hd⟩ :=
      oneIdeal_core_ray_side hrips (nearGeodesicSeg_of_geodesicSegment hγ) h1 h2 heq t ht
    exact ⟨q, hq, hd.trans (by linarith)⟩
  · obtain ⟨q, ⟨s, hs, rfl⟩ | hq, hd⟩ := oneIdeal_core_ray_side hrips
      (nearGeodesicSeg_of_geodesicSegment hγ.reverse) h2 h1
      (gromovSeqEquiv_change_basepoint heq.symm) t ht
    · exact ⟨γ (1 - s), Or.inl ⟨1 - s, ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩, rfl⟩,
        hd.trans (by linarith)⟩
    · exact ⟨q, Or.inr hq, hd.trans (by linarith)⟩

/-- Every geodesic triangle with two ideal vertices in a Rips $\delta$-hyperbolic geodesic space is
$(5\delta)$-slim. -/
theorem IsRipsHyperbolic.isSlim_idealGeodesicTriangle_twoIdeal
    {δ : ℝ} (hrips : IsRipsHyperbolic X δ) {o x : X} {p q : GromovBoundary o}
    {r₁ r₂ ℓ : ℝ → X} (hr₁ : IsGeodesicRay r₁) (hr₁0 : r₁ 0 = x)
    (hr₁_lim : hr₁.isQuasiGeodesicRay.limit o = p) (hr₂ : IsGeodesicRay r₂)
    (hr₂0 : r₂ 0 = x) (hr₂_lim : hr₂.isQuasiGeodesicRay.limit o = q)
    (hℓ : IsGeodesicLine ℓ)
    (hℓ_lim :
      (hℓ.isQuasiGeodesicLine.negLimit o = p ∧ hℓ.isQuasiGeodesicLine.posLimit o = q) ∨
      (hℓ.isQuasiGeodesicLine.posLimit o = p ∧ hℓ.isQuasiGeodesicLine.negLimit o = q)) :
    (∀ t ≥ 0, ∃ z ∈ r₂ '' Ici 0 ∪ range ℓ, dist (r₁ t) z ≤ 5 * δ) ∧
    (∀ t ≥ 0, ∃ z ∈ r₁ '' Ici 0 ∪ range ℓ, dist (r₂ t) z ≤ 5 * δ) ∧
    (∀ t : ℝ, ∃ z ∈ r₁ '' Ici 0 ∪ r₂ '' Ici 0, dist (ℓ t) z ≤ 5 * δ) := by
  have hδ := hrips.nonneg
  obtain ⟨ℓ', hrℓ', hℓ', hℓn, hℓp⟩ := or_reverse_geodesicLine hℓ hℓ_lim
  obtain ⟨c1, c2, c3⟩ := twoIdeal_core_all hrips
    (fun N ↦ hr₁0 ▸ nearGeodesicSeg_of_geodesicRay hr₁ N)
    (fun N ↦ hr₂0 ▸ nearGeodesicSeg_of_geodesicRay hr₂ N)
    (nearGeodesicSeg_of_geodesicLine hℓ')
    ((GromovBoundary.mk_eq_mk_iff _ _).mp (hr₁_lim.trans hℓn.symm))
    ((GromovBoundary.mk_eq_mk_iff _ _).mp (hr₂_lim.trans hℓp.symm))
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨z, hz, hd⟩ := c1 t ht; rw [← hrℓ']; exact ⟨z, hz, hd.trans (by linarith)⟩
  · obtain ⟨z, hz, hd⟩ := c2 t ht; rw [← hrℓ']; exact ⟨z, hz, hd.trans (by linarith)⟩
  · have ⟨u, hu⟩ : ℓ t ∈ range ℓ' := hrℓ' ▸ ⟨t, rfl⟩
    obtain ⟨z, hz, hd⟩ := c3 u; exact ⟨z, hz, hu ▸ hd.trans (by linarith)⟩

/-- Every ideal geodesic triangle in a Rips $\delta$-hyperbolic geodesic space is $(5\delta)$-slim.
-/
theorem IsRipsHyperbolic.isSlim_idealGeodesicTriangle_threeIdeal
    {δ : ℝ} (hrips : IsRipsHyperbolic X δ) {o : X} {p₀ p₁ p₂ : GromovBoundary o}
    {ℓ₀ ℓ₁ ℓ₂ : ℝ → X} (hℓ₀ : IsGeodesicLine ℓ₀)
    (hℓ₀_lim : (hℓ₀.isQuasiGeodesicLine.negLimit o = p₀ ∧
        hℓ₀.isQuasiGeodesicLine.posLimit o = p₁) ∨
      (hℓ₀.isQuasiGeodesicLine.posLimit o = p₀ ∧
        hℓ₀.isQuasiGeodesicLine.negLimit o = p₁))
    (hℓ₁ : IsGeodesicLine ℓ₁)
    (hℓ₁_lim : (hℓ₁.isQuasiGeodesicLine.negLimit o = p₁ ∧
        hℓ₁.isQuasiGeodesicLine.posLimit o = p₂) ∨
      (hℓ₁.isQuasiGeodesicLine.posLimit o = p₁ ∧
        hℓ₁.isQuasiGeodesicLine.negLimit o = p₂))
    (hℓ₂ : IsGeodesicLine ℓ₂)
    (hℓ₂_lim : (hℓ₂.isQuasiGeodesicLine.negLimit o = p₀ ∧
        hℓ₂.isQuasiGeodesicLine.posLimit o = p₂) ∨
      (hℓ₂.isQuasiGeodesicLine.posLimit o = p₀ ∧
        hℓ₂.isQuasiGeodesicLine.negLimit o = p₂)) :
    (∀ t : ℝ, ∃ z ∈ range ℓ₁ ∪ range ℓ₂, dist (ℓ₀ t) z ≤ 5 * δ) ∧
    (∀ t : ℝ, ∃ z ∈ range ℓ₀ ∪ range ℓ₂, dist (ℓ₁ t) z ≤ 5 * δ) ∧
    (∀ t : ℝ, ∃ z ∈ range ℓ₀ ∪ range ℓ₁, dist (ℓ₂ t) z ≤ 5 * δ) := by
  have hδ := hrips.nonneg
  obtain ⟨ℓ₀', hr0, hℓ₀', h0n, h0p⟩ := or_reverse_geodesicLine hℓ₀ hℓ₀_lim
  obtain ⟨ℓ₁', hr1, hℓ₁', h1n, h1p⟩ := or_reverse_geodesicLine hℓ₁ hℓ₁_lim
  obtain ⟨ℓ₂', hr2, hℓ₂', h2n, h2p⟩ := or_reverse_geodesicLine hℓ₂ hℓ₂_lim
  obtain ⟨c0, c1, c2⟩ := threeIdeal_core_all hrips (nearGeodesicSeg_of_geodesicLine hℓ₀')
    (nearGeodesicSeg_of_geodesicLine hℓ₁') (nearGeodesicSeg_of_geodesicLine hℓ₂')
    ((GromovBoundary.mk_eq_mk_iff _ _).mp (h0n.trans h2n.symm))
    ((GromovBoundary.mk_eq_mk_iff _ _).mp (h0p.trans h1n.symm))
    ((GromovBoundary.mk_eq_mk_iff _ _).mp (h1p.trans h2p.symm))
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have ⟨u, hu⟩ : ℓ₀ t ∈ range ℓ₀' := hr0 ▸ ⟨t, rfl⟩
    obtain ⟨z, hz, hd⟩ := c0 u; rw [← hr1, ← hr2]; exact ⟨z, hz, hu ▸ hd.trans (by linarith)⟩
  · have ⟨u, hu⟩ : ℓ₁ t ∈ range ℓ₁' := hr1 ▸ ⟨t, rfl⟩
    obtain ⟨z, hz, hd⟩ := c1 u; rw [← hr0, ← hr2]; exact ⟨z, hz, hu ▸ hd.trans (by linarith)⟩
  · have ⟨u, hu⟩ : ℓ₂ t ∈ range ℓ₂' := hr2 ▸ ⟨t, rfl⟩
    obtain ⟨z, hz, hd⟩ := c2 u; rw [← hr0, ← hr1]; exact ⟨z, hz, hu ▸ hd.trans (by linarith)⟩

/-- In a $\delta$-hyperbolic geodesic space, for every $\lambda \ge 1$ and $c \ge 0$, there exists
$\delta' \ge 0$ depending only on $\delta, \lambda, c$ such that every generalized
$(\lambda, c)$-quasi-geodesic triangle with one ideal vertex is $\delta'$-slim. -/
theorem IsGromovHyperbolicWith.isSlim_idealQuasiGeodesicTriangle_oneIdeal
    {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X) {lam c : ℝ} (hlam : 1 ≤ lam) (hc : 0 ≤ c) :
    ∃ δ' ≥ 0, ∀ (o x y : X) (p : GromovBoundary o) (γ r₁ r₂ : ℝ → X) (a b : ℝ)
      (_hγ : IsQuasiGeodesic lam c γ a b), γ a = x → γ b = y →
      ∀ (hr₁ : IsQuasiGeodesicRay lam c r₁), r₁ 0 = x → hr₁.limit o = p →
      ∀ (hr₂ : IsQuasiGeodesicRay lam c r₂), r₂ 0 = y → hr₂.limit o = p →
      (∀ t ∈ Icc a b, ∃ q ∈ r₁ '' Ici 0 ∪ r₂ '' Ici 0, dist (γ t) q ≤ δ') ∧
      (∀ t ≥ 0, ∃ q ∈ γ '' Icc a b ∪ r₂ '' Ici 0, dist (r₁ t) q ≤ δ') ∧
      (∀ t ≥ 0, ∃ q ∈ γ '' Icc a b ∪ r₁ '' Ici 0, dist (r₂ t) q ≤ δ') := by
  obtain ⟨H, hH, hmorse⟩ := hδ.morse_stability_continuous hlam hc
  have hrips := isRipsHyperbolic_four_mul_of_isGromovHyperbolicWith hδ
  refine ⟨2 * H + 8 * δ, by linarith [hδ.nonneg], fun o x y p γ r₁ r₂ a b
      hγ hγa hγb hr₁ hr₁0 hr₁_lim hr₂ hr₂0 hr₂_lim ↦ ?_⟩
  have hsγ := hγa ▸ hγb ▸ nearGeodesicSeg_of_qg hmorse hγ
  have hs1 := fun N ↦
    hr₁0 ▸ nearGeodesicSeg_of_qg hmorse (hr₁.isQuasiGeodesic le_rfl (Nat.cast_nonneg N))
  have hs2 := fun N ↦
    hr₂0 ▸ nearGeodesicSeg_of_qg hmorse (hr₂.isQuasiGeodesic le_rfl (Nat.cast_nonneg N))
  have heq : GromovSeqEquiv x (fun n : ℕ ↦ r₁ (n : ℝ)) (fun n : ℕ ↦ r₂ (n : ℝ)) :=
    gromovSeqEquiv_change_basepoint
      ((GromovBoundary.mk_eq_mk_iff _ _).mp (hr₁_lim.trans hr₂_lim.symm))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [show 2 * H + 2 * (4 * δ) = 2 * H + 8 * δ by ring] using
      oneIdeal_core_segment_side hrips hsγ hs1 hs2 heq
  · simpa only [show 2 * H + 2 * (4 * δ) = 2 * H + 8 * δ by ring] using
      oneIdeal_core_ray_side hrips hsγ hs1 hs2 heq
  · let γ' : ℝ → X := fun t ↦ γ (-t)
    have hγ' : IsQuasiGeodesic lam c γ' (-b) (-a) :=
      ⟨by linarith [hγ.1], hlam, hc, fun s hs t ht ↦ by
        simpa only [γ', neg_sub_neg, abs_sub_comm] using hγ.2.2.2 (-s)
          ⟨by linarith [hs.2], by linarith [hs.1]⟩ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
    have hsγ' : NearGeodesicSeg H γ' (-b) (-a) y x := by
      simpa only [γ', neg_neg, hγa, hγb] using nearGeodesicSeg_of_qg hmorse hγ'
    intro t ht
    obtain ⟨q, ⟨w, hw, rfl⟩ | hq, hd⟩ := oneIdeal_core_ray_side hrips hsγ' hs2 hs1
      (gromovSeqEquiv_change_basepoint heq.symm) t ht
    · exact ⟨γ (-w), Or.inl ⟨-w, ⟨by linarith [hw.2], by linarith [hw.1]⟩, rfl⟩,
        hd.trans (by linarith)⟩
    · exact ⟨q, Or.inr hq, hd.trans (by linarith)⟩

/-- In a $\delta$-hyperbolic geodesic space, for every $\lambda \ge 1$ and $c \ge 0$, there exists
$\delta' \ge 0$ depending only on $\delta, \lambda, c$ such that every generalized
$(\lambda, c)$-quasi-geodesic triangle with two ideal vertices is $\delta'$-slim. -/
theorem IsGromovHyperbolicWith.isSlim_idealQuasiGeodesicTriangle_twoIdeal
    {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X) {lam c : ℝ} (hlam : 1 ≤ lam) (hc : 0 ≤ c) :
    ∃ δ' ≥ 0, ∀ (o x : X) (p q : GromovBoundary o) (r₁ r₂ ℓ : ℝ → X)
      (hr₁ : IsQuasiGeodesicRay lam c r₁), r₁ 0 = x → hr₁.limit o = p →
      ∀ (hr₂ : IsQuasiGeodesicRay lam c r₂), r₂ 0 = x → hr₂.limit o = q →
      ∀ (hℓ : IsQuasiGeodesicLine lam c ℓ),
        ((hℓ.negLimit o = p ∧ hℓ.posLimit o = q) ∨
          (hℓ.posLimit o = p ∧ hℓ.negLimit o = q)) →
      (∀ t ≥ 0, ∃ z ∈ r₂ '' Ici 0 ∪ range ℓ, dist (r₁ t) z ≤ δ') ∧
      (∀ t ≥ 0, ∃ z ∈ r₁ '' Ici 0 ∪ range ℓ, dist (r₂ t) z ≤ δ') ∧
      (∀ t : ℝ, ∃ z ∈ r₁ '' Ici 0 ∪ r₂ '' Ici 0, dist (ℓ t) z ≤ δ') := by
  obtain ⟨H, hH, hmorse⟩ := hδ.morse_stability_continuous hlam hc
  have hrips := isRipsHyperbolic_four_mul_of_isGromovHyperbolicWith hδ
  refine ⟨2 * H + 12 * δ, by linarith [hδ.nonneg],
    fun o x p q r₁ r₂ ℓ hr₁ hr₁0 hr₁_lim hr₂ hr₂0 hr₂_lim hℓ hℓ_lim ↦ ?_⟩
  obtain ⟨ℓ', hrℓ', hℓ', hℓn, hℓp⟩ := or_reverse_qgLine hℓ hℓ_lim
  obtain ⟨c1, c2, c3⟩ := twoIdeal_core_all hrips
    (fun N ↦ hr₁0 ▸
      nearGeodesicSeg_of_qg hmorse (hr₁.isQuasiGeodesic le_rfl (Nat.cast_nonneg N)))
    (fun N ↦ hr₂0 ▸
      nearGeodesicSeg_of_qg hmorse (hr₂.isQuasiGeodesic le_rfl (Nat.cast_nonneg N)))
    (fun N ↦ nearGeodesicSeg_of_qg hmorse (hℓ'.isQuasiGeodesic
      (a := -(N : ℝ)) (b := (N : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) N])))
    ((GromovBoundary.mk_eq_mk_iff _ _).mp (hr₁_lim.trans hℓn.symm))
    ((GromovBoundary.mk_eq_mk_iff _ _).mp (hr₂_lim.trans hℓp.symm))
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨z, hz, hd⟩ := c1 t ht; rw [← hrℓ']; exact ⟨z, hz, hd.trans (by linarith)⟩
  · obtain ⟨z, hz, hd⟩ := c2 t ht; rw [← hrℓ']; exact ⟨z, hz, hd.trans (by linarith)⟩
  · have ⟨u, hu⟩ : ℓ t ∈ range ℓ' := hrℓ' ▸ ⟨t, rfl⟩
    obtain ⟨z, hz, hd⟩ := c3 u; exact ⟨z, hz, hu ▸ hd.trans (by linarith)⟩

/-- In a $\delta$-hyperbolic geodesic space, for every $\lambda \ge 1$ and $c \ge 0$, there exists
$\delta' \ge 0$ depending only on $\delta, \lambda, c$ such that every generalized
$(\lambda, c)$-quasi-geodesic ideal triangle is $\delta'$-slim. -/
theorem IsGromovHyperbolicWith.isSlim_idealQuasiGeodesicTriangle_threeIdeal
    {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X) {lam c : ℝ} (hlam : 1 ≤ lam) (hc : 0 ≤ c) :
    ∃ δ' ≥ 0,
      ∀ (o : X) (p₀ p₁ p₂ : GromovBoundary o) (ℓ₀ ℓ₁ ℓ₂ : ℝ → X)
      (hℓ₀ : IsQuasiGeodesicLine lam c ℓ₀),
        ((hℓ₀.negLimit o = p₀ ∧ hℓ₀.posLimit o = p₁) ∨
          (hℓ₀.posLimit o = p₀ ∧ hℓ₀.negLimit o = p₁)) →
      ∀ (hℓ₁ : IsQuasiGeodesicLine lam c ℓ₁),
        ((hℓ₁.negLimit o = p₁ ∧ hℓ₁.posLimit o = p₂) ∨
          (hℓ₁.posLimit o = p₁ ∧ hℓ₁.negLimit o = p₂)) →
      ∀ (hℓ₂ : IsQuasiGeodesicLine lam c ℓ₂),
        ((hℓ₂.negLimit o = p₀ ∧ hℓ₂.posLimit o = p₂) ∨
          (hℓ₂.posLimit o = p₀ ∧ hℓ₂.negLimit o = p₂)) →
      (∀ t : ℝ, ∃ z ∈ range ℓ₁ ∪ range ℓ₂, dist (ℓ₀ t) z ≤ δ') ∧
      (∀ t : ℝ, ∃ z ∈ range ℓ₀ ∪ range ℓ₂, dist (ℓ₁ t) z ≤ δ') ∧
      (∀ t : ℝ, ∃ z ∈ range ℓ₀ ∪ range ℓ₁, dist (ℓ₂ t) z ≤ δ') := by
  obtain ⟨H, _hH, hmorse⟩ := hδ.morse_stability_continuous hlam hc
  have hrips := isRipsHyperbolic_four_mul_of_isGromovHyperbolicWith hδ
  refine ⟨2 * H + 16 * δ, by linarith [hδ.nonneg], fun o p₀ p₁ p₂ ℓ₀ ℓ₁ ℓ₂
      hℓ₀ hℓ₀_lim hℓ₁ hℓ₁_lim hℓ₂ hℓ₂_lim ↦ ?_⟩
  obtain ⟨ℓ₀', hr0, hℓ₀', h0n, h0p⟩ := or_reverse_qgLine hℓ₀ hℓ₀_lim
  obtain ⟨ℓ₁', hr1, hℓ₁', h1n, h1p⟩ := or_reverse_qgLine hℓ₁ hℓ₁_lim
  obtain ⟨ℓ₂', hr2, hℓ₂', h2n, h2p⟩ := or_reverse_qgLine hℓ₂ hℓ₂_lim
  let seg : ∀ (f : ℝ → X), IsQuasiGeodesicLine lam c f → ∀ N : ℕ,
      NearGeodesicSeg H f (-(N : ℝ)) (N : ℝ) (f (-(N : ℝ))) (f (N : ℝ)) :=
    fun f hf N ↦ nearGeodesicSeg_of_qg hmorse (hf.isQuasiGeodesic (a := -(N : ℝ))
      (b := (N : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) N]))
  obtain ⟨c0, c1, c2⟩ := threeIdeal_core_all hrips
    (seg ℓ₀' hℓ₀') (seg ℓ₁' hℓ₁') (seg ℓ₂' hℓ₂')
    ((GromovBoundary.mk_eq_mk_iff _ _).mp (h0n.trans h2n.symm))
    ((GromovBoundary.mk_eq_mk_iff _ _).mp (h0p.trans h1n.symm))
    ((GromovBoundary.mk_eq_mk_iff _ _).mp (h1p.trans h2p.symm))
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have ⟨u, hu⟩ : ℓ₀ t ∈ range ℓ₀' := hr0 ▸ ⟨t, rfl⟩
    obtain ⟨z, hz, hd⟩ := c0 u; rw [← hr1, ← hr2]; exact ⟨z, hz, hu ▸ hd.trans (by linarith)⟩
  · have ⟨u, hu⟩ : ℓ₁ t ∈ range ℓ₁' := hr1 ▸ ⟨t, rfl⟩
    obtain ⟨z, hz, hd⟩ := c1 u; rw [← hr0, ← hr2]; exact ⟨z, hz, hu ▸ hd.trans (by linarith)⟩
  · have ⟨u, hu⟩ : ℓ₂ t ∈ range ℓ₂' := hr2 ▸ ⟨t, rfl⟩
    obtain ⟨z, hz, hd⟩ := c2 u; rw [← hr0, ← hr1]; exact ⟨z, hz, hu ▸ hd.trans (by linarith)⟩

end SlimIdealTriangles

/-! ### Boundary neighborhoods and closeness of ray initial segments -/

section NeighborhoodCloseness

variable {X : Type*} [PseudoMetricSpace X] [IsGromovHyperbolic X] [TauCeti.IsGeodesicSpace X]

/-- In a $\delta$-hyperbolic geodesic space, there exists $C \ge 0$ depending only on $\delta$
such that for any $x \in X$, $p \in \partial_\infty X$, $R \in \mathbb{R}$, and
$(1, 20\delta)$-ray $\ell$ from $x$ to $p$, there is an open neighborhood $U$ of $p$ such that
any $(1, 20\delta)$-ray $\ell'$ from $x$ to $q \in U$ stays within distance $C$ of every point
$\ell(t)$ with $\mathrm{dist}(x, \ell(t)) \le 2R$. -/
theorem IsGromovHyperbolicWith.exists_nhds_ray_initial_close
    {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X) :
    ∃ C ≥ 0, ∀ (o x : X) (p : GromovBoundary o) (R : ℝ)
      (ℓ : ℝ → X) (hℓ : IsQuasiGeodesicRay 1 (20 * δ) ℓ),
      ℓ 0 = x → hℓ.limit o = p →
      ∃ U : Set (GromovBoundary o), IsOpen U ∧ p ∈ U ∧
        ∀ q ∈ U, ∀ (ℓ' : ℝ → X) (hℓ' : IsQuasiGeodesicRay 1 (20 * δ) ℓ'),
          ℓ' 0 = x → hℓ'.limit o = q → ∀ t ≥ 0, dist x (ℓ t) ≤ 2 * R →
            ∃ s ≥ 0, dist (ℓ t) (ℓ' s) ≤ C ∧ |dist x (ℓ' s) - dist x (ℓ t)| ≤ C := by
  have hc20 : 0 ≤ 20 * δ := by linarith [hδ.nonneg]
  obtain ⟨H, hH, hmorse⟩ := hδ.morse_stability_continuous le_rfl hc20
  have hrips := isRipsHyperbolic_four_mul_of_isGromovHyperbolicWith hδ
  refine ⟨2 * H + 4 * δ, by linarith [hδ.nonneg], fun o x p R ℓ hℓ hℓ0 hℓ_lim ↦ ?_⟩
  let r : ℝ := dist o x + 2 * max R 0 + H + 6 * δ + 1
  have hr_mem : GromovCompactification.inr o ⁻¹' gromovNbhd o p r ∈ 𝓝 p := by
    rw [(isClosedEmbedding_inr o).isInducing.nhds_eq_comap]
    exact Filter.preimage_mem_comap (gromovNbhd_mem_nhds o p r)
  obtain ⟨U, hU_sub, hU_open, hpU⟩ := _root_.mem_nhds_iff.mp hr_mem
  refine ⟨U, hU_open, hpU, fun q hqU ℓ' hℓ' hℓ'0 hℓ'_lim t ht hdt ↦ ?_⟩
  have hbgp : ENNReal.ofReal r < boundaryGromovProduct o q p := by
    simpa only [Set.mem_preimage, mem_gromovNbhd_iff, extGromovProduct_inr_inr] using hU_sub hqU
  have hle_seq := boundaryGromovProduct_le_seqPairLiminf_add hδ
    (hℓ'.isGromovSeq o) (hℓ.isGromovSeq o)
  rw [← IsQuasiGeodesicRay.limit_def hℓ', ← IsQuasiGeodesicRay.limit_def hℓ,
    hℓ'_lim, hℓ_lim] at hle_seq
  have hr_sub : ENNReal.ofReal (dist o x + 2 * max R 0 + H + 4 * δ + 1) + ENNReal.ofReal (2 * δ) =
      ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_add (by linarith [dist_nonneg (x := o) (y := x), le_max_right R 0,
      hH, hδ.nonneg]) (by linarith [hδ.nonneg])]
    congr 1; ring
  have hlt_seq : ENNReal.ofReal (dist o x + 2 * max R 0 + H + 4 * δ + 1) <
      seqPairLiminf o (fun n : ℕ ↦ ℓ' (n : ℝ)) (fun n : ℕ ↦ ℓ (n : ℝ)) :=
    (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp
      (hr_sub.symm ▸ lt_of_lt_of_le hbgp hle_seq)
  obtain ⟨N₁, hN₁⟩ := exists_nat_of_lt_seqPairLiminf hlt_seq
  let n : ℕ := max N₁ ⌈t⌉₊
  have htn : t ≤ (n : ℝ) := (Nat.le_ceil t).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hgp_o : dist o x + 2 * max R 0 + H + 4 * δ + 1 <
      gromovProduct o (ℓ' (n : ℝ)) (ℓ (n : ℝ)) :=
    (ENNReal.ofReal_lt_ofReal_iff'.mp (hN₁ n (le_max_left _ _) n (le_max_left _ _))).1
  have hbp := (abs_sub_le_iff.mp
    (abs_gromovProduct_sub_basepoint_le o x (ℓ' (n : ℝ)) (ℓ (n : ℝ)))).1
  have hgp_x : 2 * R + H + 4 * δ + 1 < gromovProduct x (ℓ' (n : ℝ)) (ℓ (n : ℝ)) := by
    linarith [le_max_left R 0]
  obtain ⟨σ, hσ⟩ := exists_isGeodesicSegment x (ℓ (n : ℝ))
  obtain ⟨σ', hσ'⟩ := exists_isGeodesicSegment x (ℓ' (n : ℝ))
  obtain ⟨τ, hτ⟩ := exists_isGeodesicSegment (ℓ' (n : ℝ)) (ℓ (n : ℝ))
  obtain ⟨r₁, hr₁, hdr₁⟩ := (hmorse 0 (n : ℝ) ℓ σ
    (hℓ.isQuasiGeodesic le_rfl (Nat.cast_nonneg n)) (hℓ0 ▸ hσ)).2 t ⟨ht, htn⟩
  have htri : dist x (σ r₁) + 4 * δ < gromovProduct x (ℓ' (n : ℝ)) (ℓ (n : ℝ)) := by
    linarith [dist_triangle x (ℓ t) (σ r₁)]
  obtain ⟨r₂, hr₂, hdr₂⟩ := geodesic_mem_of_isRipsHyperbolic_avoid
    hrips hσ hτ.reverse hσ' hr₁ (by rw [gromovProduct_comm]; exact htri)
  obtain ⟨s, hs, hds⟩ := (hmorse 0 (n : ℝ) ℓ' σ'
    (hℓ'.isQuasiGeodesic le_rfl (Nat.cast_nonneg n)) (hℓ'0 ▸ hσ')).1 r₂ hr₂
  have hd_final : dist (ℓ t) (ℓ' s) ≤ 2 * H + 4 * δ := by
    linarith [dist_triangle4 (ℓ t) (σ r₁) (σ' r₂) (ℓ' s)]
  refine ⟨s, hs.1, hd_final, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [dist_triangle x (ℓ' s) (ℓ t), dist_comm (ℓ' s) (ℓ t)]
  · linarith [dist_triangle x (ℓ t) (ℓ' s)]

end NeighborhoodCloseness

end Metric
