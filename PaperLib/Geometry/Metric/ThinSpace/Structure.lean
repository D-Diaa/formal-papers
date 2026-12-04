module

public import PaperLib.Geometry.Metric.ThinSpace.Compact
public import PaperLib.Geometry.Metric.ThinSpace.CoveringStructure
public import PaperLib.Geometry.Metric.UrysohnWidth
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Covering.AddCircle

/-!
# One-Manifold Approximation, $1$-Urysohn Width, and `AddCircle` Structure of Thin Spaces

This module combines the non-compact (`PaperLib.Geometry.Metric.ThinSpace.Noncompact`),
compact (`PaperLib.Geometry.Metric.ThinSpace.Compact`), and Urysohn-width / covering modules
(`PaperLib.Geometry.Metric.ThinSpace.UrysohnWidth`,
`PaperLib.Geometry.Metric.ThinSpace.CoveringStructure`) into the unified structure theorem and
$1$-Urysohn width corollary for $(R, D)$-thin proper geodesic metric spaces:

- `Metric.IsThinSpace.exists_oneManifold_nhd`: every nonempty proper geodesic $(R, D)$-thin metric
  space lies in the open $200R$-neighborhood of an isometric embedding of $\mathbb{R}$,
  $[0, \infty)$, $[0, L_0]$, or $\mathrm{AddCircle}(P)$ ($P \ge 100\pi R$).
- `Metric.IsThinSpace.exists_continuous_oneManifold_diam_le`,
  `Metric.IsThinSpace.hasUrysohnWidthLE_one`, `Metric.IsThinSpace.hasBoundedUrysohnWidth_one`:
  every nonempty proper geodesic $(R, D)$-thin metric space admits a continuous map to $\mathbb{R}$
  or $\mathrm{AddCircle}(r)$ with fibers of diameter at most $400000 R$, and therefore has
  $1$-Urysohn width at most $400000 R$.
- `Metric.isGeodesicSpace_addCircle`, `Metric.isThinSpace_addCircle`, and `[Nontrivial]` witnesses
  for `AddCircle (100 : ℝ)` and the universal metric covering `ℝ → AddCircle (100 : ℝ)`.

## Main declarations

- `Metric.IsThinSpace.exists_oneManifold_nhd`
- `Metric.IsThinSpace.exists_continuous_oneManifold_diam_le`
- `Metric.IsThinSpace.hasUrysohnWidthLE_one`
- `Metric.IsThinSpace.hasBoundedUrysohnWidth_one`
- `Metric.isGeodesicSpace_addCircle`, `Metric.isThinSpace_addCircle`
- `Metric.addCircle_structure_witness`, `Metric.real_covering_addCircle_witness`
-/

public section

open Filter Set
open scoped Topology ENNReal

namespace Metric

/-! ### Unified one-manifold approximation and $1$-Urysohn width -/

section StructureTheorem

universe u

/-- **One-manifold approximation of thin spaces**: every nonempty proper geodesic $(R, D)$-thin
metric space $X$ lies in the open $200R$-neighborhood of the image of a metric line
$\mathbb{R} \to X$, a metric ray $[0, \infty) \to X$, a metric segment $[0, L_0] \to X$
($L_0 \ge 0$), or an isometric circle $\mathrm{AddCircle}(P) \to X$ ($P \ge 100\pi R$). -/
theorem IsThinSpace.exists_oneManifold_nhd {X : Type*} [MetricSpace X] [ProperSpace X]
    [Nonempty X] [TauCeti.IsGeodesicSpace X] {R D : ℝ} (hX : IsThinSpace R D X) :
    (∃ l : ℝ → X, IsMetricLine l ∧ ∀ x : X, Metric.infDist x (Set.range l) < 200 * R) ∨
      (∃ r : ℝ → X, IsMetricRay r ∧ ∀ x : X, Metric.infDist x (r '' Set.Ici 0) < 200 * R) ∨
      (∃ L₀ ≥ 0, ∃ l : ℝ → X, IsMetricSegment l L₀ ∧
        ∀ x : X, Metric.infDist x (l '' Set.Icc 0 L₀) < 200 * R) ∨
      (∃ P : ℝ, 100 * Real.pi * R ≤ P ∧ ∃ φ : AddCircle P → X, Isometry φ ∧
        ∀ x : X, Metric.infDist x (Set.range φ) < 200 * R) := by
  have hD := hX.D_pos
  have h20 := hX.twenty_mul_le
  have hR := hX.R_pos
  by_cases hcmp : CompactSpace X
  · rcases hX.exists_isMetricSegment_or_isometry_addCircle_of_compactSpace with
        ⟨L₀, hL₀, l, hl, hnhd⟩ | ⟨P, hP, φ, hφ, hnhd⟩
    · exact Or.inr (Or.inr (Or.inl ⟨L₀, hL₀, l, hl, hnhd⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨P, hP, φ, hφ, fun x ↦ (hnhd x).trans (by linarith)⟩))
  · have : NoncompactSpace X := ⟨fun h ↦ hcmp ⟨h⟩⟩
    rcases hX.exists_isMetricLine_or_isMetricRay_nhd with
        ⟨l, hl, hnhd⟩ | ⟨r, hr, hnhd⟩
    · exact Or.inl ⟨l, hl, fun x ↦ (hnhd x).trans (by linarith)⟩
    · exact Or.inr (Or.inl ⟨r, hr, fun x ↦ (hnhd x).trans (by linarith)⟩)

private lemma fiber_isBounded_and_diam_le {X Y : Type*} [PseudoMetricSpace X] {w : ℝ}
    (hw : 0 ≤ w) {f : X → Y} (hdist : ∀ x₁ x₂ : X, f x₁ = f x₂ → dist x₁ x₂ ≤ w) :
    ∀ y : Y, Bornology.IsBounded (f ⁻¹' {y}) ∧ Metric.diam (f ⁻¹' {y}) ≤ w := fun y ↦ by
  rcases (f ⁻¹' {y}).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · rw [hemp]; exact ⟨Bornology.isBounded_empty, by simp [hw]⟩
  · refine ⟨(Metric.isBounded_closedBall (x := x₀) (r := w)).subset fun x hx ↦ ?_,
        Metric.diam_le_of_forall_dist_le hw fun x₁ hx₁ x₂ hx₂ ↦
          hdist x₁ x₂ (hx₁.trans hx₂.symm)⟩
    rw [Metric.mem_closedBall]; exact hdist x x₀ (hx.trans hx₀.symm)

/-- **Continuous one-manifold fiber bound**: every nonempty proper geodesic $(R, D)$-thin metric
space $X$ admits a continuous map $f : X \to Y$ to $Y = \mathbb{R}$ or $Y = \mathrm{AddCircle}(r)$
($r > 0$) whose fibers are bounded with diameter at most `400000 * R`. -/
theorem IsThinSpace.exists_continuous_oneManifold_diam_le {X : Type*} [MetricSpace X]
    [ProperSpace X] [Nonempty X] [TauCeti.IsGeodesicSpace X]
    {R D : ℝ} (hX : IsThinSpace R D X) :
    (∃ f : X → ℝ, Continuous f ∧
      ∀ y : ℝ, Bornology.IsBounded (f ⁻¹' {y}) ∧ Metric.diam (f ⁻¹' {y}) ≤ 400000 * R) ∨
    (∃ r : ℝ, 0 < r ∧ ∃ f : X → AddCircle r, Continuous f ∧
      ∀ y : AddCircle r,
        Bornology.IsBounded (f ⁻¹' {y}) ∧ Metric.diam (f ⁻¹' {y}) ≤ 400000 * R) := by
  have hw : 0 ≤ 400000 * R := by linarith [hX.R_pos]
  rcases hX.exists_oneManifold_nhd with
      ⟨l, hl, hnhd⟩ | ⟨r, hr, hnhd⟩ | ⟨L₀, _, l, hl, hnhd⟩ | ⟨P, hP, φ, hφ, hnhd⟩
  · obtain ⟨f, hf, hdist⟩ :=
      PaperLib.Metric.exists_continuous_real_diam_le_of_isMetricLine_nhd hl hnhd
    exact Or.inl ⟨f, hf, fiber_isBounded_and_diam_le hw
      fun x₁ x₂ hx ↦ (hdist x₁ x₂ hx).trans (by linarith [hX.R_pos])⟩
  · obtain ⟨f, hf, hdist⟩ :=
      PaperLib.Metric.exists_continuous_real_diam_le_of_isMetricRay_nhd hr hnhd
    exact Or.inl ⟨f, hf, fiber_isBounded_and_diam_le hw
      fun x₁ x₂ hx ↦ (hdist x₁ x₂ hx).trans (by linarith [hX.R_pos])⟩
  · obtain ⟨f, hf, hdist⟩ :=
      PaperLib.Metric.exists_continuous_real_diam_le_of_isMetricSegment_nhd hl hnhd
    exact Or.inl ⟨f, hf, fiber_isBounded_and_diam_le hw
      fun x₁ x₂ hx ↦ (hdist x₁ x₂ hx).trans (by linarith [hX.R_pos])⟩
  · rcases PaperLib.Metric.exists_continuous_oneManifold_diam_le_of_isometry_addCircle_nhd
        (by have := hX.R_pos; nlinarith [Real.pi_gt_three]) hφ hnhd with
        ⟨f, hf, hdist⟩ | ⟨r, hr, f, hf, hdist⟩
    · exact Or.inl ⟨f, hf, fiber_isBounded_and_diam_le hw
        fun x₁ x₂ hx ↦ (hdist x₁ x₂ hx).trans (by linarith [hX.R_pos])⟩
    · exact Or.inr ⟨r, hr, f, hf, fiber_isBounded_and_diam_le hw
        fun x₁ x₂ hx ↦ (hdist x₁ x₂ hx).trans (by linarith [hX.R_pos])⟩

/-- **1-Urysohn width of thin spaces**: every nonempty proper geodesic $(R, D)$-thin metric space
has $1$-Urysohn width at most `400000 * R`. -/
theorem IsThinSpace.hasUrysohnWidthLE_one {X : Type u} [MetricSpace X]
    [ProperSpace X] [Nonempty X] [TauCeti.IsGeodesicSpace X]
    {R D : ℝ} (hX : IsThinSpace R D X) :
    PaperLib.Metric.HasUrysohnWidthLE 1 (400000 * R) X := by
  have hw : 0 ≤ 400000 * R := by linarith [hX.R_pos]
  rcases hX.exists_continuous_oneManifold_diam_le with
      ⟨f, hf, hdiam⟩ | ⟨r, hr, f, hf, hdiam⟩
  · exact PaperLib.Metric.hasUrysohnWidthLE_one_of_continuous_real hw hf fun x₁ x₂ hx ↦
      (Metric.dist_le_diam_of_mem (hdiam (f x₁)).1 rfl hx.symm).trans (hdiam (f x₁)).2
  · exact PaperLib.Metric.hasUrysohnWidthLE_one_of_continuous_addCircle hr hw hf fun x₁ x₂ hx ↦
      (Metric.dist_le_diam_of_mem (hdiam (f x₁)).1 rfl hx.symm).trans (hdiam (f x₁)).2

/-- Every nonempty proper geodesic $(R, D)$-thin metric space has bounded $1$-Urysohn width. -/
theorem IsThinSpace.hasBoundedUrysohnWidth_one {X : Type u} [MetricSpace X]
    [ProperSpace X] [Nonempty X] [TauCeti.IsGeodesicSpace X]
    {R D : ℝ} (hX : IsThinSpace R D X) :
    PaperLib.Metric.HasBoundedUrysohnWidth 1 X :=
  ⟨400000 * R, hX.hasUrysohnWidthLE_one⟩

end StructureTheorem

/-! ### Geodesic and thinness properties of `AddCircle` -/

section AddCircleThinSpace

private lemma addCircle_coe_add_period' {P : ℝ} (t : ℝ) :
    ((t + P : ℝ) : AddCircle P) = (t : AddCircle P) := by
  rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]

private lemma addCircle_dist_le_abs' {P u v : ℝ} (hP : 0 < P) :
    dist (u : AddCircle P) (v : AddCircle P) ≤ |u - v| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq]
  have h0 := round_le (P⁻¹ * (u - v)) 0
  rw [Int.cast_zero, sub_zero] at h0
  have hmul := mul_le_mul_of_nonneg_left h0 (abs_nonneg P)
  rwa [← abs_mul, ← abs_mul, mul_sub, mul_inv_cancel_left₀ hP.ne',
    mul_comm P (round _ : ℝ)] at hmul

private lemma addCircle_dist_eq_min' {P u v : ℝ} (hP : 0 < P) (huv : u ≤ v) (hvu : v - u ≤ P) :
    dist (u : AddCircle P) (v : AddCircle P) = min (v - u) (P - (v - u)) := by
  rw [dist_eq_norm, norm_sub_rev, ← QuotientAddGroup.mk_sub]
  rcases le_or_gt (v - u) (P / 2) with hle | hgt
  · rw [(AddCircle.norm_coe_eq_abs_iff P hP.ne').2 (by
      rw [abs_of_pos hP, abs_of_nonneg (sub_nonneg.2 huv)]; exact hle),
      abs_of_nonneg (sub_nonneg.2 huv), min_eq_left (by linarith)]
  · have hcoe : ((v - u : ℝ) : AddCircle P) = ((v - u - P : ℝ) : AddCircle P) := by
      rw [← addCircle_coe_add_period' (P := P) (v - u - P), sub_add_cancel]
    rw [hcoe, (AddCircle.norm_coe_eq_abs_iff P hP.ne').2 (by
      rw [abs_of_pos hP, abs_of_nonpos (by linarith)]; linarith),
      abs_of_nonpos (by linarith), neg_sub, min_eq_right (by linarith)]

/-- Every metric circle `AddCircle P` ($P > 0$) is a geodesic metric space. -/
theorem isGeodesicSpace_addCircle {P : ℝ} (hP : 0 < P) :
    TauCeti.IsGeodesicSpace (AddCircle P) := by
  have : Fact (0 < P) := ⟨hP⟩
  refine ⟨fun x y ↦ ?_⟩
  let d : ℝ := (AddCircle.equivIco P (-P / 2) (y - x) : ℝ)
  have hd_mem : d ∈ Set.Ico (-P / 2) (-P / 2 + P) := (AddCircle.equivIco P (-P / 2) (y - x)).2
  have hd_coe : (d : AddCircle P) = y - x := AddCircle.coe_equivIco (p := P) (a := -P / 2)
  have hd_abs : |d| ≤ P / 2 := abs_le.2 ⟨by linarith [hd_mem.1], by linarith [hd_mem.2]⟩
  have hd_norm : dist x y = |d| := by
    rw [dist_comm, dist_eq_norm, ← hd_coe, (AddCircle.norm_coe_eq_abs_iff P hP.ne').2
      (by rwa [abs_of_pos hP])]
  refine ⟨fun t ↦ x + ((t * d : ℝ) : AddCircle P), by simp, by simp [hd_coe], fun s hs t ht ↦ ?_⟩
  have hst_abs : |(s - t) * d| ≤ P / 2 := by
    rw [abs_mul]
    have hst1 : |s - t| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    exact (mul_le_mul hst1 hd_abs (abs_nonneg d) zero_le_one).trans (by linarith)
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← QuotientAddGroup.mk_sub,
    show s * d - t * d = (s - t) * d by ring,
    (AddCircle.norm_coe_eq_abs_iff P hP.ne').2 (by rwa [abs_of_pos hP]),
    abs_mul, hd_norm]

/-- Every metric circle `AddCircle P` ($P > 0$) is $(R, D)$-thin whenever `0 < D` and
`20 * D ≤ R`. In fact, every interior point of any metric segment has a singleton projection
fiber. -/
theorem isThinSpace_addCircle {P R D : ℝ} (hP : 0 < P) (hD : 0 < D) (h20 : 20 * D ≤ R) :
    IsThinSpace R D (AddCircle P) := by
  have : Fact (0 < P) := ⟨hP⟩
  refine isThinSpace_iff.2 ⟨hD, h20, fun r L hr hL t ht x hx ↦ ?_⟩
  have hR : 0 < R := by linarith
  have hL_pos : 0 < L := by linarith [ht.1, ht.2]
  have hr0_rep : ∃ u₀ : ℝ, (u₀ : AddCircle P) = r 0 := Quot.exists_rep (r 0)
  obtain ⟨u₀, hu₀⟩ := hr0_rep
  have hparam : ∀ s ∈ Set.Icc 0 L, ∃ ds ∈ Set.Ico (-P / 2) (-P / 2 + P),
      r s = ((u₀ + ds : ℝ) : AddCircle P) ∧ |ds| = s := fun s hs ↦ by
    let ds : ℝ := (AddCircle.equivIco P (-P / 2) (r s - r 0) : ℝ)
    have hmem : ds ∈ Set.Ico (-P / 2) (-P / 2 + P) := (AddCircle.equivIco P (-P / 2) _).2
    have hcoe : (ds : AddCircle P) = r s - r 0 := AddCircle.coe_equivIco (p := P) (a := -P / 2)
    have hnorm : |ds| = dist (r 0) (r s) := by
      rw [dist_comm, dist_eq_norm, ← hcoe,
        (AddCircle.norm_coe_eq_abs_iff P hP.ne').2 (by
          rw [abs_of_pos hP]; exact abs_le.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)]
    have hrs : dist (r 0) (r s) = s := by
      rw [hr.dist_eq ⟨le_rfl, hr.nonneg⟩ hs, zero_sub, abs_neg, abs_of_nonneg hs.1]
    exact ⟨ds, hmem, by rw [QuotientAddGroup.mk_add, hu₀, hcoe, add_sub_cancel], hnorm.trans hrs⟩
  obtain ⟨dL, hdL_mem, _, hdL_abs⟩ := hparam L ⟨hr.nonneg, le_rfl⟩
  have hLP : L ≤ P / 2 := by
    rw [← hdL_abs]; exact abs_le.2 ⟨by linarith [hdL_mem.1], by linarith [hdL_mem.2]⟩
  obtain ⟨dm, hdm_mem, hdm_eq, hdm_abs⟩ := hparam (L / 2) ⟨by linarith, by linarith⟩
  let sg : ℝ := if dm = L / 2 then 1 else -1
  have hsg_cases : sg = 1 ∨ sg = -1 := by dsimp [sg]; split_ifs <;> simp
  have hsg_abs : |sg| = 1 := by dsimp [sg]; split_ifs <;> norm_num
  have hrm_eq : r (L / 2) = ((u₀ + sg * (L / 2) : ℝ) : AddCircle P) := by
    rcases abs_eq (by linarith : 0 ≤ L / 2) |>.1 hdm_abs with h1 | h2
    · simp only [sg, h1, ↓reduceIte, one_mul]; rw [hdm_eq, h1]
    · have hne : dm ≠ L / 2 := by linarith
      simp only [sg, hne, ↓reduceIte, neg_one_mul]; rw [hdm_eq, h2]
  have hr_eq : ∀ s ∈ Set.Icc 0 L, r s = ((u₀ + sg * s : ℝ) : AddCircle P) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with hs0_eq | hs0
    · rw [← hs0_eq]; simp [hu₀]
    rcases eq_or_lt_of_le hs.2 with hsL_eq | hsL
    · rw [hsL_eq]
      obtain ⟨dL, -, hdL_eq, hdL_abs⟩ := hparam L ⟨hr.nonneg, le_rfl⟩
      rcases abs_eq hr.nonneg |>.1 hdL_abs with h1 | h2
      · rcases hsg_cases with hsg | hsg
        · rw [hdL_eq, hsg, one_mul, h1]
        · have hd_eq : dist (r (L / 2)) (r L) = L / 2 := by
            rw [hr.dist_eq ⟨by linarith, by linarith⟩ ⟨hr.nonneg, le_rfl⟩,
              show L / 2 - L = -(L / 2) by ring, abs_neg, abs_of_nonneg (by linarith)]
          rw [hrm_eq, hdL_eq, hsg, h1, dist_eq_norm, ← QuotientAddGroup.mk_sub,
            show u₀ + -1 * (L / 2) - (u₀ + L) = -(3 * L / 2) by ring,
            QuotientAddGroup.mk_neg, norm_neg] at hd_eq
          have hP_eq : L = P / 2 := by
            by_contra hlt
            have hlt' : L < P / 2 := lt_of_le_of_ne hLP hlt
            have hnorm_half : ‖((3 * L / 2 : ℝ) : AddCircle P)‖ =
                min (3 * L / 2) (P - 3 * L / 2) := by
              rw [← dist_zero_left, ← QuotientAddGroup.mk_zero]
              simpa only [sub_zero] using addCircle_dist_eq_min' (P := P) (u := 0) (v := 3 * L / 2)
                hP (by linarith) (by linarith)
            rw [hnorm_half] at hd_eq
            rcases min_cases (3 * L / 2) (P - 3 * L / 2) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
          have hper : ((u₀ + (-1 * L) : ℝ) : AddCircle P) = ((u₀ + L : ℝ) : AddCircle P) := by
            rw [show u₀ + L = (u₀ + (-1 * L)) + P by linarith, addCircle_coe_add_period']
          rw [hdL_eq, hsg, hper, h1]
      · rcases hsg_cases with hsg | hsg
        · have hd_eq : dist (r (L / 2)) (r L) = L / 2 := by
            rw [hr.dist_eq ⟨by linarith, by linarith⟩ ⟨hr.nonneg, le_rfl⟩,
              show L / 2 - L = -(L / 2) by ring, abs_neg, abs_of_nonneg (by linarith)]
          rw [hrm_eq, hdL_eq, hsg, h2, dist_eq_norm, ← QuotientAddGroup.mk_sub,
            show u₀ + 1 * (L / 2) - (u₀ + -L) = 3 * L / 2 by ring] at hd_eq
          have hP_eq : L = P / 2 := by
            by_contra hlt
            have hlt' : L < P / 2 := lt_of_le_of_ne hLP hlt
            have hnorm_half : ‖((3 * L / 2 : ℝ) : AddCircle P)‖ =
                min (3 * L / 2) (P - 3 * L / 2) := by
              rw [← dist_zero_left, ← QuotientAddGroup.mk_zero]
              simpa only [sub_zero] using addCircle_dist_eq_min' (P := P) (u := 0) (v := 3 * L / 2)
                hP (by linarith) (by linarith)
            rw [hnorm_half] at hd_eq
            rcases min_cases (3 * L / 2) (P - 3 * L / 2) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
          have hper : ((u₀ + 1 * L : ℝ) : AddCircle P) = ((u₀ + (-L) : ℝ) : AddCircle P) := by
            rw [show u₀ + 1 * L = (u₀ + (-L)) + P by linarith, addCircle_coe_add_period']
          rw [hdL_eq, hsg, hper, h2]
        · rw [hdL_eq, hsg, neg_one_mul, h2]
    · obtain ⟨ds, _, hds_eq, hds_abs⟩ := hparam s hs
      rcases abs_eq hs.1 |>.1 hds_abs with h1 | h2
      · rcases hsg_cases with hsg | hsg
        · rw [hds_eq, hsg, one_mul, h1]
        · exfalso
          have hd_eq : dist (r (L / 2)) (r s) = |L / 2 - s| :=
            hr.dist_eq ⟨by linarith, by linarith⟩ hs
          rw [hrm_eq, hds_eq, hsg, h1, dist_eq_norm, ← QuotientAddGroup.mk_sub,
            show u₀ + -1 * (L / 2) - (u₀ + s) = -(L / 2 + s) by ring,
            QuotientAddGroup.mk_neg, norm_neg] at hd_eq
          have hmin : ‖((L / 2 + s : ℝ) : AddCircle P)‖ = min (L / 2 + s) (P - (L / 2 + s)) := by
            rw [← dist_zero_left, ← QuotientAddGroup.mk_zero]
            simpa only [sub_zero] using addCircle_dist_eq_min' (P := P) (u := 0) (v := L / 2 + s)
              hP (by linarith) (by linarith)
          rw [hmin] at hd_eq
          rcases min_cases (L / 2 + s) (P - (L / 2 + s)) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
            rcases abs_cases (L / 2 - s) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> linarith
      · rcases hsg_cases with hsg | hsg
        · exfalso
          have hd_eq : dist (r (L / 2)) (r s) = |L / 2 - s| :=
            hr.dist_eq ⟨by linarith, by linarith⟩ hs
          rw [hrm_eq, hds_eq, hsg, h2, dist_eq_norm, ← QuotientAddGroup.mk_sub,
            show u₀ + 1 * (L / 2) - (u₀ + -s) = L / 2 + s by ring] at hd_eq
          have hmin : ‖((L / 2 + s : ℝ) : AddCircle P)‖ = min (L / 2 + s) (P - (L / 2 + s)) := by
            rw [← dist_zero_left, ← QuotientAddGroup.mk_zero]
            simpa only [sub_zero] using addCircle_dist_eq_min' (P := P) (u := 0) (v := L / 2 + s)
              hP (by linarith) (by linarith)
          rw [hmin] at hd_eq
          rcases min_cases (L / 2 + s) (P - (L / 2 + s)) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
            rcases abs_cases (L / 2 - s) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> linarith
        · rw [hds_eq, hsg, neg_one_mul, h2]
  have hx_proj : r t ∈ metricProj (r '' Set.Icc 0 L) x := mem_metricProjPreimage_iff.1 hx
  let dx_raw : ℝ := (AddCircle.equivIco P 0 (x - r 0) : ℝ)
  have hdx_raw_mem : dx_raw ∈ Set.Ico 0 P := by
    simpa [zero_add] using (AddCircle.equivIco P 0 (x - r 0)).2
  have hdx_raw_coe : (dx_raw : AddCircle P) = x - r 0 := AddCircle.coe_equivIco (p := P) (a := 0)
  let d : ℝ := if sg = 1 then dx_raw else if dx_raw = 0 then 0 else P - dx_raw
  have hd_mem : d ∈ Set.Ico 0 P := by
    dsimp [d]; split_ifs with h1 h2
    · exact hdx_raw_mem
    · exact ⟨le_rfl, hP⟩
    · have : 0 < dx_raw := lt_of_le_of_ne hdx_raw_mem.1 (Ne.symm h2)
      exact ⟨by linarith [hdx_raw_mem.2], by linarith⟩
  have hd_coe : ((u₀ + sg * d : ℝ) : AddCircle P) = x := by
    rcases hsg_cases with h1 | h1
    · simp only [d, h1, ↓reduceIte, one_mul, QuotientAddGroup.mk_add]
      rw [hu₀, hdx_raw_coe, add_sub_cancel]
    · have hne : sg ≠ 1 := by linarith
      by_cases h2 : dx_raw = 0
      · simp only [d, hne, ↓reduceIte, h2, mul_zero, add_zero]
        have hx0 : x - r 0 = 0 := by rw [← hdx_raw_coe, h2, QuotientAddGroup.mk_zero]
        rw [hu₀, sub_eq_zero.1 hx0]
      · simp only [d, h1, ↓reduceIte, h2]
        norm_num
        rw [AddCircle.coe_period, sub_zero, hu₀, hdx_raw_coe, add_sub_cancel]
  rcases le_or_gt d L with hdL | hdL
  · have hx_mem : x ∈ r '' Set.Icc 0 L :=
      ⟨d, ⟨hd_mem.1, hdL⟩, by rw [hr_eq d ⟨hd_mem.1, hdL⟩, hd_coe]⟩
    rw [infDist_zero_of_mem hx_mem]; exact hD
  · exfalso
    have ht_Icc : t ∈ Set.Icc 0 L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hle_L : dist x (r t) ≤ dist x (r L) :=
      dist_le_of_mem_metricProj hx_proj ⟨L, ⟨hr.nonneg, le_rfl⟩, rfl⟩
    have hle_0 : dist x (r t) ≤ dist x (r 0) :=
      dist_le_of_mem_metricProj hx_proj ⟨0, ⟨le_rfl, hr.nonneg⟩, rfl⟩
    have hdt : dist x (r t) = min (d - t) (P - (d - t)) := by
      rw [← hd_coe, hr_eq t ht_Icc, dist_comm, dist_eq_norm, ← QuotientAddGroup.mk_sub,
        show u₀ + sg * t - (u₀ + sg * d) = -(sg * (d - t)) by ring,
        QuotientAddGroup.mk_neg, norm_neg]
      have hmin : ‖((d - t : ℝ) : AddCircle P)‖ = min (d - t) (P - (d - t)) := by
        rw [← dist_zero_left, ← QuotientAddGroup.mk_zero]
        simpa only [sub_zero] using addCircle_dist_eq_min' (P := P) (u := 0) (v := d - t)
          hP (by linarith [ht.2]) (by linarith [ht.1, hd_mem.2])
      rcases hsg_cases with hsg | hsg
      · rw [hsg, one_mul, hmin]
      · rw [hsg, neg_one_mul, QuotientAddGroup.mk_neg, norm_neg, hmin]
    have hd_L_bound : dist x (r L) ≤ d - L := by
      rw [← hd_coe, hr_eq L ⟨hr.nonneg, le_rfl⟩]
      refine (addCircle_dist_le_abs' hP).trans ?_
      rw [show u₀ + sg * d - (u₀ + sg * L) = sg * (d - L) by ring, abs_mul, hsg_abs, one_mul,
        abs_of_pos (by linarith)]
    have hd_0_bound : dist x (r 0) ≤ P - d := by
      rw [← hd_coe, hr_eq 0 ⟨le_rfl, hr.nonneg⟩]
      have hper : ((u₀ + sg * d : ℝ) : AddCircle P) = ((u₀ + sg * (d - P) : ℝ) : AddCircle P) := by
        rcases hsg_cases with hsg | hsg
        · rw [hsg, one_mul, one_mul, show u₀ + d = (u₀ + (d - P)) + P by ring,
            addCircle_coe_add_period']
        · rw [hsg, show u₀ + -1 * (d - P) = (u₀ + -1 * d) + P by ring,
            addCircle_coe_add_period']
      rw [hper]
      refine (addCircle_dist_le_abs' hP).trans ?_
      rw [show u₀ + sg * (d - P) - (u₀ + sg * 0) = sg * (d - P) by ring, abs_mul, hsg_abs,
        one_mul, abs_of_neg (by linarith [hd_mem.2]), neg_sub]
    rw [hdt] at hle_L hle_0
    rcases min_cases (d - t) (P - (d - t)) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith [ht.1, ht.2]

end AddCircleThinSpace

/-! ### `[Nontrivial]` `AddCircle` and metric-covering witnesses -/

section Witnesses

private lemma eVariationOn_eq_of_edist_eq {α E F : Type*} [LinearOrder α]
    [PseudoEMetricSpace E] [PseudoEMetricSpace F] {f : α → E} {g : α → F} {s : Set α}
    (h : ∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) = edist (g x) (g y)) :
    eVariationOn f s = eVariationOn g s := by
  dsimp only [eVariationOn]
  congr 1 with p : 1
  congr 1 with i : 1
  exact h _ (p.snd.prop.2 (i + 1)) _ (p.snd.prop.2 i)

private lemma eVariationOn_addCircle_coe {P : ℝ} (hP : 0 < P) {γ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hγ : ContinuousOn γ (Set.Icc a b)) :
    eVariationOn ((fun x : ℝ ↦ (x : AddCircle P)) ∘ γ) (Set.Icc a b) =
      eVariationOn γ (Set.Icc a b) := by
  have : Fact (0 < P) := ⟨hP⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [Set.Icc_self]
  have huc : UniformContinuousOn γ (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hγ
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (P / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, Nat.cast_zero] at hN
    exact absurd hN (not_lt.2 (div_nonneg (sub_nonneg.2 hab) hδ_pos.le))
  let step : ℝ := (b - a) / (N : ℝ)
  have hstep_pos : 0 < step := div_pos (sub_pos.2 hlt) (Nat.cast_pos.2 hN_pos)
  have hstep_lt : step < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.2 hN_pos)]
    exact ((div_lt_iff₀ hδ_pos).1 hN).trans_eq (mul_comm δ (N : ℝ)).symm
  let t : ℕ → ℝ := fun k ↦ a + (k : ℝ) * step
  have ht_mono : ∀ k, t k ≤ t (k + 1) := fun k ↦ by
    dsimp [t]; push_cast; linarith
  have ht_sub : ∀ k, k ≤ N → t k ∈ Set.Icc a b := fun k hk ↦ by
    dsimp [t]
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hstep_pos.le), ?_⟩
    have hmul : (k : ℝ) * step ≤ (N : ℝ) * step :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hstep_pos.le
    have hN_eq : (N : ℝ) * step = b - a := mul_div_cancel₀ (b - a) (Nat.cast_pos.2 hN_pos).ne'
    linarith
  have hsub_eq : ∀ k, k < N →
      eVariationOn ((fun x : ℝ ↦ (x : AddCircle P)) ∘ γ) (Set.Icc (t k) (t (k + 1))) =
        eVariationOn γ (Set.Icc (t k) (t (k + 1))) := fun k hk ↦ by
    refine eVariationOn_eq_of_edist_eq fun u hu v hv ↦ ?_
    have hu_Icc : u ∈ Set.Icc a b :=
      ⟨(ht_sub k hk.le).1.trans hu.1, hu.2.trans (ht_sub (k + 1) hk).2⟩
    have hv_Icc : v ∈ Set.Icc a b :=
      ⟨(ht_sub k hk.le).1.trans hv.1, hv.2.trans (ht_sub (k + 1) hk).2⟩
    have huv_dist : dist u v < δ := by
      rw [Real.dist_eq, abs_lt]
      have hdiff : t (k + 1) - t k = step := by dsimp [t]; push_cast; ring
      exact ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
    have hγ_dist : |γ u - γ v| ≤ P / 2 :=
      (hδ u hu_Icc v hv_Icc huv_dist).le.trans' (by rw [Real.dist_eq])
    change edist ((γ u : ℝ) : AddCircle P) ((γ v : ℝ) : AddCircle P) = edist (γ u) (γ v)
    rw [edist_dist, edist_dist, dist_eq_norm, ← QuotientAddGroup.mk_sub,
      (AddCircle.norm_coe_eq_abs_iff P hP.ne').2 (by rwa [abs_of_pos hP]), Real.dist_eq]
  have hind : ∀ k ≤ N,
      eVariationOn ((fun x : ℝ ↦ (x : AddCircle P)) ∘ γ) (Set.Icc a (t k)) =
        eVariationOn γ (Set.Icc a (t k)) := fun k ↦ by
    induction k with
    | zero => intro _; simp [t]
    | succ m ih =>
      intro hm
      have h1 := eVariationOn.Icc_add_Icc ((fun x : ℝ ↦ (x : AddCircle P)) ∘ γ)
        (s := Set.univ) (ht_sub m (Nat.le_of_succ_le hm)).1 (ht_mono m) (Set.mem_univ _)
      have h2 := eVariationOn.Icc_add_Icc γ
        (s := Set.univ) (ht_sub m (Nat.le_of_succ_le hm)).1 (ht_mono m) (Set.mem_univ _)
      simp only [Set.univ_inter] at h1 h2
      rw [← h1, ← h2, ih (Nat.le_of_succ_le hm), hsub_eq m (Nat.lt_of_succ_le hm)]
  have htN : t N = b := by
    dsimp [t, step]
    rw [mul_div_cancel₀ (b - a) (Nat.cast_pos.2 hN_pos).ne', add_sub_cancel]
  rw [← htN]
  exact hind N le_rfl

/-- `[Nontrivial]` circle-case witness: `AddCircle (100 : ℝ)` is a nontrivial compact geodesic
`(1, 1 / 20)`-thin metric space with `1`-Urysohn width at most `400000` and bounded $1$-Urysohn
width. -/
theorem addCircle_structure_witness :
    Nontrivial (AddCircle (100 : ℝ)) ∧ CompactSpace (AddCircle (100 : ℝ)) ∧
      TauCeti.IsGeodesicSpace (AddCircle (100 : ℝ)) ∧
      IsThinSpace 1 (1 / 20) (AddCircle (100 : ℝ)) ∧
      PaperLib.Metric.HasUrysohnWidthLE 1 (400000 : ℝ) (AddCircle (100 : ℝ)) ∧
      PaperLib.Metric.HasBoundedUrysohnWidth 1 (AddCircle (100 : ℝ)) := by
  have : Fact ((0 : ℝ) < 100) := ⟨by norm_num⟩
  have hnt : Nontrivial (AddCircle (100 : ℝ)) := by
    refine ⟨(0 : AddCircle (100 : ℝ)), ((50 : ℝ) : AddCircle (100 : ℝ)), fun h ↦ ?_⟩
    have hd : dist (0 : AddCircle (100 : ℝ)) ((50 : ℝ) : AddCircle (100 : ℝ)) = 0 := by
      rw [h, dist_self]
    rw [dist_zero_left, ← show ((100 / 2 : ℝ) : AddCircle (100 : ℝ)) =
      ((50 : ℝ) : AddCircle (100 : ℝ)) by norm_num, AddCircle.norm_half_period_eq] at hd
    norm_num at hd
  have hgeo := isGeodesicSpace_addCircle (P := 100) (by norm_num)
  have hthin := isThinSpace_addCircle (P := 100) (R := 1) (D := 1 / 20)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hnt, inferInstance, hgeo, hthin,
    by simpa using hthin.hasUrysohnWidthLE_one, hthin.hasBoundedUrysohnWidth_one⟩

/-- `[Nontrivial]` covering-dichotomy and infinite-order loop witness: the universal covering
`(↑) : ℝ → AddCircle (100 : ℝ)` with deck group `Multiplicative (AddSubgroup.zmultiples (100 : ℝ))`
realizes `IsThinSpace.infinite_deck_iff_compactSpace_and_noncompactSpace` and
`IsThinSpace.dist_loop_lt_of_infinite_order`. -/
theorem real_covering_addCircle_witness :
    let Γ := Multiplicative (AddSubgroup.zmultiples (100 : ℝ))
    Infinite Γ ∧ CompactSpace (AddCircle (100 : ℝ)) ∧ NoncompactSpace ℝ ∧
      (∀ x : AddCircle (100 : ℝ),
        Metric.infDist x ((fun t : ℝ ↦ (t : AddCircle (100 : ℝ))) '' Set.Icc 0 100) <
          10 * (200 * max (1 : ℝ) 1)) := by
  have : Fact ((0 : ℝ) < 100) := ⟨by norm_num⟩
  let Γ := Multiplicative (AddSubgroup.zmultiples (100 : ℝ))
  let val (z : Γ) : ℝ := ((Multiplicative.toAdd z : AddSubgroup.zmultiples (100 : ℝ)) : ℝ)
  have h_iso : IsIsometricSMul Γ ℝ := ⟨fun g ↦ Isometry.of_dist_eq fun x y ↦ by
    change dist (val g + x) (val g + y) = dist x y
    simp [Real.dist_eq]⟩
  have h_pd : ProperlyDiscontinuousSMul Γ ℝ := ⟨fun {K L} hK hL ↦ by
    obtain ⟨M, hM⟩ := (hK.union hL).isBounded.subset_closedBall (0 : ℝ)
    let N : ℤ := ⌈2 * max M 0 / 100⌉
    let embed : ℤ → Γ := fun k ↦ Multiplicative.ofAdd ⟨k • (100 : ℝ), k, rfl⟩
    refine ((Set.finite_Icc (-N) N).image embed).subset ?_
    rintro g ⟨y, ⟨x, hxK, rfl⟩, hyL⟩
    have hxM : |x| ≤ max M 0 :=
      (show |x| ≤ M by
        simpa only [Real.dist_eq, sub_zero] using Metric.mem_closedBall.1 (hM (Or.inl hxK))).trans
        (le_max_left M 0)
    have hyM : |g • x| ≤ max M 0 :=
      (show |g • x| ≤ M by
        simpa only [Real.dist_eq, sub_zero] using Metric.mem_closedBall.1 (hM (Or.inr hyL))).trans
        (le_max_left M 0)
    have hg_abs : |val g| ≤ 2 * max M 0 := by
      have hgx : (g • x : ℝ) = val g + x := rfl
      have : val g = g • x - x := by linarith
      rw [this]
      exact (abs_sub _ _).trans (by linarith)
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (Multiplicative.toAdd g).2
    have hk_eq : (k : ℝ) * 100 = val g := by simpa [val, zsmul_eq_mul] using hk
    have hk_abs : |(k : ℝ)| ≤ 2 * max M 0 / 100 := by
      rw [← hk_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)] at hg_abs
      linarith
    have hk_le_N : |k| ≤ N := by
      have hN : 2 * max M 0 / 100 ≤ (N : ℝ) := Int.le_ceil _
      exact Int.cast_le (R := ℝ).1 (by push_cast; exact hk_abs.trans hN)
    refine ⟨k, abs_le.1 hk_le_N, ?_⟩
    exact Equiv.injective Multiplicative.toAdd (Subtype.ext (by simpa [embed] using hk))⟩
  have hp : IsQuotientCoveringMap ((↑) : ℝ → AddCircle (100 : ℝ)) Γ :=
    (AddCircle.isAddQuotientCoveringMap_coe (100 : ℝ)).toMultiplicative _
  have hp_lip : LipschitzWith 1 ((↑) : ℝ → AddCircle (100 : ℝ)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      exact addCircle_dist_le_abs' (by norm_num)
  have hp_len : ∀ (γLift : ℝ → ℝ) (a b : ℝ), a ≤ b → ContinuousOn γLift (Set.Icc a b) →
      eVariationOn (((↑) : ℝ → AddCircle (100 : ℝ)) ∘ γLift) (Set.Icc a b) =
        eVariationOn γLift (Set.Icc a b) :=
    fun _ _ _ hab hγ ↦ eVariationOn_addCircle_coe (by norm_num) hab hγ
  have hX := isThinSpace_addCircle (P := 100) (R := 1) (D := 1 / 20)
    (by norm_num) (by norm_num) (by norm_num)
  have hXtilde := isThinSpace_real (R := 1) (D := 1 / 20) (by norm_num) (by norm_num)
  have hgeo := isGeodesicSpace_addCircle (P := 100) (by norm_num)
  have hinf : Infinite Γ :=
    (hX.infinite_deck_iff_compactSpace_and_noncompactSpace hXtilde hp hp_lip hp_len).2
      ⟨inferInstance, inferInstance⟩
  let g : Γ := Multiplicative.ofAdd ⟨(100 : ℝ), AddSubgroup.mem_zmultiples 100⟩
  have hg_ord : orderOf g = 0 := orderOf_eq_zero_iff'.2 fun n hn hgn ↦ by
    have hadd : (n : ℝ) * 100 = 0 := by
      have h0 := congrArg val hgn
      simpa [val, g, nsmul_eq_mul] using h0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    linarith
  have hγ_bv : BoundedVariationOn (fun t : ℝ ↦ (t : AddCircle (100 : ℝ))) (Set.Icc 0 100) := by
    change eVariationOn (((↑) : ℝ → AddCircle (100 : ℝ)) ∘ id) (Set.Icc 0 100) ≠ ⊤
    rw [hp_len id 0 100 (by norm_num) continuousOn_id, eVariationOn_id_Icc]
    exact ENNReal.coe_ne_top
  have hloop := hX.dist_loop_lt_of_infinite_order hXtilde hp hp_lip hp_len (Lγ := 100)
    (by norm_num) hp_lip.continuous.continuousOn hγ_bv continuousOn_id
    (fun _ _ ↦ rfl) (g := g) (by
      change (100 : ℝ) = val g + 0
      simp [val, g]) hg_ord
  exact ⟨hinf, inferInstance, inferInstance, hloop⟩

end Witnesses

end Metric
