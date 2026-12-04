module

public import PaperLib.Analysis.Convex.StarCone.Basic
public import Mathlib.Analysis.Convex.Star

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# $\ell^1$ Star-Shaped Domains, Uniform Inward Cone Coverings, and Monomial Monotonicity

Topic umbrella re-exporting `PaperLib.Analysis.Convex.StarCone.Basic` and developing the core
geometry of $\ell^1$-star-shaped domains in $\mathbb{R}^\iota$ and $\mathbb{R}_+^\iota$:

1. **Star-convexity from an $\ell^1$ ball and uniform inward cone coverings**:
   `StarCone.IsStarConvexFromBall`, inward open-ball inclusion
   `StarCone.IsStarConvexFromBall.inward_l1Ball_subset_of_mem_closure`, quantitative shrinkage
   distance bounds `StarCone.IsStarConvexFromBall.exists_inward_shrink_dist_le`, local
   constant-direction cone bounds `StarCone.IsStarConvexFromBall.local_cone_l1Ball_subset`,
   finite uniform inward cone coverings `StarCone.IsStarConvexFromBall.exists_finite_cone_cover`,
   preservation under expansions and ambient shrinkages, and contraction of $\delta$-expansions
   into the interior.
2. **Inward monomial positivity, superadditivity, and monotonicity**: `StarCone.monomial`,
   superadditivity `StarCone.monomial_add_ge`, inward convex-combination lower bounds
   `StarCone.monomial_inward_ge`, strict positive lower bounds
   `StarCone.monomial_inward_pos_lower_bound`, and monotonicity along inward segments.
3. **Sharpness counterexamples and non-vacuity witnesses**: `StarCone.unitCube`, the planar
   unit-square corner sharpness bound `StarCone.two_mul_le_l1Dist_ones_of_mem_l1Shrink_unitSquare`,
   and the non-star-convex union of two disjoint balls
   `StarCone.not_isStarConvexFromBall_twoDisjointBalls`.

## Main declarations

* `StarCone.IsStarConvexFromBall`, `StarCone.isStarConvexFromBall_def`,
  `StarCone.isStarConvexFromBall_iff`, `StarCone.IsStarConvexFromBall.of_convex`,
  `StarCone.IsStarConvexFromBall.inward_l1Ball_subset`,
  `StarCone.IsStarConvexFromBall.inward_l1Ball_subset_of_mem_closure`,
  `StarCone.IsStarConvexFromBall.inward_mem_l1InteriorShrink`,
  `StarCone.IsStarConvexFromBall.exists_inward_shrink_dist_le`,
  `StarCone.IsStarConvexFromBall.exists_inward_l1Shrink_dist_le`,
  `StarCone.IsStarConvexFromBall.local_cone_l1Ball_subset`,
  `StarCone.IsStarConvexFromBall.local_cone_dist_ge`,
  `StarCone.IsStarConvexFromBall.exists_finite_cone_cover`,
  `StarCone.IsStarConvexFromBall.l1NbhdIn`, `StarCone.IsStarConvexFromBall.l1Nbhd`,
  `StarCone.IsStarConvexFromBall.l1NbhdIn_radius_add`,
  `StarCone.IsStarConvexFromBall.inward_l1Ball_subset_of_mem_l1NbhdIn`,
  `StarCone.IsStarConvexFromBall.inward_mem_interior_of_mem_l1NbhdIn`,
  `StarCone.IsStarConvexFromBall.exists_inward_from_l1Nbhd_dist_le`,
  `StarCone.IsStarConvexFromBall.l1InteriorShrink`,
  `StarCone.IsStarConvexFromBall.starConvex_l1InteriorShrink`,
  `StarCone.IsStarConvexFromBall.add_smul_mem_l1InteriorShrink`.
* `StarCone.monomial`, `StarCone.inward_coord_ge`, `StarCone.inward_mem_posOrthant`,
  `StarCone.monomial_add_ge`, `StarCone.monomial_inward_ge_left`, `StarCone.monomial_inward_ge`,
  `StarCone.monomial_inward_pos_lower_bound`, `StarCone.monomial_le_monomial_inward_of_le`,
  `StarCone.monomial_le_monomial_inward_of_small`.
* `StarCone.unitCube`, `StarCone.isStarConvexFromBall_unitCube`,
  `StarCone.half_mem_l1InteriorShrink_unitCube`,
  `StarCone.coord_le_one_sub_of_mem_l1Shrink_unitCube`,
  `StarCone.card_mul_le_l1Dist_ones_of_mem_l1Shrink_unitCube`,
  `StarCone.two_mul_le_l1Dist_ones_of_mem_l1Shrink_unitSquare`,
  `StarCone.two_mul_le_l1Dist_ones_of_mem_l1InteriorShrink_unitSquare`,
  `StarCone.twoDisjointBalls`, `StarCone.not_isStarConvexFromBall_twoDisjointBalls`.
-/

@[expose] public section

namespace StarCone

open PaperLib.StarCone

/-! ### 1. Star-Convexity from an $\ell^1$ Ball and Uniform Inward Cone Coverings -/

section StarConvexBall

variable {ι : Type*} [Fintype ι]

/-- A set `D : Set (ι → ℝ)` is *star-shaped from the open $\ell^1$ ball* `l1Ball x₀ r₀` if
`0 < r₀`, `l1Ball x₀ r₀ ⊆ D`, and `D` is star-convex from every point `y ∈ l1Ball x₀ r₀`. -/
def IsStarConvexFromBall (D : Set (ι → ℝ)) (x₀ : ι → ℝ) (r₀ : ℝ) : Prop :=
  0 < r₀ ∧ l1Ball x₀ r₀ ⊆ D ∧ ∀ y ∈ l1Ball x₀ r₀, StarConvex ℝ y D

/-- Definitional expansion of `StarCone.IsStarConvexFromBall`. -/
theorem isStarConvexFromBall_def (D : Set (ι → ℝ)) (x₀ : ι → ℝ) (r₀ : ℝ) :
    IsStarConvexFromBall D x₀ r₀ ↔
      0 < r₀ ∧ l1Ball x₀ r₀ ⊆ D ∧ ∀ y ∈ l1Ball x₀ r₀, StarConvex ℝ y D := Iff.rfl

/-- Parameterized segment characterization of `StarCone.IsStarConvexFromBall`. -/
theorem isStarConvexFromBall_iff {D : Set (ι → ℝ)} {x₀ : ι → ℝ} {r₀ : ℝ} :
    IsStarConvexFromBall D x₀ r₀ ↔
      0 < r₀ ∧ l1Ball x₀ r₀ ⊆ D ∧
        ∀ y ∈ l1Ball x₀ r₀, ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ D := by
  constructor
  · rintro ⟨hr₀, hsub, hstar⟩
    refine ⟨hr₀, hsub, fun y hy x hx t ht ↦ ?_⟩
    simpa only [add_comm] using hstar y hy hx ht.1 (sub_nonneg.mpr ht.2) (by ring)
  · rintro ⟨hr₀, hsub, hseg⟩
    refine ⟨hr₀, hsub, fun y hy x hx a b ha hb hab ↦ ?_⟩
    rw [show b = 1 - a by linarith, add_comm]
    exact hseg y hy x hx a ⟨ha, by linarith⟩

namespace IsStarConvexFromBall

variable {D : Set (ι → ℝ)} {x₀ : ι → ℝ} {r₀ : ℝ}

/-- The radius of the star-center ball is positive. -/
theorem radius_pos (h : IsStarConvexFromBall D x₀ r₀) : 0 < r₀ := h.1

/-- The star-center open $\ell^1$ ball is contained in `D`. -/
theorem ball_subset (h : IsStarConvexFromBall D x₀ r₀) : l1Ball x₀ r₀ ⊆ D := h.2.1

/-- The center `x₀` belongs to `D`. -/
theorem center_mem (h : IsStarConvexFromBall D x₀ r₀) : x₀ ∈ D :=
  h.ball_subset (mem_l1Ball_self h.radius_pos)

/-- `D` is star-convex from every point of `l1Ball x₀ r₀`. -/
theorem starConvex (h : IsStarConvexFromBall D x₀ r₀) {y : ι → ℝ} (hy : y ∈ l1Ball x₀ r₀) :
    StarConvex ℝ y D :=
  h.2.2 y hy

/-- `D` is star-convex from the center `x₀`. -/
theorem starConvex_center (h : IsStarConvexFromBall D x₀ r₀) : StarConvex ℝ x₀ D :=
  h.starConvex (mem_l1Ball_self h.radius_pos)

/-- Explicit segment membership for `IsStarConvexFromBall`. -/
theorem convexComb_mem (h : IsStarConvexFromBall D x₀ r₀) {y x : ι → ℝ}
    (hy : y ∈ l1Ball x₀ r₀) (hx : x ∈ D) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) • x + t • y ∈ D :=
  (isStarConvexFromBall_iff.mp h).2.2 y hy x hx t ht

/-- Any convex set containing an open $\ell^1$ ball of positive radius is star-convex from it. -/
theorem of_convex (hD : Convex ℝ D) (hr₀ : 0 < r₀) (hsub : l1Ball x₀ r₀ ⊆ D) :
    IsStarConvexFromBall D x₀ r₀ :=
  ⟨hr₀, hsub, fun _ hy ↦ hD.starConvex (hsub hy)⟩

/-- Monotonicity with respect to a smaller open $\ell^1$ ball inside `l1Ball x₀ r₀`. -/
theorem mono_ball (h : IsStarConvexFromBall D x₀ r₀) {x₁ : ι → ℝ} {r₁ : ℝ}
    (hr₁ : 0 < r₁) (hsub : l1Ball x₁ r₁ ⊆ l1Ball x₀ r₀) :
    IsStarConvexFromBall D x₁ r₁ :=
  ⟨hr₁, hsub.trans h.ball_subset, fun _ hy ↦ h.starConvex (hsub hy)⟩

/-- **Inward $\ell^1$-cone ball inclusion (points of `D`)**: for any `x ∈ D` and `t ∈ (0, 1]`,
moving `x` fraction `t` toward `x₀` yields an open $\ell^1$ ball of radius `t * r₀` inside `D`. -/
theorem inward_l1Ball_subset (h : IsStarConvexFromBall D x₀ r₀) {x : ι → ℝ} (hx : x ∈ D)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    l1Ball ((1 - t) • x + t • x₀) (t * r₀) ⊆ D := fun w hw ↦ by
  let z : ι → ℝ := (1 - t) • x + t • x₀
  let y : ι → ℝ := x₀ + t⁻¹ • (w - z)
  have ht_pos : 0 < t := ht.1
  have hy_ball : y ∈ l1Ball x₀ r₀ := by
    rw [mem_l1Ball, l1Dist_comm, l1Dist_def, show y - x₀ = t⁻¹ • (w - z) by simp [y],
      l1Norm_smul, abs_of_pos (inv_pos.mpr ht_pos)]
    have hw' : l1Norm (w - z) < t * r₀ := by rw [← l1Dist_def, l1Dist_comm]; exact hw
    calc
      t⁻¹ * l1Norm (w - z) < t⁻¹ * (t * r₀) := mul_lt_mul_of_pos_left hw' (inv_pos.mpr ht_pos)
      _ = r₀ := inv_mul_cancel_left₀ ht_pos.ne' r₀
  have hw_eq : (1 - t) • x + t • y = w := by
    ext i
    simp only [y, z, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [ht_pos.ne']
    ring
  rw [← hw_eq]
  exact h.convexComb_mem hy_ball hx ⟨le_of_lt ht.1, ht.2⟩

/-- **Inward $\ell^1$-cone ball inclusion (closure points)**: for every `x ∈ closure D` and
`t ∈ (0, 1]`, the open $\ell^1$ ball of radius `t * r₀` around `(1 - t) • x + t • x₀` lies
entirely inside `D`. -/
theorem inward_l1Ball_subset_of_mem_closure (h : IsStarConvexFromBall D x₀ r₀)
    {x : ι → ℝ} (hx : x ∈ closure D) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    l1Ball ((1 - t) • x + t • x₀) (t * r₀) ⊆ D := fun w hw ↦ by
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simp only [sub_self, zero_smul, one_smul, zero_add, one_mul] at hw
    exact h.ball_subset hw
  · have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
    let z : ι → ℝ := (1 - t) • x + t • x₀
    let ε : ℝ := t * r₀ - l1Dist z w
    have hε : 0 < ε := sub_pos.mpr hw
    obtain ⟨x', hx'ball, hx'D⟩ :=
      (mem_closure_iff_nhds.mp hx) _ (l1Ball_mem_nhds x (div_pos hε h1t_pos))
    let z' : ι → ℝ := (1 - t) • x' + t • x₀
    have hw_z' : w ∈ l1Ball z' (t * r₀) := by
      rw [mem_l1Ball]
      have hzz' : l1Dist z' z = (1 - t) * l1Dist x' x := by
        rw [l1Dist_def, l1Dist_def]
        have hdiff : z' - z = (1 - t) • (x' - x) := by
          ext i; simp only [z', z, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hdiff, l1Norm_smul, abs_of_pos h1t_pos]
      have htri := l1Dist_triangle z' z w
      have hmul : (1 - t) * l1Dist x x' < ε := by
        calc
          (1 - t) * l1Dist x x' < (1 - t) * (ε / (1 - t)) :=
            mul_lt_mul_of_pos_left (mem_l1Ball.mp hx'ball) h1t_pos
          _ = ε := mul_div_cancel₀ ε h1t_pos.ne'
      rw [hzz', l1Dist_comm x' x] at htri
      dsimp [ε] at hmul
      linarith
    exact h.inward_l1Ball_subset hx'D ht hw_z'

/-- Every inward cone ball around `(1 - t) • x + t • x₀` for `x ∈ closure D` lies in
`interior D`. -/
theorem inward_l1Ball_subset_interior_of_mem_closure (h : IsStarConvexFromBall D x₀ r₀)
    {x : ι → ℝ} (hx : x ∈ closure D) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    l1Ball ((1 - t) • x + t • x₀) (t * r₀) ⊆ interior D :=
  l1Ball_subset_interior (h.inward_l1Ball_subset_of_mem_closure hx ht)

/-- Star-convexity from an $\ell^1$ ball is preserved under topological closure. -/
protected theorem closure (h : IsStarConvexFromBall D x₀ r₀) :
    IsStarConvexFromBall (closure D) x₀ r₀ := by
  refine ⟨h.radius_pos, h.ball_subset.trans subset_closure, fun y hy x hx a b ha hb hab ↦ ?_⟩
  have hcont : Continuous (fun z : ι → ℝ ↦ a • y + b • z) :=
    continuous_const.add (continuous_id.const_smul b)
  have hmem : a • y + b • x ∈ closure ((fun z : ι → ℝ ↦ a • y + b • z) '' D) :=
    image_closure_subset_closure_image hcont ⟨x, hx, rfl⟩
  exact closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact h.starConvex hy hz ha hb hab) hmem

/-- Star-convexity from an $\ell^1$ ball is preserved under topological interior. -/
protected theorem interior (h : IsStarConvexFromBall D x₀ r₀) :
    IsStarConvexFromBall (interior D) x₀ r₀ := by
  rw [isStarConvexFromBall_iff]
  refine ⟨h.radius_pos, l1Ball_subset_interior h.ball_subset, fun y hy x hx t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simpa using hx
  · have hr' : 0 < r₀ - l1Dist x₀ y := sub_pos.mpr hy
    have hsub : l1Ball y (r₀ - l1Dist x₀ y) ⊆ l1Ball x₀ r₀ :=
      l1Ball_subset_l1Ball_of_dist_add_le (by linarith)
    exact mem_interior_of_l1Ball_subset (mul_pos ht_pos hr')
      ((h.mono_ball hr' hsub).inward_l1Ball_subset (interior_subset hx) ⟨ht_pos, ht.2⟩)

/-- Moving `x ∈ closure D` fraction `δ / r₀` toward `x₀` lands in `l1InteriorShrink D δ`. -/
theorem inward_mem_l1InteriorShrink (h : IsStarConvexFromBall D x₀ r₀) {x : ι → ℝ}
    (hx : x ∈ closure D) {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r₀) :
    (1 - δ / r₀) • x + (δ / r₀) • x₀ ∈ PaperLib.StarCone.l1InteriorShrink D δ := by
  have hr₀ : 0 < r₀ := h.radius_pos
  have ht : δ / r₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hδ hr₀, (div_le_one hr₀).mpr hδr⟩
  have hball : l1Ball ((1 - δ / r₀) • x + (δ / r₀) • x₀) δ ⊆ D := by
    simpa only [div_mul_cancel₀ δ hr₀.ne'] using h.inward_l1Ball_subset_of_mem_closure hx ht
  exact ⟨hball (mem_l1Ball_self hδ), hball⟩

/-- **Quantitative shrinkage distance bound (ambient shrinkage)**: if `D` is $\ell^1$-bounded by `R`
around `x₀`, then every `x ∈ closure D` lies within $\ell^1$ distance `(R / r₀) * δ` of a point in
`l1InteriorShrink D δ`. -/
theorem exists_inward_shrink_dist_le (h : IsStarConvexFromBall D x₀ r₀) {R : ℝ}
    (hR : ∀ y ∈ D, l1Dist y x₀ ≤ R) {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r₀)
    {x : ι → ℝ} (hx : x ∈ closure D) :
    ∃ z ∈ PaperLib.StarCone.l1InteriorShrink D δ, l1Dist z x ≤ (R / r₀) * δ := by
  have hr₀ : 0 < r₀ := h.radius_pos
  have hxR : l1Dist x x₀ ≤ R := by
    have hsub : closure D ⊆ l1ClosedBall x₀ R :=
      closure_minimal (fun y hy ↦ by rw [mem_l1ClosedBall, l1Dist_comm]; exact hR y hy)
        (isClosed_l1ClosedBall x₀ R)
    rw [l1Dist_comm]
    exact hsub hx
  refine ⟨(1 - δ / r₀) • x + (δ / r₀) • x₀, h.inward_mem_l1InteriorShrink hx hδ hδr, ?_⟩
  rw [l1Dist_smul_convex, abs_of_pos (div_pos hδ hr₀), l1Dist_comm]
  calc
    δ / r₀ * l1Dist x x₀ ≤ δ / r₀ * R := mul_le_mul_of_nonneg_left hxR (div_pos hδ hr₀).le
    _ = (R / r₀) * δ := by ring

/-- **Quantitative shrinkage distance bound (relative-orthant shrinkage)**: corollary of
`exists_inward_shrink_dist_le` for `l1Shrink D δ`. -/
theorem exists_inward_l1Shrink_dist_le (h : IsStarConvexFromBall D x₀ r₀) {R : ℝ}
    (hR : ∀ y ∈ D, l1Dist y x₀ ≤ R) {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r₀)
    {x : ι → ℝ} (hx : x ∈ closure D) :
    ∃ z ∈ l1Shrink D δ, l1Dist z x ≤ (R / r₀) * δ :=
  let ⟨z, hz, hdist⟩ := h.exists_inward_shrink_dist_le hR hδ hδr hx
  ⟨z, l1InteriorShrink_subset_l1Shrink D δ hz, hdist⟩

/-- **Local constant-direction inward cone lemma**: fixing a reference center `c`, the single
direction `v = R⁻¹ • (x₀ - c)` pushes every `x ∈ closure D` with `l1Dist x c ≤ ρ` (`ρ < r₀`)
strictly into `D` with an open $\ell^1$ ball of radius `((r₀ - ρ) / R) * s` for all
`s ∈ (0, R]`. -/
theorem local_cone_l1Ball_subset (h : IsStarConvexFromBall D x₀ r₀) {c x : ι → ℝ} {R ρ s : ℝ}
    (hR : 0 < R) (hρ : ρ < r₀) (hx : x ∈ closure D) (hxc : l1Dist x c ≤ ρ)
    (hs : s ∈ Set.Ioc (0 : ℝ) R) :
    l1Ball (x + s • (R⁻¹ • (x₀ - c))) (((r₀ - ρ) / R) * s) ⊆ D := by
  let y₀ : ι → ℝ := x₀ + (x - c)
  have hy₀_dist : l1Dist x₀ y₀ ≤ ρ := by
    rw [l1Dist_comm, l1Dist_def, show y₀ - x₀ = x - c by simp [y₀], ← l1Dist_def]
    exact hxc
  have hr' : 0 < r₀ - ρ := sub_pos.mpr hρ
  have hsub : l1Ball y₀ (r₀ - ρ) ⊆ l1Ball x₀ r₀ :=
    l1Ball_subset_l1Ball_of_dist_add_le (by linarith)
  have ht : s / R ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hs.1 hR, (div_le_one hR).mpr hs.2⟩
  have hpt : x + s • (R⁻¹ • (x₀ - c)) = (1 - s / R) • x + (s / R) • y₀ := by
    ext i
    simp only [y₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hR.ne']
    ring
  rw [hpt, show ((r₀ - ρ) / R) * s = (s / R) * (r₀ - ρ) by ring]
  exact (h.mono_ball hr' hsub).inward_l1Ball_subset_of_mem_closure hx ht

/-- Complement-distance form of `local_cone_l1Ball_subset` in both $\ell^1$ and supremum metrics. -/
theorem local_cone_dist_ge (h : IsStarConvexFromBall D x₀ r₀) {c x w : ι → ℝ} {R ρ s : ℝ}
    (hR : 0 < R) (hρ : ρ < r₀) (hx : x ∈ closure D) (hxc : l1Dist x c ≤ ρ)
    (hs : s ∈ Set.Ioc (0 : ℝ) R) (hw : w ∉ D) :
    ((r₀ - ρ) / R) * s ≤ l1Dist (x + s • (R⁻¹ • (x₀ - c))) w ∧
      ((r₀ - ρ) / R) * s ≤ (Fintype.card ι : ℝ) * dist (x + s • (R⁻¹ • (x₀ - c))) w := by
  have h1 : ((r₀ - ρ) / R) * s ≤ l1Dist (x + s • (R⁻¹ • (x₀ - c))) w := by
    by_contra hlt
    push Not at hlt
    exact hw (h.local_cone_l1Ball_subset hR hρ hx hxc hs hlt)
  exact ⟨h1, le_trans h1 (l1Dist_le_card_mul_dist _ _)⟩

/-- **Finite uniform inward cone covering**: if `D` is $\ell^1$-bounded by `R > 0` around `x₀` and
star-shaped from `l1Ball x₀ r₀`, then `closure D` admits a finite covering by open $\ell^1$ balls
`l1Ball c (r₀ / 4)` with centers `c ∈ closure D` such that `v c = R⁻¹ • (x₀ - c)` satisfies
`l1Norm (v c) ≤ 1` and `l1Ball (x + s • v c) ((r₀ / (2 * R)) * s) ⊆ D` for all `x ∈ closure D`
within `r₀ / 2` of `c` and all `s ∈ (0, R]`. -/
theorem exists_finite_cone_cover (h : IsStarConvexFromBall D x₀ r₀) {R : ℝ} (hR : 0 < R)
    (hbound : ∀ x ∈ D, l1Dist x x₀ ≤ R) :
    ∃ S : Finset (ι → ℝ),
      (∀ c ∈ S, c ∈ closure D ∧ l1Dist c x₀ ≤ R ∧ l1Norm (R⁻¹ • (x₀ - c)) ≤ 1) ∧
      closure D ⊆ ⋃ c ∈ S, l1Ball c (r₀ / 4) ∧
      ∀ c ∈ S, ∀ x ∈ closure D, l1Dist x c ≤ r₀ / 2 → ∀ s ∈ Set.Ioc (0 : ℝ) R,
        l1Ball (x + s • (R⁻¹ • (x₀ - c))) ((r₀ / (2 * R)) * s) ⊆ D := by
  have hr₀ : 0 < r₀ := h.radius_pos
  have hcl_sub : closure D ⊆ l1ClosedBall x₀ R :=
    closure_minimal (fun y hy ↦ by rw [mem_l1ClosedBall, l1Dist_comm]; exact hbound y hy)
      (isClosed_l1ClosedBall x₀ R)
  have hcompact : IsCompact (closure D) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      ((isBounded_l1ClosedBall x₀ R).subset hcl_sub)
  have hcover : closure D ⊆ ⋃ c ∈ closure D, l1Ball c (r₀ / 4) := fun x hx ↦
    Set.mem_biUnion hx (mem_l1Ball_self (by positivity))
  obtain ⟨S, hS_sub, hS_fin, hS_cov⟩ :=
    hcompact.elim_finite_subcover_image (fun c _ ↦ isOpen_l1Ball c (r₀ / 4)) hcover
  refine ⟨hS_fin.toFinset, ?_, ?_, ?_⟩
  · intro c hc
    have hc_cl : c ∈ closure D := hS_sub (hS_fin.mem_toFinset.mp hc)
    have hcR : l1Dist c x₀ ≤ R := by rw [l1Dist_comm]; exact hcl_sub hc_cl
    refine ⟨hc_cl, hcR, ?_⟩
    rw [l1Norm_smul, abs_of_pos (inv_pos.mpr hR), ← l1Dist_def, l1Dist_comm]
    exact (inv_mul_le_iff₀ hR).mpr (by simpa only [mul_one] using hcR)
  · intro x hx
    obtain ⟨c, hcS, hxc⟩ := Set.mem_iUnion₂.mp (hS_cov hx)
    exact Set.mem_iUnion₂.mpr ⟨c, hS_fin.mem_toFinset.mpr hcS, hxc⟩
  · intro c _ x hx hxc s hs
    have hrad : (r₀ - r₀ / 2) / R = r₀ / (2 * R) := by ring
    simpa only [hrad] using h.local_cone_l1Ball_subset hR (by linarith) hx hxc hs

/-- Star-convexity from `l1Ball x₀ r₀` is preserved under convex-ambient $\ell^1$ expansion. -/
protected theorem l1NbhdIn (h : IsStarConvexFromBall D x₀ r₀) {A : Set (ι → ℝ)} (hA : Convex ℝ A)
    (hballA : l1Ball x₀ r₀ ⊆ A) {δ : ℝ} (hδ : 0 < δ) :
    IsStarConvexFromBall (PaperLib.StarCone.l1NbhdIn A D δ) x₀ r₀ := by
  rw [isStarConvexFromBall_iff]
  refine ⟨h.radius_pos, fun y hy ↦ ⟨hballA hy, y, h.ball_subset hy, by simpa using hδ⟩, ?_⟩
  rintro y hy x ⟨hxA, x', hx'D, hxx'⟩ t ht
  refine ⟨hA hxA (hballA hy) (sub_nonneg.mpr ht.2) ht.1 (by ring),
    (1 - t) • x' + t • y, h.convexComb_mem hy hx'D ht, ?_⟩
  have hdiff : ((1 - t) • x + t • y) - ((1 - t) • x' + t • y) = (1 - t) • (x - x') := by
    ext i; simp; ring
  rw [l1Dist_def, hdiff, l1Norm_smul, abs_of_nonneg (sub_nonneg.mpr ht.2), ← l1Dist_def]
  calc
    (1 - t) * l1Dist x x' ≤ 1 * l1Dist x x' :=
      mul_le_mul_of_nonneg_right (by linarith [ht.1]) (l1Dist_nonneg x x')
    _ < δ := by simpa only [one_mul] using hxx'

/-- Star-convexity from `l1Ball x₀ r₀` is preserved under orthant $\ell^1$ expansion `l1Nbhd`. -/
protected theorem l1Nbhd (h : IsStarConvexFromBall D x₀ r₀) (hD : D ⊆ nonnegOrthant ι)
    {δ : ℝ} (hδ : 0 < δ) :
    IsStarConvexFromBall (PaperLib.StarCone.l1Nbhd D δ) x₀ r₀ :=
  h.l1NbhdIn (convex_nonnegOrthant ι) (h.ball_subset.trans hD) hδ

/-- If the expanded ball `l1Ball x₀ (r₀ + δ)` lies inside the convex ambient set `A`, then
`l1NbhdIn A D δ` is star-convex from the expanded ball `l1Ball x₀ (r₀ + δ)`. -/
theorem l1NbhdIn_radius_add (h : IsStarConvexFromBall D x₀ r₀) {A : Set (ι → ℝ)} {δ : ℝ}
    (hA : Convex ℝ A) (hballA : l1Ball x₀ (r₀ + δ) ⊆ A) (hδ : 0 < δ) :
    IsStarConvexFromBall (PaperLib.StarCone.l1NbhdIn A D δ) x₀ (r₀ + δ) := by
  have hr₀ : 0 < r₀ := h.radius_pos
  have hden : 0 < r₀ + δ := add_pos hr₀ hδ
  have hex : ∀ y ∈ l1Ball x₀ (r₀ + δ), ∃ y' ∈ l1Ball x₀ r₀, l1Dist y y' < δ := fun y hy ↦ by
    let θ : ℝ := r₀ / (r₀ + δ)
    let y' : ι → ℝ := (1 - θ) • x₀ + θ • y
    refine ⟨y', ?_, ?_⟩
    · rw [mem_l1Ball, l1Dist_comm, l1Dist_smul_convex, abs_of_pos (div_pos hr₀ hden), l1Dist_comm]
      calc
        r₀ / (r₀ + δ) * l1Dist x₀ y < r₀ / (r₀ + δ) * (r₀ + δ) :=
          mul_lt_mul_of_pos_left hy (div_pos hr₀ hden)
        _ = r₀ := div_mul_cancel₀ r₀ hden.ne'
    · rw [l1Dist_comm, l1Dist_smul_convex_right, l1Dist_comm]
      have h1θ : 1 - θ = δ / (r₀ + δ) := by dsimp [θ]; field_simp [hden.ne']; ring
      rw [h1θ, abs_of_pos (div_pos hδ hden), l1Dist_comm]
      calc
        δ / (r₀ + δ) * l1Dist x₀ y < δ / (r₀ + δ) * (r₀ + δ) :=
          mul_lt_mul_of_pos_left hy (div_pos hδ hden)
        _ = δ := div_mul_cancel₀ δ hden.ne'
  rw [isStarConvexFromBall_iff]
  refine ⟨hden, fun y hy ↦ ?_, ?_⟩
  · obtain ⟨y', hy', hdist⟩ := hex y hy
    exact ⟨hballA hy, y', h.ball_subset hy', hdist⟩
  · rintro y hy x ⟨hxA, x', hx'D, hxx'⟩ t ht
    obtain ⟨y', hy', hyy'⟩ := hex y hy
    refine ⟨hA hxA (hballA hy) (sub_nonneg.mpr ht.2) ht.1 (by ring),
      (1 - t) • x' + t • y', h.convexComb_mem hy' hx'D ht, ?_⟩
    have hdiff : ((1 - t) • x + t • y) - ((1 - t) • x' + t • y') =
        (1 - t) • (x - x') + t • (y - y') := by ext i; simp; ring
    rw [l1Dist_def, hdiff]
    calc
      l1Norm ((1 - t) • (x - x') + t • (y - y'))
          ≤ l1Norm ((1 - t) • (x - x')) + l1Norm (t • (y - y')) := l1Norm_add_le _ _
      _ = (1 - t) * l1Dist x x' + t * l1Dist y y' := by
          rw [l1Norm_smul, l1Norm_smul, abs_of_nonneg (sub_nonneg.mpr ht.2),
            abs_of_nonneg ht.1, l1Dist_def, l1Dist_def]
      _ < (1 - t) * δ + t * δ := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · simpa using hxx'
          · exact add_lt_add_of_le_of_lt
              (mul_le_mul_of_nonneg_left (le_of_lt hxx') (sub_nonneg.mpr ht.2))
              (mul_lt_mul_of_pos_left hyy' ht_pos)
      _ = δ := by ring

/-- Shrinking any point `x ∈ l1NbhdIn A D δ` fraction `t ∈ (0, 1]` toward `x₀` yields an open
$\ell^1$ ball of radius `t * r₀ - (1 - t) * δ` inside `D`. -/
theorem inward_l1Ball_subset_of_mem_l1NbhdIn (h : IsStarConvexFromBall D x₀ r₀)
    {A : Set (ι → ℝ)} {δ : ℝ} {x : ι → ℝ} (hx : x ∈ PaperLib.StarCone.l1NbhdIn A D δ)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    l1Ball ((1 - t) • x + t • x₀) (t * r₀ - (1 - t) * δ) ⊆ D := by
  obtain ⟨_, x', hx'D, hxx'⟩ := hx
  intro w hw
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hdist : l1Dist ((1 - t) • x' + t • x₀) ((1 - t) • x + t • x₀) ≤ (1 - t) * δ := by
    have hdiff : ((1 - t) • x' + t • x₀) - ((1 - t) • x + t • x₀) = (1 - t) • (x' - x) := by
      ext i; simp; ring
    rw [l1Dist_def, hdiff, l1Norm_smul, abs_of_nonneg h1t, ← l1Dist_def, l1Dist_comm]
    exact mul_le_mul_of_nonneg_left (le_of_lt hxx') h1t
  have hw' : w ∈ l1Ball ((1 - t) • x' + t • x₀) (t * r₀) := by
    rw [mem_l1Ball]
    have htri := l1Dist_triangle ((1 - t) • x' + t • x₀) ((1 - t) • x + t • x₀) w
    rw [mem_l1Ball] at hw
    linarith
  exact h.inward_l1Ball_subset hx'D ht hw'

/-- Contracting `x ∈ l1NbhdIn A D δ` toward `x₀` by `t ∈ (0, 1]` with `(1 - t) * δ ≤ t * r₀` lands
in `interior D` (hence in `D`). -/
theorem inward_mem_interior_of_mem_l1NbhdIn (h : IsStarConvexFromBall D x₀ r₀)
    {A : Set (ι → ℝ)} {δ : ℝ} {x : ι → ℝ} (hx : x ∈ PaperLib.StarCone.l1NbhdIn A D δ)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hcond : (1 - t) * δ ≤ t * r₀) :
    (1 - t) • x + t • x₀ ∈ interior D := by
  obtain ⟨_, x', hx'D, hxx'⟩ := hx
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hdist : l1Dist ((1 - t) • x' + t • x₀) ((1 - t) • x + t • x₀) < t * r₀ := by
    have hdiff : ((1 - t) • x' + t • x₀) - ((1 - t) • x + t • x₀) = (1 - t) • (x' - x) := by
      ext i; simp; ring
    rw [l1Dist_def, hdiff, l1Norm_smul, abs_of_nonneg h1t, ← l1Dist_def, l1Dist_comm]
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simpa using mul_pos ht.1 h.radius_pos
    · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hxx' (sub_pos.mpr ht1)) hcond
  exact l1Ball_subset_interior (h.inward_l1Ball_subset hx'D ht) hdist

/-- Quantitative inward contraction from `l1Nbhd D δ` into `interior D` with explicit distance
bound `(δ / (r₀ + δ)) * (R + δ)`. -/
theorem exists_inward_from_l1Nbhd_dist_le (h : IsStarConvexFromBall D x₀ r₀) {R : ℝ}
    (hR : ∀ y ∈ D, l1Dist y x₀ ≤ R) {δ : ℝ} (hδ : 0 < δ) {x : ι → ℝ}
    (hx : x ∈ PaperLib.StarCone.l1Nbhd D δ) :
    ∃ z ∈ interior D, l1Dist z x ≤ (δ / (r₀ + δ)) * (R + δ) := by
  have hr₀ : 0 < r₀ := h.radius_pos
  have hden : 0 < r₀ + δ := add_pos hr₀ hδ
  let t : ℝ := δ / (r₀ + δ)
  have ht : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hδ hden, (div_le_one hden).mpr (by linarith)⟩
  have hcond : (1 - t) * δ ≤ t * r₀ := by
    dsimp [t]
    exact le_of_eq (by field_simp [hden.ne']; ring)
  have ⟨_, x', hx'D, hxx'⟩ := hx
  have hx_bound : l1Dist x x₀ ≤ R + δ := by
    have htri := l1Dist_triangle x x' x₀
    have hx'R := hR x' hx'D
    linarith
  refine ⟨(1 - t) • x + t • x₀, h.inward_mem_interior_of_mem_l1NbhdIn hx ht hcond, ?_⟩
  rw [l1Dist_smul_convex, abs_of_pos ht.1, l1Dist_comm]
  exact mul_le_mul_of_nonneg_left hx_bound ht.1.le

/-- For `0 < δ < r₀`, the ambient inward shrinkage `l1InteriorShrink D δ` is itself star-convex
from the shrunken open $\ell^1$ ball `l1Ball x₀ (r₀ - δ)`. -/
protected theorem l1InteriorShrink (h : IsStarConvexFromBall D x₀ r₀) {δ : ℝ}
    (hδ : 0 < δ) (hδr : δ < r₀) :
    IsStarConvexFromBall (PaperLib.StarCone.l1InteriorShrink D δ) x₀ (r₀ - δ) := by
  have hr' : 0 < r₀ - δ := sub_pos.mpr hδr
  rw [isStarConvexFromBall_iff]
  refine ⟨hr', fun y hy ↦ ?_, fun y hy x hx t ht ↦ ?_⟩
  · have hsub : l1Ball y δ ⊆ D :=
      (l1Ball_subset_l1Ball_of_dist_add_le (by linarith [mem_l1Ball.mp hy])).trans h.ball_subset
    exact ⟨hsub (mem_l1Ball_self hδ), hsub⟩
  · have hball : l1Ball ((1 - t) • x + t • y) δ ⊆ D := fun w hw ↦ by
      let v : ι → ℝ := w - ((1 - t) • x + t • y)
      have hv : l1Norm v < δ := by rw [← l1Norm_neg, neg_sub]; exact hw
      have hxv : x + v ∈ D := hx.2 <| by
        rw [mem_l1Ball, l1Dist_def]
        simpa only [sub_add_cancel_left, l1Norm_neg] using hv
      have hyv : y + v ∈ l1Ball x₀ r₀ := by
        rw [mem_l1Ball]
        have htri := l1Dist_triangle x₀ y (y + v)
        have hdyv : l1Dist y (y + v) = l1Norm v := by
          rw [l1Dist_def, sub_add_cancel_left, l1Norm_neg]
        rw [hdyv] at htri
        linarith [mem_l1Ball.mp hy]
      have hw_eq : (1 - t) • (x + v) + t • (y + v) = w := by
        ext i; simp only [v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [← hw_eq]
      exact h.convexComb_mem hyv hxv ht
    exact ⟨hball (mem_l1Ball_self hδ), hball⟩

/-- For all `0 ≤ δ ≤ r₀`, the ambient inward shrinkage `l1InteriorShrink D δ` is star-convex from
the center `x₀`: every inward segment toward `x₀` stays inside `l1InteriorShrink D δ`. -/
theorem starConvex_l1InteriorShrink (h : IsStarConvexFromBall D x₀ r₀) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδr : δ ≤ r₀) :
    StarConvex ℝ x₀ (PaperLib.StarCone.l1InteriorShrink D δ) := by
  intro x hx a b ha hb hab
  have hball : l1Ball (a • x₀ + b • x) δ ⊆ D := fun w hw ↦ by
    let v : ι → ℝ := w - (a • x₀ + b • x)
    have hv : l1Norm v < δ := by rw [← l1Norm_neg, neg_sub]; exact hw
    have hxv : x + v ∈ D := hx.2 <| by
      rw [mem_l1Ball, l1Dist_def]
      simpa only [sub_add_cancel_left, l1Norm_neg] using hv
    have hx₀v : x₀ + v ∈ l1Ball x₀ r₀ := by
      rw [mem_l1Ball, l1Dist_def]
      simpa only [sub_add_cancel_left, l1Norm_neg] using lt_of_lt_of_le hv hδr
    have hw_eq : a • (x₀ + v) + b • (x + v) = w := by
      ext i
      simp only [v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : w i = (a + b) * w i := by rw [hab, one_mul]
      have h2 : (a + b) * (a * x₀ i + b * x i) = a * x₀ i + b * x i := by rw [hab, one_mul]
      linarith
    rw [← hw_eq]
    exact h.starConvex hx₀v hxv ha hb hab
  refine ⟨?_, hball⟩
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · exact h.starConvex_center hx.1 ha hb hab
  · exact hball (mem_l1Ball_self hδ_pos)

/-- Constant-direction inward rays preserve `l1InteriorShrink D δ`: if `x ∈ l1InteriorShrink D δ`,
`l1Dist x c ≤ ρ`, `0 < δ`, and `ρ + δ ≤ r₀`, then
`x + s • (R⁻¹ • (x₀ - c)) ∈ l1InteriorShrink D δ` for every `s ∈ [0, R]`. -/
theorem add_smul_mem_l1InteriorShrink (h : IsStarConvexFromBall D x₀ r₀) {c x : ι → ℝ}
    {R ρ δ s : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hρδ : ρ + δ ≤ r₀)
    (hx : x ∈ PaperLib.StarCone.l1InteriorShrink D δ) (hxc : l1Dist x c ≤ ρ)
    (hs : s ∈ Set.Icc (0 : ℝ) R) :
    x + s • (R⁻¹ • (x₀ - c)) ∈ PaperLib.StarCone.l1InteriorShrink D δ := by
  let y₀ : ι → ℝ := x₀ + (x - c)
  have hy₀_dist : l1Dist x₀ y₀ ≤ ρ := by
    rw [l1Dist_comm, l1Dist_def, show y₀ - x₀ = x - c by simp [y₀], ← l1Dist_def]
    exact hxc
  have hpt : x + s • (R⁻¹ • (x₀ - c)) = (s / R) • y₀ + (1 - s / R) • x := by
    ext i
    simp only [y₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hR.ne']
    ring
  have ht0 : 0 ≤ s / R := div_nonneg hs.1 hR.le
  have ht1 : s / R ≤ 1 := (div_le_one hR).mpr hs.2
  have hsub : l1Ball y₀ δ ⊆ l1Ball x₀ r₀ :=
    l1Ball_subset_l1Ball_of_dist_add_le (by linarith)
  rw [hpt]
  exact (h.mono_ball hδ hsub).starConvex_l1InteriorShrink hδ.le le_rfl hx ht0
    (sub_nonneg.mpr ht1) (by ring)

end IsStarConvexFromBall

end StarConvexBall

/-! ### 2. Inward Monomial Positivity and Superadditivity -/

section InwardCoordinates

/-- Coordinate lower bound along an inward segment from `nonnegOrthant ι` toward a point `x₀`
whose coordinates are bounded below by `m`. -/
theorem inward_coord_ge {ι : Type*} {x x₀ : ι → ℝ} {m t : ℝ} (hx : x ∈ nonnegOrthant ι)
    (hx₀ : ∀ i, m ≤ x₀ i) (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    t * m ≤ ((1 - t) • x + t • x₀) i := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : 0 ≤ (1 - t) * x i := mul_nonneg (sub_nonneg.mpr ht.2) (hx i)
  have h2 : t * m ≤ t * x₀ i := mul_le_mul_of_nonneg_left (hx₀ i) ht.1
  linarith

/-- Any strict inward point `(1 - t) • x + t • x₀` (`t ∈ (0, 1]`) from `x ∈ nonnegOrthant ι`
toward `x₀ ∈ posOrthant ι` lies in `posOrthant ι`. -/
theorem inward_mem_posOrthant {ι : Type*} {x x₀ : ι → ℝ} {t : ℝ} (hx : x ∈ nonnegOrthant ι)
    (hx₀ : x₀ ∈ posOrthant ι) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    (1 - t) • x + t • x₀ ∈ posOrthant ι := fun i ↦ by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (hx i))
    (mul_pos ht.1 (hx₀ i))

end InwardCoordinates

section Monomials

variable {ι : Type*} [Fintype ι]

/-- The real monomial $\prod_{i \in \iota} x_i^{a_i}$ with multi-index `a : ι → ℕ`. -/
def monomial (a : ι → ℕ) (x : ι → ℝ) : ℝ := ∏ i, (x i) ^ (a i)

/-- Definitional expansion of `StarCone.monomial`. -/
theorem monomial_def (a : ι → ℕ) (x : ι → ℝ) : monomial a x = ∏ i, (x i) ^ (a i) := rfl

@[simp, grind =]
theorem monomial_zero_exp (x : ι → ℝ) : monomial (0 : ι → ℕ) x = 1 := by
  simp [monomial]

/-- Nonnegativity of `StarCone.monomial` on the nonnegative orthant. -/
theorem monomial_nonneg (a : ι → ℕ) {x : ι → ℝ} (hx : x ∈ nonnegOrthant ι) :
    0 ≤ monomial a x :=
  Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i) (a i)

/-- Strict positivity of `StarCone.monomial` on the positive orthant. -/
theorem monomial_pos (a : ι → ℕ) {x : ι → ℝ} (hx : x ∈ posOrthant ι) :
    0 < monomial a x :=
  Finset.prod_pos fun i _ ↦ pow_pos (hx i) (a i)

/-- Homogeneity of `StarCone.monomial` under scalar multiplication. -/
theorem monomial_smul (a : ι → ℕ) (c : ℝ) (x : ι → ℝ) :
    monomial a (c • x) = c ^ (∑ i, a i) * monomial a x := by
  simp only [monomial_def, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

/-- Coordinatewise monotonicity of `StarCone.monomial` on the nonnegative orthant. -/
theorem monomial_mono (a : ι → ℕ) {x y : ι → ℝ} (hx : x ∈ nonnegOrthant ι)
    (hxy : ∀ i, x i ≤ y i) : monomial a x ≤ monomial a y :=
  Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hx i) (a i))
    (fun i _ ↦ pow_le_pow_left₀ (hx i) (hxy i) (a i))

/-- Continuity of `StarCone.monomial a` on `ι → ℝ`. -/
theorem continuous_monomial (a : ι → ℕ) : Continuous (monomial a) := by
  unfold monomial
  fun_prop

private lemma pow_add_pow_le_add_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ {n : ℕ}, 1 ≤ n → x ^ n + y ^ n ≤ (x + y) ^ n
  | 0, hn => absurd hn (by omega)
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := pow_add_pow_le_add_pow hx hy (n := n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    have hxy : 0 ≤ x + y := add_nonneg hx hy
    calc
      x ^ (n + 2) + y ^ (n + 2)
          ≤ x ^ (n + 2) + y ^ (n + 2) + (x * y ^ (n + 1) + y * x ^ (n + 1)) := by
            have hcross : 0 ≤ x * y ^ (n + 1) + y * x ^ (n + 1) := by positivity
            linarith
      _ = (x + y) * (x ^ (n + 1) + y ^ (n + 1)) := by ring
      _ ≤ (x + y) * (x + y) ^ (n + 1) := mul_le_mul_of_nonneg_left ih hxy
      _ = (x + y) ^ (n + 2) := by ring

/-- Monotonicity of a monomial under nonnegative additive shifts. -/
theorem monomial_le_monomial_add (a : ι → ℕ) {u v : ι → ℝ}
    (hu : u ∈ nonnegOrthant ι) (hv : v ∈ nonnegOrthant ι) :
    monomial a u ≤ monomial a (u + v) :=
  monomial_mono a hu fun i ↦ le_add_of_nonneg_right (hv i)

/-- **Superadditivity of non-constant monomials on the nonnegative orthant**: whenever
`1 ≤ ∑ i, a i`, $\prod_i u_i^{a_i} + \prod_i v_i^{a_i} \le \prod_i (u_i + v_i)^{a_i}$ for all
$u, v \in \mathbb{R}_+^\iota$. -/
theorem monomial_add_ge {a : ι → ℕ} (ha : 1 ≤ ∑ i, a i) {u v : ι → ℝ}
    (hu : u ∈ nonnegOrthant ι) (hv : v ∈ nonnegOrthant ι) :
    monomial a u + monomial a v ≤ monomial a (u + v) := by
  classical
  have hne : ∑ i : ι, a i ≠ 0 := by omega
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hi₀_ge : 1 ≤ a i₀ := Nat.one_le_iff_ne_zero.mpr hi₀
  let P : ℝ := ∏ i ∈ Finset.univ.erase i₀, (u i + v i) ^ (a i)
  have hP_nn : 0 ≤ P := Finset.prod_nonneg fun i _ ↦ pow_nonneg (add_nonneg (hu i) (hv i)) (a i)
  have hPu : ∏ i ∈ Finset.univ.erase i₀, (u i) ^ (a i) ≤ P :=
    Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hu i) (a i))
      (fun i _ ↦ pow_le_pow_left₀ (hu i) (le_add_of_nonneg_right (hv i)) (a i))
  have hPv : ∏ i ∈ Finset.univ.erase i₀, (v i) ^ (a i) ≤ P :=
    Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hv i) (a i))
      (fun i _ ↦ pow_le_pow_left₀ (hv i) (le_add_of_nonneg_left (hu i)) (a i))
  have hmu : monomial a u = (u i₀) ^ (a i₀) * ∏ i ∈ Finset.univ.erase i₀, (u i) ^ (a i) := by
    rw [monomial_def, ← Finset.mul_prod_erase Finset.univ (fun i ↦ (u i) ^ (a i))
      (Finset.mem_univ i₀)]
  have hmv : monomial a v = (v i₀) ^ (a i₀) * ∏ i ∈ Finset.univ.erase i₀, (v i) ^ (a i) := by
    rw [monomial_def, ← Finset.mul_prod_erase Finset.univ (fun i ↦ (v i) ^ (a i))
      (Finset.mem_univ i₀)]
  have hmuv : monomial a (u + v) = (u i₀ + v i₀) ^ (a i₀) * P := by
    rw [monomial_def]
    simpa only [Pi.add_apply] using
      (Finset.mul_prod_erase Finset.univ (fun i ↦ (u i + v i) ^ (a i)) (Finset.mem_univ i₀)).symm
  rw [hmu, hmv, hmuv]
  calc
    (u i₀) ^ (a i₀) * ∏ i ∈ Finset.univ.erase i₀, (u i) ^ (a i) +
        (v i₀) ^ (a i₀) * ∏ i ∈ Finset.univ.erase i₀, (v i) ^ (a i)
        ≤ (u i₀) ^ (a i₀) * P + (v i₀) ^ (a i₀) * P := add_le_add
          (mul_le_mul_of_nonneg_left hPu (pow_nonneg (hu i₀) (a i₀)))
          (mul_le_mul_of_nonneg_left hPv (pow_nonneg (hv i₀) (a i₀)))
    _ = ((u i₀) ^ (a i₀) + (v i₀) ^ (a i₀)) * P := by ring
    _ ≤ (u i₀ + v i₀) ^ (a i₀) * P :=
        mul_le_mul_of_nonneg_right (pow_add_pow_le_add_pow (hu i₀) (hv i₀) hi₀_ge) hP_nn

/-- For any multi-index `a : ι → ℕ` and `t ∈ [0, 1]`, the monomial along `(1 - t) • x + t • x₀`
is bounded below by `(1 - t) ^ (∑ i, a i) * monomial a x`. -/
theorem monomial_inward_ge_left (a : ι → ℕ) {x x₀ : ι → ℝ} {t : ℝ}
    (hx : x ∈ nonnegOrthant ι) (hx₀ : x₀ ∈ nonnegOrthant ι) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) ^ (∑ i, a i) * monomial a x ≤ monomial a ((1 - t) • x + t • x₀) := by
  rw [← monomial_smul]
  exact monomial_le_monomial_add a
    (fun i ↦ mul_nonneg (sub_nonneg.mpr ht.2) (hx i))
    (fun i ↦ mul_nonneg ht.1 (hx₀ i))

/-- **Inward superadditivity of non-constant monomials**: for `1 ≤ ∑ i, a i`,
`x, x₀ ∈ nonnegOrthant ι`, and `t ∈ [0, 1]`,
$(1 - t)^{\sum_i a_i} \prod_i x_i^{a_i} + t^{\sum_i a_i} \prod_i (x_0)_i^{a_i}
\le \prod_i ((1 - t) x_i + t (x_0)_i)^{a_i}$. -/
theorem monomial_inward_ge {a : ι → ℕ} (ha : 1 ≤ ∑ i, a i) {x x₀ : ι → ℝ} {t : ℝ}
    (hx : x ∈ nonnegOrthant ι) (hx₀ : x₀ ∈ nonnegOrthant ι) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) ^ (∑ i, a i) * monomial a x + t ^ (∑ i, a i) * monomial a x₀ ≤
      monomial a ((1 - t) • x + t • x₀) := by
  rw [← monomial_smul, ← monomial_smul]
  exact monomial_add_ge ha
    (fun i ↦ mul_nonneg (sub_nonneg.mpr ht.2) (hx i))
    (fun i ↦ mul_nonneg ht.1 (hx₀ i))

/-- Quantitative positive lower bound on `monomial a ((1 - t) • x + t • x₀)` when every coordinate
of `x₀` is at least `m > 0`. -/
theorem monomial_inward_pos_lower_bound (a : ι → ℕ) {x x₀ : ι → ℝ} {m t : ℝ}
    (hx : x ∈ nonnegOrthant ι) (hx₀ : ∀ i, m ≤ x₀ i) (hm : 0 < m)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    (t * m) ^ (∑ i, a i) ≤ monomial a ((1 - t) • x + t • x₀) ∧
      0 < monomial a ((1 - t) • x + t • x₀) := by
  have htm : 0 < t * m := mul_pos ht.1 hm
  have hle : (t * m) ^ (∑ i, a i) ≤ monomial a ((1 - t) • x + t • x₀) := by
    rw [monomial_def, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg htm.le (a i))
      (fun i _ ↦ pow_le_pow_left₀ htm.le (inward_coord_ge hx hx₀ ⟨ht.1.le, ht.2⟩ i) (a i))
  exact ⟨hle, lt_of_lt_of_le (pow_pos htm _) hle⟩

/-- Monotonicity of `monomial a` along an inward segment whenever `x i ≤ x₀ i` on the support
of `a`. -/
theorem monomial_le_monomial_inward_of_le (a : ι → ℕ) {x x₀ : ι → ℝ} {t : ℝ}
    (hx : x ∈ nonnegOrthant ι) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hle : ∀ i, a i ≠ 0 → x i ≤ x₀ i) :
    monomial a x ≤ monomial a ((1 - t) • x + t • x₀) := by
  refine Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hx i) (a i)) fun i _ ↦ ?_
  by_cases hai : a i = 0
  · simp [hai]
  · refine pow_le_pow_left₀ (hx i) ?_ (a i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hle i hai, ht.1]

/-- Monotonicity of a non-constant monomial along an inward segment whenever `monomial a x` is
sufficiently small relative to `monomial a x₀`. -/
theorem monomial_le_monomial_inward_of_small {a : ι → ℕ} (ha : 1 ≤ ∑ i, a i)
    {x x₀ : ι → ℝ} {t : ℝ} (hx : x ∈ nonnegOrthant ι) (hx₀ : x₀ ∈ nonnegOrthant ι)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hsmall : (1 - (1 - t) ^ (∑ i, a i)) * monomial a x ≤ t ^ (∑ i, a i) * monomial a x₀) :
    monomial a x ≤ monomial a ((1 - t) • x + t • x₀) := by
  have hsup := monomial_inward_ge ha hx hx₀ ht
  linarith

end Monomials

/-! ### 3. Sharpness Counterexamples and Non-Vacuity Witnesses -/

section Witnesses

/-- The closed unit cube $[0, 1]^\iota \subseteq \mathbb{R}^\iota$. -/
def unitCube (ι : Type*) : Set (ι → ℝ) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- Definitional expansion of `StarCone.unitCube`. -/
theorem unitCube_def (ι : Type*) : unitCube ι = {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := rfl

@[simp, grind =]
theorem mem_unitCube {ι : Type*} {x : ι → ℝ} :
    x ∈ unitCube ι ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := Iff.rfl

/-- The unit cube lies in the nonnegative orthant. -/
theorem unitCube_subset_nonnegOrthant (ι : Type*) : unitCube ι ⊆ nonnegOrthant ι :=
  fun _ hx i ↦ (hx i).1

/-- The unit cube is convex. -/
theorem convex_unitCube (ι : Type*) : Convex ℝ (unitCube ι) := by
  intro x hx y hy a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1), by
    nlinarith [(hx i).2, (hy i).2]⟩

/-- The unit cube is compact in the product topology. -/
theorem isCompact_unitCube (ι : Type*) : IsCompact (unitCube ι) := by
  have h : unitCube ι = Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [mem_unitCube, Set.mem_univ_pi, Set.mem_Icc]
  rw [h]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The open $\ell^1$ ball of radius `1 / 2` around `(1 / 2, ..., 1 / 2)` lies in `unitCube ι`. -/
theorem l1Ball_half_subset_unitCube (ι : Type*) [Fintype ι] :
    l1Ball (fun _ : ι ↦ (1 / 2 : ℝ)) (1 / 2) ⊆ unitCube ι := fun y hy i ↦ by
  have h1 : |(fun _ : ι ↦ (1 / 2 : ℝ)) i - y i| < 1 / 2 :=
    lt_of_le_of_lt (abs_sub_le_l1Dist (fun _ : ι ↦ (1 / 2 : ℝ)) y i) hy
  rw [abs_lt] at h1
  exact ⟨by linarith, by linarith⟩

/-- **Positive non-vacuity witness**: for every finite index type `ι`, `unitCube ι` is star-convex
from the open $\ell^1$ ball of radius `1 / 2` centered at `(1 / 2, ..., 1 / 2)`. -/
theorem isStarConvexFromBall_unitCube (ι : Type*) [Fintype ι] :
    IsStarConvexFromBall (unitCube ι) (fun _ ↦ (1 / 2 : ℝ)) (1 / 2) :=
  IsStarConvexFromBall.of_convex (convex_unitCube ι) (by norm_num) (l1Ball_half_subset_unitCube ι)

/-- Every point of `unitCube ι` has $\ell^1$ distance at most `card ι / 2` from
`(1 / 2, ..., 1 / 2)`. -/
theorem unitCube_l1Dist_half_le {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ∈ unitCube ι) :
    l1Dist x (fun _ ↦ (1 / 2 : ℝ)) ≤ (Fintype.card ι : ℝ) / 2 := by
  rw [l1Dist_eq_sum]
  calc
    ∑ i : ι, |x i - 1 / 2| ≤ ∑ _i : ι, (1 / 2 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_le]
      exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
    _ = (Fintype.card ι : ℝ) / 2 := by simp [div_eq_mul_inv]

/-- Non-vacuity of the shrunken unit cube: for `0 < δ ≤ 1 / 2`, the center `(1 / 2, ..., 1 / 2)`
lies in `l1InteriorShrink (unitCube ι) δ` (and hence in `l1Shrink (unitCube ι) δ`). -/
theorem half_mem_l1InteriorShrink_unitCube (ι : Type*) [Fintype ι] {δ : ℝ} (hδ : 0 < δ)
    (hδhalf : δ ≤ 1 / 2) :
    (fun _ : ι ↦ (1 / 2 : ℝ)) ∈ l1InteriorShrink (unitCube ι) δ := by
  have hsub : l1Ball (fun _ : ι ↦ (1 / 2 : ℝ)) δ ⊆ unitCube ι :=
    (l1Ball_subset_l1Ball hδhalf).trans (l1Ball_half_subset_unitCube ι)
  exact ⟨hsub (mem_l1Ball_self hδ), hsub⟩

/-- Every point `w ∈ l1Shrink (unitCube ι) δ` satisfies `w i ≤ 1 - δ` in every coordinate `i`. -/
theorem coord_le_one_sub_of_mem_l1Shrink_unitCube {ι : Type*} [Fintype ι] {δ : ℝ}
    {w : ι → ℝ} (hw : w ∈ l1Shrink (unitCube ι) δ) (i : ι) :
    w i ≤ 1 - δ := by
  classical
  by_contra hgt
  push Not at hgt
  let ε : ℝ := (δ - (1 - w i)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let y : ι → ℝ := Function.update w i (1 + ε)
  have hy_nn : y ∈ nonnegOrthant ι := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp only [y, Function.update_self]; linarith
    · simp only [y, Function.update_of_ne hji]; exact (hw.1 j).1
  have hy_not : y ∉ unitCube ι := fun hy ↦ by
    have h1 : y i ≤ 1 := (hy i).2
    simp only [y, Function.update_self] at h1
    linarith
  have hdist : l1Dist w y = 1 + ε - w i := by
    rw [l1Dist_eq_sum]
    have hsum : ∑ j : ι, |w j - y j| = |w i - y i| :=
      Finset.sum_eq_single i (fun j _ hji ↦ by simp [y, hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)
    rw [hsum]
    simp only [y, Function.update_self]
    rw [abs_of_neg (by linarith [(hw.1 i).2])]
    ring
  have hge := hw.2 y ⟨hy_nn, hy_not⟩
  rw [hdist] at hge
  dsimp [ε] at hge
  linarith

/-- **Dimension-sharp corner lower bound on `unitCube ι`**: every point
`w ∈ l1Shrink (unitCube ι) δ` lies at $\ell^1$ distance at least `(Fintype.card ι : ℝ) * δ` from
the top corner `(1, ..., 1)`. -/
theorem card_mul_le_l1Dist_ones_of_mem_l1Shrink_unitCube {ι : Type*} [Fintype ι] {δ : ℝ}
    {w : ι → ℝ} (hw : w ∈ l1Shrink (unitCube ι) δ) :
    (Fintype.card ι : ℝ) * δ ≤ l1Dist w (fun _ ↦ (1 : ℝ)) := by
  rw [l1Dist_eq_sum]
  calc
    (Fintype.card ι : ℝ) * δ = ∑ _i : ι, δ := by simp
    _ ≤ ∑ i : ι, |w i - 1| := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hw1 : w i ≤ 1 := (hw.1 i).2
      have hwd : w i ≤ 1 - δ := coord_le_one_sub_of_mem_l1Shrink_unitCube hw i
      rw [abs_of_nonpos (sub_nonpos.mpr hw1)]
      linarith

/-- **Unit square corner sharpness counterexample (relative-orthant shrinkage)**: on `Fin 2 → ℝ`,
for every `δ : ℝ` and every `w ∈ l1Shrink (unitCube (Fin 2)) δ`, the $\ell^1$ distance from `w` to
the corner `(1, 1) ∈ unitCube (Fin 2)` is at least `2 * δ` (strictly exceeding `δ` whenever
`0 < δ`). -/
theorem two_mul_le_l1Dist_ones_of_mem_l1Shrink_unitSquare {δ : ℝ} {w : Fin 2 → ℝ}
    (hw : w ∈ l1Shrink (unitCube (Fin 2)) δ) :
    2 * δ ≤ l1Dist w (fun _ ↦ (1 : ℝ)) := by
  simpa using card_mul_le_l1Dist_ones_of_mem_l1Shrink_unitCube hw

/-- **Unit square corner sharpness counterexample (ambient shrinkage)**: on `Fin 2 → ℝ`, every
`w ∈ l1InteriorShrink (unitCube (Fin 2)) δ` has $\ell^1$ distance at least `2 * δ` from
`(1, 1)`. -/
theorem two_mul_le_l1Dist_ones_of_mem_l1InteriorShrink_unitSquare {δ : ℝ} {w : Fin 2 → ℝ}
    (hw : w ∈ l1InteriorShrink (unitCube (Fin 2)) δ) :
    2 * δ ≤ l1Dist w (fun _ ↦ (1 : ℝ)) :=
  two_mul_le_l1Dist_ones_of_mem_l1Shrink_unitSquare
    (l1InteriorShrink_subset_l1Shrink (unitCube (Fin 2)) δ hw)

/-- Two disjoint open $\ell^1$ balls of radius `1 / 2` in `Fin 2 → ℝ`, centered at `(0, 0)` and
`(2, 2)`. -/
noncomputable def twoDisjointBalls : Set (Fin 2 → ℝ) :=
  l1Ball (0 : Fin 2 → ℝ) (1 / 2) ∪ l1Ball (fun _ ↦ (2 : ℝ)) (1 / 2)

/-- Definitional expansion of `StarCone.twoDisjointBalls`. -/
theorem twoDisjointBalls_def :
    twoDisjointBalls = l1Ball (0 : Fin 2 → ℝ) (1 / 2) ∪ l1Ball (fun _ ↦ (2 : ℝ)) (1 / 2) := rfl

private lemma midpoint_notMem_twoBalls {a b x₀ : Fin 2 → ℝ} (hab : l1Dist a b = 4)
    (hx₀ : x₀ ∈ l1Ball a (1 / 2)) :
    (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • b ∉ l1Ball a (1 / 2) ∪ l1Ball b (1 / 2) := by
  let m : Fin 2 → ℝ := (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • b
  have hd_x₀_b : 7 / 2 < l1Dist x₀ b := by
    have htri := l1Dist_triangle a x₀ b
    rw [hab] at htri
    linarith [mem_l1Ball.mp hx₀]
  have hdm_b : l1Dist b m = (1 / 2 : ℝ) * l1Dist x₀ b := by
    rw [l1Dist_comm]
    simpa only [m, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      using l1Dist_smul_convex_right x₀ b (1 / 2)
  have hdm_x₀ : l1Dist x₀ m = (1 / 2 : ℝ) * l1Dist x₀ b := by
    rw [l1Dist_comm]
    simpa only [m, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), l1Dist_comm b x₀]
      using l1Dist_smul_convex x₀ b (1 / 2)
  rintro (hma | hmb)
  · have htri := l1Dist_triangle x₀ a m
    rw [l1Dist_comm x₀ a] at htri
    linarith [mem_l1Ball.mp hma, mem_l1Ball.mp hx₀]
  · linarith [mem_l1Ball.mp hmb]

/-- **Negative witness**: the union `twoDisjointBalls` of two disjoint open $\ell^1$ balls in
`Fin 2 → ℝ` is not star-convex from any open $\ell^1$ ball. -/
theorem not_isStarConvexFromBall_twoDisjointBalls (x₀ : Fin 2 → ℝ) (r₀ : ℝ) :
    ¬ IsStarConvexFromBall twoDisjointBalls x₀ r₀ := by
  intro h
  have hdist02 : l1Dist (0 : Fin 2 → ℝ) (fun _ ↦ (2 : ℝ)) = 4 := by
    rw [l1Dist_eq_sum, Fin.sum_univ_two]
    norm_num
  have hzero : (0 : Fin 2 → ℝ) ∈ twoDisjointBalls := Or.inl (mem_l1Ball_self (by norm_num))
  have htwos : (fun _ : Fin 2 ↦ (2 : ℝ)) ∈ twoDisjointBalls :=
    Or.inr (mem_l1Ball_self (by norm_num))
  rcases h.center_mem with hx₀ | hx₀
  · exact midpoint_notMem_twoBalls hdist02 hx₀
      (h.starConvex_center htwos (by norm_num) (by norm_num) (by norm_num))
  · have hmid : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • (0 : Fin 2 → ℝ) ∈ twoDisjointBalls :=
      h.starConvex_center hzero (by norm_num) (by norm_num) (by norm_num)
    have hbad := midpoint_notMem_twoBalls (by rw [l1Dist_comm]; exact hdist02) hx₀
    exact hbad (hmid.elim Or.inr Or.inl)

end Witnesses

end StarCone
