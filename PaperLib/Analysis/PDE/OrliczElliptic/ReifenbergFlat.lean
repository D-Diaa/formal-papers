module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Exterior Reifenberg-Flat Domains, Conical Comparison, and Shifted Half-Ball Geometry

This module develops exterior $\delta$-Reifenberg flatness at boundary points of subsets
$\Omega \subseteq \mathbb{R}^n$, its equivalence with scale-by-scale unit-normal half-space traps
via Householder reflections, its comparison with the local exterior cone condition, the shifted
half-ball geometry used in iterative barrier arguments, and positive and negative geometric
benchmarks.

## Main declarations

* `PaperLib.Metric.lastFin`, `PaperLib.Metric.lastBasisVec`,
  `PaperLib.Metric.norm_lastBasisVec`, `PaperLib.Metric.inner_lastBasisVec`:
  the vertical coordinate index $n - 1$ in `Fin n` and the unit vertical basis vector $e_n$ in
  `EuclideanSpace ℝ (Fin n)`.
* `PaperLib.Metric.IsExteriorReifenbergFlatAtWithin`, `PaperLib.Metric.IsExteriorReifenbergFlatAt`:
  fixed-scale and local exterior $\delta$-Reifenberg flatness at $x_0 \in \partial \Omega$ via
  isometric Euclidean coordinate charts `EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)`,
  with monotonicity, affine-isometric invariance, dilation invariance, and the unit-normal
  characterizations `PaperLib.Metric.isExteriorReifenbergFlatAtWithin_iff_unitNormal` and
  `PaperLib.Metric.isExteriorReifenbergFlatAt_iff_unitNormal`.
* `PaperLib.Metric.HasExteriorConeConditionAtWithin`, `PaperLib.Metric.HasExteriorConeConditionAt`,
  `PaperLib.Metric.HasExteriorConeConditionAtWithin.isExteriorReifenbergFlatAtWithin`,
  `PaperLib.Metric.HasExteriorConeConditionAtWithin.isExteriorReifenbergFlatAtWithin_of_isOpen`,
  `PaperLib.Metric.HasExteriorConeConditionAt.isExteriorReifenbergFlatAt`:
  local exterior cone condition of slope $\delta$ and its implication of exterior
  $\delta$-Reifenberg flatness.
* `PaperLib.Metric.shiftedHalfBallCenter`, `PaperLib.Metric.shiftedHalfBall`,
  `PaperLib.Metric.shiftedFlatBottom`, `PaperLib.Metric.frontier_shiftedHalfBall_subset`,
  `PaperLib.Metric.closure_shiftedHalfBall_subset_ball`,
  `PaperLib.Metric.frontier_inter_shiftedHalfBall_subset`,
  `PaperLib.Metric.mem_shiftedHalfBall_of_vertical`:
  vertically shifted half-balls and boundary decompositions for barrier iteration.
* `PaperLib.Metric.hasExteriorConeConditionAtWithin_upperHalfSpace`,
  `PaperLib.Metric.isExteriorReifenbergFlatAtWithin_upperHalfSpace`,
  `PaperLib.Metric.isExteriorReifenbergFlatAt_ball`,
  `PaperLib.Metric.not_isExteriorReifenbergFlatAt_punctured_unitBall`,
  `PaperLib.Metric.not_isExteriorReifenbergFlatAt_threeQuarterPlane_half`:
  positive benchmarks on upper half-spaces and open Euclidean balls, and negative witnesses on the
  punctured disk and planar three-quarter space.
-/

public noncomputable section

namespace PaperLib.Metric

open _root_.Metric Set Topology
open scoped InnerProductSpace Pointwise

/-! ### Vertical coordinate index and unit basis vector -/

section LastBasis

/-- The last coordinate index $n - 1$ in `Fin n` for $n \neq 0$. -/
abbrev lastFin (n : ℕ) [NeZero n] : Fin n :=
  ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩

/-- The unit vertical standard basis vector $e_n$ in `EuclideanSpace ℝ (Fin n)`. -/
def lastBasisVec (n : ℕ) [NeZero n] : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single (lastFin n) 1

/-- Unfolding equation for `PaperLib.Metric.lastBasisVec`. -/
theorem lastBasisVec_def (n : ℕ) [NeZero n] :
    lastBasisVec n = EuclideanSpace.single (lastFin n) 1 := by rfl

@[simp, grind =]
theorem lastBasisVec_apply_self (n : ℕ) [NeZero n] : lastBasisVec n (lastFin n) = 1 := by
  simp [lastBasisVec]

/-- Off the last coordinate, `lastBasisVec n` vanishes. -/
theorem lastBasisVec_apply_of_ne {n : ℕ} [NeZero n] {i : Fin n} (hi : i ≠ lastFin n) :
    lastBasisVec n i = 0 := by simp [lastBasisVec, hi]

/-- The vertical basis vector `lastBasisVec n` has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_lastBasisVec {n : ℕ} [NeZero n] : ‖lastBasisVec n‖ = 1 := by simp [lastBasisVec]

/-- The vertical basis vector `lastBasisVec n` is nonzero. -/
theorem lastBasisVec_ne_zero (n : ℕ) [NeZero n] : lastBasisVec n ≠ 0 := fun h ↦ by
  have hnorm : ‖lastBasisVec n‖ = 0 := by simp [h]
  linarith [norm_lastBasisVec (n := n)]

/-- Inner product on the right with `lastBasisVec n` extracts the last coordinate. -/
@[simp, grind =]
theorem inner_lastBasisVec {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, lastBasisVec n⟫_ℝ = x (lastFin n) := by
  simp [lastBasisVec, EuclideanSpace.inner_single_right]

/-- Inner product on the left with `lastBasisVec n` extracts the last coordinate. -/
@[simp, grind =]
theorem inner_lastBasisVec_left {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    ⟪lastBasisVec n, x⟫_ℝ = x (lastFin n) := by rw [real_inner_comm, inner_lastBasisVec]

private lemma exists_linearIsometryEquiv_lastFin_eq_inner {n : ℕ} [NeZero n]
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    ∃ L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ v : EuclideanSpace ℝ (Fin n), (L v) (lastFin n) = ⟪v, ν⟫_ℝ := by
  by_cases h_eq : ν = lastBasisVec n
  · exact ⟨LinearIsometryEquiv.refl ℝ _, fun v ↦ by
      rw [h_eq, LinearIsometryEquiv.coe_refl, id_eq, inner_lastBasisVec]⟩
  · set e : EuclideanSpace ℝ (Fin n) := lastBasisVec n
    have hu_pos : 0 < ‖ν - e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h_eq)
    set w : EuclideanSpace ℝ (Fin n) := ‖ν - e‖⁻¹ • (ν - e)
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hw_inner : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw_norm, one_pow]
    let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := fun v ↦ v - (2 * ⟪w, v⟫_ℝ) • w
        map_add' := fun x y ↦ by simp only [inner_add_right]; module
        map_smul' := fun c x ↦ by simp only [inner_smul_right, RingHom.id_apply]; module }
    have hf_invol (v : EuclideanSpace ℝ (Fin n)) : f (f v) = v := by
      have hinner_fv : ⟪w, f v⟫_ℝ = -⟪w, v⟫_ℝ := by
        change ⟪w, v - (2 * ⟪w, v⟫_ℝ) • w⟫_ℝ = -⟪w, v⟫_ℝ
        rw [inner_sub_right, inner_smul_right, hw_inner]; ring
      change (v - (2 * ⟪w, v⟫_ℝ) • w) - (2 * ⟪w, f v⟫_ℝ) • w = v
      rw [hinner_fv]; module
    have hf_norm (v : EuclideanSpace ℝ (Fin n)) : ‖f v‖ = ‖v‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖v - (2 * ⟪w, v⟫_ℝ) • w‖ ^ 2 = ‖v‖ ^ 2
      rw [norm_sub_sq_real, inner_smul_right, real_inner_comm w v, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, hw_norm, one_pow]; ring
    let L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { f with invFun := f, left_inv := hf_invol, right_inv := hf_invol, norm_map' := hf_norm }
    have hLν : L ν = lastBasisVec n := by
      have he_norm : ‖e‖ = 1 := norm_lastBasisVec
      have hu_sq : ‖ν - e‖ ^ 2 = 2 - 2 * ⟪ν, e⟫_ℝ := by rw [norm_sub_sq_real, hν, he_norm]; ring
      have hu_inner : ⟪ν - e, ν⟫_ℝ = 1 - ⟪ν, e⟫_ℝ := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq, hν, real_inner_comm e ν]; ring
      have hwν : 2 * ⟪w, ν⟫_ℝ = ‖ν - e‖ := by
        have hne : ‖ν - e‖ ≠ 0 := hu_pos.ne'
        rw [inner_smul_left, RCLike.conj_to_real, hu_inner]
        refine mul_right_cancel₀ hne ?_
        calc
          2 * (‖ν - e‖⁻¹ * (1 - ⟪ν, e⟫_ℝ)) * ‖ν - e‖
              = (2 - 2 * ⟪ν, e⟫_ℝ) * (‖ν - e‖⁻¹ * ‖ν - e‖) := by ring
          _ = ‖ν - e‖ * ‖ν - e‖ := by rw [inv_mul_cancel₀ hne, mul_one, ← sq, hu_sq]
      change ν - (2 * ⟪w, ν⟫_ℝ) • w = e
      rw [hwν, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul, sub_sub_cancel]
    exact ⟨L, fun v ↦ by rw [← inner_lastBasisVec, ← hLν, L.inner_map_map]⟩

end LastBasis

/-! ### Exterior $\delta$-Reifenberg flatness and unit-normal equivalence -/

section ReifenbergFlat

/-- Fixed-scale exterior $\delta$-Reifenberg flatness of $\Omega \subseteq \mathbb{R}^n$ at
$x_0 \in \partial \Omega$ up to scale $r_0 > 0$: for every $r \in (0, r_0)$ there exists an affine
isometric coordinate chart $\Phi$ sending $x_0$ to $0$ such that every $x \in B_r(x_0) \cap \Omega$
satisfies $(\Phi(x))_n > -\delta r$. -/
def IsExteriorReifenbergFlatAtWithin {n : ℕ} [NeZero n]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (δ r₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  x₀ ∈ frontier Ω ∧ 0 < r₀ ∧ ∀ r ∈ Ioo 0 r₀,
    ∃ Φ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n),
      Φ x₀ = 0 ∧ ∀ x ∈ Metric.ball x₀ r ∩ Ω, -δ * r < (Φ x) (lastFin n)

/-- Local exterior $\delta$-Reifenberg flatness of $\Omega \subseteq \mathbb{R}^n$ at
$x_0 \in \partial \Omega$ at some positive scale $r_0 > 0$. -/
def IsExteriorReifenbergFlatAt {n : ℕ} [NeZero n]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ r₀ > 0, IsExteriorReifenbergFlatAtWithin Ω δ r₀ x₀

variable {n : ℕ} [NeZero n]

/-- Unfolding equation for `PaperLib.Metric.IsExteriorReifenbergFlatAtWithin`. -/
theorem isExteriorReifenbergFlatAtWithin_def
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (δ r₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsExteriorReifenbergFlatAtWithin Ω δ r₀ x₀ =
      (x₀ ∈ frontier Ω ∧ 0 < r₀ ∧ ∀ r ∈ Ioo 0 r₀,
        ∃ Φ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n),
          Φ x₀ = 0 ∧ ∀ x ∈ Metric.ball x₀ r ∩ Ω, -δ * r < (Φ x) (lastFin n)) := by rfl

/-- Unfolding equation for `PaperLib.Metric.IsExteriorReifenbergFlatAt`. -/
theorem isExteriorReifenbergFlatAt_def
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsExteriorReifenbergFlatAt Ω δ x₀ =
      (∃ r₀ > 0, IsExteriorReifenbergFlatAtWithin Ω δ r₀ x₀) := by rfl

variable {Ω : Set (EuclideanSpace ℝ (Fin n))}

@[grind =]
theorem isExteriorReifenbergFlatAtWithin_iff
    {δ r₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} :
    IsExteriorReifenbergFlatAtWithin Ω δ r₀ x₀ ↔
      x₀ ∈ frontier Ω ∧ 0 < r₀ ∧ ∀ r ∈ Ioo 0 r₀,
        ∃ Φ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n),
          Φ x₀ = 0 ∧ ∀ x ∈ Metric.ball x₀ r ∩ Ω, -δ * r < (Φ x) (lastFin n) := Iff.rfl

@[grind =]
theorem isExteriorReifenbergFlatAt_iff {δ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} :
    IsExteriorReifenbergFlatAt Ω δ x₀ ↔
      ∃ r₀ > 0, IsExteriorReifenbergFlatAtWithin Ω δ r₀ x₀ := Iff.rfl

/-- A point where $\Omega$ is exterior Reifenberg flat within scale $r_0$ lies in `frontier Ω`. -/
theorem IsExteriorReifenbergFlatAtWithin.mem_frontier {δ r₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : IsExteriorReifenbergFlatAtWithin Ω δ r₀ x₀) : x₀ ∈ frontier Ω := h.1

/-- The reference radius $r_0$ in `IsExteriorReifenbergFlatAtWithin` is strictly positive. -/
theorem IsExteriorReifenbergFlatAtWithin.radius_pos {δ r₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : IsExteriorReifenbergFlatAtWithin Ω δ r₀ x₀) : 0 < r₀ := h.2.1

/-- Scale-by-scale isometric coordinate witness from `IsExteriorReifenbergFlatAtWithin`. -/
theorem IsExteriorReifenbergFlatAtWithin.exists_affineIsometryEquiv {δ r₀ r : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : IsExteriorReifenbergFlatAtWithin Ω δ r₀ x₀)
    (hr : r ∈ Ioo 0 r₀) :
    ∃ Φ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n),
      Φ x₀ = 0 ∧ ∀ x ∈ Metric.ball x₀ r ∩ Ω, -δ * r < (Φ x) (lastFin n) := h.2.2 r hr

/-- Fixed-scale exterior Reifenberg flatness implies local exterior Reifenberg flatness. -/
theorem IsExteriorReifenbergFlatAtWithin.isExteriorReifenbergFlatAt {δ r₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : IsExteriorReifenbergFlatAtWithin Ω δ r₀ x₀) :
    IsExteriorReifenbergFlatAt Ω δ x₀ := ⟨r₀, h.radius_pos, h⟩

/-- A point where $\Omega$ is locally exterior Reifenberg flat lies in `frontier Ω`. -/
theorem IsExteriorReifenbergFlatAt.mem_frontier {δ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : IsExteriorReifenbergFlatAt Ω δ x₀) : x₀ ∈ frontier Ω := by
  rcases h with ⟨_, _, hw⟩; exact hw.mem_frontier

/-- Any exterior Reifenberg flatness parameter $\delta$ at a frontier point is nonnegative. -/
theorem IsExteriorReifenbergFlatAtWithin.delta_nonneg {δ r₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : IsExteriorReifenbergFlatAtWithin Ω δ r₀ x₀) : 0 ≤ δ := by
  by_contra hneg; push Not at hneg
  set r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos h.radius_pos
  obtain ⟨Φ, hΦ₀, hΦ⟩ := h.exists_affineIsometryEquiv ⟨hr_pos, half_lt_self h.radius_pos⟩
  obtain ⟨x, hxΩ, hx_dist⟩ :=
    Metric.mem_closure_iff.mp h.mem_frontier.1 (min r (-δ * r)) (lt_min hr_pos (by nlinarith))
  rw [dist_comm] at hx_dist
  have hlo := hΦ x ⟨Metric.mem_ball.mpr (hx_dist.trans_le (min_le_left _ _)), hxΩ⟩
  have hhi : (Φ x) (lastFin n) < -δ * r := calc
    (Φ x) (lastFin n) ≤ ‖(Φ x) (lastFin n)‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖Φ x‖ := PiLp.norm_apply_le (Φ x) (lastFin n)
    _ = dist x x₀ := by rw [← dist_zero_right, ← hΦ₀, Φ.dist_map x x₀]
    _ < -δ * r := hx_dist.trans_le (min_le_right _ _)
  linarith

/-- Any local exterior Reifenberg flatness parameter $\delta$ is nonnegative. -/
theorem IsExteriorReifenbergFlatAt.delta_nonneg {δ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : IsExteriorReifenbergFlatAt Ω δ x₀) : 0 ≤ δ := by
  rcases h with ⟨_, _, hw⟩; exact hw.delta_nonneg

/-- Enlarging $\delta_1 \le \delta_2$ preserves `IsExteriorReifenbergFlatAtWithin`. -/
theorem IsExteriorReifenbergFlatAtWithin.mono_delta {δ₁ δ₂ r₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : IsExteriorReifenbergFlatAtWithin Ω δ₁ r₀ x₀) (hδ : δ₁ ≤ δ₂) :
    IsExteriorReifenbergFlatAtWithin Ω δ₂ r₀ x₀ := by
  refine ⟨h.mem_frontier, h.radius_pos, fun r hr ↦ ?_⟩
  obtain ⟨Φ, hΦ₀, hΦ⟩ := h.exists_affineIsometryEquiv hr
  exact ⟨Φ, hΦ₀, fun x hx ↦ (by nlinarith [hr.1] : -δ₂ * r ≤ -δ₁ * r).trans_lt (hΦ x hx)⟩

/-- Enlarging $\delta_1 \le \delta_2$ preserves `IsExteriorReifenbergFlatAt`. -/
theorem IsExteriorReifenbergFlatAt.mono_delta {δ₁ δ₂ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : IsExteriorReifenbergFlatAt Ω δ₁ x₀) (hδ : δ₁ ≤ δ₂) :
    IsExteriorReifenbergFlatAt Ω δ₂ x₀ := by
  rcases h with ⟨r₀, hr₀, hw⟩; exact ⟨r₀, hr₀, hw.mono_delta hδ⟩

/-- Decreasing $0 < r_1 \le r_2$ preserves `IsExteriorReifenbergFlatAtWithin`. -/
theorem IsExteriorReifenbergFlatAtWithin.mono_radius {δ r₁ r₂ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : IsExteriorReifenbergFlatAtWithin Ω δ r₂ x₀) (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    IsExteriorReifenbergFlatAtWithin Ω δ r₁ x₀ :=
  ⟨h.mem_frontier, hr₁, fun r hr ↦ h.2.2 r ⟨hr.1, hr.2.trans_le hle⟩⟩

/-- Exterior $\delta$-Reifenberg flatness within scale $r_0$ is preserved under affine isometric
equivalences of $\mathbb{R}^n$. -/
theorem IsExteriorReifenbergFlatAtWithin.image_affineIsometryEquiv {δ r₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : IsExteriorReifenbergFlatAtWithin Ω δ r₀ x₀)
    (Ψ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsExteriorReifenbergFlatAtWithin (Ψ '' Ω) δ r₀ (Ψ x₀) := by
  have hfr : Ψ x₀ ∈ frontier (Ψ '' Ω) := by
    have himg := Ψ.toHomeomorph.image_frontier Ω
    simp only [AffineIsometryEquiv.coe_toHomeomorph] at himg
    exact himg ▸ ⟨x₀, h.mem_frontier, rfl⟩
  refine ⟨hfr, h.radius_pos, fun r hr ↦ ?_⟩
  obtain ⟨Φ, hΦ₀, hΦ⟩ := h.exists_affineIsometryEquiv hr
  refine ⟨Ψ.symm.trans Φ, by simp [hΦ₀], fun y hy ↦ ?_⟩
  rcases hy with ⟨hy_ball, x, hxΩ, rfl⟩
  have hx_ball : x ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, ← Ψ.dist_map x x₀]; exact Metric.mem_ball.mp hy_ball
  simpa using hΦ x ⟨hx_ball, hxΩ⟩

/-- Fixed-scale exterior $\delta$-Reifenberg flatness is invariant under affine isometric
equivalences of $\mathbb{R}^n$. -/
theorem isExteriorReifenbergFlatAtWithin_image_affineIsometryEquiv_iff {δ r₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (Ψ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsExteriorReifenbergFlatAtWithin (Ψ '' Ω) δ r₀ (Ψ x₀) ↔
      IsExteriorReifenbergFlatAtWithin Ω δ r₀ x₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_affineIsometryEquiv Ψ⟩
  have himg : Ψ.symm '' (Ψ '' Ω) = Ω := by ext z; simp
  simpa [himg] using h.image_affineIsometryEquiv Ψ.symm

/-- Local exterior $\delta$-Reifenberg flatness is preserved under affine isometric equivalences
of $\mathbb{R}^n$. -/
theorem IsExteriorReifenbergFlatAt.image_affineIsometryEquiv {δ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : IsExteriorReifenbergFlatAt Ω δ x₀)
    (Ψ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsExteriorReifenbergFlatAt (Ψ '' Ω) δ (Ψ x₀) := by
  rcases h with ⟨r₀, hr₀, hw⟩; exact ⟨r₀, hr₀, hw.image_affineIsometryEquiv Ψ⟩

/-- Local exterior $\delta$-Reifenberg flatness is invariant under affine isometric equivalences
of $\mathbb{R}^n$. -/
theorem isExteriorReifenbergFlatAt_image_affineIsometryEquiv_iff {δ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (Ψ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsExteriorReifenbergFlatAt (Ψ '' Ω) δ (Ψ x₀) ↔ IsExteriorReifenbergFlatAt Ω δ x₀ := by
  simp only [IsExteriorReifenbergFlatAt,
    isExteriorReifenbergFlatAtWithin_image_affineIsometryEquiv_iff]

/-- Positive Euclidean dilation by $c > 0$ scales the reference radius $r_0$ to $c r_0$ while
preserving the exact flatness parameter $\delta$. -/
theorem IsExteriorReifenbergFlatAtWithin.smul_set {δ r₀ c : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : IsExteriorReifenbergFlatAtWithin Ω δ r₀ x₀) (hc : 0 < c) :
    IsExteriorReifenbergFlatAtWithin (c • Ω) δ (c * r₀) (c • x₀) := by
  have hc_ne : c ≠ 0 := hc.ne'
  have hfr : c • x₀ ∈ frontier (c • Ω) := by
    have himg := (Homeomorph.smulOfNeZero c hc_ne).image_frontier Ω
    have hset : (Homeomorph.smulOfNeZero c hc_ne :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) '' Ω = c • Ω := by
      ext z; simp [Homeomorph.smulOfNeZero, Set.mem_smul_set]
    rw [hset] at himg; exact himg ▸ ⟨x₀, h.mem_frontier, rfl⟩
  refine ⟨hfr, mul_pos hc h.radius_pos, fun r' hr' ↦ ?_⟩
  set r : ℝ := c⁻¹ * r'
  have hr_lt : r < r₀ := by
    simpa [r, inv_mul_cancel_left₀ hc_ne] using mul_lt_mul_of_pos_left hr'.2 (inv_pos.mpr hc)
  obtain ⟨Φ, hΦ₀, hΦ⟩ := h.exists_affineIsometryEquiv ⟨mul_pos (inv_pos.mpr hc) hr'.1, hr_lt⟩
  let L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := Φ.linearIsometryEquiv
  let Φ' : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (AffineIsometryEquiv.vaddConst ℝ (c • x₀)).symm.trans L.toAffineIsometryEquiv
  refine ⟨Φ', by simp [Φ'], fun y hy ↦ ?_⟩
  rcases hy with ⟨hy_ball, x, hxΩ, rfl⟩
  have hx_ball : x ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm] at hy_ball ⊢
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le] at hy_ball
    simpa [r, inv_mul_cancel_left₀ hc_ne] using mul_lt_mul_of_pos_left hy_ball (inv_pos.mpr hc)
  have hΦx_eq : Φ x = L (x - x₀) := by simpa [L, vsub_eq_sub, hΦ₀] using (Φ.map_vsub x x₀).symm
  have hΦ'y_eq : Φ' (c • x) = c • Φ x := by
    change L (c • x - c • x₀) = c • Φ x; rw [← smul_sub, map_smul, hΦx_eq]
  have hlo := hΦ x ⟨hx_ball, hxΩ⟩
  rw [hΦ'y_eq, PiLp.smul_apply, smul_eq_mul, (mul_inv_cancel_left₀ hc_ne r').symm]
  nlinarith

/-- Positive Euclidean dilation by $c > 0$ preserves `IsExteriorReifenbergFlatAt` with the same
flatness parameter $\delta$. -/
theorem IsExteriorReifenbergFlatAt.smul_set {δ c : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : IsExteriorReifenbergFlatAt Ω δ x₀) (hc : 0 < c) :
    IsExteriorReifenbergFlatAt (c • Ω) δ (c • x₀) := by
  rcases h with ⟨r₀, hr₀, hw⟩; exact ⟨c * r₀, mul_pos hc hr₀, hw.smul_set hc⟩

/-- Characterization of `IsExteriorReifenbergFlatAtWithin` via scale-dependent inward unit normals:
at each scale $r \in (0, r_0)$ there exists a unit vector $\nu_r$ such that
$\langle x - x_0, \nu_r \rangle > -\delta r$ on $B_r(x_0) \cap \Omega$. -/
theorem isExteriorReifenbergFlatAtWithin_iff_unitNormal {δ r₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} :
    IsExteriorReifenbergFlatAtWithin Ω δ r₀ x₀ ↔
      x₀ ∈ frontier Ω ∧ 0 < r₀ ∧ ∀ r ∈ Ioo 0 r₀,
        ∃ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 ∧
          ∀ x ∈ Metric.ball x₀ r ∩ Ω, -δ * r < ⟪x - x₀, ν⟫_ℝ := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun r _ ↦ ⟨?_, ?_⟩
  · rintro ⟨Φ, hΦ₀, hΦ⟩
    let L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := Φ.linearIsometryEquiv
    refine ⟨L.symm (lastBasisVec n), by simp [L], fun x hx ↦ ?_⟩
    have hΦx : Φ x = L (x - x₀) := by simpa [L, vsub_eq_sub, hΦ₀] using (Φ.map_vsub x x₀).symm
    rw [← L.inner_map_map (x - x₀) (L.symm (lastBasisVec n)), L.apply_symm_apply,
      ← hΦx, inner_lastBasisVec]
    exact hΦ x hx
  · rintro ⟨ν, hν, hinner⟩
    obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_lastFin_eq_inner hν
    let Φ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (AffineIsometryEquiv.vaddConst ℝ x₀).symm.trans L.toAffineIsometryEquiv
    exact ⟨Φ, by simp [Φ], fun x hx ↦ (hL (x - x₀)).symm ▸ hinner x hx⟩

/-- Characterization of `IsExteriorReifenbergFlatAt` via scale-dependent inward unit normals. -/
theorem isExteriorReifenbergFlatAt_iff_unitNormal {δ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} :
    IsExteriorReifenbergFlatAt Ω δ x₀ ↔
      ∃ r₀ > 0, x₀ ∈ frontier Ω ∧ 0 < r₀ ∧ ∀ r ∈ Ioo 0 r₀,
        ∃ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 ∧
          ∀ x ∈ Metric.ball x₀ r ∩ Ω, -δ * r < ⟪x - x₀, ν⟫_ℝ := by
  simp only [IsExteriorReifenbergFlatAt, isExteriorReifenbergFlatAtWithin_iff_unitNormal]

end ReifenbergFlat

/-! ### Exterior cone condition and implication of exterior Reifenberg flatness -/

section ExteriorConeCondition

/-- Fixed-scale exterior cone condition of slope $\delta$ for $\Omega \subseteq \mathbb{R}^n$ at
$x_0 \in \partial \Omega$ up to radius $r_0 > 0$: there exists a unit vector $\nu$ such that
$\{x \in B_{r_0}(x_0) \mid \langle x - x_0, \nu \rangle < -\delta \|x - x_0\|\} \subseteq
\Omega^c$. -/
def HasExteriorConeConditionAtWithin {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (δ r₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  x₀ ∈ frontier Ω ∧ 0 < r₀ ∧ ∃ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 ∧
    {x ∈ Metric.ball x₀ r₀ | ⟪x - x₀, ν⟫_ℝ < -δ * ‖x - x₀‖} ⊆ Ωᶜ

/-- Local exterior cone condition of slope $\delta$ at $x_0 \in \partial \Omega$ at some positive
radius $r_0 > 0$. -/
def HasExteriorConeConditionAt {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ r₀ > 0, HasExteriorConeConditionAtWithin Ω δ r₀ x₀

variable {n : ℕ}

/-- Unfolding equation for `PaperLib.Metric.HasExteriorConeConditionAtWithin`. -/
theorem hasExteriorConeConditionAtWithin_def
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (δ r₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    HasExteriorConeConditionAtWithin Ω δ r₀ x₀ =
      (x₀ ∈ frontier Ω ∧ 0 < r₀ ∧ ∃ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 ∧
        {x ∈ Metric.ball x₀ r₀ | ⟪x - x₀, ν⟫_ℝ < -δ * ‖x - x₀‖} ⊆ Ωᶜ) := by rfl

/-- Unfolding equation for `PaperLib.Metric.HasExteriorConeConditionAt`. -/
theorem hasExteriorConeConditionAt_def
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    HasExteriorConeConditionAt Ω δ x₀ =
      (∃ r₀ > 0, HasExteriorConeConditionAtWithin Ω δ r₀ x₀) := by rfl

variable {Ω : Set (EuclideanSpace ℝ (Fin n))}

@[grind =]
theorem hasExteriorConeConditionAtWithin_iff {δ r₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} :
    HasExteriorConeConditionAtWithin Ω δ r₀ x₀ ↔
      x₀ ∈ frontier Ω ∧ 0 < r₀ ∧ ∃ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 ∧
        {x ∈ Metric.ball x₀ r₀ | ⟪x - x₀, ν⟫_ℝ < -δ * ‖x - x₀‖} ⊆ Ωᶜ := Iff.rfl

@[grind =]
theorem hasExteriorConeConditionAt_iff {δ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} :
    HasExteriorConeConditionAt Ω δ x₀ ↔
      ∃ r₀ > 0, HasExteriorConeConditionAtWithin Ω δ r₀ x₀ := Iff.rfl

/-- A point satisfying `HasExteriorConeConditionAtWithin` belongs to `frontier Ω`. -/
theorem HasExteriorConeConditionAtWithin.mem_frontier {δ r₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : HasExteriorConeConditionAtWithin Ω δ r₀ x₀) : x₀ ∈ frontier Ω := h.1

/-- The cone radius $r_0$ in `HasExteriorConeConditionAtWithin` is strictly positive. -/
theorem HasExteriorConeConditionAtWithin.radius_pos {δ r₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : HasExteriorConeConditionAtWithin Ω δ r₀ x₀) : 0 < r₀ := h.2.1

/-- Fixed-scale exterior cone condition implies the local exterior cone condition. -/
theorem HasExteriorConeConditionAtWithin.hasExteriorConeConditionAt {δ r₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : HasExteriorConeConditionAtWithin Ω δ r₀ x₀) :
    HasExteriorConeConditionAt Ω δ x₀ := ⟨r₀, h.radius_pos, h⟩

/-- A point satisfying `HasExteriorConeConditionAt` belongs to `frontier Ω`. -/
theorem HasExteriorConeConditionAt.mem_frontier {δ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : HasExteriorConeConditionAt Ω δ x₀) : x₀ ∈ frontier Ω := by
  rcases h with ⟨_, _, hw⟩; exact hw.mem_frontier

/-- Enlarging $\delta_1 \le \delta_2$ preserves `HasExteriorConeConditionAtWithin`. -/
theorem HasExteriorConeConditionAtWithin.mono_delta {δ₁ δ₂ r₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : HasExteriorConeConditionAtWithin Ω δ₁ r₀ x₀)
    (hδ : δ₁ ≤ δ₂) : HasExteriorConeConditionAtWithin Ω δ₂ r₀ x₀ := by
  rcases h with ⟨hfr, hr₀, ν, hν, hcone⟩
  exact ⟨hfr, hr₀, ν, hν, fun x hx ↦
    hcone ⟨hx.1, hx.2.trans_le (by nlinarith [norm_nonneg (x - x₀)])⟩⟩

/-- Decreasing $0 < r_1 \le r_2$ preserves `HasExteriorConeConditionAtWithin`. -/
theorem HasExteriorConeConditionAtWithin.mono_radius {δ r₁ r₂ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : HasExteriorConeConditionAtWithin Ω δ r₂ x₀)
    (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) : HasExteriorConeConditionAtWithin Ω δ r₁ x₀ := by
  rcases h with ⟨hfr, _, ν, hν, hcone⟩
  exact ⟨hfr, hr₁, ν, hν, fun x hx ↦ hcone ⟨Metric.ball_subset_ball hle hx.1, hx.2⟩⟩

/-- Enlarging $\delta_1 \le \delta_2$ preserves `HasExteriorConeConditionAt`. -/
theorem HasExteriorConeConditionAt.mono_delta {δ₁ δ₂ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : HasExteriorConeConditionAt Ω δ₁ x₀) (hδ : δ₁ ≤ δ₂) :
    HasExteriorConeConditionAt Ω δ₂ x₀ := by
  rcases h with ⟨r₀, hr₀, hw⟩; exact ⟨r₀, hr₀, hw.mono_delta hδ⟩

variable [NeZero n]

/-- For any positive slope $\delta > 0$, the exterior cone condition up to radius $r_0$ implies
exterior $\delta$-Reifenberg flatness up to radius $r_0$ with the same $\delta$ and $r_0$. -/
theorem HasExteriorConeConditionAtWithin.isExteriorReifenbergFlatAtWithin {δ r₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : HasExteriorConeConditionAtWithin Ω δ r₀ x₀)
    (hδ : 0 < δ) : IsExteriorReifenbergFlatAtWithin Ω δ r₀ x₀ := by
  rcases h with ⟨hfr, hr₀, ν, hν, hcone⟩
  rw [isExteriorReifenbergFlatAtWithin_iff_unitNormal]
  refine ⟨hfr, hr₀, fun r hr ↦ ⟨ν, hν, fun x hx ↦ ?_⟩⟩
  have hge : -δ * ‖x - x₀‖ ≤ ⟪x - x₀, ν⟫_ℝ := by
    by_contra hlt; push Not at hlt
    exact hcone ⟨Metric.ball_subset_ball hr.2.le hx.1, hlt⟩ hx.2
  have hnorm_lt : ‖x - x₀‖ < r := by simpa [dist_eq_norm] using hx.1
  exact (by nlinarith : -δ * r < -δ * ‖x - x₀‖).trans_le hge

/-- For an open set $\Omega$ and any nonnegative slope $\delta \ge 0$ (including $\delta = 0$),
the exterior cone condition up to radius $r_0$ implies exterior $\delta$-Reifenberg flatness up to
radius $r_0$. -/
theorem HasExteriorConeConditionAtWithin.isExteriorReifenbergFlatAtWithin_of_isOpen {δ r₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : HasExteriorConeConditionAtWithin Ω δ r₀ x₀)
    (hδ : 0 ≤ δ) (hΩ : IsOpen Ω) : IsExteriorReifenbergFlatAtWithin Ω δ r₀ x₀ := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · rcases h with ⟨hfr, hr₀, ν, hν, hcone⟩
    rw [isExteriorReifenbergFlatAtWithin_iff_unitNormal]
    refine ⟨hfr, hr₀, fun r hr ↦ ⟨ν, hν, fun x hx ↦ ?_⟩⟩
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hΩ x hx.2
    have hdist_lt : ‖x - x₀‖ < r := by simpa [dist_eq_norm] using hx.1
    set η : ℝ := min (ε / 2) ((r - ‖x - x₀‖) / 2)
    have hη_pos : 0 < η := lt_min (half_pos hε_pos) (half_pos (sub_pos.mpr hdist_lt))
    let y : EuclideanSpace ℝ (Fin n) := x - η • ν
    have hy_dist_x : dist y x < ε := by
      rw [dist_eq_norm, show y - x = -(η • ν) from sub_sub_cancel_left x (η • ν), norm_neg,
        norm_smul, Real.norm_of_nonneg hη_pos.le, hν, mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hε_pos)
    have hy_r₀ : y ∈ Metric.ball x₀ r₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have htri : ‖y - x₀‖ ≤ ‖x - x₀‖ + η := calc
        ‖(x - η • ν) - x₀‖ = ‖(x - x₀) - η • ν‖ := by rw [sub_right_comm]
        _ ≤ ‖x - x₀‖ + ‖η • ν‖ := norm_sub_le _ _
        _ = ‖x - x₀‖ + η := by rw [norm_smul, Real.norm_of_nonneg hη_pos.le, hν, mul_one]
      linarith [min_le_right (ε / 2) ((r - ‖x - x₀‖) / 2), hr.2]
    have hge_y : 0 ≤ ⟪y - x₀, ν⟫_ℝ := by
      by_contra hlt; push Not at hlt; exact hcone ⟨hy_r₀, by simpa using hlt⟩ (hε_sub hy_dist_x)
    have hy_inner : ⟪y - x₀, ν⟫_ℝ = ⟪x - x₀, ν⟫_ℝ - η := by
      change ⟪(x - η • ν) - x₀, ν⟫_ℝ = ⟪x - x₀, ν⟫_ℝ - η
      rw [sub_right_comm, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
    linarith
  · exact h.isExteriorReifenbergFlatAtWithin hδ_pos

/-- For any positive slope $\delta > 0$, the local exterior cone condition implies local exterior
$\delta$-Reifenberg flatness. -/
theorem HasExteriorConeConditionAt.isExteriorReifenbergFlatAt {δ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : HasExteriorConeConditionAt Ω δ x₀) (hδ : 0 < δ) :
    IsExteriorReifenbergFlatAt Ω δ x₀ := by
  rcases h with ⟨r₀, hr₀, hw⟩; exact ⟨r₀, hr₀, hw.isExteriorReifenbergFlatAtWithin hδ⟩

/-- For an open set $\Omega$ and any nonnegative slope $\delta \ge 0$, the local exterior cone
condition implies local exterior $\delta$-Reifenberg flatness. -/
theorem HasExteriorConeConditionAt.isExteriorReifenbergFlatAt_of_isOpen {δ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : HasExteriorConeConditionAt Ω δ x₀) (hδ : 0 ≤ δ)
    (hΩ : IsOpen Ω) : IsExteriorReifenbergFlatAt Ω δ x₀ := by
  rcases h with ⟨r₀, hr₀, hw⟩; exact ⟨r₀, hr₀, hw.isExteriorReifenbergFlatAtWithin_of_isOpen hδ hΩ⟩

end ExteriorConeCondition

/-! ### Shifted half-ball geometry for barrier iteration -/

section ShiftedHalfBall

variable {n : ℕ} [NeZero n]

/-- Center $z' - \sigma r e_n$ of a vertically shifted half-ball at horizontal offset $z'$,
shift ratio $\sigma$, and radius $r$. -/
def shiftedHalfBallCenter (z' : EuclideanSpace ℝ (Fin n)) (σ r : ℝ) : EuclideanSpace ℝ (Fin n) :=
  z' - (σ * r) • lastBasisVec n

/-- Vertically shifted open half-ball
$\widetilde{B}_r^+(z', \sigma) = \{x \in B_r(z' - \sigma r e_n) \mid x_n > -\sigma r\}$. -/
def shiftedHalfBall (z' : EuclideanSpace ℝ (Fin n)) (σ r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Metric.ball (shiftedHalfBallCenter z' σ r) r | -σ * r < x (lastFin n)}

/-- Closed flat bottom
$\widetilde{T}_r(z', \sigma) = \{x \in \overline{B}_r(z' - \sigma r e_n) \mid x_n = -\sigma r\}$
of `shiftedHalfBall z' σ r`. -/
def shiftedFlatBottom (z' : EuclideanSpace ℝ (Fin n)) (σ r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) |
    dist x (shiftedHalfBallCenter z' σ r) ≤ r ∧ x (lastFin n) = -σ * r}

/-- Unfolding equation for `PaperLib.Metric.shiftedHalfBallCenter`. -/
theorem shiftedHalfBallCenter_def (z' : EuclideanSpace ℝ (Fin n)) (σ r : ℝ) :
    shiftedHalfBallCenter z' σ r = z' - (σ * r) • lastBasisVec n := by rfl

@[simp, grind =]
theorem shiftedHalfBallCenter_apply_lastFin (z' : EuclideanSpace ℝ (Fin n)) (σ r : ℝ) :
    shiftedHalfBallCenter z' σ r (lastFin n) = z' (lastFin n) - σ * r := by
  simp [shiftedHalfBallCenter]

/-- Horizontal coordinates of `shiftedHalfBallCenter z' σ r` coincide with those of `z'`. -/
theorem shiftedHalfBallCenter_apply_of_ne (z' : EuclideanSpace ℝ (Fin n)) (σ r : ℝ) {i : Fin n}
    (hi : i ≠ lastFin n) : shiftedHalfBallCenter z' σ r i = z' i := by
  simp [shiftedHalfBallCenter, lastBasisVec_apply_of_ne hi]

/-- Unfolding equation for `PaperLib.Metric.shiftedHalfBall`. -/
theorem shiftedHalfBall_def (z' : EuclideanSpace ℝ (Fin n)) (σ r : ℝ) :
    shiftedHalfBall z' σ r =
      {x ∈ Metric.ball (shiftedHalfBallCenter z' σ r) r | -σ * r < x (lastFin n)} := by rfl

@[simp, grind =]
theorem mem_shiftedHalfBall_iff {z' x : EuclideanSpace ℝ (Fin n)} {σ r : ℝ} :
    x ∈ shiftedHalfBall z' σ r ↔
      dist x (shiftedHalfBallCenter z' σ r) < r ∧ -σ * r < x (lastFin n) := by
  simp [shiftedHalfBall]

/-- Every point of `shiftedHalfBall z' σ r` lies in $B_r(z' - \sigma r e_n)$. -/
theorem shiftedHalfBall_subset_ball (z' : EuclideanSpace ℝ (Fin n)) (σ r : ℝ) :
    shiftedHalfBall z' σ r ⊆ Metric.ball (shiftedHalfBallCenter z' σ r) r := fun _ hx ↦ hx.1

/-- Unfolding equation for `PaperLib.Metric.shiftedFlatBottom`. -/
theorem shiftedFlatBottom_def (z' : EuclideanSpace ℝ (Fin n)) (σ r : ℝ) :
    shiftedFlatBottom z' σ r =
      {x : EuclideanSpace ℝ (Fin n) |
        dist x (shiftedHalfBallCenter z' σ r) ≤ r ∧ x (lastFin n) = -σ * r} := by rfl

@[simp, grind =]
theorem mem_shiftedFlatBottom_iff {z' x : EuclideanSpace ℝ (Fin n)} {σ r : ℝ} :
    x ∈ shiftedFlatBottom z' σ r ↔
      dist x (shiftedHalfBallCenter z' σ r) ≤ r ∧ x (lastFin n) = -σ * r := Iff.rfl

/-- When $z'_n = 0$ and $r \ge 0$, the center $z' - \sigma r e_n$ lies on `shiftedFlatBottom`. -/
theorem shiftedHalfBallCenter_mem_shiftedFlatBottom {z' : EuclideanSpace ℝ (Fin n)} {σ r : ℝ}
    (hz' : z' (lastFin n) = 0) (hr : 0 ≤ r) :
    shiftedHalfBallCenter z' σ r ∈ shiftedFlatBottom z' σ r := by simp [hz', hr]

/-- The shifted half-ball `shiftedHalfBall z' σ r` is an open subset of $\mathbb{R}^n$. -/
theorem isOpen_shiftedHalfBall (z' : EuclideanSpace ℝ (Fin n)) (σ r : ℝ) :
    IsOpen (shiftedHalfBall z' σ r) := by
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ x (lastFin n) :=
    PiLp.continuous_apply 2 _ (lastFin n)
  change IsOpen (Metric.ball (shiftedHalfBallCenter z' σ r) r ∩ {x | -σ * r < x (lastFin n)})
  exact Metric.isOpen_ball.inter (isOpen_lt continuous_const hc)

/-- The shifted half-ball `shiftedHalfBall z' σ r` is bounded in $\mathbb{R}^n$. -/
theorem isBounded_shiftedHalfBall (z' : EuclideanSpace ℝ (Fin n)) (σ r : ℝ) :
    Bornology.IsBounded (shiftedHalfBall z' σ r) :=
  Metric.isBounded_ball.subset (shiftedHalfBall_subset_ball z' σ r)

/-- The closure of `shiftedHalfBall z' σ r` is contained in the closed shifted half-ball. -/
theorem closure_shiftedHalfBall_subset (z' : EuclideanSpace ℝ (Fin n)) (σ r : ℝ) :
    closure (shiftedHalfBall z' σ r) ⊆
      {x : EuclideanSpace ℝ (Fin n) |
        dist x (shiftedHalfBallCenter z' σ r) ≤ r ∧ -σ * r ≤ x (lastFin n)} := by
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ x (lastFin n) :=
    PiLp.continuous_apply 2 _ (lastFin n)
  change closure (shiftedHalfBall z' σ r) ⊆
    Metric.closedBall (shiftedHalfBallCenter z' σ r) r ∩ {x | -σ * r ≤ x (lastFin n)}
  exact closure_minimal (fun _ hx ↦ ⟨Metric.ball_subset_closedBall hx.1, hx.2.le⟩)
    (Metric.isClosed_closedBall.inter (isClosed_le continuous_const hc))

/-- The topological frontier of `shiftedHalfBall z' σ r` decomposes into its flat bottom
`shiftedFlatBottom z' σ r` and its upper spherical cap. -/
theorem frontier_shiftedHalfBall_subset (z' : EuclideanSpace ℝ (Fin n)) (σ r : ℝ) :
    frontier (shiftedHalfBall z' σ r) ⊆
      shiftedFlatBottom z' σ r ∪
        {x : EuclideanSpace ℝ (Fin n) |
          dist x (shiftedHalfBallCenter z' σ r) = r ∧ -σ * r < x (lastFin n)} := by
  intro x hx
  rw [(isOpen_shiftedHalfBall z' σ r).frontier_eq] at hx
  obtain ⟨hx_cl, hx_not⟩ := hx
  obtain ⟨hdist_le, hcoord_ge⟩ := closure_shiftedHalfBall_subset z' σ r hx_cl
  rcases eq_or_lt_of_le hcoord_ge with hflat | hcoord_gt
  · exact Or.inl ⟨hdist_le, hflat.symm⟩
  · rcases lt_or_eq_of_le hdist_le with hdist_lt | hdist_eq
    · exact False.elim (hx_not ⟨Metric.mem_ball.mpr hdist_lt, hcoord_gt⟩)
    · exact Or.inr ⟨hdist_eq, hcoord_gt⟩

/-- If $0 < r$, $0 \le \sigma$, and $\|z'\| + \sigma r + r < R$, then the closure of
`shiftedHalfBall z' σ r` is contained in the open ball $B_R(0)$. -/
theorem closure_shiftedHalfBall_subset_ball {z' : EuclideanSpace ℝ (Fin n)} {σ r R : ℝ}
    (hr : 0 < r) (hσ : 0 ≤ σ) (hR : ‖z'‖ + σ * r + r < R) :
    closure (shiftedHalfBall z' σ r) ⊆ Metric.ball 0 R := by
  intro x hx
  have hdist_le : ‖x - shiftedHalfBallCenter z' σ r‖ ≤ r := by
    simpa [dist_eq_norm] using (closure_shiftedHalfBall_subset z' σ r hx).1
  have hcenter_norm : ‖shiftedHalfBallCenter z' σ r‖ ≤ ‖z'‖ + σ * r := calc
    ‖z' - (σ * r) • lastBasisVec n‖ ≤ ‖z'‖ + ‖(σ * r) • lastBasisVec n‖ := norm_sub_le _ _
    _ = ‖z'‖ + σ * r := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hσ hr.le), norm_lastBasisVec, mul_one]
  rw [Metric.mem_ball, dist_zero_right]
  have htri : ‖x‖ ≤ ‖x - shiftedHalfBallCenter z' σ r‖ + ‖shiftedHalfBallCenter z' σ r‖ := by
    simpa [sub_add_cancel] using norm_add_le (x - shiftedHalfBallCenter z' σ r)
      (shiftedHalfBallCenter z' σ r)
  linarith

/-- When $\Omega \cap B_R(0)$ lies strictly above $\{x_n = -\sigma r\}$ and
$\overline{\widetilde{B}_r^+(z', \sigma)} \subseteq B_R(0)$, the frontier of
$\Omega \cap \widetilde{B}_r^+(z', \sigma)$ omits the flat bottom $\widetilde{T}_r(z', \sigma)$ and
is covered by $(\partial \Omega \cap \overline{\widetilde{B}_r^+}) \cup (\Omega \cap
\{x \mid \mathrm{dist}(x, z' - \sigma r e_n) = r \wedge x_n > -\sigma r\})$. -/
theorem frontier_inter_shiftedHalfBall_subset {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {z' : EuclideanSpace ℝ (Fin n)} {σ r R : ℝ}
    (hΩ : ∀ x ∈ Metric.ball 0 R ∩ Ω, -σ * r < x (lastFin n))
    (hcl : closure (shiftedHalfBall z' σ r) ⊆ Metric.ball 0 R) :
    frontier (Ω ∩ shiftedHalfBall z' σ r) ⊆
      (frontier Ω ∩ closure (shiftedHalfBall z' σ r)) ∪
        (Ω ∩ {x : EuclideanSpace ℝ (Fin n) |
          dist x (shiftedHalfBallCenter z' σ r) = r ∧ -σ * r < x (lastFin n)}) := by
  intro x ⟨hx_cl_inter, hx_not_int⟩
  have hx_clΩ : x ∈ closure Ω := closure_mono inter_subset_left hx_cl_inter
  have hx_clB : x ∈ closure (shiftedHalfBall z' σ r) :=
    closure_mono inter_subset_right hx_cl_inter
  by_cases hx_intΩ : x ∈ interior Ω
  · have hx_Ω : x ∈ Ω := interior_subset hx_intΩ
    have hx_not_B : x ∉ shiftedHalfBall z' σ r := fun hx_B ↦ hx_not_int <| by
      rw [interior_inter, (isOpen_shiftedHalfBall z' σ r).interior_eq]; exact ⟨hx_intΩ, hx_B⟩
    have hx_frB : x ∈ frontier (shiftedHalfBall z' σ r) := by
      rw [(isOpen_shiftedHalfBall z' σ r).frontier_eq]; exact ⟨hx_clB, hx_not_B⟩
    rcases frontier_shiftedHalfBall_subset z' σ r hx_frB with hflat | hcap
    · linarith [hΩ x ⟨hcl hx_clB, hx_Ω⟩, hflat.2]
    · exact Or.inr ⟨hx_Ω, hcap⟩
  · exact Or.inl ⟨⟨hx_clΩ, hx_intΩ⟩, hx_clB⟩

/-- Vertical segment points $z = z' + t e_n$ above $z'$ with $z'_n = 0$, $-\sigma r < t$, and
$t + \sigma r < r$ belong to `shiftedHalfBall z' σ r`. -/
theorem mem_shiftedHalfBall_of_vertical {z' : EuclideanSpace ℝ (Fin n)} {σ r t : ℝ}
    (hz' : z' (lastFin n) = 0) (ht_lo : -σ * r < t) (ht_hi : t + σ * r < r) :
    z' + t • lastBasisVec n ∈ shiftedHalfBall z' σ r := by
  rw [mem_shiftedHalfBall_iff]
  refine ⟨?_, by simpa [hz'] using ht_lo⟩
  have hdiff : (z' + t • lastBasisVec n) - shiftedHalfBallCenter z' σ r =
      (t + σ * r) • lastBasisVec n := by rw [shiftedHalfBallCenter_def]; module
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ t + σ * r),
    norm_lastBasisVec, mul_one]
  exact ht_hi

end ShiftedHalfBall

/-! ### Benchmark positive and negative witnesses -/

section Benchmarks

/-- The open upper half-space $\{x \in \mathbb{R}^n \mid x_n > 0\}$ satisfies the exterior cone
condition at the origin with slope $0$ for every positive radius $r_0 > 0$. -/
theorem hasExteriorConeConditionAtWithin_upperHalfSpace {n : ℕ} [NeZero n] {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    HasExteriorConeConditionAtWithin
      {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastFin n)} 0 r₀ 0 := by
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < x (lastFin n)}
  have hopen : IsOpen H := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (lastFin n))
  have hfr : (0 : EuclideanSpace ℝ (Fin n)) ∈ frontier H := by
    rw [hopen.frontier_eq]
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ⟨(ε / 2) • lastBasisVec n,
      by simp [H, half_pos hε], ?_⟩, by simp [H]⟩
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (half_pos hε).le, norm_lastBasisVec, mul_one]
    exact half_lt_self hε
  refine ⟨hfr, hr₀, lastBasisVec n, norm_lastBasisVec, fun x hx hxH ↦ ?_⟩
  have hlt : x (lastFin n) < 0 := by simpa using hx.2
  have hgt : 0 < x (lastFin n) := hxH
  linarith

/-- The open upper half-space $\{x \in \mathbb{R}^n \mid x_n > 0\}$ is exterior
$\delta$-Reifenberg flat at the origin within every scale $r_0 > 0$ for every $\delta \ge 0$. -/
theorem isExteriorReifenbergFlatAtWithin_upperHalfSpace {n : ℕ} [NeZero n] {δ r₀ : ℝ}
    (hδ : 0 ≤ δ) (hr₀ : 0 < r₀) :
    IsExteriorReifenbergFlatAtWithin
      {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastFin n)} δ r₀ 0 :=
  ((hasExteriorConeConditionAtWithin_upperHalfSpace hr₀).isExteriorReifenbergFlatAtWithin_of_isOpen
    le_rfl (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (lastFin n)))).mono_delta hδ

/-- The open upper half-space $\{x \in \mathbb{R}^n \mid x_n > 0\}$ is locally exterior
$\delta$-Reifenberg flat at the origin for every $\delta \ge 0$. -/
theorem isExteriorReifenbergFlatAt_upperHalfSpace {n : ℕ} [NeZero n] {δ : ℝ} (hδ : 0 ≤ δ) :
    IsExteriorReifenbergFlatAt {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastFin n)} δ 0 :=
  (isExteriorReifenbergFlatAtWithin_upperHalfSpace hδ zero_lt_one).isExteriorReifenbergFlatAt

/-- Sharpness of openness at $\delta = 0$: adjoining the origin to the open upper half-space
preserves `HasExteriorConeConditionAtWithin` at slope $0$ while violating
`IsExteriorReifenbergFlatAt` at $\delta = 0$. -/
theorem not_isExteriorReifenbergFlatAt_upperHalfSpace_union_zero (n : ℕ) [NeZero n] :
    HasExteriorConeConditionAtWithin
      ({x : EuclideanSpace ℝ (Fin n) | 0 < x (lastFin n)} ∪ {0}) 0 1 0 ∧
    ¬ IsExteriorReifenbergFlatAt
      ({x : EuclideanSpace ℝ (Fin n) | 0 < x (lastFin n)} ∪ {0}) 0 0 := by
  set Ω : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < x (lastFin n)} ∪ {0}
  refine ⟨?_, ?_⟩
  · have hfr : (0 : EuclideanSpace ℝ (Fin n)) ∈ frontier Ω := by
      refine ⟨subset_closure (Or.inr rfl), fun h0_int ↦ ?_⟩
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
      let y : EuclideanSpace ℝ (Fin n) := -((ε / 2) • lastBasisVec n)
      have hy_ball : y ∈ Metric.ball 0 ε := by
        rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul,
          Real.norm_of_nonneg (half_pos hε_pos).le, norm_lastBasisVec, mul_one]
        exact half_lt_self hε_pos
      have hy_coord : y (lastFin n) = -(ε / 2) := by simp [y]
      rcases hε_sub hy_ball with hy_pos | hy_zero
      · have hgt : 0 < y (lastFin n) := hy_pos; linarith
      · have hzero : y (lastFin n) = 0 := by simp [mem_singleton_iff.mp hy_zero]
        linarith
    refine ⟨hfr, zero_lt_one, lastBasisVec n, norm_lastBasisVec, fun x hx hxΩ ↦ ?_⟩
    have hlt : x (lastFin n) < 0 := by simpa using hx.2
    rcases hxΩ with hx_pos | hx_zero
    · have hgt : 0 < x (lastFin n) := hx_pos; linarith
    · simp [mem_singleton_iff.mp hx_zero] at hlt
  · rintro ⟨r₀, hr₀, hw⟩
    obtain ⟨Φ, hΦ₀, hΦ⟩ := hw.exists_affineIsometryEquiv ⟨half_pos hr₀, half_lt_self hr₀⟩
    have hlt := hΦ 0 ⟨Metric.mem_ball_self (half_pos hr₀), Or.inr rfl⟩
    simp [hΦ₀] at hlt

/-- Every open Euclidean ball $B_R(c)$ ($R > 0$) satisfies `HasExteriorConeConditionAtWithin` with
slope $0$ and arbitrary positive radius $r_0 > 0$ at every boundary point $x_0 \in S_R(c)$. -/
theorem hasExteriorConeConditionAtWithin_ball {n : ℕ} [NeZero n]
    {c x₀ : EuclideanSpace ℝ (Fin n)} {R r₀ : ℝ}
    (hR : 0 < R) (hr₀ : 0 < r₀) (hx₀ : x₀ ∈ Metric.sphere c R) :
    HasExteriorConeConditionAtWithin (Metric.ball c R) 0 r₀ x₀ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨lastBasisVec n, 0, lastBasisVec_ne_zero n⟩⟩
  have hfr : x₀ ∈ frontier (Metric.ball c R) := by rw [frontier_ball c hR.ne']; exact hx₀
  have hcx₀ : ‖c - x₀‖ = R := by rw [norm_sub_rev, ← dist_eq_norm]; exact Metric.mem_sphere.mp hx₀
  set ν : EuclideanSpace ℝ (Fin n) := R⁻¹ • (c - x₀)
  have hν : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hcx₀, inv_mul_cancel₀ hR.ne']
  refine ⟨hfr, hr₀, ν, hν, fun x hx hx_ball ↦ ?_⟩
  have hlt : ⟪x - x₀, ν⟫_ℝ < 0 := by simpa using hx.2
  have hnorm_lt : ‖x - c‖ < R := by simpa [dist_eq_norm] using hx_ball
  have hsq_lt : ‖x - c‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg (x - c)]
  have hexp : ‖x - c‖ ^ 2 = ‖x - x₀‖ ^ 2 - 2 * ⟪x - x₀, c - x₀⟫_ℝ + R ^ 2 := by
    rw [show x - c = (x - x₀) - (c - x₀) by abel, norm_sub_sq_real, hcx₀]
  have hν_pos : 0 < ⟪x - x₀, ν⟫_ℝ := by
    rw [inner_smul_right]; exact mul_pos (inv_pos.mpr hR) (by nlinarith [sq_nonneg ‖x - x₀‖])
  linarith

/-- Every open Euclidean ball $B_R(c)$ ($R > 0$) satisfies `IsExteriorReifenbergFlatAtWithin` at
every boundary point $x_0 \in S_R(c)$ for every $\delta \ge 0$ and every $r_0 > 0$. -/
theorem isExteriorReifenbergFlatAtWithin_ball {n : ℕ} [NeZero n]
    {c x₀ : EuclideanSpace ℝ (Fin n)} {R δ r₀ : ℝ}
    (hR : 0 < R) (hδ : 0 ≤ δ) (hr₀ : 0 < r₀) (hx₀ : x₀ ∈ Metric.sphere c R) :
    IsExteriorReifenbergFlatAtWithin (Metric.ball c R) δ r₀ x₀ :=
  ((hasExteriorConeConditionAtWithin_ball hR hr₀ hx₀).isExteriorReifenbergFlatAtWithin_of_isOpen
    le_rfl Metric.isOpen_ball).mono_delta hδ

/-- Every open Euclidean ball $B_R(c)$ ($R > 0$) is locally exterior $\delta$-Reifenberg flat at
every boundary point $x_0 \in S_R(c)$ for every $\delta \ge 0$ (including $\delta = 0$). -/
theorem isExteriorReifenbergFlatAt_ball {n : ℕ} [NeZero n] {c x₀ : EuclideanSpace ℝ (Fin n)}
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ) (hx₀ : x₀ ∈ Metric.sphere c R) :
    IsExteriorReifenbergFlatAt (Metric.ball c R) δ x₀ :=
  (isExteriorReifenbergFlatAtWithin_ball hR hδ hR hx₀).isExteriorReifenbergFlatAt

/-- For any $R > 0$ and any $\delta < 1$, the punctured ball $B_R(0) \setminus \{0\}$ in
$\mathbb{R}^n$ fails `IsExteriorReifenbergFlatAt` at its isolated puncture $0$. -/
theorem not_isExteriorReifenbergFlatAt_punctured_ball {n : ℕ} [NeZero n] {R δ : ℝ}
    (hR : 0 < R) (hδ : δ < 1) :
    ¬ IsExteriorReifenbergFlatAt (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R \ {0}) δ 0 := by
  intro h
  have hδ₀ : 0 ≤ δ := h.delta_nonneg
  obtain ⟨r₀, hr₀, -, -, hscale⟩ := isExteriorReifenbergFlatAt_iff_unitNormal.mp h
  set r : ℝ := min (r₀ / 2) (R / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₀) (half_pos hR)
  obtain ⟨ν, hν, hinner⟩ := hscale r ⟨hr_pos, (min_le_left _ _).trans_lt (half_lt_self hr₀)⟩
  let s : ℝ := (δ + 1) / 2 * r
  have hs_pos : 0 < s := by positivity
  have hs_lt_r : s < r := by dsimp [s]; nlinarith
  let x : EuclideanSpace ℝ (Fin n) := -(s • ν)
  have hx_norm : ‖x‖ = s := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hs_pos.le, hν, mul_one]
  have hx_r : x ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right, hx_norm]; exact hs_lt_r
  have hx_R : x ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right, hx_norm]
    exact hs_lt_r.trans_le ((min_le_right _ _).trans (half_lt_self hR).le)
  have hx_ne : x ≠ 0 := fun hx0 ↦ by rw [hx0, norm_zero] at hx_norm; linarith
  have hgt := hinner x ⟨hx_r, hx_R, hx_ne⟩
  rw [sub_zero, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, hν, one_pow, mul_one] at hgt
  dsimp [s] at hgt; nlinarith

/-- Negative benchmark in $\mathbb{R}^2$: the punctured unit disk
$B_1(0) \setminus \{0\} \subseteq \mathbb{R}^2$ fails `IsExteriorReifenbergFlatAt` at $0$ for
every $\delta < 1$ (in particular for all $0 \le \delta < 1$). -/
theorem not_isExteriorReifenbergFlatAt_punctured_unitBall {δ : ℝ} (hδ : δ < 1) :
    ¬ IsExteriorReifenbergFlatAt (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0}) δ 0 :=
  not_isExteriorReifenbergFlatAt_punctured_ball zero_lt_one hδ

/-- Sharpness of $\delta < 1$ on punctured balls: at $\delta = 1$, $B_R(0) \setminus \{0\}$
satisfies `IsExteriorReifenbergFlatAtWithin` up to radius $R$. -/
theorem isExteriorReifenbergFlatAtWithin_punctured_ball_one {n : ℕ} [NeZero n] {R : ℝ}
    (hR : 0 < R) :
    IsExteriorReifenbergFlatAtWithin
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R \ {0}) 1 R 0 := by
  have hopen : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R \ {0}) :=
    Metric.isOpen_ball.sdiff isClosed_singleton
  have hfr : (0 : EuclideanSpace ℝ (Fin n)) ∈
      frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R \ {0}) := by
    rw [hopen.frontier_eq]
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, by simp⟩
    set s : ℝ := min (R / 2) (ε / 2)
    have hs_pos : 0 < s := lt_min (half_pos hR) (half_pos hε)
    refine ⟨s • lastBasisVec n, ⟨?_, smul_ne_zero hs_pos.ne' (lastBasisVec_ne_zero n)⟩, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le,
        norm_lastBasisVec, mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hR)
    · rw [dist_zero_left, norm_smul, Real.norm_of_nonneg hs_pos.le, norm_lastBasisVec, mul_one]
      exact (min_le_right _ _).trans_lt (half_lt_self hε)
  refine ⟨hfr, hR, fun r _ ↦ ⟨AffineIsometryEquiv.refl ℝ _, rfl, fun x hx ↦ ?_⟩⟩
  have hx_norm : ‖x‖ < r := by simpa [dist_zero_right] using Metric.mem_ball.mp hx.1
  have hx_abs : |x (lastFin n)| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (lastFin n)
  have hx_coord : -‖x‖ ≤ x (lastFin n) := neg_le.mp ((neg_le_abs _).trans hx_abs)
  change -1 * r < x (lastFin n); linarith

private lemma norm_pair_eq (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = √(a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, sq_abs]

/-- The planar three-quarter space $\{x \in \mathbb{R}^2 \mid x_0 > 0 \vee x_1 > 0\}$ satisfies
`HasExteriorConeConditionAtWithin` at $0$ with slope $1 / \sqrt{2}$ for every $r_0 > 0$. -/
theorem hasExteriorConeConditionAtWithin_threeQuarterPlane {r₀ : ℝ} (hr₀ : 0 < r₀) :
    HasExteriorConeConditionAtWithin
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∨ 0 < x 1} (1 / √2) r₀ 0 := by
  set Q : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0 ∨ 0 < x 1}
  have hc (i : Fin 2) : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x i :=
    PiLp.continuous_apply 2 _ i
  have hopen : IsOpen Q :=
    (isOpen_lt continuous_const (hc 0)).union (isOpen_lt continuous_const (hc 1))
  have hfr : (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier Q := by
    rw [hopen.frontier_eq]
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, by simp [Q]⟩
    have h1 : (1 : Fin 2) = lastFin 2 := rfl
    refine ⟨(ε / 2) • lastBasisVec 2, Or.inr (by simp [h1, half_pos hε]), ?_⟩
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (half_pos hε).le, norm_lastBasisVec, mul_one]
    exact half_lt_self hε
  let ν : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / √2, 1 / √2]
  have h2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
  have hν : ‖ν‖ = 1 := by
    rw [norm_pair_eq, show (1 / √2) ^ 2 + (1 / √2) ^ 2 = 1 by
      rw [div_pow, one_pow, Real.sq_sqrt two_pos.le]; norm_num, Real.sqrt_one]
  refine ⟨hfr, hr₀, ν, hν, fun x hx hxQ ↦ ?_⟩
  have hlt := hx.2
  rw [sub_zero, PiLp.inner_apply] at hlt
  simp only [ν, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hlt
  have hsum_lt : x 0 + x 1 < -‖x‖ := by
    have hmul := mul_lt_mul_of_pos_left hlt h2_pos
    have hne : (√2 : ℝ) ≠ 0 := h2_pos.ne'
    have hlhs : √2 * (1 / √2 * x 0 + 1 / √2 * x 1) = x 0 + x 1 := by field_simp [hne]
    have hrhs : √2 * (-(1 / √2) * ‖x‖) = -‖x‖ := by field_simp [hne]
    linarith
  have hx0_abs : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  have hx1_abs : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
  have hx0_ge : -‖x‖ ≤ x 0 := neg_le.mp ((neg_le_abs _).trans hx0_abs)
  have hx1_ge : -‖x‖ ≤ x 1 := neg_le.mp ((neg_le_abs _).trans hx1_abs)
  rcases hxQ with hx0_pos | hx1_pos <;> linarith

/-- The planar three-quarter space $\{x \in \mathbb{R}^2 \mid x_0 > 0 \vee x_1 > 0\}$ satisfies
`IsExteriorReifenbergFlatAtWithin` at $0$ for every $\delta \ge 1 / \sqrt{2}$ and $r_0 > 0$. -/
theorem isExteriorReifenbergFlatAtWithin_threeQuarterPlane {δ r₀ : ℝ}
    (hδ : 1 / √2 ≤ δ) (hr₀ : 0 < r₀) :
    IsExteriorReifenbergFlatAtWithin
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∨ 0 < x 1} δ r₀ 0 :=
  ((hasExteriorConeConditionAtWithin_threeQuarterPlane hr₀).isExteriorReifenbergFlatAtWithin
    (div_pos one_pos (Real.sqrt_pos.mpr two_pos))).mono_delta hδ

/-- Negative benchmark at a re-entrant corner: the planar three-quarter space
$\{x \in \mathbb{R}^2 \mid x_0 > 0 \vee x_1 > 0\}$ fails `IsExteriorReifenbergFlatAt` at $0$ for
$\delta = 1 / 2$ (strictly below the sharp corner slope $1 / \sqrt{2}$). -/
theorem not_isExteriorReifenbergFlatAt_threeQuarterPlane_half :
    ¬ IsExteriorReifenbergFlatAt
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∨ 0 < x 1} (1 / 2) 0 := by
  intro h
  obtain ⟨r₀, hr₀, -, -, hscale⟩ := isExteriorReifenbergFlatAt_iff_unitNormal.mp h
  set r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀
  obtain ⟨ν, hν, hinner⟩ := hscale r ⟨hr_pos, half_lt_self hr₀⟩
  have hν_sq : ν 0 ^ 2 + ν 1 ^ 2 = 1 := by
    have h1 : ‖ν‖ ^ 2 = 1 := by rw [hν, one_pow]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
    simpa [Fin.sum_univ_two, sq_abs] using h1
  have hpt (u v : ℝ) (huv : u ^ 2 + v ^ 2 < 1) (hor : 0 < u ∨ 0 < v) :
      -(1 / 2) < u * ν 0 + v * ν 1 := by
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u * r, v * r]
    have hp_ball : p ∈ Metric.ball 0 r := by
      rw [Metric.mem_ball, dist_zero_right, norm_pair_eq]
      exact (Real.sqrt_lt' hr_pos).mpr (by nlinarith [sq_pos_of_pos hr_pos])
    have hp_mem : 0 < p 0 ∨ 0 < p 1 := by
      rcases hor with hu | hv
      · exact Or.inl (by simp [p, mul_pos hu hr_pos])
      · exact Or.inr (by simp [p, mul_pos hv hr_pos])
    have hin := hinner p ⟨hp_ball, hp_mem⟩
    rw [sub_zero, PiLp.inner_apply] at hin
    simp only [p, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hin
    nlinarith
  have h1 := hpt (-(9 / 10)) (1 / 10) (by norm_num) (Or.inr (by norm_num))
  have h2 := hpt (1 / 10) (-(9 / 10)) (by norm_num) (Or.inl (by norm_num))
  have h3 := hpt (9 / 10) 0 (by norm_num) (Or.inl (by norm_num))
  have h4 := hpt 0 (9 / 10) (by norm_num) (Or.inr (by norm_num))
  have ha_hi : ν 0 < 5 / 8 := by linarith
  have ha_lo : -(5 / 8) < ν 0 := by linarith
  have hb_hi : ν 1 < 5 / 8 := by linarith
  have hb_lo : -(5 / 8) < ν 1 := by linarith
  nlinarith [ha_hi, ha_lo, hb_hi, hb_lo]

end Benchmarks

end PaperLib.Metric
