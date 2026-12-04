module

public import PaperLib.Geometry.EuclideanConeSurface.Basic
public import PaperLib.Geometry.EuclideanConeSurface.EllipticResidue

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Manifold.Connected

/-!
# Cyclic Holonomy Principal Divisors, Angle Splitting, and the Holonomy Theorem

This module establishes the cyclic circle subgroup rigidity lattice, the principal divisor theorem
for Euclidean cone metrics with cyclic rotational holonomy on a torus, and the two-cone-point
Holonomy Theorem together with its doubly-periodic residue and metric angle-splitting forms.

## Main declarations

- `TauCeti.cyclicCircleSubgroup_le_iff_circleExp_mem`,
  `TauCeti.eq_cyclicCircleSubgroup_of_le`,
  `TauCeti.eq_cyclicCircleSubgroup_six_of_lt_three`,
  `TauCeti.eq_cyclicCircleSubgroup_six_of_lt_two`,
  `TauCeti.eq_cyclicCircleSubgroup_four_of_lt_two`,
  `TauCeti.strictSupergroup_cyclic_of_open_angle_mem`,
  `TauCeti.strictSupergroup_cyclic_of_angle_split`
- `TauCeti.EuclideanConeSurface.instPathConnectedSpaceSmoothLocus`,
  `TauCeti.EuclideanConeSurface.exists_int_curvature_eq_of_rotHolonomyGroup_le_cyclic`,
  `TauCeti.EuclideanConeSurface.exists_meromorphic_divisor_of_rotHolonomyGroup_le_cyclic`,
  `TauCeti.EuclideanConeSurface.principalDivisor_of_rotHolonomyGroup_le_cyclic`
- `TauCeti.EuclideanConeSurface.holonomy_theorem_torus_two_cone_points`,
  `TauCeti.EuclideanConeSurface.holonomy_theorem_markedComplexTorus_two_cone_points_residue`
-/

public section
noncomputable section

open Set Filter Topology ChartedSpace StructureGroupoid
open scoped Manifold ContDiff UpperHalfPlane

namespace TauCeti

/-! ### Part 1: Subgroup Lattice of $C_N \le S^1$ and Angle-Splitting Bounds -/

/-- For positive `n`, a subgroup `H ≤ Circle` contains `cyclicCircleSubgroup n` if and only if it
contains the primitive generator `Circle.exp (2 * Real.pi / n)`. -/
theorem cyclicCircleSubgroup_le_iff_circleExp_mem {n : ℕ} (hn : 0 < n) (H : Subgroup Circle) :
    cyclicCircleSubgroup n ≤ H ↔ Circle.exp (2 * Real.pi / n) ∈ H := by
  refine ⟨fun hle ↦ ?_, fun hmem u hu ↦ ?_⟩
  · have h1 := hle (circleExp_mem_cyclicCircleSubgroup 1 hn)
    simpa only [Int.cast_one, mul_one] using h1
  · rw [mem_cyclicCircleSubgroup_iff] at hu
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    rw [← Circle.exp_natCast_mul, Circle.exp_eq_one] at hu
    obtain ⟨k, hk⟩ := hu
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hθ : θ = (k : ℝ) * (2 * Real.pi / n) := by
      field_simp [hn_ne] at hk ⊢; linarith
    rw [hθ, Circle.exp_intCast_mul]
    exact H.zpow_mem hmem k

/-- **Subgroup lattice classification of `cyclicCircleSubgroup N`**: every subgroup `H ≤ Circle`
contained in `cyclicCircleSubgroup N` (`0 < N`) equals `cyclicCircleSubgroup d` for a positive
divisor `d ∣ N`. -/
theorem eq_cyclicCircleSubgroup_of_le {N : ℕ} (hN : 0 < N) {H : Subgroup Circle}
    (hH : H ≤ cyclicCircleSubgroup N) :
    ∃ d : ℕ, 0 < d ∧ d ∣ N ∧ H = cyclicCircleSubgroup d := by
  let ζ : Circle := Circle.exp (2 * Real.pi / N)
  let A : AddSubgroup ℤ :=
    { carrier := {r : ℤ | ζ ^ r ∈ H}
      zero_mem' := by simp [H.one_mem]
      add_mem' := fun {a b} ha hb ↦ by change ζ ^ (a + b) ∈ H; rw [zpow_add]; exact H.mul_mem ha hb
      neg_mem' := fun {a} ha ↦ by change ζ ^ (-a) ∈ H; rw [zpow_neg]; exact H.inv_mem ha }
  have hcyc : IsAddCyclic A := AddSubgroup.isAddCyclic A
  obtain ⟨m, hm⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq A).mp hcyc
  have hN_mem : (N : ℤ) ∈ A := by
    change ζ ^ (N : ℤ) ∈ H
    rw [zpow_natCast]
    have h1 := circleExp_mem_cyclicCircleSubgroup 1 hN
    rw [Int.cast_one, mul_one, mem_cyclicCircleSubgroup_iff] at h1
    rw [h1]; exact H.one_mem
  let k : ℕ := m.natAbs
  have hm_eq : AddSubgroup.zmultiples (k : ℤ) = A := by
    rw [Int.zmultiples_natAbs, hm]
  have hk_dvd : k ∣ N := by
    rw [← hm_eq, Int.mem_zmultiples_iff] at hN_mem
    exact Int.natCast_dvd_natCast.mp hN_mem
  have hk_pos : 0 < k :=
    Nat.pos_of_ne_zero fun hk0 ↦ hN.ne' (zero_dvd_iff.mp (hk0 ▸ hk_dvd))
  let d : ℕ := N / k
  have hd_mul : k * d = N := Nat.mul_div_cancel' hk_dvd
  have hd_dvd : d ∣ N := ⟨k, hd_mul.symm.trans (mul_comm k d)⟩
  have hd_pos : 0 < d :=
    Nat.pos_of_ne_zero fun hd0 ↦ hN.ne' (by rw [← hd_mul, hd0, mul_zero])
  refine ⟨d, hd_pos, hd_dvd, le_antisymm (fun u hu ↦ ?_) ?_⟩
  · have huN : u ^ N = 1 := mem_cyclicCircleSubgroup_iff.mp (hH hu)
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    rw [← Circle.exp_natCast_mul, Circle.exp_eq_one] at huN
    obtain ⟨r, hr⟩ := huN
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hθ : θ = (r : ℝ) * (2 * Real.pi / N) := by
      field_simp [hN_ne] at hr ⊢; linarith
    have hrA : r ∈ A := by
      change ζ ^ r ∈ H
      dsimp only [ζ]; rw [← Circle.exp_intCast_mul, ← hθ]; exact hu
    rw [← hm_eq, Int.mem_zmultiples_iff] at hrA
    obtain ⟨q, rfl⟩ := hrA
    rw [mem_cyclicCircleSubgroup_iff, hθ, Circle.exp_intCast_mul, ← zpow_natCast, ← zpow_mul]
    have hexp : ((k : ℤ) * q) * (d : ℤ) = q * (N : ℤ) := by
      have hcast : (k : ℤ) * (d : ℤ) = (N : ℤ) := by exact_mod_cast hd_mul
      calc ((k : ℤ) * q) * (d : ℤ) = q * ((k : ℤ) * (d : ℤ)) := by ring
        _ = q * (N : ℤ) := by rw [hcast]
    rw [hexp, mul_comm q (N : ℤ), zpow_mul, zpow_natCast]
    have hζN : ζ ^ N = 1 := by
      have h1 := circleExp_mem_cyclicCircleSubgroup 1 hN
      simpa only [ζ, Int.cast_one, mul_one, mem_cyclicCircleSubgroup_iff] using h1
    rw [hζN, one_zpow]
  · rw [cyclicCircleSubgroup_le_iff_circleExp_mem hd_pos]
    have hkA : (k : ℤ) ∈ A := by rw [← hm_eq]; exact AddSubgroup.mem_zmultiples (k : ℤ)
    have hζk : ζ ^ (k : ℤ) ∈ H := hkA
    dsimp only [ζ] at hζk
    rw [← Circle.exp_intCast_mul] at hζk
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have harg : ((k : ℤ) : ℝ) * (2 * Real.pi / N) = 2 * Real.pi / d := by
      have hN_eq : (N : ℝ) = (k : ℝ) * (d : ℝ) := by exact_mod_cast hd_mul.symm
      rw [Int.cast_natCast, hN_eq]; field_simp [hk_ne, hd_ne]
    rwa [harg] at hζk

/-- Any subgroup `H ≤ cyclicCircleSubgroup 6` strictly containing `cyclicCircleSubgroup 3` equals
`cyclicCircleSubgroup 6`. -/
theorem eq_cyclicCircleSubgroup_six_of_lt_three {H : Subgroup Circle}
    (hlt : cyclicCircleSubgroup 3 < H) (hle : H ≤ cyclicCircleSubgroup 6) :
    H = cyclicCircleSubgroup 6 := by
  obtain ⟨d, hd_pos, hd_dvd, rfl⟩ := eq_cyclicCircleSubgroup_of_le (by decide) hle
  have h3d : 3 ∣ d := (cyclicCircleSubgroup_le_iff (by decide)).mp hlt.le
  have hd3_ne : d ≠ 3 := fun h ↦ hlt.ne (h ▸ rfl)
  have hd_le : d ≤ 6 := Nat.le_of_dvd (by decide) hd_dvd
  obtain ⟨q, rfl⟩ := h3d
  have hq : q = 2 := by omega
  rw [hq]

/-- Any subgroup `H ≤ cyclicCircleSubgroup 6` strictly containing `cyclicCircleSubgroup 2` equals
`cyclicCircleSubgroup 6`. -/
theorem eq_cyclicCircleSubgroup_six_of_lt_two {H : Subgroup Circle}
    (hlt : cyclicCircleSubgroup 2 < H) (hle : H ≤ cyclicCircleSubgroup 6) :
    H = cyclicCircleSubgroup 6 := by
  obtain ⟨d, hd_pos, hd_dvd, rfl⟩ := eq_cyclicCircleSubgroup_of_le (by decide) hle
  have h2d : 2 ∣ d := (cyclicCircleSubgroup_le_iff (by decide)).mp hlt.le
  have hd2_ne : d ≠ 2 := fun h ↦ hlt.ne (h ▸ rfl)
  have hd_le : d ≤ 6 := Nat.le_of_dvd (by decide) hd_dvd
  obtain ⟨q, rfl⟩ := h2d
  have hq_ne_two : q ≠ 2 := fun hq2 ↦ by
    rw [hq2] at hd_dvd; norm_num at hd_dvd
  have hq : q = 3 := by omega
  rw [hq]

/-- Any subgroup `H ≤ cyclicCircleSubgroup 4` strictly containing `cyclicCircleSubgroup 2` equals
`cyclicCircleSubgroup 4`. -/
theorem eq_cyclicCircleSubgroup_four_of_lt_two {H : Subgroup Circle}
    (hlt : cyclicCircleSubgroup 2 < H) (hle : H ≤ cyclicCircleSubgroup 4) :
    H = cyclicCircleSubgroup 4 := by
  obtain ⟨d, hd_pos, hd_dvd, rfl⟩ := eq_cyclicCircleSubgroup_of_le (by decide) hle
  have h2d : 2 ∣ d := (cyclicCircleSubgroup_le_iff (by decide)).mp hlt.le
  have hd2_ne : d ≠ 2 := fun h ↦ hlt.ne (h ▸ rfl)
  have hd_le : d ≤ 4 := Nat.le_of_dvd (by decide) hd_dvd
  obtain ⟨q, rfl⟩ := h2d
  have hq : q = 2 := by omega
  rw [hq]

/-- **Open-interval rotation strict supergroup lemma**: if `cyclicCircleSubgroup n ≤ H` (`1 ≤ n`)
and `Circle.exp θ ∈ H` for an angle `θ ∈ (0, 2π / n)`, then `cyclicCircleSubgroup n < H`. -/
theorem strictSupergroup_cyclic_of_open_angle_mem {n : ℕ} (hn : 1 ≤ n) {H : Subgroup Circle}
    (hle : cyclicCircleSubgroup n ≤ H) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi / n))
    (hmem : Circle.exp θ ∈ H) :
    cyclicCircleSubgroup n < H := by
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hexp_mem : Circle.exp θ ∈ cyclicCircleSubgroup n := heq ▸ hmem
  rw [mem_cyclicCircleSubgroup_iff, ← Circle.exp_natCast_mul, Circle.exp_eq_one] at hexp_mem
  obtain ⟨k, hk⟩ := hexp_mem
  have hlt1 : (n : ℝ) * θ < 2 * Real.pi := by
    have := mul_lt_mul_of_pos_left hθ.2 hn_pos
    rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
  have hpos1 : 0 < (n : ℝ) * θ := mul_pos hn_pos hθ.1
  rw [hk] at hpos1 hlt1
  have hk_pos : (0 : ℤ) < k := by
    exact_mod_cast pos_of_mul_pos_left hpos1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  have hk_lt_one : k < (1 : ℤ) := by
    have hr : (k : ℝ) < 1 := by
      nlinarith [Real.pi_pos]
    exact_mod_cast hr
  omega

/-- **Angle-splitting strict supergroup lemma**: if `cyclicCircleSubgroup n ≤ H` (`1 ≤ n`) and the
angle `2π / n` splits into `α + β = 2π / n` with `0 < β ≤ α` such that `Circle.exp α ∈ H` or
`Circle.exp β ∈ H`, then `cyclicCircleSubgroup n < H`. -/
theorem strictSupergroup_cyclic_of_angle_split {n : ℕ} (hn : 1 ≤ n) {H : Subgroup Circle}
    (hle : cyclicCircleSubgroup n ≤ H) {α β : ℝ} (hβ_pos : 0 < β) (hβα : β ≤ α)
    (hsum : α + β = 2 * Real.pi / n) (hmem : Circle.exp α ∈ H ∨ Circle.exp β ∈ H) :
    cyclicCircleSubgroup n < H := by
  rcases hmem with hα | hβ
  · exact strictSupergroup_cyclic_of_open_angle_mem hn hle ⟨by linarith, by linarith⟩ hα
  · exact strictSupergroup_cyclic_of_open_angle_mem hn hle ⟨hβ_pos, by linarith⟩ hβ

/-! ### Part 2: Path-Connectedness of the Smooth Locus and Cyclic Principal Divisors -/

namespace EuclideanConeSurface

section ConnectedSmoothLocus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]

/-- When `M` is connected, removing the finite cone set `S.coneSet` leaves `S.SmoothLocus`
path-connected (since `ℂ` has real dimension $2 > 1$). -/
instance instPathConnectedSpaceSmoothLocus (S : EuclideanConeSurface M) [ConnectedSpace M] :
    PathConnectedSpace S.SmoothLocus :=
  isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_of_finite_of_one_lt_rank (E := ℂ)
      (by simp [Complex.rank_real_complex]) S.coneSet.finite_toSet)

/-- If the rotational holonomy group `S.rotHolonomyGroup x₀` on a connected Riemann surface `M` is
contained in `cyclicCircleSubgroup n` (`0 < n`), then at every point `p : M` the curvature
`S.curvature p` is an integer multiple of `2π / n` (`S.curvature p = 2 * π * k / n` with `k < n`).
-/
theorem exists_int_curvature_eq_of_rotHolonomyGroup_le_cyclic (S : EuclideanConeSurface M)
    [ConnectedSpace M] (x₀ : S.SmoothLocus) {n : ℕ} (hn : 0 < n)
    (hH : S.rotHolonomyGroup x₀ ≤ cyclicCircleSubgroup n) (p : M) :
    ∃ k : ℤ, S.curvature p = 2 * Real.pi * (k : ℝ) / n ∧ k < (n : ℤ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hp : p ∈ S.coneSet
  · have hmem : Circle.exp (S.curvature p) ∈ cyclicCircleSubgroup n :=
      hH (S.circleExp_curvature_mem_rotHolonomyGroup x₀ hp)
    rw [mem_cyclicCircleSubgroup_iff, ← Circle.exp_natCast_mul, Circle.exp_eq_one] at hmem
    obtain ⟨k, hk⟩ := hmem
    have hcurv : S.curvature p = 2 * Real.pi * (k : ℝ) / n := by
      field_simp [hn_pos.ne'] at hk ⊢; linarith
    have hlt : k < (n : ℤ) := by
      have hcurv_lt := S.curvature_lt_two_pi p
      rw [hcurv, div_lt_iff₀ hn_pos] at hcurv_lt
      have hkr : (k : ℝ) < (n : ℝ) := by nlinarith [Real.pi_pos]
      exact_mod_cast hkr
    exact ⟨k, hcurv, hlt⟩
  · exact ⟨0, by simp [S.curvature_of_not_mem hp], Int.natCast_pos.mpr hn⟩

end ConnectedSmoothLocus

section TorusCoordinate

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

private theorem isLocalDiffeomorph_markedComplexTorusMk (τ : ℍ) :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (Complex.markedComplexTorusMk τ) := by
  rw [Complex.markedComplexTorusMk_def, (Complex.periodLattice τ).coe_orbitRelQuotientMkHom]
  exact TauCeti.isLocalDiffeomorph_addQuotientMk (G := Complex.periodLattice τ) (M := ℂ)
    (I := 𝓘(ℂ)) (n := ω)

private def torusCoord (τ : ℍ) (Φ : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Complex.MarkedComplexTorus τ)
    (z₀ : ℂ) (y : M) : ℂ :=
  (isLocalDiffeomorph_markedComplexTorusMk τ z₀).localInverse (Φ y)

private theorem torusCoord_eventuallyEq_add_period (τ : ℍ)
    (Φ : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Complex.MarkedComplexTorus τ) {z₁ z₂ : ℂ} {x : M}
    (hz₁ : Complex.markedComplexTorusMk τ z₁ = Φ x)
    (hz₂ : Complex.markedComplexTorusMk τ z₂ = Φ x) :
    torusCoord τ Φ z₂ =ᶠ[𝓝 x] fun y ↦ torusCoord τ Φ z₁ y + (z₂ - z₁) := by
  have hmem : z₂ - z₁ ∈ Complex.periodLattice τ :=
    Complex.markedComplexTorusMk_eq_iff.mp (hz₂.trans hz₁.symm)
  let h₁ := isLocalDiffeomorph_markedComplexTorusMk τ z₁
  let h₂ := isLocalDiffeomorph_markedComplexTorusMk τ z₂
  have hx₁ : Φ x ∈ h₁.localInverse.source := hz₁ ▸ h₁.localInverse_mem_source
  have hL₁z₁ : h₁.localInverse (Φ x) = z₁ := by
    rw [← hz₁]; exact h₁.localInverse_left_inv h₁.localInverse_mem_target
  have hshift : Tendsto (fun w : ℂ ↦ w + (z₂ - z₁)) (𝓝 z₁) (𝓝 z₂) := by
    have hc : Continuous (fun w : ℂ ↦ w + (z₂ - z₁)) := continuous_id.add continuous_const
    simpa only [add_sub_cancel] using hc.continuousAt (x := z₁) |>.tendsto
  have hcomp_z₁ : ∀ᶠ w in 𝓝 z₁,
      h₂.localInverse (Complex.markedComplexTorusMk τ w) = w + (z₂ - z₁) := by
    filter_upwards [hshift.eventually
      (h₂.localInverse.open_target.mem_nhds h₂.localInverse_mem_target)] with w hw
    have heq : Complex.markedComplexTorusMk τ (w + (z₂ - z₁)) = Complex.markedComplexTorusMk τ w :=
      Complex.markedComplexTorusMk_eq_iff.mpr (by simpa only [add_sub_cancel_left] using hmem)
    rw [← heq]; exact h₂.localInverse_left_inv hw
  have hcont_L₁ : Tendsto (fun y ↦ h₁.localInverse (Φ y)) (𝓝 x) (𝓝 z₁) := by
    have ht := ((hz₁ ▸ h₁.continuousAt_localInverse).comp Φ.continuous.continuousAt).tendsto
    rwa [Function.comp_apply, hL₁z₁] at ht
  filter_upwards [Φ.continuous.continuousAt.eventually (h₁.localInverse_open_source.mem_nhds hx₁),
    hcont_L₁.eventually hcomp_z₁] with y hy₁ hy_eq
  change h₂.localInverse (Φ y) = h₁.localInverse (Φ y) + (z₂ - z₁)
  exact (congrArg h₂.localInverse (h₁.localInverse_right_inv hy₁)).symm.trans hy_eq

private theorem analyticAt_torusCoord_comp_symm (τ : ℍ)
    (Φ : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Complex.MarkedComplexTorus τ)
    {e : OpenPartialHomeomorph M ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 M)
    {x : M} (hx : x ∈ e.source) {z₀ : ℂ} (hz₀ : Complex.markedComplexTorusMk τ z₀ = Φ x) :
    AnalyticAt ℂ (torusCoord τ Φ z₀ ∘ e.symm) (e x) ∧
      deriv (torusCoord τ Φ z₀ ∘ e.symm) (e x) ≠ 0 := by
  let h₀ := isLocalDiffeomorph_markedComplexTorusMk τ z₀
  have hω_ne : (ω : ℕ∞ω) ≠ 0 := by simp
  have hx₀ : Φ x ∈ h₀.localInverse.source := hz₀ ▸ h₀.localInverse_mem_source
  have hmd_coord : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (torusCoord τ Φ z₀) y := by
    filter_upwards [Φ.continuous.continuousAt.eventually
      (h₀.localInverse_open_source.mem_nhds hx₀)] with y hy
    exact ((h₀.contMDiffOn_localInverse.contMDiffAt
      (h₀.localInverse_open_source.mem_nhds hy)).mdifferentiableAt hω_ne).comp y
        (Φ.contMDiff.contMDiffAt.mdifferentiableAt hω_ne)
  have han : AnalyticAt ℂ (torusCoord τ Φ z₀ ∘ e.symm) (e x) :=
    TauCeti.analyticAt_chart_comp_comp_symm he
      (IsManifold.chart_mem_maximalAtlas (torusCoord τ Φ z₀ x)) hx (mem_chart_source ℂ _) hmd_coord
  have hinv_md : ∀ᶠ w in 𝓝 z₀,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w ↦ Φ.symm (Complex.markedComplexTorusMk τ w)) w :=
    Eventually.of_forall fun w ↦
      (Φ.symm.contMDiff.contMDiffAt.mdifferentiableAt hω_ne).comp w
        (((Complex.contMDiff_markedComplexTorusMk τ ω).contMDiffAt).mdifferentiableAt hω_ne)
  have hfx : Φ.symm (Complex.markedComplexTorusMk τ z₀) = x := by rw [hz₀, Φ.symm_apply_apply]
  have han_inv : AnalyticAt ℂ (fun w ↦ e (Φ.symm (Complex.markedComplexTorusMk τ w))) z₀ :=
    TauCeti.analyticAt_chart_comp_comp_symm (IsManifold.chart_mem_maximalAtlas z₀) he
      (mem_chart_source ℂ z₀) (hfx.symm ▸ hx) hinv_md
  have hev_id : (fun w ↦ (torusCoord τ Φ z₀ ∘ e.symm)
      (e (Φ.symm (Complex.markedComplexTorusMk τ w)))) =ᶠ[𝓝 z₀] id := by
    have ht_inv : Tendsto (fun w ↦ Φ.symm (Complex.markedComplexTorusMk τ w)) (𝓝 z₀) (𝓝 x) := by
      have ht := (hinv_md.self_of_nhds).continuousAt.tendsto
      rwa [hfx] at ht
    filter_upwards [ht_inv.eventually (e.open_source.mem_nhds hx),
      h₀.localInverse.open_target.mem_nhds h₀.localInverse_mem_target] with w hw_e hw_t
    dsimp only [Function.comp_apply, torusCoord]
    rw [e.left_inv hw_e, Φ.apply_symm_apply, h₀.localInverse_left_inv hw_t, id_eq]
  refine ⟨han, fun h0 ↦ zero_ne_one (α := ℂ) ?_⟩
  have hval0 : e (Φ.symm (Complex.markedComplexTorusMk τ z₀)) = e x := congrArg e hfx
  have hcomp_deriv := ((hval0 ▸ han.differentiableAt.hasDerivAt).comp z₀
    han_inv.differentiableAt.hasDerivAt).congr_of_eventuallyEq hev_id.symm
  have h1 : deriv (torusCoord τ Φ z₀ ∘ e.symm) (e x) *
      deriv (fun w ↦ e (Φ.symm (Complex.markedComplexTorusMk τ w))) z₀ = 1 := by
    have h1' := hcomp_deriv.unique (hasDerivAt_id z₀)
    rwa [hval0] at h1'
  rwa [h0, zero_mul] at h1

private def chosenTorusCoord (τ : ℍ) (Φ : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Complex.MarkedComplexTorus τ)
    (x : M) : M → ℂ :=
  torusCoord τ Φ (Function.surjInv (Complex.isOpenQuotientMap_markedComplexTorusMk τ).surjective
    (Φ x))

private theorem markedComplexTorusMk_surjInv (τ : ℍ)
    (Φ : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Complex.MarkedComplexTorus τ) (x : M) :
    Complex.markedComplexTorusMk τ
      (Function.surjInv (Complex.isOpenQuotientMap_markedComplexTorusMk τ).surjective (Φ x)) =
        Φ x :=
  Function.surjInv_eq (Complex.isOpenQuotientMap_markedComplexTorusMk τ).surjective (Φ x)

private theorem deriv_chosenTorusCoord_comp_symm_eq (τ : ℍ)
    (Φ : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Complex.MarkedComplexTorus τ)
    {e : OpenPartialHomeomorph M ℂ} {x : M} (hx : x ∈ e.source)
    {z₀ : ℂ} (hz₀ : Complex.markedComplexTorusMk τ z₀ = Φ x) :
    deriv (chosenTorusCoord τ Φ x ∘ e.symm) (e x) =
      deriv (torusCoord τ Φ z₀ ∘ e.symm) (e x) := by
  have hev := torusCoord_eventuallyEq_add_period τ Φ hz₀ (markedComplexTorusMk_surjInv τ Φ x)
  have hev_w : chosenTorusCoord τ Φ x ∘ e.symm =ᶠ[𝓝 (e x)]
      fun w ↦ (torusCoord τ Φ z₀ ∘ e.symm) w +
        (Function.surjInv (Complex.isOpenQuotientMap_markedComplexTorusMk τ).surjective (Φ x) -
          z₀) :=
    (e.tendsto_symm hx).eventually hev
  rw [hev_w.deriv_eq, deriv_add_const]

end TorusCoordinate

section PrincipalDivisorConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

private def devBranch [IsManifold 𝓘(ℂ) 1 M] (S : EuclideanConeSurface M) (x₀ : S.SmoothLocus)
    (e : OpenPartialHomeomorph M ℂ) (u : UniversalCover x₀) (w : ℂ) : ℂ :=
  pullbackChart S.coneSet e
    (fun y ↦ S.developingMap x₀
      ((UniversalCover.isCoveringMap x₀).isLocalHomeomorph.localInverseAt u y)) w

private theorem devBranch_eventuallyEq_smul_pullbackFlatChart [IsManifold 𝓘(ℂ) 1 M]
    (S : EuclideanConeSurface M) (x₀ : S.SmoothLocus) (e : OpenPartialHomeomorph M ℂ)
    {x : S.SmoothLocus} (hx : x.1 ∈ e.source) (u : UniversalCover x₀) (hu : u.proj = x) :
    devBranch S x₀ e u =ᶠ[𝓝 (e x.1)]
      fun w ↦ pathTransport EuclideanMotion2D ℂ u.path • S.pullbackFlatChart e x w := by
  let hp := (UniversalCover.isCoveringMap x₀).isLocalHomeomorph
  let L := hp.localInverseAt u
  have hx_L : x ∈ L.source := hu ▸ hp.apply_self_mem_localInverseAt_source
  have hLu : L x = u := hu ▸ hp.localInverseAt_apply_self
  have hev_dev := universalDevelopingMap_eventuallyEq_chartAt EuclideanMotion2D ℂ x₀ u
  obtain ⟨V_dev, hV_dev_prop, hV_dev_open, hu_V_dev⟩ := eventually_nhds_iff.mp
    (by rwa [← S.developingMap_def x₀] at hev_dev)
  have hx_open : x ∈ L.source ∩ L ⁻¹' V_dev := ⟨hx_L, by change L x ∈ V_dev; rwa [hLu]⟩
  have hopen_L : IsOpen (L.source ∩ L ⁻¹' V_dev) :=
    L.continuousOn.isOpen_inter_preimage L.open_source hV_dev_open
  obtain ⟨W_M, hWM_open, hWM_eq⟩ := isOpen_induced_iff.mp hopen_L
  have hx_WM : x.1 ∈ W_M := by
    have : x ∈ Subtype.val ⁻¹' W_M := hWM_eq ▸ hx_open
    exact this
  have hts : Tendsto e.symm (𝓝 (e x.1)) (𝓝 x.1) := e.tendsto_symm hx
  filter_upwards [hts.eventually (S.isOpen_compl_coneSet.mem_nhds x.2),
    hts.eventually (hWM_open.mem_nhds hx_WM)] with w hwnot hwWM
  have hmem_ind : (⟨e.symm w, hwnot⟩ : S.SmoothLocus) ∈ L.source ∩ L ⁻¹' V_dev :=
    hWM_eq.symm ▸ hwWM
  have hw_eq : S.developingMap x₀ (L ⟨e.symm w, hwnot⟩) =
      pathTransport EuclideanMotion2D ℂ u.path • chartAt ℂ u (L ⟨e.symm w, hwnot⟩) :=
    hV_dev_prop _ hmem_ind.2
  change pullbackChart S.coneSet e _ w =
    pathTransport EuclideanMotion2D ℂ u.path • S.pullbackFlatChart e x w
  rw [pullbackChart_apply_of_not_mem hwnot, hw_eq, S.pullbackFlatChart_apply_of_not_mem e x hwnot]
  congr 1
  have hchart := hp.chartAt_chartedSpaceComap_apply (H := ℂ) u (L ⟨e.symm w, hwnot⟩)
  rw [hchart, hu]
  exact congrArg (chartAt ℂ x) (hp.apply_localInverseAt_of_mem hmem_ind.1)

private theorem deriv_devBranch_pow_eq_of_proj [IsManifold 𝓘(ℂ) 1 M] (S : EuclideanConeSurface M)
    (x₀ : S.SmoothLocus) {n : ℕ} (hH : S.rotHolonomyGroup x₀ ≤ cyclicCircleSubgroup n)
    (e : OpenPartialHomeomorph M ℂ) {x : S.SmoothLocus} (hx : x.1 ∈ e.source)
    {u₁ u₂ : UniversalCover x₀} (hu₁ : u₁.proj = x) (hu₂ : u₂.proj = x) :
    (deriv (devBranch S x₀ e u₁) (e x.1)) ^ n =
      (deriv (devBranch S x₀ e u₂) (e x.1)) ^ n := by
  obtain ⟨γ, rfl⟩ := UniversalCover.proj_eq_iff_mem_orbit.mp (hu₁.trans hu₂.symm)
  have hev₁ := devBranch_eventuallyEq_smul_pullbackFlatChart S x₀ e hx (γ • u₂) hu₁
  have hev₂ := devBranch_eventuallyEq_smul_pullbackFlatChart S x₀ e hx u₂ hu₂
  by_cases hdiff : DifferentiableAt ℂ (S.pullbackFlatChart e x) (e x.1)
  · have hd₁ : deriv (devBranch S x₀ e (γ • u₂)) (e x.1) =
        ((pathTransport EuclideanMotion2D ℂ (γ • u₂).path).rot : ℂ) *
          deriv (S.pullbackFlatChart e x) (e x.1) :=
      (((EuclideanMotion2D.hasDerivAt_smul _ _).comp (e x.1)
        hdiff.hasDerivAt).congr_of_eventuallyEq hev₁).deriv
    have hd₂ : deriv (devBranch S x₀ e u₂) (e x.1) =
        ((pathTransport EuclideanMotion2D ℂ u₂.path).rot : ℂ) *
          deriv (S.pullbackFlatChart e x) (e x.1) :=
      (((EuclideanMotion2D.hasDerivAt_smul _ _).comp (e x.1)
        hdiff.hasDerivAt).congr_of_eventuallyEq hev₂).deriv
    have hpath : pathTransport EuclideanMotion2D ℂ (γ • u₂).path =
        S.affineHolonomyHom x₀ γ * pathTransport EuclideanMotion2D ℂ u₂.path := by
      rcases u₂ with ⟨p, q⟩
      change pathTransport EuclideanMotion2D ℂ (γ⁻¹.toPath.trans q) = _
      rw [pathTransport_trans, S.affineHolonomyHom_apply, holonomyHom_apply]
    have hrot_pow : (((S.affineHolonomyHom x₀ γ).rot : ℂ)) ^ n = 1 := by
      have hmem : S.rotHolonomyHom x₀ γ ∈ cyclicCircleSubgroup n :=
        hH ((S.mem_rotHolonomyGroup_iff x₀).mpr ⟨γ, rfl⟩)
      rw [mem_cyclicCircleSubgroup_iff, S.rotHolonomyHom_apply] at hmem
      simpa only [Circle.coe_pow, Circle.coe_one] using congrArg ((↑) : Circle → ℂ) hmem
    rw [hd₁, hd₂, hpath, EuclideanMotion2D.mul_rot, Circle.coe_mul, mul_assoc, mul_pow,
      hrot_pow, one_mul]
  · have hnd₁ : ¬ DifferentiableAt ℂ (devBranch S x₀ e (γ • u₂)) (e x.1) := fun hd ↦ hdiff <| by
      set g := pathTransport EuclideanMotion2D ℂ (γ • u₂).path
      have hinv : S.pullbackFlatChart e x =ᶠ[𝓝 (e x.1)]
          fun w ↦ g⁻¹ • devBranch S x₀ e (γ • u₂) w :=
        hev₁.mono fun w hw ↦ by dsimp only at hw ⊢; rw [hw, inv_smul_smul]
      exact (((EuclideanMotion2D.hasDerivAt_smul g⁻¹ _).comp (e x.1)
        hd.hasDerivAt).congr_of_eventuallyEq hinv).differentiableAt
    have hnd₂ : ¬ DifferentiableAt ℂ (devBranch S x₀ e u₂) (e x.1) := fun hd ↦ hdiff <| by
      set g := pathTransport EuclideanMotion2D ℂ u₂.path
      have hinv : S.pullbackFlatChart e x =ᶠ[𝓝 (e x.1)]
          fun w ↦ g⁻¹ • devBranch S x₀ e u₂ w :=
        hev₂.mono fun w hw ↦ by dsimp only at hw ⊢; rw [hw, inv_smul_smul]
      exact (((EuclideanMotion2D.hasDerivAt_smul g⁻¹ _).comp (e x.1)
        hd.hasDerivAt).congr_of_eventuallyEq hinv).differentiableAt
    rw [deriv_zero_of_not_differentiableAt hnd₁, deriv_zero_of_not_differentiableAt hnd₂]

private def chosenDevLift [IsManifold 𝓘(ℂ) 1 M] [ConnectedSpace M]
    (S : EuclideanConeSurface M) (x₀ : S.SmoothLocus) (x : S.SmoothLocus) :
    UniversalCover x₀ :=
  Function.surjInv (UniversalCover.proj_surjective (x₀ := x₀)) x

private theorem proj_chosenDevLift [IsManifold 𝓘(ℂ) 1 M] [ConnectedSpace M]
    (S : EuclideanConeSurface M) (x₀ : S.SmoothLocus) (x : S.SmoothLocus) :
    (chosenDevLift S x₀ x).proj = x :=
  Function.surjInv_eq (UniversalCover.proj_surjective (x₀ := x₀)) x

private def ratioFunction [IsManifold 𝓘(ℂ) 1 M] [ConnectedSpace M]
    (S : EuclideanConeSurface M) (x₀ : S.SmoothLocus) (n : ℕ) (τ : ℍ)
    (Φ : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Complex.MarkedComplexTorus τ) (x : M) : ℂ :=
  by classical exact if hx : x ∉ S.coneSet then
    (deriv (chosenTorusCoord τ Φ x ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) ^ n /
      (deriv (devBranch S x₀ (chartAt ℂ x) (chosenDevLift S x₀ ⟨x, hx⟩)) (chartAt ℂ x x)) ^ n
  else 0

private theorem ratioFunction_eq_in_maximalAtlas [IsManifold 𝓘(ℂ) 1 M] [ConnectedSpace M]
    (S : EuclideanConeSurface M) (x₀ : S.SmoothLocus) {n : ℕ}
    (hH : S.rotHolonomyGroup x₀ ≤ cyclicCircleSubgroup n) (τ : ℍ)
    (Φ : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Complex.MarkedComplexTorus τ)
    {e : OpenPartialHomeomorph M ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 M)
    {x : S.SmoothLocus} (hx_e : x.1 ∈ e.source)
    {z₀ : ℂ} (hz₀ : Complex.markedComplexTorusMk τ z₀ = Φ x.1)
    {u : UniversalCover x₀} (hu : u.proj = x) :
    ratioFunction S x₀ n τ Φ x.1 =
      (deriv (torusCoord τ Φ z₀ ∘ e.symm) (e x.1)) ^ n /
        (deriv (devBranch S x₀ e u) (e x.1)) ^ n := by
  have hdef : ratioFunction S x₀ n τ Φ x.1 =
      (deriv (chosenTorusCoord τ Φ x.1 ∘ (chartAt ℂ x.1).symm) (chartAt ℂ x.1 x.1)) ^ n /
        (deriv (devBranch S x₀ (chartAt ℂ x.1) (chosenDevLift S x₀ x))
          (chartAt ℂ x.1 x.1)) ^ n := by
    classical simp [ratioFunction, x.2]
  rw [hdef, deriv_chosenTorusCoord_comp_symm_eq τ Φ (mem_chart_source ℂ x.1) hz₀,
    deriv_devBranch_pow_eq_of_proj S x₀ hH (chartAt ℂ x.1) (mem_chart_source ℂ x.1)
      (proj_chosenDevLift S x₀ x) hu]
  let c := chartAt ℂ x.1
  have hc_max : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 M := IsManifold.chart_mem_maximalAtlas x.1
  have hx_c : x.1 ∈ c.source := mem_chart_source ℂ x.1
  have han_tr : AnalyticAt ℂ (e ∘ c.symm) (c x.1) :=
    TauCeti.analyticAt_symm_trans hc_max he hx_c hx_e
  have htr_ne : deriv (e ∘ c.symm) (c x.1) ≠ 0 :=
    TauCeti.deriv_symm_trans_ne_zero hc_max he hx_c hx_e
  have htr_val : (e ∘ c.symm) (c x.1) = e x.1 := by simp [c, c.left_inv hx_c]
  have han_Z := (analyticAt_torusCoord_comp_symm τ Φ he hx_e hz₀).1
  have hev_Z : torusCoord τ Φ z₀ ∘ c.symm =ᶠ[𝓝 (c x.1)]
      (torusCoord τ Φ z₀ ∘ e.symm) ∘ (e ∘ c.symm) := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hx_c),
      (c.tendsto_symm hx_c).eventually (e.open_source.mem_nhds hx_e)] with w _ hw_e
    simp only [Function.comp_apply, e.left_inv hw_e]
  have hd_Z : deriv (torusCoord τ Φ z₀ ∘ c.symm) (c x.1) =
      deriv (torusCoord τ Φ z₀ ∘ e.symm) (e x.1) * deriv (e ∘ c.symm) (c x.1) := by
    have hc_deriv := ((htr_val ▸ han_Z.differentiableAt.hasDerivAt).comp (c x.1)
      han_tr.differentiableAt.hasDerivAt).congr_of_eventuallyEq hev_Z
    simpa only [htr_val] using hc_deriv.deriv
  have hev_tr : ∀ {e₁ e₂ : OpenPartialHomeomorph M ℂ}, x.1 ∈ e₁.source → x.1 ∈ e₂.source →
      devBranch S x₀ e₁ u =ᶠ[𝓝 (e₁ x.1)] devBranch S x₀ e₂ u ∘ (e₂ ∘ e₁.symm) :=
    fun {e₁ e₂} hx₁ hx₂ ↦ by
      have hts := e₁.tendsto_symm hx₁
      filter_upwards [hts.eventually (e₂.open_source.mem_nhds hx₂),
        hts.eventually (S.isOpen_compl_coneSet.mem_nhds x.2)] with w hw₂ hwnot
      dsimp only [Function.comp_apply, devBranch]
      have hw₂_not : e₂.symm (e₂ (e₁.symm w)) ∉ S.coneSet := by rwa [e₂.left_inv hw₂]
      rw [pullbackChart_apply_of_not_mem hwnot, pullbackChart_apply_of_not_mem hw₂_not]
      exact congrArg (fun y : S.SmoothLocus ↦ S.developingMap x₀
        ((UniversalCover.isCoveringMap x₀).isLocalHomeomorph.localInverseAt u y))
        (Subtype.ext (e₂.left_inv hw₂).symm)
  have hd_dev : deriv (devBranch S x₀ c u) (c x.1) =
      deriv (devBranch S x₀ e u) (e x.1) * deriv (e ∘ c.symm) (c x.1) := by
    obtain ⟨c_amb, _, hc_amb_deriv⟩ := S.hasDerivAt_pullbackFlatChart_ambient x
    have hdiff_c : DifferentiableAt ℂ (devBranch S x₀ c u) (c x.1) :=
      (((EuclideanMotion2D.hasDerivAt_smul _ _).comp (c x.1) hc_amb_deriv).congr_of_eventuallyEq
        (devBranch_eventuallyEq_smul_pullbackFlatChart S x₀ c hx_c u hu)).differentiableAt
    have han_tr_inv : AnalyticAt ℂ (c ∘ e.symm) (e x.1) :=
      TauCeti.analyticAt_symm_trans he hc_max hx_e hx_c
    have htr_inv_val : (c ∘ e.symm) (e x.1) = c x.1 := by simp [c, e.left_inv hx_e]
    have hdiff_e : DifferentiableAt ℂ (devBranch S x₀ e u) (e x.1) :=
      (((htr_inv_val ▸ hdiff_c.hasDerivAt).comp (e x.1)
        han_tr_inv.differentiableAt.hasDerivAt).congr_of_eventuallyEq
        (hev_tr hx_e hx_c)).differentiableAt
    have hdiff_e' : HasDerivAt (devBranch S x₀ e u) (deriv (devBranch S x₀ e u) (e x.1))
        ((e ∘ c.symm) (c x.1)) := by
      rw [htr_val]
      exact hdiff_e.hasDerivAt
    exact ((hdiff_e'.comp (c x.1) han_tr.differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (hev_tr hx_c hx_e)).deriv
  rw [hd_Z, hd_dev, mul_pow, mul_pow, mul_div_mul_right _ _ (pow_ne_zero n htr_ne)]

private theorem meromorphicAt_and_order_ratioFunction [IsManifold 𝓘(ℂ) 1 M] [ConnectedSpace M]
    (S : EuclideanConeSurface M) (x₀ : S.SmoothLocus) {n : ℕ} (hn : 0 < n)
    (hH : S.rotHolonomyGroup x₀ ≤ cyclicCircleSubgroup n) (τ : ℍ)
    (Φ : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Complex.MarkedComplexTorus τ)
    {k : M → ℤ} (hk : ∀ p : M, S.curvature p = 2 * Real.pi * (k p : ℝ) / n) (p : M) :
    TauCeti.RiemannSurface.MeromorphicAt (ratioFunction S x₀ n τ Φ) p ∧
      TauCeti.RiemannSurface.meromorphicOrderAt (ratioFunction S x₀ n τ Φ) p = k p := by
  classical
  obtain ⟨r, e, hr_pos, he_max, hp_src, hep, he_tgt, h_iso, h_deriv⟩ := S.hasConeChart p
  let z_p := Function.surjInv (Complex.isOpenQuotientMap_markedComplexTorusMk τ).surjective (Φ p)
  have hz_p : Complex.markedComplexTorusMk τ z_p = Φ p := markedComplexTorusMk_surjInv τ Φ p
  obtain ⟨han_Zp, hd_Zp_ne⟩ := analyticAt_torusCoord_comp_symm τ Φ he_max hp_src hz_p
  rw [hep] at han_Zp hd_Zp_ne
  let h₀ := isLocalDiffeomorph_markedComplexTorusMk τ z_p
  have hx₀ : Φ p ∈ h₀.localInverse.source := hz_p ▸ h₀.localInverse_mem_source
  have hts_e : Tendsto e.symm (𝓝 (0 : ℂ)) (𝓝 p) := hep ▸ e.tendsto_symm hp_src
  let D : Set ℂ := Metric.ball (0 : ℂ) r \ {0}
  have hD_sub_tgt : D ⊆ e.target := he_tgt.symm ▸ Set.sdiff_subset
  have hw_not_cone : ∀ w ∈ D, e.symm w ∉ S.coneSet := fun w hw hmem ↦ hw.2 <| by
    change w = 0
    calc w = e (e.symm w) := (e.right_inv (hD_sub_tgt hw)).symm
      _ = e p := congrArg e (h_iso _ (e.map_target (hD_sub_tgt hw)) hmem)
      _ = 0 := hep
  let G : ℂ → ℂ := fun w ↦ if hw : w ∈ D then
    (deriv (devBranch S x₀ e (chosenDevLift S x₀ ⟨e.symm w, hw_not_cone w hw⟩)) w) ^ n else 0
  have hα_mul : (n : ℝ) * (S.coneAngle p / (2 * Real.pi) - 1) = -(k p : ℝ) := by
    have hcurv := hk p; rw [S.curvature_def] at hcurv
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h2pi_ne : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    field_simp [hn_ne, h2pi_ne] at hcurv ⊢; linarith
  have hG_loc : ∀ w₀ ∈ D, ∃ C₀ : ℂ, C₀ ≠ 0 ∧ ∀ᶠ w in 𝓝 w₀, G w = C₀ * w ^ (-k p) := fun w₀ hw₀ ↦ by
    let x_w₀ : S.SmoothLocus := ⟨e.symm w₀, hw_not_cone w₀ hw₀⟩
    have hx_w₀_src : x_w₀.1 ∈ e.source := e.map_target (hD_sub_tgt hw₀)
    have hex_w₀ : e x_w₀.1 = w₀ := e.right_inv (hD_sub_tgt hw₀)
    have hx_w₀_ne : x_w₀.1 ≠ p := fun heq ↦
      hw₀.2 (Set.mem_singleton_iff.mpr (by rw [← hex_w₀, heq, hep]))
    obtain ⟨c_loc, logBranch, hc_ne, hlog_ev⟩ := (h_deriv x_w₀ hx_w₀_src).1 hx_w₀_ne
    rw [hex_w₀] at hlog_ev
    let u₀ := chosenDevLift S x₀ x_w₀
    have hu₀ : u₀.proj = x_w₀ := proj_chosenDevLift S x₀ x_w₀
    have hev_u₀ := devBranch_eventuallyEq_smul_pullbackFlatChart S x₀ e hx_w₀_src u₀ hu₀
    rw [hex_w₀] at hev_u₀
    let hp_cov := (UniversalCover.isCoveringMap x₀).isLocalHomeomorph
    let L₀ := hp_cov.localInverseAt u₀
    have hx_L₀ : x_w₀ ∈ L₀.source := hu₀ ▸ hp_cov.apply_self_mem_localInverseAt_source
    obtain ⟨W_M, hWM_open, hWM_eq⟩ := isOpen_induced_iff.mp L₀.open_source
    have hx_WM : x_w₀.1 ∈ W_M := by exact (hWM_eq ▸ hx_L₀ : x_w₀ ∈ Subtype.val ⁻¹' W_M)
    obtain ⟨U_ev, hU_ev_eq, hU_ev_open, hw₀_U⟩ := eventually_nhds_iff.mp hev_u₀
    obtain ⟨V_log, hV_log_prop, hV_log_open, hw₀_V⟩ := eventually_nhds_iff.mp hlog_ev
    have hD_open : IsOpen D := Metric.isOpen_ball.sdiff isClosed_singleton
    let W_nbd : Set ℂ := D ∩ U_ev ∩ V_log ∩ (e.target ∩ e.symm ⁻¹' W_M)
    have hW_nbd_open : IsOpen W_nbd :=
      ((hD_open.inter hU_ev_open).inter hV_log_open).inter
        (e.continuousOn_symm.isOpen_inter_preimage e.open_target hWM_open)
    have hw₀_nbd : w₀ ∈ W_nbd := ⟨⟨⟨hw₀, hw₀_U⟩, hw₀_V⟩, hD_sub_tgt hw₀, hx_WM⟩
    set rot₀ : ℂ := ((pathTransport EuclideanMotion2D ℂ u₀.path).rot : ℂ)
    refine ⟨(rot₀ * c_loc) ^ n, pow_ne_zero n (mul_ne_zero (Circle.coe_ne_zero _) hc_ne), ?_⟩
    filter_upwards [hW_nbd_open.mem_nhds hw₀_nbd] with w ⟨⟨⟨hwD, hwU⟩, hwV⟩, hw_tgt, hwWM⟩
    have hGw : G w = (deriv (devBranch S x₀ e
        (chosenDevLift S x₀ ⟨e.symm w, hw_not_cone w hwD⟩)) w) ^ n :=
      dite_eq_left_of_eq_true (eq_true hwD)
    let x_w : S.SmoothLocus := ⟨e.symm w, hw_not_cone w hwD⟩
    have hx_w_src : x_w.1 ∈ e.source := e.map_target hw_tgt
    have hex_w : e x_w.1 = w := e.right_inv hw_tgt
    have hx_w_L₀ : x_w ∈ L₀.source := hWM_eq.symm ▸ hwWM
    let u_w : UniversalCover x₀ := L₀ x_w
    have hu_w_proj : u_w.proj = x_w := hp_cov.apply_localInverseAt_of_mem hx_w_L₀
    have hpow_eq := deriv_devBranch_pow_eq_of_proj S x₀ hH e hx_w_src
      (proj_chosenDevLift S x₀ x_w) hu_w_proj
    rw [hex_w] at hpow_eq
    have hev_uw_u0 : devBranch S x₀ e u_w =ᶠ[𝓝 w] devBranch S x₀ e u₀ := by
      have heq_L : L₀ =ᶠ[𝓝 x_w] hp_cov.localInverseAt u_w := by
        have hcomp : hp_cov.localInverseAt u_w ∘ UniversalCover.proj =ᶠ[𝓝 u_w] id :=
          hp_cov.localInverseAt_comp_eventuallyEq continuousAt_id
            hp_cov.self_mem_localInverseAt_target (Eventually.of_forall fun _ ↦ rfl)
        have hcont_L₀ : ContinuousAt L₀ x_w :=
          L₀.continuousOn.continuousAt (L₀.open_source.mem_nhds hx_w_L₀)
        filter_upwards [L₀.open_source.mem_nhds hx_w_L₀, hcont_L₀.eventually hcomp] with y hy hy_eq
        have hy_eq' : hp_cov.localInverseAt u_w (L₀ y).proj = L₀ y := hy_eq
        rwa [hp_cov.apply_localInverseAt_of_mem hy, eq_comm] at hy_eq'
      obtain ⟨O_S, hOS_eq, hOS_open, hxw_OS⟩ := eventually_nhds_iff.mp heq_L
      obtain ⟨O_M, hOM_open, hOM_eq⟩ := isOpen_induced_iff.mp hOS_open
      have hxw_OM : x_w.1 ∈ O_M := by exact (hOM_eq ▸ hxw_OS : x_w ∈ Subtype.val ⁻¹' O_M)
      filter_upwards [hD_open.mem_nhds hwD,
        (hex_w ▸ e.tendsto_symm hx_w_src).eventually (hOM_open.mem_nhds hxw_OM)] with z hzD hzOM
      dsimp only [devBranch]
      rw [pullbackChart_apply_of_not_mem (hw_not_cone z hzD),
        pullbackChart_apply_of_not_mem (hw_not_cone z hzD),
        ← hOS_eq _ (hOM_eq.symm ▸ hzOM)]
    rw [hGw, hpow_eq, hev_uw_u0.deriv_eq]
    have hderiv_flat : HasDerivAt (S.pullbackFlatChart e x_w₀)
        (c_loc * Complex.exp
          (((S.coneAngle p / (2 * Real.pi) - 1 : ℝ) : ℂ) * logBranch w)) w := by
      rw [S.pullbackFlatChart_eq]; exact (hV_log_prop w hwV).2.2
    have hderiv_u0 : HasDerivAt (devBranch S x₀ e u₀)
        (rot₀ * (c_loc * Complex.exp
          (((S.coneAngle p / (2 * Real.pi) - 1 : ℝ) : ℂ) * logBranch w))) w :=
      ((EuclideanMotion2D.hasDerivAt_smul _ _).comp w hderiv_flat).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU_ev_open.mem_nhds hwU) hU_ev_eq)
    rw [hderiv_u0.deriv, ← mul_assoc, mul_pow, ← Complex.exp_nat_mul]
    congr 1
    have hexp_eq : ((n : ℂ) * (((S.coneAngle p / (2 * Real.pi) - 1 : ℝ) : ℂ) * logBranch w)) =
        ((-k p : ℤ) : ℂ) * logBranch w := by
      rw [← mul_assoc]; congr 1; exact_mod_cast hα_mul
    rw [hexp_eq, Complex.exp_int_mul, (hV_log_prop w hwV).2.1]
  have hD_conn : IsConnected D :=
    TauCeti.isConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex]) (0 : ℂ) hr_pos
  let H_const : D → ℂ := fun w ↦ G w.1 * w.1 ^ (k p)
  have hH_lc : IsLocallyConstant H_const := by
    rw [IsLocallyConstant.iff_exists_open]
    intro w₀
    obtain ⟨C₀, _, hC₀_ev⟩ := hG_loc w₀.1 w₀.2
    obtain ⟨W₀, hW₀_eq, hW₀_open, hw₀_W₀⟩ := eventually_nhds_iff.mp hC₀_ev
    refine ⟨Subtype.val ⁻¹' W₀, hW₀_open.preimage continuous_subtype_val, hw₀_W₀, fun w hw ↦ ?_⟩
    have hw_ne : w.1 ≠ 0 := w.2.2
    have hw₀_ne : w₀.1 ≠ 0 := w₀.2.2
    change G w.1 * w.1 ^ (k p) = G w₀.1 * w₀.1 ^ (k p)
    have h1 : G w.1 = C₀ * w.1 ^ (-k p) := hW₀_eq w.1 hw
    have h2 : G w₀.1 = C₀ * w₀.1 ^ (-k p) := hW₀_eq w₀.1 hw₀_W₀
    rw [h1, h2, mul_assoc, mul_assoc, ← zpow_add₀ hw_ne, ← zpow_add₀ hw₀_ne, neg_add_cancel]
    simp
  let _ : PreconnectedSpace D := Subtype.preconnectedSpace hD_conn.isPreconnected
  obtain ⟨w_base, hw_base⟩ := hD_conn.nonempty
  obtain ⟨C_base, hC_base_ne, hC_base_ev⟩ := hG_loc w_base hw_base
  have hH_base : H_const ⟨w_base, hw_base⟩ = C_base := by
    dsimp only [H_const]
    have hw_ne : w_base ≠ 0 := hw_base.2
    rw [hC_base_ev.self_of_nhds, mul_assoc, ← zpow_add₀ hw_ne, neg_add_cancel, zpow_zero, mul_one]
  have hG_eq : ∀ w ∈ D, G w = C_base * w ^ (-k p) := fun w hw ↦ by
    have hconst_eq : H_const ⟨w, hw⟩ = C_base :=
      (hH_lc.apply_eq_of_preconnectedSpace ⟨w, hw⟩ ⟨w_base, hw_base⟩).trans hH_base
    dsimp only [H_const] at hconst_eq
    have hw_ne : w ≠ 0 := hw.2
    calc G w = (G w * w ^ (k p)) * w ^ (-k p) := by
          rw [mul_assoc, ← zpow_add₀ hw_ne, add_neg_cancel, zpow_zero, mul_one]
      _ = C_base * w ^ (-k p) := by rw [hconst_eq]
  let numFn : ℂ → ℂ := fun w ↦ (deriv (torusCoord τ Φ z_p ∘ e.symm) w) ^ n * C_base⁻¹
  have hev_ratio : (ratioFunction S x₀ n τ Φ ∘ e.symm) =ᶠ[𝓝[≠] (0 : ℂ)]
      numFn * (fun w ↦ w ^ (k p)) := by
    have hΦ_src : ∀ᶠ w in 𝓝 (0 : ℂ), Φ (e.symm w) ∈ h₀.localInverse.source :=
      (Φ.continuous.continuousAt.tendsto.comp hts_e).eventually
        (h₀.localInverse_open_source.mem_nhds hx₀)
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)),
      nhdsWithin_le_nhds hΦ_src, self_mem_nhdsWithin] with w hw_ball hw_Φ hw_ne
    have hwD : w ∈ D := ⟨hw_ball, hw_ne⟩
    have hw_src : e.symm w ∈ e.source := e.map_target (hD_sub_tgt hwD)
    have hexw : e (e.symm w) = w := e.right_inv (hD_sub_tgt hwD)
    let z_w := h₀.localInverse (Φ (e.symm w))
    have hz_w : Complex.markedComplexTorusMk τ z_w = Φ (e.symm w) :=
      h₀.localInverse_right_inv hw_Φ
    have hev_zw_zp : torusCoord τ Φ z_w =ᶠ[𝓝 (e.symm w)] torusCoord τ Φ z_p := by
      let h_zw := isLocalDiffeomorph_markedComplexTorusMk τ z_w
      have hcomp_id : h_zw.localInverse ∘ Complex.markedComplexTorusMk τ =ᶠ[𝓝 z_w] id :=
        h_zw.localInverse_eventuallyEq_left
      have hcont_L₀ : ContinuousAt (torusCoord τ Φ z_p) (e.symm w) :=
        (h₀.contMDiffOn_localInverse.continuousOn.continuousAt
          (h₀.localInverse_open_source.mem_nhds hw_Φ)).comp Φ.continuous.continuousAt
      filter_upwards [Φ.continuous.continuousAt.eventually
        (h₀.localInverse_open_source.mem_nhds hw_Φ),
        hcont_L₀.eventually hcomp_id] with y hy_Φ hy_id
      change h_zw.localInverse (Φ y) = h₀.localInverse (Φ y)
      exact (congrArg h_zw.localInverse (h₀.localInverse_right_inv hy_Φ)).symm.trans hy_id
    have hd_zw_zp : deriv (torusCoord τ Φ z_w ∘ e.symm) w =
        deriv (torusCoord τ Φ z_p ∘ e.symm) w := by
      have hev_comp : torusCoord τ Φ z_w ∘ e.symm =ᶠ[𝓝 w] torusCoord τ Φ z_p ∘ e.symm :=
        (hexw ▸ e.tendsto_symm hw_src).eventually hev_zw_zp
      exact hev_comp.deriv_eq
    let x_w : S.SmoothLocus := ⟨e.symm w, hw_not_cone w hwD⟩
    have hrat := ratioFunction_eq_in_maximalAtlas S x₀ hH τ Φ he_max hw_src hz_w
      (proj_chosenDevLift S x₀ x_w)
    rw [hexw] at hrat
    have hGw : (deriv (devBranch S x₀ e (chosenDevLift S x₀ x_w)) w) ^ n =
        C_base * w ^ (-k p) :=
      (dite_eq_left_of_eq_true (eq_true hwD)).symm.trans (hG_eq w hwD)
    dsimp only [Function.comp_apply, Pi.mul_apply, numFn]
    rw [hrat, hd_zw_zp, hGw, div_eq_mul_inv, mul_inv_rev, zpow_neg, inv_inv, mul_comm (w ^ k p),
      ← mul_assoc]
  have han_num : AnalyticAt ℂ numFn 0 :=
    ((han_Zp.deriv.pow n).mul analyticAt_const)
  have hnum_ne : numFn 0 ≠ 0 :=
    mul_ne_zero (pow_ne_zero n hd_Zp_ne) (inv_ne_zero hC_base_ne)
  have hmero_zpow : _root_.MeromorphicAt (fun w : ℂ ↦ w ^ (k p)) 0 :=
    (_root_.MeromorphicAt.id (0 : ℂ)).zpow (k p)
  have hmero_prod : _root_.MeromorphicAt (numFn * fun w : ℂ ↦ w ^ (k p)) 0 :=
    han_num.meromorphicAt.mul hmero_zpow
  have hmero_p : TauCeti.RiemannSurface.MeromorphicAt (ratioFunction S x₀ n τ Φ) p := by
    rw [TauCeti.RiemannSurface.meromorphicAt_iff_of_mem_maximalAtlas he_max hp_src, hep]
    exact hmero_prod.congr hev_ratio.symm
  refine ⟨hmero_p, ?_⟩
  rw [TauCeti.RiemannSurface.meromorphicOrderAt_eq_of_mem_maximalAtlas he_max hp_src, hep,
    _root_.meromorphicOrderAt_congr hev_ratio,
    _root_.meromorphicOrderAt_mul han_num.meromorphicAt hmero_zpow]
  have hord_num : _root_.meromorphicOrderAt numFn 0 = 0 := by
    rw [han_num.meromorphicOrderAt_eq, han_num.analyticOrderAt_eq_zero.mpr hnum_ne]
    rfl
  have hord_zpow : _root_.meromorphicOrderAt (fun w : ℂ ↦ w ^ (k p)) 0 = (k p : WithTop ℤ) := by
    have heq : (fun w : ℂ ↦ w ^ (k p)) =ᶠ[𝓝[≠] (0 : ℂ)] fun w ↦ (w - 0) ^ (k p) :=
      Eventually.of_forall fun w ↦ by simp
    rw [_root_.meromorphicOrderAt_congr heq]
    exact _root_.meromorphicOrderAt_zpow_id_sub_const
  rw [hord_num, hord_zpow, zero_add]

/-- **Cyclic holonomy meromorphic divisor theorem (function form)**: on a compact connected
Hausdorff second-countable Riemann surface `M` homeomorphic to `Circle × Circle`, if a Euclidean
cone surface `S : EuclideanConeSurface M` has rotational holonomy `S.rotHolonomyGroup x₀ ≤
cyclicCircleSubgroup n` (`0 < n`) and curvatures `S.curvature p = 2 * π * k p / n`, then there
exists a meromorphic function `f : M → ℂ` on `M` whose meromorphic order at every `p : M` equals
`k p`. -/
theorem exists_meromorphic_divisor_of_rotHolonomyGroup_le_cyclic
    [IsManifold 𝓘(ℂ) 1 M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    [SecondCountableTopology M] (htorus : Nonempty (M ≃ₜ Circle × Circle))
    (S : EuclideanConeSurface M) (x₀ : S.SmoothLocus) {n : ℕ} (hn : 0 < n)
    (hH : S.rotHolonomyGroup x₀ ≤ cyclicCircleSubgroup n)
    {k : M → ℤ} (hk : ∀ p : M, S.curvature p = 2 * Real.pi * (k p : ℝ) / n) :
    ∃ f : M → ℂ, (∀ p : M, TauCeti.RiemannSurface.MeromorphicAt f p) ∧
      ∀ p : M, TauCeti.RiemannSurface.meromorphicOrderAt f p = k p := by
  obtain ⟨τ, ⟨Φ⟩⟩ := Complex.exists_biholomorph_markedComplexTorus_of_homeomorph_torus htorus
  exact ⟨ratioFunction S x₀ n τ Φ,
    fun p ↦ (meromorphicAt_and_order_ratioFunction S x₀ hn hH τ Φ hk p).1,
    fun p ↦ (meromorphicAt_and_order_ratioFunction S x₀ hn hH τ Φ hk p).2⟩

/-- **Cyclic holonomy principal divisor lemma**: under the hypotheses of
`exists_meromorphic_divisor_of_rotHolonomyGroup_le_cyclic`, the formal curvature divisor
`∑ p ∈ S.coneSet, k p • WeilDivisor.ofPoint p` lies in the principal divisor subgroup
`(MeromorphicFunction.orderSystem M).principalSubgroup`. -/
theorem principalDivisor_of_rotHolonomyGroup_le_cyclic
    [IsManifold 𝓘(ℂ) 1 M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    [SecondCountableTopology M] (htorus : Nonempty (M ≃ₜ Circle × Circle))
    (S : EuclideanConeSurface M) (x₀ : S.SmoothLocus) {n : ℕ} (hn : 0 < n)
    (hH : S.rotHolonomyGroup x₀ ≤ cyclicCircleSubgroup n)
    {k : M → ℤ} (hk : ∀ p : M, S.curvature p = 2 * Real.pi * (k p : ℝ) / n) :
    (∑ p ∈ S.coneSet, k p • AlgebraicGeometry.WeilDivisor.ofPoint p) ∈
      (TauCeti.RiemannSurface.MeromorphicFunction.orderSystem M).principalSubgroup := by
  classical
  obtain ⟨f, hf_mero, hf_ord⟩ :=
    exists_meromorphic_divisor_of_rotHolonomyGroup_le_cyclic htorus S x₀ hn hH hk
  let F : TauCeti.RiemannSurface.MeromorphicFunction M :=
    TauCeti.RiemannSurface.MeromorphicFunction.ofMeromorphic hf_mero
  have hF_ord : ∀ p : M, TauCeti.RiemannSurface.MeromorphicFunction.order p F = k p := fun p ↦ by
    rw [TauCeti.RiemannSurface.MeromorphicFunction.order_apply,
      TauCeti.RiemannSurface.meromorphicOrderAt_congr
        (TauCeti.RiemannSurface.MeromorphicFunction.finitePart_ofMeromorphic_eventuallyEq
          hf_mero p),
      hf_ord p]
  have hF_ne_zero : F ≠ 0 := fun h0 ↦ by
    have htop := hF_ord x₀.1
    have hord0 : TauCeti.RiemannSurface.MeromorphicFunction.order x₀.1 0 = ⊤ :=
      AddValuation.map_zero _
    rw [h0, hord0] at htop
    exact WithTop.coe_ne_top htop.symm
  let u : Additive (TauCeti.RiemannSurface.MeromorphicFunction M)ˣ :=
    Additive.ofMul (Units.mk0 F hF_ne_zero)
  rw [AlgebraicGeometry.WeilDivisor.OrderSystem.mem_principalSubgroup]
  refine ⟨u, AlgebraicGeometry.WeilDivisor.ext fun p ↦ ?_⟩
  have hcoeff_u : ((AlgebraicGeometry.WeilDivisor.coeff
      ((TauCeti.RiemannSurface.MeromorphicFunction.orderSystem M).principalDivisor u) p :
        WithTop ℤ)) = k p := by
    rw [TauCeti.RiemannSurface.MeromorphicFunction.coe_coeff_principalDivisor_orderSystem]
    exact hF_ord p
  rw [WithTop.coe_injective hcoeff_u]
  let coeffHom : AlgebraicGeometry.WeilDivisor M →+ ℤ :=
    AddMonoidHom.mk' (fun D ↦ AlgebraicGeometry.WeilDivisor.coeff D p)
      fun D₁ D₂ ↦ AlgebraicGeometry.WeilDivisor.coeff_add D₁ D₂ p
  have hsum_coeff : AlgebraicGeometry.WeilDivisor.coeff
      (∑ q ∈ S.coneSet, k q • AlgebraicGeometry.WeilDivisor.ofPoint q) p =
      if p ∈ S.coneSet then k p else 0 := by
    change coeffHom (∑ q ∈ S.coneSet, k q • AlgebraicGeometry.WeilDivisor.ofPoint q) = _
    rw [map_sum]
    simp only [coeffHom, AddMonoidHom.mk'_apply, AlgebraicGeometry.WeilDivisor.coeff_zsmul]
    by_cases hp : p ∈ S.coneSet
    · rw [ite_eq_left_iff.mpr fun hnp ↦ (hnp hp).elim, Finset.sum_eq_single p
        (fun q _ hqp ↦ by
          rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hqp.symm, mul_zero])
        (fun hnp ↦ (hnp hp).elim),
        AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self, mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hp h).elim]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hpq : p ≠ q := fun heq ↦ hp (heq ▸ hq)
      rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hpq, mul_zero]
  rw [hsum_coeff]
  split_ifs with hp
  · rfl
  · have hcurv0 : S.curvature p = 0 := S.curvature_of_not_mem hp
    rw [hk p, div_eq_zero_iff] at hcurv0
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h2pi_ne : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hk0 : (k p : ℝ) = 0 :=
      (mul_eq_zero.mp (hcurv0.resolve_right hn_ne)).resolve_left h2pi_ne
    exact_mod_cast hk0

end PrincipalDivisorConstruction

/-! ### Part 3: The Holonomy Theorem for Two-Cone-Point Tori -/

section HolonomyTheorem

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]

private theorem two_cone_divisor_setup (S : EuclideanConeSurface M)
    {n : ℕ} (hn : 2 ≤ n) {p₁ p₂ : M}
    (hcone : ∀ p : M, p ≠ p₁ → p ≠ p₂ → p ∉ S.coneSet)
    (hp₁_curv : S.curvature p₁ = 2 * Real.pi / n)
    (hp₂_curv : S.curvature p₂ = -(2 * Real.pi / n)) :
    p₁ ∈ S.coneSet ∧ p₁ ≠ p₂ ∧
      ∃ k : M → ℤ, k p₁ = 1 ∧ k p₂ = -1 ∧ (∀ p, p ≠ p₁ → p ≠ p₂ → k p = 0) ∧
        ∀ p : M, S.curvature p = 2 * Real.pi * (k p : ℝ) / n := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hval_pos : 0 < 2 * Real.pi / (n : ℝ) :=
    div_pos (mul_pos two_pos Real.pi_pos) hn_pos
  have hp₁_mem : p₁ ∈ S.coneSet := by_contra fun hnot ↦
    hval_pos.ne' (hp₁_curv.symm.trans (S.curvature_of_not_mem hnot))
  have hp₁₂ : p₁ ≠ p₂ := fun heq ↦ by
    have h1 := hp₁_curv; rw [heq, hp₂_curv] at h1; linarith
  refine ⟨hp₁_mem, hp₁₂, fun p ↦ if p = p₁ then 1 else if p = p₂ then -1 else 0,
    by simp, by simp [hp₁₂.symm], fun p h1 h2 ↦ by simp [h1, h2], fun p ↦ ?_⟩
  by_cases h1 : p = p₁
  · subst h1; simp [hp₁_curv]
  · by_cases h2 : p = p₂
    · subst h2; simp [hp₁₂.symm, hp₂_curv, neg_div]
    · simp [h1, h2, S.curvature_of_not_mem (hcone p h1 h2)]

/-- **Holonomy Theorem for two-cone-point tori**: on a compact connected Hausdorff second-countable
Riemann surface `M` homeomorphic to `Circle × Circle`, if `S : EuclideanConeSurface M` has all cone
points contained in `{p₁, p₂}` with curvatures `S.curvature p₁ = 2π / n` and
`S.curvature p₂ = -2π / n` for `2 ≤ n`, then the rotational holonomy group `S.rotHolonomyGroup x₀`
strictly contains `cyclicCircleSubgroup n`. -/
theorem holonomy_theorem_torus_two_cone_points
    [CompactSpace M] [ConnectedSpace M] [T2Space M]
    [SecondCountableTopology M] (htorus : Nonempty (M ≃ₜ Circle × Circle))
    (S : EuclideanConeSurface M) (x₀ : S.SmoothLocus) {n : ℕ} (hn : 2 ≤ n) {p₁ p₂ : M}
    (hcone : ∀ p : M, p ≠ p₁ → p ≠ p₂ → p ∉ S.coneSet)
    (hp₁_curv : S.curvature p₁ = 2 * Real.pi / n)
    (hp₂_curv : S.curvature p₂ = -(2 * Real.pi / n)) :
    cyclicCircleSubgroup n < S.rotHolonomyGroup x₀ := by
  have hn_pos : 0 < n := by omega
  obtain ⟨hp₁_mem, _, k, hk₁, hk₂, hk₀, hk_curv⟩ :=
    two_cone_divisor_setup S hn hcone hp₁_curv hp₂_curv
  have hle : cyclicCircleSubgroup n ≤ S.rotHolonomyGroup x₀ :=
    (cyclicCircleSubgroup_le_iff_circleExp_mem hn_pos _).mpr
      (hp₁_curv ▸ S.circleExp_curvature_mem_rotHolonomyGroup x₀ hp₁_mem)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨τ, ⟨Φ⟩⟩ := Complex.exists_biholomorph_markedComplexTorus_of_homeomorph_torus htorus
  have hns : IsEmpty (M ≃ₜ OnePoint ℂ) :=
    ⟨fun e ↦ (Complex.isEmpty_homeomorph_riemannSphere_markedComplexTorus τ).false
      (e.symm.trans Φ.toHomeomorph)⟩
  obtain ⟨f, hf_mero, hf_ord⟩ :=
    exists_meromorphic_divisor_of_rotHolonomyGroup_le_cyclic htorus S x₀ hn_pos heq.symm.le hk_curv
  exact TauCeti.RiemannSurface.not_exists_meromorphicOn_single_zero_pole hns hf_mero
    (by rw [hf_ord p₁, hk₁]; rfl) (by rw [hf_ord p₂, hk₂]; rfl)
    (fun x hx1 hx2 ↦ by rw [hf_ord x, hk₀ x hx1 hx2]; rfl)

/-- **Holonomy Theorem via doubly-periodic Cauchy residues**: on `Complex.MarkedComplexTorus τ`
(and by biholomorphic uniformization on any topological-torus Riemann surface `M`), no Euclidean
cone surface `S` with cone points in `{p₁, p₂}` of curvatures `±2π / n` (`2 ≤ n`) has rotational
holonomy equal to `cyclicCircleSubgroup n`, proved directly via the doubly-periodic fundamental
parallelogram residue theorem `Complex.not_exists_periodic_single_simple_pole`. -/
theorem holonomy_theorem_markedComplexTorus_two_cone_points_residue
    [CompactSpace M] [ConnectedSpace M] [T2Space M]
    [SecondCountableTopology M] (htorus : Nonempty (M ≃ₜ Circle × Circle))
    (S : EuclideanConeSurface M) (x₀ : S.SmoothLocus) {n : ℕ} (hn : 2 ≤ n) {p₁ p₂ : M}
    (hcone : ∀ p : M, p ≠ p₁ → p ≠ p₂ → p ∉ S.coneSet)
    (hp₁_curv : S.curvature p₁ = 2 * Real.pi / n)
    (hp₂_curv : S.curvature p₂ = -(2 * Real.pi / n)) :
    cyclicCircleSubgroup n < S.rotHolonomyGroup x₀ := by
  have hn_pos : 0 < n := by omega
  obtain ⟨hp₁_mem, _, k, hk₁, hk₂, hk₀, hk_curv⟩ :=
    two_cone_divisor_setup S hn hcone hp₁_curv hp₂_curv
  have hle : cyclicCircleSubgroup n ≤ S.rotHolonomyGroup x₀ :=
    (cyclicCircleSubgroup_le_iff_circleExp_mem hn_pos _).mpr
      (hp₁_curv ▸ S.circleExp_curvature_mem_rotHolonomyGroup x₀ hp₁_mem)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨τ, ⟨Φ⟩⟩ := Complex.exists_biholomorph_markedComplexTorus_of_homeomorph_torus htorus
  obtain ⟨f, hf_mero, hf_ord⟩ :=
    exists_meromorphic_divisor_of_rotHolonomyGroup_le_cyclic htorus S x₀ hn_pos heq.symm.le hk_curv
  let ψ : ℂ → M := fun z ↦ Φ.symm (Complex.markedComplexTorusMk τ z)
  have hω_ne : (ω : ℕ∞ω) ≠ 0 := by simp
  have hψ_md : ∀ z : ℂ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ z := fun z ↦
    (Φ.symm.contMDiff.contMDiffAt.mdifferentiableAt hω_ne).comp z
      (((Complex.contMDiff_markedComplexTorusMk τ ω).contMDiffAt).mdifferentiableAt hω_ne)
  have hψ_mult : ∀ z : ℂ, TauCeti.RiemannSurface.localMultiplicity ψ z = 1 := fun z ↦ by
    refine (TauCeti.RiemannSurface.localMultiplicity_eq_one_iff
      (Eventually.of_forall hψ_md)).mpr ?_
    let hloc := isLocalDiffeomorph_markedComplexTorusMk τ z
    refine ⟨hloc.localInverse.target,
      hloc.localInverse.open_target.mem_nhds hloc.localInverse_mem_target, fun z₁ hz₁ z₂ hz₂ h ↦ ?_⟩
    have hmk : Complex.markedComplexTorusMk τ z₁ = Complex.markedComplexTorusMk τ z₂ :=
      Φ.symm.injective h
    exact (hloc.localInverse_left_inv hz₁).symm.trans
      ((congrArg hloc.localInverse hmk).trans (hloc.localInverse_left_inv hz₂))
  have hψ_nc : ∀ z : ℂ, ¬ EventuallyConst ψ (𝓝 z) := fun z ↦
    (TauCeti.RiemannSurface.localMultiplicity_pos_iff (Eventually.of_forall hψ_md)).mp
      (by rw [hψ_mult z]; exact zero_lt_one)
  have hg_mero : ∀ z : ℂ, _root_.MeromorphicAt (f ∘ ψ) z := fun z ↦ by
    have hm : TauCeti.RiemannSurface.MeromorphicAt (f ∘ ψ) z :=
      (hf_mero (ψ z)).comp (Eventually.of_forall hψ_md)
    rwa [TauCeti.RiemannSurface.meromorphicAt_def, chartAt_self_eq,
      OpenPartialHomeomorph.refl_symm] at hm
  have hg_ord : ∀ z : ℂ, _root_.meromorphicOrderAt (f ∘ ψ) z = (k (ψ z) : WithTop ℤ) := fun z ↦ by
    have ho := TauCeti.RiemannSurface.meromorphicOrderAt_comp (hf_mero (ψ z))
      (Eventually.of_forall hψ_md) (hψ_nc z)
    rw [hf_ord (ψ z), hψ_mult z, Nat.cast_one, mul_one,
      TauCeti.RiemannSurface.meromorphicOrderAt_def, chartAt_self_eq,
      OpenPartialHomeomorph.refl_symm] at ho
    exact ho
  obtain ⟨z₂, hz₂_mk⟩ := (Complex.isOpenQuotientMap_markedComplexTorusMk τ).surjective (Φ p₂)
  have hψz₂ : ψ z₂ = p₂ := by dsimp only [ψ]; rw [hz₂_mk, Φ.symm_apply_apply]
  have hper1 : ∀ z : ℂ, (f ∘ ψ) (z + 1) = (f ∘ ψ) z := fun z ↦
    congrArg (fun q ↦ f (Φ.symm q)) (Complex.markedComplexTorusMk_eq_iff.mpr
      (Complex.mem_periodLattice_iff.mpr ⟨1, 0, by ring⟩))
  have hperτ : ∀ z : ℂ, (f ∘ ψ) (z + (τ : ℂ)) = (f ∘ ψ) z := fun z ↦
    congrArg (fun q ↦ f (Φ.symm q)) (Complex.markedComplexTorusMk_eq_iff.mpr
      (Complex.mem_periodLattice_iff.mpr ⟨0, 1, by ring⟩))
  refine Complex.not_exists_periodic_single_simple_pole τ hg_mero hper1 hperτ
    (p := z₂) (by rw [hg_ord z₂, hψz₂, hk₂]; rfl) fun z hlt ↦ ?_
  rw [hg_ord z] at hlt
  have hkz_lt : k (ψ z) < 0 := by exact_mod_cast hlt
  have hψz_eq : ψ z = p₂ := by_contra fun hne2 ↦ by
    by_cases h1 : ψ z = p₁
    · rw [h1, hk₁] at hkz_lt; omega
    · rw [hk₀ (ψ z) h1 hne2] at hkz_lt; omega
  have hmk_eq : Complex.markedComplexTorusMk τ z = Complex.markedComplexTorusMk τ z₂ :=
    Φ.symm.injective (hψz_eq.trans hψz₂.symm)
  exact Complex.markedComplexTorusMk_eq_iff.mp hmk_eq

end HolonomyTheorem

end EuclideanConeSurface

end TauCeti
