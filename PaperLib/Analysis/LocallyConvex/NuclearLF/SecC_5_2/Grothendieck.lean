/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_2.Basic
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_2.WeakHolomorphy
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.TaylorSeries

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.LocallyConvex.Bipolar

/-!
# Grothendieck's Theorem for Holomorphic Vector-Valued Functions

For a quasi-complete Hausdorff locally convex complex topological vector space `E`, an open
subset `Ω ⊆ ℂ`, and a function `f : ℂ → E`, this module proves Grothendieck's criterion for
holomorphy:

1. Weak holomorphy implies continuity on `Ω` (without requiring quasi-completeness, using Mackey's
   dual boundedness theorem on difference quotients).
2. On every closed disc `closedBall z₀ r ⊆ Ω`, a weakly holomorphic function into a
   quasi-complete Hausdorff locally convex space factors through a complex Banach disk
   `DiskSpan B →L[ℂ] E` as a `DifferentiableOn ℂ` Banach-valued map `g` on `ball z₀ R` (`r < R`),
   using the second-difference Cauchy bound together with the bipolar theorem.
3. Consequently, for every weakly holomorphic `f : ℂ → E` into a quasi-complete Hausdorff locally
   convex space:
   - `f` is strongly complex-differentiable (`IsComplexDifferentiableOn f Ω`);
   - all iterated strong complex derivatives `complexIteratedDeriv k f` exist in `E` and are
     themselves strongly complex-differentiable on `Ω`;
   - every Pettis Cauchy integral `pettisCauchyIntegral k f γ a b z₀` over any positively oriented
     Jordan contour `γ` in `Ω` enclosing `z₀` lies in the image of `evalDual E` and equals
     `evalDual E (complexIteratedDeriv k f z₀)`;
   - `f` has a locally uniformly convergent Taylor series on every closed disc
     `closedBall z₀ r ⊆ Ω`.

## Main declarations

- `LocallyConvex.IsWeaklyContinuousOn.isVonNBounded_image_of_isCompact`: Mackey boundedness of
  compact images under weakly continuous functions.
- `LocallyConvex.IsWeaklyHolomorphicOn.continuousOn`: weak holomorphy implies continuity on any
  open set in a locally convex complex TVS.
- `LocallyConvex.IsWeaklyHolomorphicOn.exists_banachDisk_factorization_ball`: local holomorphic
  factorization through a complex Banach disk `DiskSpan B`.
- `LocallyConvex.IsWeaklyHolomorphicOn.isComplexDifferentiableOn`: weak holomorphy implies strong
  complex differentiability in a quasi-complete Hausdorff locally convex space.
- `LocallyConvex.complexIteratedDeriv`: `k`-th strong complex derivative `f^{(k)} : ℂ → E`.
- `LocallyConvex.grothendieck_holomorphy_tfae`: `List.TFAE` equivalence of weak holomorphy, strong
  complex differentiability, existence of `E`-valued Pettis Cauchy integrals of all orders matching
  `weakIteratedDeriv`, and uniform Taylor series convergence on closed discs inside `Ω`.
-/

@[expose] public section

open Bornology Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexOrder Interval NNReal Pointwise Real

namespace LocallyConvex

section LocalBoundednessAndContinuity

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]

/-- A weakly continuous function `f : ℂ → E` maps every compact subset `K ⊆ Ω` to a
`ℂ`-von Neumann bounded subset of `E` (by Mackey's dual boundedness theorem). -/
theorem IsWeaklyContinuousOn.isVonNBounded_image_of_isCompact {f : ℂ → E} {Ω K : Set ℂ}
    (hf : IsWeaklyContinuousOn f Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    IsVonNBounded ℂ (f '' K) := by
  rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded]
  intro φ
  have hcomp : IsCompact ((fun z ↦ φ (f z)) '' K) := hK.image_of_continuousOn ((hf φ).mono hKΩ)
  simpa [Set.image_image] using hcomp.isBounded

/-- For a weakly holomorphic function `f : ℂ → E` on an open set `Ω ⊆ ℂ` and any point `z₀ ∈ Ω`,
the difference quotients `(z - z₀)⁻¹ • (f z - f z₀)` on a punctured closed disc
`closedBall z₀ r \ {z₀}` with `closedBall z₀ r ⊆ Ω` are `ℂ`-von Neumann bounded. -/
theorem IsWeaklyHolomorphicOn.isVonNBounded_slope_image {f : ℂ → E} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : IsWeaklyHolomorphicOn f Ω) {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall z₀ r ⊆ Ω) :
    IsVonNBounded ℂ ((fun z : ℂ ↦ (z - z₀)⁻¹ • (f z - f z₀)) '' (closedBall z₀ r \ {z₀})) := by
  rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded]
  intro φ
  have hφ : DifferentiableOn ℂ (fun z ↦ φ (f z)) Ω := hf φ
  have hz₀Ω : z₀ ∈ Ω := hsub (mem_closedBall_self hr.le)
  have hd : DifferentiableAt ℂ (fun z ↦ φ (f z)) z₀ := hφ.differentiableAt (hΩ.mem_nhds hz₀Ω)
  have hcont_dslope : ContinuousOn (dslope (fun z ↦ φ (f z)) z₀) (closedBall z₀ r) :=
    ((continuousOn_dslope (hΩ.mem_nhds hz₀Ω)).mpr ⟨hφ.continuousOn, hd⟩).mono hsub
  have hbdd : IsBounded (dslope (fun z ↦ φ (f z)) z₀ '' closedBall z₀ r) :=
    ((isCompact_closedBall z₀ r).image_of_continuousOn hcont_dslope).isBounded
  refine hbdd.subset ?_
  rintro _ ⟨_, ⟨z, ⟨hzB, hzne⟩, rfl⟩, rfl⟩
  refine ⟨z, hzB, ?_⟩
  rw [dslope_of_ne _ hzne, slope_def_field]
  simp [map_smul, map_sub, smul_eq_mul, div_eq_inv_mul]

/-- **Weak holomorphy implies continuity (without quasi-completeness)**: if `E` is a locally convex
complex TVS and `f : ℂ → E` is weakly holomorphic on an open set `Ω ⊆ ℂ`, then `f` is continuous
on `Ω`. -/
theorem IsWeaklyHolomorphicOn.continuousOn {f : ℂ → E} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : IsWeaklyHolomorphicOn f Ω) : ContinuousOn f Ω := by
  intro z₀ hz₀
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.mp hΩ z₀ hz₀
  have hsub : closedBall z₀ (ε / 2) ⊆ Ω :=
    (closedBall_subset_ball (by linarith : ε / 2 < ε)).trans hεΩ
  have hbdd := hf.isVonNBounded_slope_image hΩ (by positivity : 0 < ε / 2) hsub
  refine ContinuousAt.continuousWithinAt ?_
  rw [continuousAt_iff_punctured_nhds]
  have hzero : Tendsto (fun z : ℂ ↦ z - z₀) (𝓝[≠] z₀) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ ↦ z - z₀) := continuous_id.sub continuous_const
    simpa using (hc.tendsto z₀).mono_left nhdsWithin_le_nhds
  have hev_mem : ∀ᶠ z in 𝓝[≠] z₀,
      (z - z₀)⁻¹ • (f z - f z₀) ∈
        (fun w : ℂ ↦ (w - z₀)⁻¹ • (f w - f z₀)) '' (closedBall z₀ (ε / 2) \ {z₀}) := by
    have hball : closedBall z₀ (ε / 2) ∈ 𝓝 z₀ := closedBall_mem_nhds z₀ (by positivity)
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with z hzB hzne
    exact ⟨z, ⟨hzB, hzne⟩, rfl⟩
  have hsmul : Tendsto (fun z : ℂ ↦ (z - z₀) • ((z - z₀)⁻¹ • (f z - f z₀))) (𝓝[≠] z₀) (𝓝 0) :=
    hbdd.smul_tendsto_zero hev_mem hzero
  have hsub_lim : Tendsto (fun z : ℂ ↦ f z - f z₀) (𝓝[≠] z₀) (𝓝 0) := by
    refine hsmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  simpa using hsub_lim.add (tendsto_const_nhds (x := f z₀))

end LocalBoundednessAndContinuity

/-! ### Scalar Cauchy second-difference bound -/

section ScalarCauchyBounds

/-- Scalar second-difference Cauchy bound: if `h : ℂ → ℂ` is holomorphic on `Ω`,
`closedBall z₀ R' ⊆ Ω` (`0 < R'`), `|h w| ≤ 1` for all `w ∈ sphere z₀ R'`, and
`z₁, z₂, c ∈ ball z₀ R` (`0 < R < R'`, `z₁ ≠ c`, `z₂ ≠ c`), then
`‖(h z₁ - h c) / (z₁ - c) - (h z₂ - h c) / (z₂ - c)‖ ≤ R' / (R' - R) ^ 3 * ‖z₁ - z₂‖`. -/
private lemma norm_slope_sub_slope_le_of_sphere_le_one {h : ℂ → ℂ} {Ω : Set ℂ}
    {z₀ c z₁ z₂ : ℂ} {R R' : ℝ} (hR : 0 < R) (hRR' : R < R')
    (hR'sub : closedBall z₀ R' ⊆ Ω) (hh : DifferentiableOn ℂ h Ω)
    (hbound : ∀ w ∈ sphere z₀ R', ‖h w‖ ≤ 1)
    (hc : c ∈ ball z₀ R) (hz₁ : z₁ ∈ ball z₀ R) (hz₂ : z₂ ∈ ball z₀ R)
    (h1c : z₁ ≠ c) (h2c : z₂ ≠ c) :
    ‖(h z₁ - h c) / (z₁ - c) - (h z₂ - h c) / (z₂ - c)‖ ≤
      (R' / (R' - R) ^ 3) * ‖z₁ - z₂‖ := by
  have hR'_pos : 0 < R' := hR.trans hRR'
  have hgap : 0 < R' - R := sub_pos.mpr hRR'
  have hdiff_cl : DiffContOnCl ℂ h (ball z₀ R') :=
    (hh.mono (closure_ball z₀ hR'_pos.ne' ▸ hR'sub)).diffContOnCl
  have hcont_sp : ContinuousOn h (sphere z₀ R') :=
    hh.continuousOn.mono (sphere_subset_closedBall.trans hR'sub)
  have hdist_ge : ∀ z ∈ ball z₀ R, ∀ w ∈ sphere z₀ R', R' - R ≤ ‖w - z‖ := by
    intro z hz w hw
    have hw_norm : ‖w - z₀‖ = R' := by simpa [mem_sphere_iff_norm] using hw
    have hz_norm : ‖z - z₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have htri : ‖w - z₀‖ ≤ ‖w - z‖ + ‖z - z₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (w - z) (z - z₀)
    linarith
  have hne_sp : ∀ z ∈ ball z₀ R, ∀ w ∈ sphere z₀ R', w - z ≠ 0 := fun z hz w hw ↦
    norm_pos_iff.mp (hgap.trans_le (hdist_ge z hz w hw))
  have hint : ∀ z ∈ ball z₀ R, CircleIntegrable (fun w ↦ (w - z)⁻¹ * h w) z₀ R' := fun z hz ↦
    (((continuousOn_id.sub continuousOn_const).inv₀ (hne_sp z hz)).mul hcont_sp).circleIntegrable
      hR'_pos.le
  have hcif : ∀ z ∈ ball z₀ R,
      h z = (2 * Real.pi * I : ℂ)⁻¹ * ∮ w in C(z₀, R'), (w - z)⁻¹ * h w := fun z hz ↦ by
    have hz' : z ∈ ball z₀ R' := ball_subset_ball hRR'.le hz
    simpa [smul_eq_mul] using (hdiff_cl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz').symm
  -- Express each difference quotient as a Cauchy integral:
  -- `(h z - h c) / (z - c) = (2πi)⁻¹ ∮ h(w) / ((w - z)(w - c)) dw`.
  have hslope_int : ∀ z ∈ ball z₀ R, z ≠ c →
      (h z - h c) / (z - c) =
        (2 * Real.pi * I : ℂ)⁻¹ *
          ∮ w in C(z₀, R'), ((w - z) * (w - c))⁻¹ * h w := by
    intro z hz hzc
    rw [hcif z hz, hcif c hc, ← mul_sub, ← circleIntegral.integral_sub (hint z hz) (hint c hc)]
    rw [div_eq_inv_mul, ← mul_assoc, mul_comm (z - c)⁻¹, mul_assoc,
      ← circleIntegral.integral_const_mul]
    congr 1
    refine circleIntegral.integral_congr hR'_pos.le fun w hw ↦ ?_
    have hwz : w - z ≠ 0 := hne_sp z hz w hw
    have hwc : w - c ≠ 0 := hne_sp c hc w hw
    have hzc' : z - c ≠ 0 := sub_ne_zero.mpr hzc
    field_simp [hwz, hwc, hzc']
    ring
  have hint2 : ∀ z ∈ ball z₀ R,
      CircleIntegrable (fun w ↦ ((w - z) * (w - c))⁻¹ * h w) z₀ R' := fun z hz ↦
    ((((continuousOn_id.sub continuousOn_const).mul
      (continuousOn_id.sub continuousOn_const)).inv₀ fun w hw ↦
        mul_ne_zero (hne_sp z hz w hw) (hne_sp c hc w hw)).mul hcont_sp).circleIntegrable
      hR'_pos.le
  rw [hslope_int z₁ hz₁ h1c, hslope_int z₂ hz₂ h2c, ← mul_sub,
    ← circleIntegral.integral_sub (hint2 z₁ hz₁) (hint2 z₂ hz₂)]
  -- Combine the integrands:
  -- `((w-z₁)(w-c))⁻¹ - ((w-z₂)(w-c))⁻¹ = (z₁ - z₂) / ((w-z₁)(w-z₂)(w-c))`.
  have hcomb :
      ∮ w in C(z₀, R'), (((w - z₁) * (w - c))⁻¹ * h w - ((w - z₂) * (w - c))⁻¹ * h w) =
        ∮ w in C(z₀, R'), (z₁ - z₂) * (((w - z₁) * (w - z₂) * (w - c))⁻¹ * h w) := by
    refine circleIntegral.integral_congr hR'_pos.le fun w hw ↦ ?_
    have hw1 : w - z₁ ≠ 0 := hne_sp z₁ hz₁ w hw
    have hw2 : w - z₂ ≠ 0 := hne_sp z₂ hz₂ w hw
    have hwc : w - c ≠ 0 := hne_sp c hc w hw
    field_simp [hw1, hw2, hwc]
    ring
  rw [hcomb]
  have hbound_int : ∀ w ∈ sphere z₀ R',
      ‖(z₁ - z₂) * (((w - z₁) * (w - z₂) * (w - c))⁻¹ * h w)‖ ≤
        ‖z₁ - z₂‖ / (R' - R) ^ 3 := by
    intro w hw
    have h1 : R' - R ≤ ‖w - z₁‖ := hdist_ge z₁ hz₁ w hw
    have h2 : R' - R ≤ ‖w - z₂‖ := hdist_ge z₂ hz₂ w hw
    have h3 : R' - R ≤ ‖w - c‖ := hdist_ge c hc w hw
    have hprod_ge : (R' - R) ^ 3 ≤ ‖w - z₁‖ * ‖w - z₂‖ * ‖w - c‖ := by
      have h12 : (R' - R) ^ 2 ≤ ‖w - z₁‖ * ‖w - z₂‖ := by
        rw [sq]; exact mul_le_mul h1 h2 hgap.le (hgap.le.trans h1)
      have h123 : (R' - R) ^ 3 ≤ (‖w - z₁‖ * ‖w - z₂‖) * ‖w - c‖ := by
        rw [pow_succ]; exact mul_le_mul h12 h3 hgap.le (by positivity)
      exact h123
    rw [norm_mul, norm_mul, norm_inv, norm_mul, norm_mul]
    have hinv_le : (‖w - z₁‖ * ‖w - z₂‖ * ‖w - c‖)⁻¹ ≤ ((R' - R) ^ 3)⁻¹ :=
      inv_anti₀ (pow_pos hgap 3) hprod_ge
    calc ‖z₁ - z₂‖ * ((‖w - z₁‖ * ‖w - z₂‖ * ‖w - c‖)⁻¹ * ‖h w‖)
        ≤ ‖z₁ - z₂‖ * (((R' - R) ^ 3)⁻¹ * 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact mul_le_mul hinv_le (hbound w hw) (norm_nonneg _) (by positivity)
      _ = ‖z₁ - z₂‖ / (R' - R) ^ 3 := by rw [mul_one, div_eq_mul_inv]
  have hnorm_ci := circleIntegral.norm_integral_le_of_norm_le_const hR'_pos.le hbound_int
  rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  calc (2 * Real.pi)⁻¹ * ‖∮ w in C(z₀, R'), (z₁ - z₂) * (((w - z₁) * (w - z₂) * (w - c))⁻¹ * h w)‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R' * (‖z₁ - z₂‖ / (R' - R) ^ 3)) :=
        mul_le_mul_of_nonneg_left hnorm_ci (by positivity)
    _ = (R' / (R' - R) ^ 3) * ‖z₁ - z₂‖ := by
        have hpi : (2 * Real.pi) ≠ 0 := by positivity
        field_simp [hpi]

end ScalarCauchyBounds

/-! ### Grothendieck's local Banach-disk factorization and main theorem -/

section QuasiCompleteGrothendieck

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  [T1Space E] [QuasiCompleteSpace ℂ E]

/-- **Local Banach-disk factorization for weakly holomorphic functions**: let `E` be a
quasi-complete Hausdorff locally convex complex TVS, `Ω ⊆ ℂ` open, and `f : ℂ → E` weakly
holomorphic on `Ω`. For any closed disc `closedBall z₀ r ⊆ Ω` (`0 < r`), there exist a complex
closed bounded disk `B ⊆ E` (whose Minkowski-gauge span `DiskSpan B` is a complex Banach space),
a radius `R > r` with `closedBall z₀ R ⊆ Ω`, and a holomorphic Banach-valued function
`g : ℂ → DiskSpan B` on `ball z₀ R` such that `(g z : E) = f z` for every `z ∈ closedBall z₀ R`. -/
theorem IsWeaklyHolomorphicOn.exists_banachDisk_factorization_ball {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : IsWeaklyHolomorphicOn f Ω) {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall z₀ r ⊆ Ω) :
    ∃ (B : Set E) (_ : IsComplexClosedBoundedDisk B) (R : ℝ),
      r < R ∧ closedBall z₀ R ⊆ Ω ∧
      ∃ g : ℂ → DiskSpan B,
        (∀ z ∈ closedBall z₀ R, (g z : E) = f z) ∧
        DifferentiableOn ℂ g (ball z₀ R) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  have hcomp_cb : IsCompact (closedBall z₀ r) := isCompact_closedBall z₀ r
  obtain ⟨δ, hδ, hthick⟩ := hcomp_cb.exists_cthickening_subset_open hΩ hsub
  let R : ℝ := r + δ / 3
  let R' : ℝ := r + 2 * δ / 3
  have hrR : r < R := by dsimp [R]; linarith
  have hRR' : R < R' := by dsimp [R, R']; linarith
  have hR_pos : 0 < R := hr.trans hrR
  have hR'_pos : 0 < R' := hR_pos.trans hRR'
  have hclosed_in_thick : ∀ ρ : ℝ, ρ ≤ r + δ → closedBall z₀ ρ ⊆ Ω := by
    intro ρ hρ
    refine Subset.trans ?_ hthick
    intro z hz
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_cthickening_iff]
    by_cases hzr : dist z z₀ ≤ r
    · rw [infEDist_zero_of_mem (Metric.mem_closedBall.mpr hzr)]
      exact bot_le
    · push Not at hzr
      have hpos : 0 < dist z z₀ := hr.trans hzr
      let w : ℂ := z₀ + ((r / dist z z₀ : ℝ) : ℂ) * (z - z₀)
      have hw_mem : w ∈ closedBall z₀ r := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        simp only [w, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos hr hpos), ← dist_eq_norm, div_mul_cancel₀ _ hpos.ne']
        exact le_rfl
      have hdist_zw : dist z w ≤ δ := by
        rw [dist_eq_norm]
        have hdiff : z - w = ((1 - r / dist z z₀ : ℝ) : ℂ) * (z - z₀) := by
          dsimp [w]; push_cast; ring
        rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← dist_eq_norm]
        have hnonneg : 0 ≤ 1 - r / dist z z₀ := by
          rw [sub_nonneg, div_le_one hpos]; exact hzr.le
        rw [abs_of_nonneg hnonneg, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
        linarith
      calc infEDist z (closedBall z₀ r) ≤ edist z w := infEDist_le_edist_of_mem hw_mem
        _ = ENNReal.ofReal (dist z w) := edist_dist z w
        _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hdist_zw
  have hRsub : closedBall z₀ R ⊆ Ω := hclosed_in_thick R (by dsimp [R]; linarith)
  have hR'sub : closedBall z₀ R' ⊆ Ω := hclosed_in_thick R' (by dsimp [R']; linarith)
  -- Build the complex Banach disk `B = closedAbsConvexHull ℂ (insert 0 (f '' closedBall z₀ R'))`.
  have hS_bdd : IsVonNBounded ℂ (f '' closedBall z₀ R') :=
    hf.isWeaklyContinuousOn.isVonNBounded_image_of_isCompact (isCompact_closedBall z₀ R') hR'sub
  let B : Set E := closedAbsConvexHull ℂ (insert (0 : E) (f '' closedBall z₀ R'))
  have hB : IsComplexClosedBoundedDisk B := isComplexClosedBoundedDisk_closedAbsConvexHull hS_bdd
  have : IsComplexClosedBoundedDisk B := hB
  have : IsClosedBoundedDisk B := hB.toIsClosedBoundedDisk
  have : IsBoundedDisk B := hB.toIsClosedBoundedDisk.toIsBoundedDisk
  have : CompleteSpace (DiskSpan B) := completeSpace_diskSpan_of_quasiCompleteSpace B
  have hS_ne : (insert (0 : E) (f '' closedBall z₀ R')).Nonempty := ⟨0, mem_insert 0 _⟩
  have hmemB : ∀ z ∈ closedBall z₀ R', f z ∈ B := fun z hz ↦
    subset_closedAbsConvexHull (mem_insert_of_mem 0 ⟨z, hz, rfl⟩)
  classical
  let g : ℂ → DiskSpan B := fun z ↦
    if hz : z ∈ closedBall z₀ R' then DiskSpan.ofMem B (Submodule.subset_span (hmemB z hz)) else 0
  have hg_coe : ∀ z ∈ closedBall z₀ R, (g z : E) = f z := fun z hz ↦ by
    have hz' : z ∈ closedBall z₀ R' := closedBall_subset_closedBall hRR'.le hz
    simp only [g, hz', ↓reduceDIte, DiskSpan.coe_ofMem]
  -- By the bipolar theorem, membership in `M • B` (hence `‖x‖_B ≤ M`) is tested by functionals
  -- `φ ∈ StrongDual.polar ℂ (insert 0 (f '' closedBall z₀ R'))`.
  have hnorm_le_of_polar : ∀ (x : DiskSpan B) {M : ℝ}, 0 < M →
      (∀ φ ∈ StrongDual.polar ℂ (insert (0 : E) (f '' closedBall z₀ R')), ‖φ (x : E)‖ ≤ M) →
      ‖x‖ ≤ M := by
    intro x M hM hφM
    have hmem_M : (M⁻¹ : ℝ) • (x : E) ∈ B := by
      rw [StrongDual.mem_closedAbsConvexHull_iff hS_ne]
      intro φ hφ
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, norm_smul]
      simpa [Complex.coe_algebraMap, abs_of_pos hM, inv_mul_le_iff₀ hM] using hφM φ hφ
    have hmem_smul : (x : E) ∈ M • B :=
      ⟨(M⁻¹ : ℝ) • (x : E), hmem_M, by dsimp only; rw [smul_smul, mul_inv_cancel₀ hM.ne', one_smul]⟩
    exact DiskSpan.norm_le_of_mem_smul hM.le hmem_smul
  -- Prove `g` is complex differentiable at every `c ∈ ball z₀ R` using completeness of `DiskSpan B`
  -- and the scalar Cauchy second-difference bound.
  have hg_diff : DifferentiableOn ℂ g (ball z₀ R) := by
    intro c hc
    have hC_pos : 0 < R' / (R' - R) ^ 3 := div_pos hR'_pos (pow_pos (sub_pos.mpr hRR') 3)
    let q : ℂ → DiskSpan B := fun z ↦ (z - c)⁻¹ • (g z - g c)
    have hq_lip : ∀ z₁ ∈ ball z₀ R, ∀ z₂ ∈ ball z₀ R, z₁ ≠ c → z₂ ≠ c →
        ‖q z₁ - q z₂‖ ≤ (R' / (R' - R) ^ 3) * ‖z₁ - z₂‖ := by
      intro z₁ hz₁ z₂ hz₂ h1c h2c
      by_cases h12 : z₁ = z₂
      · simp [h12]
      · have hpos : 0 < (R' / (R' - R) ^ 3) * ‖z₁ - z₂‖ :=
          mul_pos hC_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h12))
        refine hnorm_le_of_polar (q z₁ - q z₂) hpos fun φ hφ ↦ ?_
        have hφ_sp : ∀ w ∈ sphere z₀ R', ‖φ (f w)‖ ≤ 1 := fun w hw ↦
          hφ (f w) (mem_insert_of_mem 0 ⟨w, sphere_subset_closedBall hw, rfl⟩)
        have hcoe : ((q z₁ - q z₂ : DiskSpan B) : E) =
            (z₁ - c)⁻¹ • (f z₁ - f c) - (z₂ - c)⁻¹ • (f z₂ - f c) := by
          simp only [q, DiskSpan.coe_sub, DiskSpan.coe_smul_complex,
            hg_coe z₁ (ball_subset_closedBall hz₁), hg_coe z₂ (ball_subset_closedBall hz₂),
            hg_coe c (ball_subset_closedBall hc)]
        rw [hcoe, map_sub, map_smul, map_smul, map_sub, map_sub]
        simpa [smul_eq_mul, div_eq_inv_mul] using
          norm_slope_sub_slope_le_of_sphere_le_one hR_pos hRR' hR'sub (hf φ) hφ_sp hc hz₁ hz₂
            h1c h2c
    have hq_cauchy : Cauchy (Filter.map q (𝓝[≠] c)) := by
      rw [Metric.cauchy_iff]
      refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
      obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp isOpen_ball c hc
      let ρ : ℝ := min r₁ (ε / (2 * (R' / (R' - R) ^ 3)))
      have hρ_pos : 0 < ρ := lt_min hr₁ (by positivity)
      refine ⟨q '' ({c}ᶜ ∩ ball c ρ), Filter.image_mem_map
        (inter_mem_nhdsWithin _ (ball_mem_nhds c hρ_pos)), ?_⟩
      rintro _ ⟨z₁, ⟨h1c, hz₁_ball⟩, rfl⟩ _ ⟨z₂, ⟨h2c, hz₂_ball⟩, rfl⟩
      have hz₁_R : z₁ ∈ ball z₀ R :=
        hr₁_sub (ball_subset_ball (min_le_left _ _) hz₁_ball)
      have hz₂_R : z₂ ∈ ball z₀ R :=
        hr₁_sub (ball_subset_ball (min_le_left _ _) hz₂_ball)
      rw [dist_eq_norm]
      have hlip := hq_lip z₁ hz₁_R z₂ hz₂_R h1c h2c
      have hdist12 : ‖z₁ - z₂‖ < 2 * ρ := by
        have h1 : ‖z₁ - c‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hz₁_ball
        have h2 : ‖z₂ - c‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hz₂_ball
        calc ‖z₁ - z₂‖ = ‖(z₁ - c) - (z₂ - c)‖ := by ring_nf
          _ ≤ ‖z₁ - c‖ + ‖z₂ - c‖ := norm_sub_le _ _
          _ < ρ + ρ := add_lt_add h1 h2
          _ = 2 * ρ := by ring
      have hρ_le : ρ ≤ ε / (2 * (R' / (R' - R) ^ 3)) := min_le_right _ _
      calc ‖q z₁ - q z₂‖ ≤ (R' / (R' - R) ^ 3) * ‖z₁ - z₂‖ := hlip
        _ < (R' / (R' - R) ^ 3) * (2 * ρ) := mul_lt_mul_of_pos_left hdist12 hC_pos
        _ ≤ (R' / (R' - R) ^ 3) * (2 * (ε / (2 * (R' / (R' - R) ^ 3)))) := by
            gcongr
        _ = ε := by field_simp [hC_pos.ne']
    obtain ⟨v, hv⟩ := CompleteSpace.complete hq_cauchy
    have hhas : HasDerivAt g v c := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hslope_eq : slope g c = q := by ext z; simp [q, slope_def_module]
      rw [hslope_eq]
      exact hv
    exact hhas.differentiableAt.differentiableWithinAt
  exact ⟨B, hB, R, hrR, hRsub, g, hg_coe, hg_diff⟩

/-- **Grothendieck's Theorem (weak holomorphy implies strong complex differentiability)**:
in a quasi-complete Hausdorff locally convex complex TVS `E`, every weakly holomorphic function
`f : ℂ → E` on an open set `Ω ⊆ ℂ` is strongly complex-differentiable on `Ω`. -/
theorem IsWeaklyHolomorphicOn.isComplexDifferentiableOn {f : ℂ → E} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : IsWeaklyHolomorphicOn f Ω) : IsComplexDifferentiableOn f Ω := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  intro z₀ hz₀
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.mp hΩ z₀ hz₀
  have hsub : closedBall z₀ (ε / 2) ⊆ Ω :=
    (closedBall_subset_ball (by linarith : ε / 2 < ε)).trans hεΩ
  obtain ⟨B, hB, R, hrR, _, g, hg_coe, hg_diff⟩ :=
    hf.exists_banachDisk_factorization_ball hΩ (by positivity : 0 < ε / 2) hsub
  have : IsComplexClosedBoundedDisk B := hB
  have hR_pos : 0 < R := lt_trans (by positivity : (0 : ℝ) < ε / 2) hrR
  have hz₀_ball : z₀ ∈ ball z₀ R := mem_ball_self hR_pos
  have hd : HasDerivAt g (deriv g z₀) z₀ :=
    (hg_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_ball)).hasDerivAt
  have hcd_g : HasComplexDerivAt g (deriv g z₀) z₀ := hasComplexDerivAt_iff_hasDerivAt.mpr hd
  have hcd_coe : HasComplexDerivAt (fun z ↦ diskSpanInclusionComplex B (g z))
      (diskSpanInclusionComplex B (deriv g z₀)) z₀ :=
    hcd_g.comp_clm (diskSpanInclusionComplex B)
  refine ⟨diskSpanInclusionComplex B (deriv g z₀), ?_⟩
  rw [hasComplexDerivAt_iff] at hcd_coe ⊢
  refine hcd_coe.congr' ?_
  have hmem : ball z₀ R ∈ 𝓝 z₀ := isOpen_ball.mem_nhds hz₀_ball
  filter_upwards [nhdsWithin_le_nhds hmem] with z hz
  simp [diskSpanInclusionComplex_apply, hg_coe z (ball_subset_closedBall hz),
    hg_coe z₀ (ball_subset_closedBall hz₀_ball)]

/-- The strong complex derivative `complexDeriv f z₀ ∈ E` of a function `f : ℂ → E` at `z₀`,
chosen as the unique limit of `(z - z₀)⁻¹ • (f z - f z₀)` when it exists and `0` otherwise. -/
noncomputable def complexDeriv {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    (f : ℂ → F) (z₀ : ℂ) : F :=
  let _ := Classical.dec (∃ v : F, HasComplexDerivAt f v z₀)
  if h : ∃ v : F, HasComplexDerivAt f v z₀ then Classical.choose h else 0

/-- If `f` has complex derivative `v` at `z₀` in a Hausdorff space, then `complexDeriv f z₀ = v`. -/
theorem HasComplexDerivAt.complexDeriv_eq {F : Type*} [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] [T2Space F] {f : ℂ → F} {v : F} {z₀ : ℂ}
    (h : HasComplexDerivAt f v z₀) : complexDeriv f z₀ = v := by
  classical
  have hex : ∃ w : F, HasComplexDerivAt f w z₀ := ⟨v, h⟩
  simp only [complexDeriv, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).unique h

/-- If `f` is complex differentiable on `Ω`, then `HasComplexDerivAt f (complexDeriv f z₀) z₀`
holds for every `z₀ ∈ Ω`. -/
theorem IsComplexDifferentiableOn.hasComplexDerivAt {F : Type*} [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] [T2Space F] {f : ℂ → F} {Ω : Set ℂ} (hf : IsComplexDifferentiableOn f Ω)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) : HasComplexDerivAt f (complexDeriv f z₀) z₀ := by
  obtain ⟨v, hv⟩ := hf z₀ hz₀
  rwa [hv.complexDeriv_eq]

/-- The `k`-th iterated strong complex derivative `complexIteratedDeriv k f : ℂ → E`, defined by
iterating `complexDeriv`. -/
noncomputable def complexIteratedDeriv {F : Type*} [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] : ℕ → (ℂ → F) → (ℂ → F)
  | 0, f => f
  | k + 1, f => complexDeriv (complexIteratedDeriv k f)

/-- Base case `k = 0` for `complexIteratedDeriv`. -/
@[simp, grind =] theorem complexIteratedDeriv_zero {F : Type*} [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] (f : ℂ → F) : complexIteratedDeriv 0 f = f := rfl

/-- Step equation for `complexIteratedDeriv`. -/
@[simp, grind =] theorem complexIteratedDeriv_succ {F : Type*} [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] (k : ℕ) (f : ℂ → F) :
    complexIteratedDeriv (k + 1) f = complexDeriv (complexIteratedDeriv k f) := rfl

/-- On an open set `Ω ⊆ ℂ`, if `f : ℂ → E` is weakly holomorphic on `Ω` into a quasi-complete
Hausdorff locally convex space `E`, then for every `k : ℕ`:
1. `complexIteratedDeriv k f` is strongly complex-differentiable on `Ω`, and
2. `φ (complexIteratedDeriv k f z) = iteratedDeriv k (fun w ↦ φ (f w)) z` for every `z ∈ Ω` and
   every `φ : StrongDual ℂ E`. -/
theorem IsWeaklyHolomorphicOn.complexIteratedDeriv_spec {f : ℂ → E} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : IsWeaklyHolomorphicOn f Ω) (k : ℕ) :
    IsComplexDifferentiableOn (complexIteratedDeriv k f) Ω ∧
      ∀ (φ : StrongDual ℂ E) {z : ℂ}, z ∈ Ω →
        φ (complexIteratedDeriv k f z) = iteratedDeriv k (fun w ↦ φ (f w)) z := by
  induction k with
  | zero =>
    refine ⟨hf.isComplexDifferentiableOn hΩ, fun φ z _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨hdiff_k, heq_k⟩ := ih
    have hdual : ∀ (φ : StrongDual ℂ E) {z : ℂ}, z ∈ Ω →
        φ (complexIteratedDeriv (k + 1) f z) = iteratedDeriv (k + 1) (fun w ↦ φ (f w)) z := by
      intro φ z hz
      have hcd : HasComplexDerivAt (complexIteratedDeriv k f)
          (complexIteratedDeriv (k + 1) f z) z :=
        hdiff_k.hasComplexDerivAt hz
      have hd1 : HasDerivAt (fun w ↦ φ (complexIteratedDeriv k f w))
          (φ (complexIteratedDeriv (k + 1) f z)) z := hcd.hasDerivAt_dual φ
      have hd2 : HasDerivAt (iteratedDeriv k (fun w ↦ φ (f w)))
          (φ (complexIteratedDeriv (k + 1) f z)) z := by
        refine hd1.congr_of_eventuallyEq ?_
        filter_upwards [hΩ.mem_nhds hz] with w hw
        exact (heq_k φ hw).symm
      rw [iteratedDeriv_succ, hd2.deriv]
    have hweak_succ : IsWeaklyHolomorphicOn (complexIteratedDeriv (k + 1) f) Ω := by
      intro φ
      have hdiff_iter : DifferentiableOn ℂ (iteratedDeriv (k + 1) (fun w ↦ φ (f w))) Ω := by
        have hcont : ContDiffOn ℂ ⊤ (fun w ↦ φ (f w)) Ω := (hf φ).contDiffOn hΩ
        have hd_w : DifferentiableOn ℂ (iteratedDerivWithin (k + 1) (fun w ↦ φ (f w)) Ω) Ω :=
          hcont.differentiableOn_iteratedDerivWithin (by simp) hΩ.uniqueDiffOn
        exact hd_w.congr fun z hz ↦ (iteratedDerivWithin_of_isOpen hΩ hz).symm
      exact hdiff_iter.congr fun z hz ↦ hdual φ hz
    exact ⟨hweak_succ.isComplexDifferentiableOn hΩ, hdual⟩

/-- For a weakly holomorphic function `f : ℂ → E` on an open set `Ω ⊆ ℂ`, every iterated strong
complex derivative `complexIteratedDeriv k f` is strongly complex-differentiable on `Ω`. -/
theorem IsWeaklyHolomorphicOn.isComplexDifferentiableOn_iteratedDeriv {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : IsWeaklyHolomorphicOn f Ω) (k : ℕ) :
    IsComplexDifferentiableOn (complexIteratedDeriv k f) Ω :=
  (hf.complexIteratedDeriv_spec hΩ k).1

/-- For a weakly holomorphic function `f : ℂ → E` on an open set `Ω ⊆ ℂ`, the Pettis Cauchy
integral of order `k` over any positively oriented Jordan contour `γ` in `Ω` enclosing `z₀` lies
in `E` (under `evalDual E`) and equals `evalDual E (complexIteratedDeriv k f z₀)`. -/
theorem IsWeaklyHolomorphicOn.pettisCauchyIntegral_eq_evalDual_complexIteratedDeriv {f : ℂ → E}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hf : IsWeaklyHolomorphicOn f Ω) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsPositivelyOrientedJordanContour γ a b Ω) {z₀ : ℂ}
    (hz₀ : z₀ ∈ IsPositivelyOrientedJordanContour.interiorSet γ a b) (k : ℕ) :
    pettisCauchyIntegral k f γ a b z₀ hf.isWeaklyContinuousOn hγ.piecewiseC1
      (fun _ ht ↦ hγ.mem_domain ht)
      (fun _ ht ↦ IsPositivelyOrientedJordanContour.ne_of_mem_interiorSet hz₀ ht) =
      evalDual E (complexIteratedDeriv k f z₀) := by
  rw [pettisCauchyIntegral_eq_weakIteratedDeriv hΩ hf hγ hz₀ k]
  ext φ
  simp only [weakIteratedDeriv_apply, evalDual_apply]
  exact ((hf.complexIteratedDeriv_spec hΩ k).2 φ (hγ.filledHull_subset hz₀.1)).symm

/-- **Uniform Taylor series convergence on closed discs**: for a weakly holomorphic function
`f : ℂ → E` on an open set `Ω ⊆ ℂ` into a quasi-complete Hausdorff locally convex space `E`, and
any closed disc `closedBall z₀ r ⊆ Ω` (`0 < r`), the Taylor partial sums
`∑ n ∈ Finset.range N, (n ! : ℂ)⁻¹ • (z - z₀) ^ n • complexIteratedDeriv n f z₀`
converge uniformly to `f` on `closedBall z₀ r`. -/
theorem IsWeaklyHolomorphicOn.tendstoUniformlyOn_taylorSeries_closedBall {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : IsWeaklyHolomorphicOn f Ω) {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall z₀ r ⊆ Ω) :
    TendstoUniformlyOn
      (fun N z ↦ ∑ n ∈ Finset.range N,
        (n.factorial : ℂ)⁻¹ • (z - z₀) ^ n • complexIteratedDeriv n f z₀)
      f atTop (closedBall z₀ r) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  have : SeparatingDual ℂ E := separatingDual_complex E
  obtain ⟨B, hB, R, hrR, _, g, hg_coe, hg_diff⟩ :=
    hf.exists_banachDisk_factorization_ball hΩ hr hsub
  have : IsComplexClosedBoundedDisk B := hB
  have : IsClosedBoundedDisk B := hB.toIsClosedBoundedDisk
  have : IsBoundedDisk B := hB.toIsClosedBoundedDisk.toIsBoundedDisk
  have : CompleteSpace (DiskSpan B) := completeSpace_diskSpan_of_quasiCompleteSpace B
  have hR_pos : 0 < R := hr.trans hrR
  -- Identify `((iteratedDeriv n g z₀ : DiskSpan B) : E) = complexIteratedDeriv n f z₀`.
  have hiter_coe : ∀ n : ℕ, ((iteratedDeriv n g z₀ : DiskSpan B) : E) =
      complexIteratedDeriv n f z₀ := by
    intro n
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun φ ↦ ?_
    rw [(hf.complexIteratedDeriv_spec hΩ n).2 φ (hsub (mem_closedBall_self hr.le))]
    let ψ : StrongDual ℂ (DiskSpan B) := φ.comp (diskSpanInclusionComplex B)
    have hψ_iter_ball : ∀ (m : ℕ) {z : ℂ}, z ∈ ball z₀ R →
        ψ (iteratedDeriv m g z) = iteratedDeriv m (fun w ↦ ψ (g w)) z := by
      intro m
      induction m with
      | zero => intro z _; simp
      | succ m ih =>
        intro z hz
        have hg_cd : ContDiffOn ℂ ⊤ g (ball z₀ R) := hg_diff.contDiffOn isOpen_ball
        have hd_m : DifferentiableAt ℂ (iteratedDeriv m g) z := by
          have hdw : DifferentiableOn ℂ (iteratedDerivWithin m g (ball z₀ R)) (ball z₀ R) :=
            hg_cd.differentiableOn_iteratedDerivWithin (by simp) isOpen_ball.uniqueDiffOn
          exact (hdw.congr fun w hw ↦
            (iteratedDerivWithin_of_isOpen isOpen_ball hw).symm).differentiableAt
              (isOpen_ball.mem_nhds hz)
        have hd_ψ : HasDerivAt (fun w ↦ ψ (iteratedDeriv m g w))
            (ψ (iteratedDeriv (m + 1) g z)) z := by
          rw [iteratedDeriv_succ]
          exact (ψ.hasFDerivAt.comp_hasDerivAt z hd_m.hasDerivAt)
        have hd_eq : HasDerivAt (iteratedDeriv m (fun w ↦ ψ (g w)))
            (ψ (iteratedDeriv (m + 1) g z)) z := by
          refine hd_ψ.congr_of_eventuallyEq ?_
          filter_upwards [isOpen_ball.mem_nhds hz] with w hw
          exact (ih hw).symm
        simpa [iteratedDeriv_succ] using hd_eq.deriv.symm
    have hψ_iter : ψ (iteratedDeriv n g z₀) = iteratedDeriv n (fun w ↦ ψ (g w)) z₀ :=
      hψ_iter_ball n (mem_ball_self hR_pos)
    have hcongr : iteratedDeriv n (fun w ↦ ψ (g w)) z₀ =
        iteratedDeriv n (fun w ↦ φ (f w)) z₀ := by
      refine Filter.EventuallyEq.iteratedDeriv_eq n ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR_pos)] with w hw
      simp [ψ, diskSpanInclusionComplex_apply, hg_coe w (ball_subset_closedBall hw)]
    simpa [ψ, diskSpanInclusionComplex_apply] using hψ_iter.trans hcongr
  -- Show uniform convergence of the Taylor partial sums of `g` on `closedBall z₀ r`.
  let r' : NNReal := ⟨(r + R) / 2, by linarith⟩
  have hr_lt_r' : r < (r' : ℝ) := by change r < (r + R) / 2; linarith
  have hr'_lt_R : (r' : ℝ) < R := by change (r + R) / 2 < R; linarith
  -- Bound the tail uniformly on `closedBall z₀ r` using geometric ratio `r / r' < 1`.
  let q : ℝ := r / (r' : ℝ)
  have hq_nonneg : 0 ≤ q := div_nonneg hr.le (hr.trans hr_lt_r').le
  have hq_lt_one : q < 1 := (div_lt_one (hr.trans hr_lt_r')).mpr hr_lt_r'
  -- Bound `‖(n! : ℂ)⁻¹ • iteratedDeriv n g z₀‖ * (r')^n ≤ M` via Cauchy's integral formula.
  have hcont_g : ContinuousOn g (sphere z₀ r') :=
    hg_diff.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hr'_lt_R))
  obtain ⟨M, hM_pos, hM⟩ := ((isCompact_sphere z₀ (r' : ℝ)).image_of_continuousOn hcont_g).isBounded
    |>.exists_pos_norm_le
  have hcoeff_bound : ∀ n : ℕ,
      ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n g z₀‖ * (r' : ℝ) ^ n ≤ M := by
    intro n
    have hcoeff_eq : (n.factorial : ℂ)⁻¹ • iteratedDeriv n g z₀ =
        (2 * Real.pi * I : ℂ)⁻¹ • ∮ w in C(z₀, (r' : ℝ)),
          (1 / (w - z₀) ^ (n + 1)) • g w := by
      have h1 :=
        (hg_diff.mono (closedBall_subset_ball hr'_lt_R)).circleIntegral_one_div_sub_center_pow_smul
          (hr.trans hr_lt_r') n
      have hne : (2 * Real.pi * I : ℂ) ≠ 0 := by
        have h2 : (2 : ℂ) ≠ 0 := by norm_num
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero h2 hpi) Complex.I_ne_zero
      have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [h1, smul_smul]
      congr 1
      field_simp [hne, hfac]
    rw [hcoeff_eq, norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hint_b : ∀ w ∈ sphere z₀ (r' : ℝ),
        ‖(1 / (w - z₀) ^ (n + 1)) • g w‖ ≤ M / (r' : ℝ) ^ (n + 1) := by
      intro w hw
      have hwn : ‖w - z₀‖ = (r' : ℝ) := by simpa [mem_sphere_iff_norm] using hw
      rw [norm_smul, one_div, norm_inv, norm_pow, hwn, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hM (g w) ⟨w, hw, rfl⟩) (by positivity)
    have hci_b := circleIntegral.norm_integral_le_of_norm_le_const (hr.trans hr_lt_r').le hint_b
    calc (2 * Real.pi)⁻¹ * ‖∮ w in C(z₀, (r' : ℝ)), (1 / (w - z₀) ^ (n + 1)) • g w‖ * (r' : ℝ) ^ n
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (r' : ℝ) * (M / (r' : ℝ) ^ (n + 1))) * (r' : ℝ) ^ n := by
          gcongr
      _ = M := by
          have hpi : (2 * Real.pi) ≠ 0 := by positivity
          have hr'ne : (r' : ℝ) ≠ 0 := (hr.trans hr_lt_r').ne'
          rw [pow_succ]
          field_simp [hpi, hr'ne]
  have hterm_bound : ∀ z ∈ closedBall z₀ r, ∀ n : ℕ,
      ‖(n.factorial : ℂ)⁻¹ • (z - z₀) ^ n • iteratedDeriv n g z₀‖ ≤ M * q ^ n := by
    intro z hz n
    have hzn : ‖z - z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hpow : ‖z - z₀‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg _) hzn n
    have h1 : ‖(n.factorial : ℂ)⁻¹ • (z - z₀) ^ n • iteratedDeriv n g z₀‖ =
        ‖z - z₀‖ ^ n * ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n g z₀‖ := by
      rw [smul_comm, norm_smul, norm_pow]
    rw [h1]
    have hr'pow_pos : (0 : ℝ) < (r' : ℝ) ^ n := pow_pos (hr.trans hr_lt_r') n
    calc ‖z - z₀‖ ^ n * ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n g z₀‖
        ≤ r ^ n * ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n g z₀‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = (r / (r' : ℝ)) ^ n *
          (‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n g z₀‖ * (r' : ℝ) ^ n) := by
          rw [div_pow]; field_simp [hr'pow_pos.ne']
      _ ≤ q ^ n * M := mul_le_mul_of_nonneg_left (hcoeff_bound n) (pow_nonneg hq_nonneg n)
      _ = M * q ^ n := mul_comm _ _
  -- Uniform convergence of the Taylor partial sums of `g` on `closedBall z₀ r` in `DiskSpan B`.
  have hg_unif : TendstoUniformlyOn
      (fun N z ↦ ∑ n ∈ Finset.range N,
        (n.factorial : ℂ)⁻¹ • (z - z₀) ^ n • iteratedDeriv n g z₀)
      g atTop (closedBall z₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hgeom : Tendsto (fun N : ℕ ↦ M * (q ^ N / (1 - q))) atTop (𝓝 0) := by
      have hq_zero : Tendsto (fun N : ℕ ↦ q ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one
      simpa using (hq_zero.div_const (1 - q)).const_mul M
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hgeom ε hε
    refine eventually_atTop.mpr ⟨N₀, fun N hN z hz ↦ ?_⟩
    have hz_ball : z ∈ ball z₀ R := closedBall_subset_ball hrR hz
    have hsum : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (z - z₀) ^ n • iteratedDeriv n g z₀)
        (g z) := Complex.hasSum_taylorSeries_on_ball hg_diff hz_ball
    have htail : HasSum (fun k : ℕ ↦
        ((k + N).factorial : ℂ)⁻¹ • (z - z₀) ^ (k + N) • iteratedDeriv (k + N) g z₀)
        (g z - ∑ n ∈ Finset.range N,
          (n.factorial : ℂ)⁻¹ • (z - z₀) ^ n • iteratedDeriv n g z₀) :=
      (hasSum_nat_add_iff' N).mpr hsum
    have hmaj : HasSum (fun k : ℕ ↦ M * q ^ (k + N)) (M * (q ^ N / (1 - q))) := by
      have h1 : HasSum (fun k : ℕ ↦ q ^ k) (1 - q)⁻¹ :=
        hasSum_geometric_of_lt_one hq_nonneg hq_lt_one
      have h2 := (h1.mul_right (q ^ N)).mul_left M
      have hfun : (fun k : ℕ ↦ M * q ^ (k + N)) = fun k ↦ M * (q ^ k * q ^ N) := by
        ext k; rw [pow_add]
      have hval : M * (q ^ N / (1 - q)) = M * ((1 - q)⁻¹ * q ^ N) := by ring
      rw [hfun, hval]
      exact h2
    have hsumm_norm : Summable (fun k : ℕ ↦
        ‖((k + N).factorial : ℂ)⁻¹ • (z - z₀) ^ (k + N) • iteratedDeriv (k + N) g z₀‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hterm_bound z hz (k + N))
        hmaj.summable
    have hnorm_tail : ‖g z - ∑ n ∈ Finset.range N,
        (n.factorial : ℂ)⁻¹ • (z - z₀) ^ n • iteratedDeriv n g z₀‖ ≤
        M * (q ^ N / (1 - q)) := by
      rw [← htail.tsum_eq, ← hmaj.tsum_eq]
      exact (norm_tsum_le_tsum_norm hsumm_norm).trans
        (hsumm_norm.tsum_le_tsum (fun k ↦ hterm_bound z hz (k + N)) hmaj.summable)
    have hlt := hN₀ N hN
    have hnonneg : 0 ≤ M * (q ^ N / (1 - q)) :=
      mul_nonneg hM_pos.le (div_nonneg (pow_nonneg hq_nonneg N) (sub_nonneg.mpr hq_lt_one.le))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hlt
    rw [dist_eq_norm]
    exact hnorm_tail.trans_lt hlt
  -- Transfer uniform convergence from `DiskSpan B` to `E` via `diskSpanInclusionComplex B`.
  have hcomp := (diskSpanInclusionComplex B).uniformContinuous.comp_tendstoUniformlyOn hg_unif
  refine hcomp.congr_right (fun z hz ↦ by
    simp [diskSpanInclusionComplex_apply, hg_coe z (closedBall_subset_closedBall hrR.le hz)])
    |>.congr (Eventually.of_forall fun N z _ ↦ by
      simp [diskSpanInclusionComplex_apply, map_sum, map_smul, hiter_coe])

/-- **Uniform Taylor series convergence implies weak holomorphy**: if `f : ℂ → E` is represented
on every closed disc `closedBall z₀ r ⊆ Ω` (`0 < r`) as the uniform limit of a power series
`∑ n < N, (z - z₀)^n • a n`, then `f` is weakly holomorphic on `Ω`. -/
theorem isWeaklyHolomorphicOn_of_locally_taylorSeries {F : Type*} [AddCommGroup F] [Module ℂ F]
    [UniformSpace F] [IsUniformAddGroup F] {f : ℂ → F} {Ω : Set ℂ}
    (hΩ : IsOpen Ω)
    (htaylor : ∀ z₀ ∈ Ω, ∀ r : ℝ, 0 < r → closedBall z₀ r ⊆ Ω →
      ∃ a : ℕ → F, TendstoUniformlyOn
        (fun N z ↦ ∑ n ∈ Finset.range N, (z - z₀) ^ n • a n) f atTop (closedBall z₀ r)) :
    IsWeaklyHolomorphicOn f Ω := by
  intro φ z₀ hz₀
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.mp hΩ z₀ hz₀
  have hsub : closedBall z₀ (ε / 2) ⊆ Ω :=
    (closedBall_subset_ball (by linarith : ε / 2 < ε)).trans hεΩ
  obtain ⟨a, ha⟩ := htaylor z₀ hz₀ (ε / 2) (by positivity) hsub
  have hφ_unif : TendstoUniformlyOn
      (fun N z ↦ ∑ n ∈ Finset.range N, (z - z₀) ^ n * φ (a n))
      (fun z ↦ φ (f z)) atTop (ball z₀ (ε / 2)) := by
    have h1 := (φ.uniformContinuous.comp_tendstoUniformlyOn ha).mono ball_subset_closedBall
    exact h1.congr (Eventually.of_forall fun N z _ ↦ by
      simp [map_sum, map_smul, smul_eq_mul])
  have hloc : TendstoLocallyUniformlyOn
      (fun N z ↦ ∑ n ∈ Finset.range N, (z - z₀) ^ n * φ (a n))
      (fun z ↦ φ (f z)) atTop (ball z₀ (ε / 2)) :=
    hφ_unif.tendstoLocallyUniformlyOn
  have hdiff_N : ∀ᶠ N in atTop, DifferentiableOn ℂ
      (fun z ↦ ∑ n ∈ Finset.range N, (z - z₀) ^ n * φ (a n)) (ball z₀ (ε / 2)) :=
    Eventually.of_forall fun N ↦ DifferentiableOn.fun_sum fun n _ ↦
      ((differentiableOn_id.sub (differentiableOn_const z₀)).pow n).mul
        (differentiableOn_const (φ (a n)))
  have hdiff_ball : DifferentiableOn ℂ (fun z ↦ φ (f z)) (ball z₀ (ε / 2)) :=
    hloc.differentiableOn hdiff_N isOpen_ball
  exact (hdiff_ball.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity))))
    |>.differentiableWithinAt

/-- **Grothendieck's Theorem for quasi-complete locally convex spaces**: let `E` be a
quasi-complete Hausdorff locally convex complex TVS and `Ω ⊆ ℂ` open. For any function `f : ℂ → E`,
the following four conditions are equivalent (`List.TFAE`):
1. `f` is weakly holomorphic on `Ω`;
2. `f` is strongly complex-differentiable (`IsComplexDifferentiableOn f Ω`);
3. `f` is continuous on `Ω`, and for every `k : ℕ`, every positively oriented Jordan contour
   `γ` in `Ω`, and every interior point `z₀` of `γ`, the Pettis Cauchy integral
   `pettisCauchyIntegral k f γ a b z₀` lies in `E` (is of the form `evalDual E v` for some
   `v ∈ E`) and equals `evalDual E (f z₀)` when `k = 0`;
4. on every closed disc `closedBall z₀ r ⊆ Ω` (`0 < r`), `f` is the uniform limit of a power
   series `∑ n ∈ Finset.range N, (z - z₀)^n • a n` (which in fact has coefficients
   `a n = (n! : ℂ)⁻¹ • complexIteratedDeriv n f z₀`). -/
theorem grothendieck_holomorphy_tfae {f : ℂ → E} {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    List.TFAE
      [ IsWeaklyHolomorphicOn f Ω,
        IsComplexDifferentiableOn f Ω,
        ∃ hcont : ContinuousOn f Ω,
          ∀ (γ : ℝ → ℂ) (a b : ℝ) (hγ : IsPositivelyOrientedJordanContour γ a b Ω)
            (z₀ : ℂ) (hz₀ : z₀ ∈ IsPositivelyOrientedJordanContour.interiorSet γ a b),
            (∀ k : ℕ, ∃ v : E,
              pettisCauchyIntegral k f γ a b z₀ (ContinuousOn.isWeaklyContinuousOn hcont)
                hγ.piecewiseC1 (fun _ ht ↦ hγ.mem_domain ht)
                (fun _ ht ↦ IsPositivelyOrientedJordanContour.ne_of_mem_interiorSet hz₀ ht) =
                evalDual E v) ∧
            pettisCauchyIntegral 0 f γ a b z₀ (ContinuousOn.isWeaklyContinuousOn hcont)
              hγ.piecewiseC1 (fun _ ht ↦ hγ.mem_domain ht)
              (fun _ ht ↦ IsPositivelyOrientedJordanContour.ne_of_mem_interiorSet hz₀ ht) =
              evalDual E (f z₀),
        ∀ z₀ ∈ Ω, ∀ r : ℝ, 0 < r → closedBall z₀ r ⊆ Ω →
          ∃ a : ℕ → E, TendstoUniformlyOn
            (fun N z ↦ ∑ n ∈ Finset.range N, (z - z₀) ^ n • a n) f atTop
            (closedBall z₀ r) ] := by
  tfae_have 1 → 2 := fun hf ↦ hf.isComplexDifferentiableOn hΩ
  tfae_have 2 → 1 := fun hf ↦ hf.isWeaklyHolomorphicOn
  tfae_have 1 → 3 := fun hf ↦
    ⟨hf.continuousOn hΩ, fun γ a b hγ z₀ hz₀ ↦
      ⟨fun k ↦ ⟨complexIteratedDeriv k f z₀,
          hf.pettisCauchyIntegral_eq_evalDual_complexIteratedDeriv hΩ hγ hz₀ k⟩,
        pettisCauchyIntegral_zero_eq_evalDual hΩ hf hγ hz₀⟩⟩
  tfae_have 3 → 1 := fun ⟨hcont, hcif⟩ ↦
    isWeaklyHolomorphicOn_of_pettisCauchyIntegral hΩ (ContinuousOn.isWeaklyContinuousOn hcont)
      fun γ a b hγ z₀ hz₀ ↦ (hcif γ a b hγ z₀ hz₀).2
  tfae_have 1 → 4 := fun hf z₀ _ r hr hsub ↦
    ⟨fun n ↦ (n.factorial : ℂ)⁻¹ • complexIteratedDeriv n f z₀, by
      refine (hf.tendstoUniformlyOn_taylorSeries_closedBall hΩ hr hsub).congr
        (Eventually.of_forall fun N z _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_)
      rw [smul_comm]⟩
  tfae_have 4 → 1 := fun htaylor ↦ isWeaklyHolomorphicOn_of_locally_taylorSeries hΩ htaylor
  tfae_finish

/-- **Specialization to complex Banach spaces (Dunford's theorem)**: for a complex Banach space `F`
and an open set `Ω ⊆ ℂ`, weak holomorphy, strong complex differentiability
(`IsComplexDifferentiableOn`), and Mathlib's `DifferentiableOn ℂ` are pairwise equivalent. -/
theorem isWeaklyHolomorphicOn_iff_differentiableOn_banach {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {f : ℂ → F} {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    IsWeaklyHolomorphicOn f Ω ↔ DifferentiableOn ℂ f Ω := by
  rw [← isComplexDifferentiableOn_iff_differentiableOn hΩ]
  exact (grothendieck_holomorphy_tfae (E := F) hΩ).out 1 2

end QuasiCompleteGrothendieck

end LocallyConvex
