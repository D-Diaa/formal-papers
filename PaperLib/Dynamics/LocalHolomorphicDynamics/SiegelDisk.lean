module

public import PaperLib.Dynamics.Complex.FatouJulia
public import PaperLib.Dynamics.Complex.KoenigsLinearization
public import PaperLib.Dynamics.Complex.Multiplier.Basin
public import PaperLib.Dynamics.Complex.Multiplier.Defs
public import PaperLib.Dynamics.Complex.Multiplier.Invariance

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Bochner–Montel Characterization of Indifferent Holomorphic Linearization and Siegel Disks

This module formalizes Bochner's Cesàro averaging operators along rescaled forward orbits,
normalized local analytic rotation disks (Siegel disks), and the Bochner–Montel characterization of
indifferent holomorphic linearization over `ℂ`: for an analytic germ `f` at an indifferent fixed
point `z₀`, normalized Koenigs linearizability, existence of a local rotation disk, existence of a
bounded `f`-invariant open neighborhood, and uniform iterate boundedness on a ball around `z₀` are
equivalent (and equivalent to `z₀ ∈ fatouSet f` when `f` is entire).

## Main declarations

- `Dynamics.bochnerCesaroApprox`: Bochner's `N`-th Cesàro average
  `(N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (deriv f z₀)⁻¹ ^ k * (f^[k] z - z₀)`.
- `Dynamics.differentiableOn_bochnerCesaroApprox`, `Dynamics.deriv_bochnerCesaroApprox_self`,
  `Dynamics.norm_bochnerCesaroApprox_le`, `Dynamics.bochnerCesaroApprox_comp_sub_mul`:
  holomorphicity, unit derivative normalization at a fixed point, uniform `L^∞` stability under
  unimodular multipliers, and exact `O(1 / N)` Schröder telescoping identity.
- `Dynamics.IsLocalRotationDisk`: normalized local analytic rotation disk `ψ` of radius `r₀ > 0`
  conjugating `w ↦ deriv f z₀ * w` to `f` around `z₀`.
- `Dynamics.IsLocalRotationDisk.iterate_apply`, `Dynamics.IsLocalRotationDisk.isOpen_image_ball`,
  `Dynamics.IsLocalRotationDisk.eq_of_isPeriodicPt_mem_image`: iterated rotation conjugacy, open
  mapping openness of sub-disk images, and periodic-cycle exclusion inside a rotation disk when
  `deriv f z₀ ^ q ≠ 1`.
- `Dynamics.IsIndifferentFixedPt.tfae_linearizable`,
  `Dynamics.IsIndifferentFixedPt.exists_isKoenigsLinearizer_iff_exists_isLocalRotationDisk`,
  `Dynamics.IsIndifferentFixedPt.exists_isKoenigsLinearizer_iff_exists_bounded_invariant_open`,
  `Dynamics.IsIndifferentFixedPt.exists_isKoenigsLinearizer_iff_exists_ball_iterate_bounded`:
  4-way Bochner–Montel equivalence and named pairwise characterizations.
- `Dynamics.IsIndifferentFixedPt.exists_isKoenigsLinearizer_iff_mem_fatouSet`,
  `Dynamics.IsIndifferentFixedPt.not_exists_isKoenigsLinearizer_iff_mem_juliaSet`,
  `Dynamics.IsIndifferentFixedPt.tfae_linearizable_entire`: entire Fatou/Julia characterizations
  and 5-way equivalence.
- `Dynamics.isLocalRotationDisk_mul_I_id_zero_one`, `Dynamics.isKoenigsLinearizer_mul_I_id_zero`,
  `Dynamics.zero_mem_fatouSet_mul_I`, `Dynamics.not_exists_isKoenigsLinearizer_add_sq_zero`,
  `Dynamics.not_exists_isLocalRotationDisk_add_sq_zero`, `Dynamics.zero_mem_juliaSet_add_sq`:
  domain-authentic positive (`z ↦ Complex.I * z`) and negative (`z ↦ z + z ^ 2`) witnesses at `0`.
-/

@[expose] public section

open Filter Function Metric Set
open scoped Topology

namespace Dynamics

/-! ### Bochner's Cesàro averaging operators -/

section BochnerCesaro

/-- Bochner's `N`-th Cesàro average
`(N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (deriv f z₀)⁻¹ ^ k * (f^[k] z - z₀)` of the rescaled forward
orbit of `f : ℂ → ℂ` around `z₀`. -/
noncomputable def bochnerCesaroApprox (f : ℂ → ℂ) (z₀ : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (deriv f z₀)⁻¹ ^ k * (f^[k] z - z₀)

/-- Definitional equality expanding `Dynamics.bochnerCesaroApprox f z₀ N z`. -/
theorem bochnerCesaroApprox_def (f : ℂ → ℂ) (z₀ : ℂ) (N : ℕ) (z : ℂ) :
    bochnerCesaroApprox f z₀ N z =
      (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (deriv f z₀)⁻¹ ^ k * (f^[k] z - z₀) := rfl

/-- Bochner's `N`-th Cesàro average expressed as the arithmetic mean of `koenigsApprox f z₀ k z`
for `0 ≤ k < N`. -/
theorem bochnerCesaroApprox_eq_sum_koenigsApprox (f : ℂ → ℂ) (z₀ : ℂ) (N : ℕ) (z : ℂ) :
    bochnerCesaroApprox f z₀ N z =
      (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, koenigsApprox f z₀ k z := by
  simp_rw [bochnerCesaroApprox_def, koenigsApprox_def]

/-- Boundary value `bochnerCesaroApprox f z₀ 0 z = 0`. -/
@[simp, grind =] theorem bochnerCesaroApprox_zero (f : ℂ → ℂ) (z₀ z : ℂ) :
    bochnerCesaroApprox f z₀ 0 z = 0 := by simp [bochnerCesaroApprox_def]

/-- Base value `bochnerCesaroApprox f z₀ 1 z = z - z₀`. -/
@[simp, grind =] theorem bochnerCesaroApprox_one (f : ℂ → ℂ) (z₀ z : ℂ) :
    bochnerCesaroApprox f z₀ 1 z = z - z₀ := by simp [bochnerCesaroApprox_def]

/-- Every Bochner Cesàro average vanishes at a fixed point `z₀` of `f`. -/
@[simp, grind =] theorem bochnerCesaroApprox_self {f : ℂ → ℂ} {z₀ : ℂ}
    (hfix : IsFixedPt f z₀) (N : ℕ) :
    bochnerCesaroApprox f z₀ N z₀ = 0 := by
  simp [bochnerCesaroApprox_eq_sum_koenigsApprox, koenigsApprox_self hfix]

/-- If every iterate `f^[k]` for `0 ≤ k < N` is complex differentiable on `U`, then
`bochnerCesaroApprox f z₀ N` is complex differentiable on `U`. -/
theorem differentiableOn_bochnerCesaroApprox_of_iterate {f : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ} {N : ℕ}
    (hf : ∀ k < N, DifferentiableOn ℂ (f^[k]) U) :
    DifferentiableOn ℂ (bochnerCesaroApprox f z₀ N) U := by
  have hsum : DifferentiableOn ℂ
      (fun z ↦ ∑ k ∈ Finset.range N, (deriv f z₀)⁻¹ ^ k * (f^[k] z - z₀)) U :=
    DifferentiableOn.fun_sum fun k hk ↦
      ((hf k (Finset.mem_range.mp hk)).sub_const z₀).const_mul ((deriv f z₀)⁻¹ ^ k)
  exact hsum.const_mul (N : ℂ)⁻¹

/-- On any `f`-invariant set `U` where `f` is complex differentiable, every Bochner Cesàro average
is complex differentiable. -/
theorem differentiableOn_bochnerCesaroApprox {f : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : MapsTo f U U) (z₀ : ℂ) (N : ℕ) :
    DifferentiableOn ℂ (bochnerCesaroApprox f z₀ N) U :=
  differentiableOn_bochnerCesaroApprox_of_iterate fun k _ ↦ hf.iterate hU k

/-- At a differentiable fixed point `z₀` with nonzero multiplier, every Bochner Cesàro average of
order `N ≥ 1` has unit derivative at `z₀`. -/
theorem hasDerivAt_bochnerCesaroApprox_self {f : ℂ → ℂ} {z₀ : ℂ} {N : ℕ}
    (hN : 1 ≤ N) (hfix : IsFixedPt f z₀) (hf : DifferentiableAt ℂ f z₀) (h0 : deriv f z₀ ≠ 0) :
    HasDerivAt (bochnerCesaroApprox f z₀ N) 1 z₀ := by
  have hsum : HasDerivAt (fun z ↦ ∑ k ∈ Finset.range N, koenigsApprox f z₀ k z)
      (∑ _k ∈ Finset.range N, (1 : ℂ)) z₀ :=
    HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_koenigsApprox_self hf hfix h0 k
  have hmul := hsum.const_mul (N : ℂ)⁻¹
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval : (N : ℂ)⁻¹ * ∑ _k ∈ Finset.range N, (1 : ℂ) = 1 := by
    simp [inv_mul_cancel₀ hN_ne]
  rw [hval] at hmul
  exact hmul.congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ (bochnerCesaroApprox_eq_sum_koenigsApprox f z₀ N z).symm)

/-- At a differentiable fixed point `z₀` with nonzero multiplier, every Bochner Cesàro average of
order `N ≥ 1` satisfies `deriv (bochnerCesaroApprox f z₀ N) z₀ = 1`. -/
theorem deriv_bochnerCesaroApprox_self {f : ℂ → ℂ} {z₀ : ℂ} {N : ℕ}
    (hN : 1 ≤ N) (hfix : IsFixedPt f z₀) (hf : DifferentiableAt ℂ f z₀) (h0 : deriv f z₀ ≠ 0) :
    deriv (bochnerCesaroApprox f z₀ N) z₀ = 1 :=
  (hasDerivAt_bochnerCesaroApprox_self hN hfix hf h0).deriv

/-- **Uniform norm bound for Bochner Cesàro averages**: when `1 ≤ N`, `‖deriv f z₀‖ = 1`, and
`‖f^[k] z - z₀‖ ≤ M` for all `0 ≤ k < N`, the `N`-th Bochner Cesàro average satisfies
`‖bochnerCesaroApprox f z₀ N z‖ ≤ M`. -/
theorem norm_bochnerCesaroApprox_le {f : ℂ → ℂ} {z₀ z : ℂ} {N : ℕ} {M : ℝ}
    (hN : 1 ≤ N) (hnorm : ‖deriv f z₀‖ = 1) (hM : ∀ k < N, ‖f^[k] z - z₀‖ ≤ M) :
    ‖bochnerCesaroApprox f z₀ N z‖ ≤ M := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [bochnerCesaroApprox_def, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, (deriv f z₀)⁻¹ ^ k * (f^[k] z - z₀)‖
        ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖(deriv f z₀)⁻¹ ^ k * (f^[k] z - z₀)‖ := by
          gcongr; exact norm_sum_le _ _
    _ ≤ (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N, M := by
          gcongr with k hk
          simpa [norm_pow, hnorm] using hM k (Finset.mem_range.mp hk)
    _ = M := by simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN_ne]

/-- **Bochner Cesàro telescoping identity**: when `deriv f z₀ ≠ 0`, precomposing the `N`-th Bochner
Cesàro average with `f` differs from multiplication by `deriv f z₀` by
`(deriv f z₀ / (N : ℂ)) * ((deriv f z₀)⁻¹ ^ N * (f^[N] z - z₀) - (z - z₀))`. -/
theorem bochnerCesaroApprox_comp_sub_mul {f : ℂ → ℂ} {z₀ : ℂ} {N : ℕ}
    (h0 : deriv f z₀ ≠ 0) (z : ℂ) :
    bochnerCesaroApprox f z₀ N (f z) - deriv f z₀ * bochnerCesaroApprox f z₀ N z =
      (deriv f z₀ / (N : ℂ)) * ((deriv f z₀)⁻¹ ^ N * (f^[N] z - z₀) - (z - z₀)) := by
  rw [bochnerCesaroApprox_eq_sum_koenigsApprox, bochnerCesaroApprox_eq_sum_koenigsApprox]
  have hshift : ∑ k ∈ Finset.range N, koenigsApprox f z₀ k (f z) =
      deriv f z₀ * ∑ k ∈ Finset.range N, koenigsApprox f z₀ (k + 1) z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ koenigsApprox_comp_apply h0 k z
  have htel : ∑ k ∈ Finset.range N, koenigsApprox f z₀ (k + 1) z -
      ∑ k ∈ Finset.range N, koenigsApprox f z₀ k z =
      koenigsApprox f z₀ N z - koenigsApprox f z₀ 0 z := by
    simpa [Finset.sum_sub_distrib] using Finset.sum_range_sub (fun k ↦ koenigsApprox f z₀ k z) N
  rw [hshift]
  calc
    (N : ℂ)⁻¹ * (deriv f z₀ * ∑ k ∈ Finset.range N, koenigsApprox f z₀ (k + 1) z) -
        deriv f z₀ * ((N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, koenigsApprox f z₀ k z)
        = (deriv f z₀ / (N : ℂ)) *
            (∑ k ∈ Finset.range N, koenigsApprox f z₀ (k + 1) z -
              ∑ k ∈ Finset.range N, koenigsApprox f z₀ k z) := by
          rw [div_eq_mul_inv]; ring
    _ = (deriv f z₀ / (N : ℂ)) * ((deriv f z₀)⁻¹ ^ N * (f^[N] z - z₀) - (z - z₀)) := by
          rw [htel, koenigsApprox_def, koenigsApprox_zero]

end BochnerCesaro

/-! ### Local analytic rotation disks (Siegel disks) -/

section LocalRotationDisk

/-- A map `ψ : ℂ → ℂ` parametrizes a normalized local analytic rotation disk of radius `r₀ > 0` for
`f : ℂ → ℂ` around `z₀` if `ψ` is analytic and injective on `B(0, r₀)`, satisfies `ψ 0 = z₀` and
`deriv ψ 0 = 1`, and conjugates multiplication by `deriv f z₀` to `f` throughout `B(0, r₀)`. -/
def IsLocalRotationDisk (f ψ : ℂ → ℂ) (z₀ : ℂ) (r₀ : ℝ) : Prop :=
  0 < r₀ ∧ AnalyticOnNhd ℂ ψ (Metric.ball 0 r₀) ∧ Set.InjOn ψ (Metric.ball 0 r₀) ∧
    ψ 0 = z₀ ∧ deriv ψ 0 = 1 ∧ ∀ w ∈ Metric.ball 0 r₀, f (ψ w) = ψ (deriv f z₀ * w)

/-- Definitional equality expanding `Dynamics.IsLocalRotationDisk f ψ z₀ r₀`. -/
theorem isLocalRotationDisk_def (f ψ : ℂ → ℂ) (z₀ : ℂ) (r₀ : ℝ) :
    IsLocalRotationDisk f ψ z₀ r₀ =
      (0 < r₀ ∧ AnalyticOnNhd ℂ ψ (Metric.ball 0 r₀) ∧ Set.InjOn ψ (Metric.ball 0 r₀) ∧
        ψ 0 = z₀ ∧ deriv ψ 0 = 1 ∧ ∀ w ∈ Metric.ball 0 r₀, f (ψ w) = ψ (deriv f z₀ * w)) := rfl

/-- Simp characterization of `Dynamics.IsLocalRotationDisk f ψ z₀ r₀`. -/
@[simp, grind =]
theorem isLocalRotationDisk_iff {f ψ : ℂ → ℂ} {z₀ : ℂ} {r₀ : ℝ} :
    IsLocalRotationDisk f ψ z₀ r₀ ↔
      0 < r₀ ∧ AnalyticOnNhd ℂ ψ (Metric.ball 0 r₀) ∧ Set.InjOn ψ (Metric.ball 0 r₀) ∧
        ψ 0 = z₀ ∧ deriv ψ 0 = 1 ∧ ∀ w ∈ Metric.ball 0 r₀, f (ψ w) = ψ (deriv f z₀ * w) :=
  Iff.rfl

namespace IsLocalRotationDisk

section Projections
variable {f ψ : ℂ → ℂ} {z₀ : ℂ} {r₀ : ℝ}

/-- The radius `r₀` of a local analytic rotation disk is strictly positive. -/
theorem radius_pos (h : IsLocalRotationDisk f ψ z₀ r₀) : 0 < r₀ := h.1

/-- The parametrization `ψ` of a local analytic rotation disk is analytic on `B(0, r₀)`. -/
theorem analyticOnNhd (h : IsLocalRotationDisk f ψ z₀ r₀) :
    AnalyticOnNhd ℂ ψ (Metric.ball 0 r₀) := h.2.1

/-- The parametrization `ψ` of a local analytic rotation disk is analytic at `0`. -/
theorem analyticAt_zero (h : IsLocalRotationDisk f ψ z₀ r₀) : AnalyticAt ℂ ψ 0 :=
  h.analyticOnNhd 0 (Metric.mem_ball_self h.radius_pos)

/-- The parametrization `ψ` of a local analytic rotation disk is complex-differentiable on
`B(0, r₀)`. -/
theorem differentiableOn (h : IsLocalRotationDisk f ψ z₀ r₀) :
    DifferentiableOn ℂ ψ (Metric.ball 0 r₀) := h.analyticOnNhd.differentiableOn

/-- The parametrization `ψ` of a local analytic rotation disk is continuous on `B(0, r₀)`. -/
theorem continuousOn (h : IsLocalRotationDisk f ψ z₀ r₀) :
    ContinuousOn ψ (Metric.ball 0 r₀) := h.analyticOnNhd.continuousOn

/-- The parametrization `ψ` of a local analytic rotation disk is injective on `B(0, r₀)`. -/
theorem injOn (h : IsLocalRotationDisk f ψ z₀ r₀) : Set.InjOn ψ (Metric.ball 0 r₀) := h.2.2.1

/-- The parametrization `ψ` of a local analytic rotation disk sends `0` to `z₀`. -/
theorem map_zero (h : IsLocalRotationDisk f ψ z₀ r₀) : ψ 0 = z₀ := h.2.2.2.1

/-- The parametrization `ψ` of a local analytic rotation disk has unit derivative at `0`. -/
theorem deriv_zero (h : IsLocalRotationDisk f ψ z₀ r₀) : deriv ψ 0 = 1 := h.2.2.2.2.1

/-- A local analytic rotation disk satisfies the conjugacy equation
`f (ψ w) = ψ (deriv f z₀ * w)` for every `w ∈ B(0, r₀)`. -/
theorem apply_eq (h : IsLocalRotationDisk f ψ z₀ r₀) {w : ℂ} (hw : w ∈ Metric.ball 0 r₀) :
    f (ψ w) = ψ (deriv f z₀ * w) := h.2.2.2.2.2 w hw

end Projections

/-- Every local analytic rotation disk for `f` around `z₀` forces `z₀` to be a fixed point of
`f`. -/
theorem isFixedPt {f ψ : ℂ → ℂ} {z₀ : ℂ} {r₀ : ℝ} (h : IsLocalRotationDisk f ψ z₀ r₀) :
    IsFixedPt f z₀ := by
  have h0 := h.apply_eq (Metric.mem_ball_self h.radius_pos)
  rwa [h.map_zero, mul_zero, h.map_zero] at h0

/-- Shrinking the radius to any `0 < r ≤ r₀` preserves `IsLocalRotationDisk`. -/
theorem mono {f ψ : ℂ → ℂ} {z₀ : ℂ} {r₀ r : ℝ} (h : IsLocalRotationDisk f ψ z₀ r₀)
    (hr : 0 < r) (hle : r ≤ r₀) :
    IsLocalRotationDisk f ψ z₀ r :=
  ⟨hr, h.analyticOnNhd.mono (Metric.ball_subset_ball hle),
    h.injOn.mono (Metric.ball_subset_ball hle), h.map_zero, h.deriv_zero,
    fun _ hw ↦ h.apply_eq (Metric.ball_subset_ball hle hw)⟩

/-- Center membership: `z₀ ∈ ψ '' B(0, r)` for every `0 < r`. -/
theorem center_mem_image {f ψ : ℂ → ℂ} {z₀ : ℂ} {r₀ r : ℝ}
    (h : IsLocalRotationDisk f ψ z₀ r₀) (hr : 0 < r) :
    z₀ ∈ ψ '' Metric.ball 0 r :=
  ⟨0, Metric.mem_ball_self hr, h.map_zero⟩

/-- Iterated conjugacy on a local rotation disk when `‖deriv f z₀‖ = 1`: for every `n : ℕ` and
`w ∈ B(0, r₀)`, `f^[n] (ψ w) = ψ ((deriv f z₀) ^ n * w)`. -/
theorem iterate_apply {f ψ : ℂ → ℂ} {z₀ : ℂ} {r₀ : ℝ}
    (h : IsLocalRotationDisk f ψ z₀ r₀) (hnorm : ‖deriv f z₀‖ = 1)
    {w : ℂ} (hw : w ∈ Metric.ball 0 r₀) (n : ℕ) :
    f^[n] (ψ w) = ψ ((deriv f z₀) ^ n * w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow_mem : (deriv f z₀) ^ n * w ∈ Metric.ball 0 r₀ := by
      simpa [Metric.mem_ball, dist_zero_right, norm_pow, hnorm] using hw
    rw [iterate_succ_apply', ih, h.apply_eq hpow_mem, pow_succ']
    ring_nf

/-- When `‖deriv f z₀‖ = 1` and `0 ≤ r ≤ r₀`, the sub-disk image `ψ '' B(0, r)` is forward
invariant under `f`. -/
theorem mapsTo_image_ball {f ψ : ℂ → ℂ} {z₀ : ℂ} {r₀ r : ℝ}
    (h : IsLocalRotationDisk f ψ z₀ r₀) (hnorm : ‖deriv f z₀‖ = 1) (hle : r ≤ r₀) :
    MapsTo f (ψ '' Metric.ball 0 r) (ψ '' Metric.ball 0 r) := by
  rintro _ ⟨w, hw, rfl⟩
  have hw0 : w ∈ Metric.ball 0 r₀ := Metric.ball_subset_ball hle hw
  exact ⟨deriv f z₀ * w, by simpa [Metric.mem_ball, dist_zero_right, hnorm] using hw,
    (h.apply_eq hw0).symm⟩

/-- By the open mapping theorem for nonconstant holomorphic maps, `ψ` maps every open subset
`s ⊆ B(0, r₀)` to an open set in `ℂ`. -/
theorem isOpen_image {f ψ : ℂ → ℂ} {z₀ : ℂ} {r₀ : ℝ}
    (h : IsLocalRotationDisk f ψ z₀ r₀) {s : Set ℂ} (hs : s ⊆ Metric.ball 0 r₀) (hso : IsOpen s) :
    IsOpen (ψ '' s) := by
  rcases h.analyticOnNhd.is_constant_or_isOpen (convex_ball (0 : ℂ) r₀).isPreconnected with
    ⟨_, hc⟩ | hopen
  · exfalso
    let w : ℂ := ((r₀ / 2 : ℝ) : ℂ)
    have hw : w ∈ Metric.ball (0 : ℂ) r₀ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (half_pos h.radius_pos).le]
      linarith [h.radius_pos]
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := Metric.mem_ball_self h.radius_pos
    have heq : ψ w = ψ 0 := (hc w hw).trans (hc 0 h0).symm
    have hw0 : w = 0 := h.injOn hw h0 heq
    exact Complex.ofReal_ne_zero.mpr (half_pos h.radius_pos).ne' hw0
  · exact hopen s hs hso

/-- For every `r ≤ r₀`, the sub-disk image `ψ '' B(0, r)` is open in `ℂ` (including `r ≤ 0`, where
the ball and its image are empty). -/
theorem isOpen_image_ball {f ψ : ℂ → ℂ} {z₀ : ℂ} {r₀ r : ℝ}
    (h : IsLocalRotationDisk f ψ z₀ r₀) (hle : r ≤ r₀) :
    IsOpen (ψ '' Metric.ball 0 r) :=
  h.isOpen_image (Metric.ball_subset_ball hle) isOpen_ball

/-- **Periodic-point exclusion on a local rotation disk**: if `‖deriv f z₀‖ = 1` and
`deriv f z₀ ^ q ≠ 1`, then the only `q`-periodic point of `f` inside `ψ '' B(0, r₀)` is the fixed
center `z₀` itself. -/
theorem eq_of_isPeriodicPt_mem_image {f ψ : ℂ → ℂ} {z₀ z : ℂ} {r₀ : ℝ} {q : ℕ}
    (h : IsLocalRotationDisk f ψ z₀ r₀) (hnorm : ‖deriv f z₀‖ = 1) (hq : deriv f z₀ ^ q ≠ 1)
    (hz : z ∈ ψ '' Metric.ball 0 r₀) (hper : Function.IsPeriodicPt f q z) :
    z = z₀ := by
  obtain ⟨w, hw, rfl⟩ := hz
  have hiter : f^[q] (ψ w) = ψ ((deriv f z₀) ^ q * w) := h.iterate_apply hnorm hw q
  have hpow_mem : (deriv f z₀) ^ q * w ∈ Metric.ball 0 r₀ := by
    simpa [Metric.mem_ball, dist_zero_right, norm_pow, hnorm] using hw
  have hψ_eq : ψ ((deriv f z₀) ^ q * w) = ψ w := hiter.symm.trans hper
  have hw_eq : (deriv f z₀) ^ q * w = w := h.injOn hpow_mem hw hψ_eq
  have hsub : ((deriv f z₀) ^ q - 1) * w = 0 := by linear_combination hw_eq
  have hw0 : w = 0 := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hq)
  rw [hw0, h.map_zero]

end IsLocalRotationDisk

end LocalRotationDisk

/-! ### Bochner–Montel characterization of indifferent holomorphic linearization -/

section BochnerMontel

namespace IsIndifferentFixedPt

private lemma exists_isLocalRotationDisk_of_isKoenigsLinearizer {f φ : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hind : IsIndifferentFixedPt f z₀)
    (hφ : IsKoenigsLinearizer f φ z₀) :
    ∃ (r₀ : ℝ) (ψ : ℂ → ℂ), IsLocalRotationDisk f ψ z₀ r₀ := by
  have hfix : IsFixedPt f z₀ := (isIndifferentFixedPt_iff.mp hind).1
  obtain ⟨Θ, _, _, h0_tgt, _, hψ_tgt, hψ0, hψ_deriv, hconj_ev⟩ :=
    hφ.exists_openPartialHomeomorph_symm hf.continuousAt hfix
  have hnhds : {u : ℂ | u ∈ Θ.target ∧ f (Θ.symm u) = Θ.symm (deriv f z₀ * u)} ∈ 𝓝 (0 : ℂ) := by
    filter_upwards [Θ.open_target.mem_nhds h0_tgt, hconj_ev] with u hu hcu
    exact ⟨hu, hcu.2.2⟩
  obtain ⟨r₀, hr₀, hball_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  have hball_tgt : Metric.ball (0 : ℂ) r₀ ⊆ Θ.target := fun u hu ↦ (hball_sub hu).1
  exact ⟨r₀, Θ.symm, hr₀, hψ_tgt.mono hball_tgt, Θ.symm.injOn.mono hball_tgt,
    hψ0, hψ_deriv, fun u hu ↦ (hball_sub hu).2⟩

private lemma exists_bounded_invariant_open_of_isLocalRotationDisk {f ψ : ℂ → ℂ} {z₀ : ℂ} {r₀ : ℝ}
    (hf : AnalyticAt ℂ f z₀) (hind : IsIndifferentFixedPt f z₀)
    (hψ : IsLocalRotationDisk f ψ z₀ r₀) :
    ∃ U : Set ℂ,
      IsOpen U ∧ Bornology.IsBounded U ∧ z₀ ∈ U ∧ AnalyticOnNhd ℂ f U ∧ Set.MapsTo f U U := by
  have hnorm : ‖deriv f z₀‖ = 1 := (isIndifferentFixedPt_iff.mp hind).2.2
  have hψ_tends : Tendsto ψ (𝓝 (0 : ℂ)) (𝓝 z₀) := by
    simpa [hψ.map_zero] using hψ.analyticAt_zero.continuousAt.tendsto
  have hpre_an : ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ f (ψ w) :=
    hψ_tends.eventually ((isOpen_analyticAt ℂ f).mem_nhds hf)
  obtain ⟨δ, hδ, hδ_an⟩ := Metric.mem_nhds_iff.mp hpre_an
  let r₁ : ℝ := min (r₀ / 2) (δ / 2)
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hψ.radius_pos) (half_pos hδ)
  have hr₁_lt_r₀ : r₁ < r₀ :=
    (min_le_left (r₀ / 2) (δ / 2)).trans_lt (half_lt_self hψ.radius_pos)
  have hr₁_lt_δ : r₁ < δ :=
    (min_le_right (r₀ / 2) (δ / 2)).trans_lt (half_lt_self hδ)
  let U : Set ℂ := ψ '' Metric.ball 0 r₁
  have hcb_sub : Metric.closedBall (0 : ℂ) r₁ ⊆ Metric.ball (0 : ℂ) r₀ :=
    Metric.closedBall_subset_ball hr₁_lt_r₀
  have hU_bdd : Bornology.IsBounded U :=
    ((isCompact_closedBall (0 : ℂ) r₁).image_of_continuousOn
      (hψ.continuousOn.mono hcb_sub)).isBounded.subset
      (Set.image_mono Metric.ball_subset_closedBall)
  have hf_an : AnalyticOnNhd ℂ f U := by
    rintro _ ⟨w, hw, rfl⟩
    exact hδ_an (Metric.ball_subset_ball hr₁_lt_δ.le hw)
  exact ⟨U, hψ.isOpen_image_ball hr₁_lt_r₀.le, hU_bdd, hψ.center_mem_image hr₁_pos,
    hf_an, hψ.mapsTo_image_ball hnorm hr₁_lt_r₀.le⟩

private lemma exists_ball_iterate_bounded_of_bounded_invariant_open {f : ℂ → ℂ} {z₀ : ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hz₀ : z₀ ∈ U)
    (hfU : AnalyticOnNhd ℂ f U) (hmaps : Set.MapsTo f U U) :
    ∃ r > 0, ∃ M ≥ 0, ∀ n : ℕ,
      AnalyticOnNhd ℂ (f^[n]) (Metric.ball z₀ r) ∧
        ∀ z ∈ Metric.ball z₀ r, ‖f^[n] z - z₀‖ ≤ M := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo z₀ hz₀
  obtain ⟨C, hC⟩ := hUb.subset_closedBall z₀
  refine ⟨r, hr, max C 0, le_max_right C 0,
    fun n ↦ ⟨((hfU.differentiableOn.iterate hmaps n).analyticOnNhd hUo).mono hball,
      fun z hz ↦ ?_⟩⟩
  have hmem : f^[n] z ∈ Metric.closedBall z₀ C := hC ((hmaps.iterate n) (hball hz))
  have hnormC : ‖f^[n] z - z₀‖ ≤ C := by simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
  exact hnormC.trans (le_max_left C 0)

private lemma exists_isKoenigsLinearizer_of_ball_iterate_bounded {f : ℂ → ℂ} {z₀ : ℂ} {r M : ℝ}
    (hf : AnalyticAt ℂ f z₀) (hind : IsIndifferentFixedPt f z₀)
    (hr : 0 < r)
    (hiter : ∀ n : ℕ, AnalyticOnNhd ℂ (f^[n]) (Metric.ball z₀ r) ∧
      ∀ z ∈ Metric.ball z₀ r, ‖f^[n] z - z₀‖ ≤ M) :
    ∃ φ : ℂ → ℂ, IsKoenigsLinearizer f φ z₀ := by
  have hfix : IsFixedPt f z₀ := (isIndifferentFixedPt_iff.mp hind).1
  have hf_diff : DifferentiableAt ℂ f z₀ := (isIndifferentFixedPt_iff.mp hind).2.1
  have hnorm : ‖deriv f z₀‖ = 1 := (isIndifferentFixedPt_iff.mp hind).2.2
  have hd_ne : deriv f z₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  let B : Set ℂ := Metric.ball z₀ r
  let Ψ : ℕ → ℂ → ℂ := fun m ↦ bochnerCesaroApprox f z₀ (m + 1)
  have hΨ_diff : ∀ m : ℕ, DifferentiableOn ℂ (Ψ m) B := fun m ↦
    differentiableOn_bochnerCesaroApprox_of_iterate fun k _ ↦ (hiter k).1.differentiableOn
  have hΨ_norm : IsNormalFamilyOn (Set.range Ψ) B := by
    rw [isNormalFamilyOn_iff_isLocallyBoundedOn isOpen_ball]
    · refine TauCeti.isLocallyBoundedOn_of_forall_norm_le (C := M) fun g z hz ↦ ?_
      obtain ⟨m, hm⟩ := g.2
      rw [← congrFun hm z]
      exact norm_bochnerCesaroApprox_le (Nat.le_add_left 1 m) hnorm fun k _ ↦ (hiter k).2 z hz
    · rintro _ ⟨m, rfl⟩; exact hΨ_diff m
  obtain ⟨σ, φ, hσ, hφ_diff, hφ_conv⟩ := isNormalFamilyOn_iff.mp hΨ_norm Ψ fun m ↦ ⟨m, rfl⟩
  have hz₀B : z₀ ∈ B := Metric.mem_ball_self hr
  have hφ_an : AnalyticAt ℂ φ z₀ := (hφ_diff.analyticOnNhd isOpen_ball) z₀ hz₀B
  have hφ_zero : φ z₀ = 0 := by
    have ht := hφ_conv.tendsto_at hz₀B
    rw [show (fun k : ℕ ↦ Ψ (σ k) z₀) = fun _ ↦ (0 : ℂ) from
      funext fun k ↦ bochnerCesaroApprox_self hfix (σ k + 1)] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hφ_deriv : deriv φ z₀ = 1 := by
    have ht : Tendsto (fun k : ℕ ↦ deriv (Ψ (σ k)) z₀) atTop (𝓝 (deriv φ z₀)) :=
      (hφ_conv.deriv (Eventually.of_forall fun k ↦ hΨ_diff (σ k)) isOpen_ball).tendsto_at hz₀B
    rw [show (fun k : ℕ ↦ deriv (Ψ (σ k)) z₀) = fun _ ↦ (1 : ℂ) from funext fun k ↦
      deriv_bochnerCesaroApprox_self (Nat.le_add_left 1 (σ k)) hfix hf_diff hd_ne] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hft : Tendsto f (𝓝 z₀) (𝓝 z₀) := by simpa [hfix.eq] using hf.continuousAt.tendsto
  obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.mp (hft.eventually (Metric.ball_mem_nhds z₀ hr))
  let r' : ℝ := min r δ
  have hr' : 0 < r' := lt_min hr hδ
  have hconj : (φ ∘ f) =ᶠ[𝓝 z₀] (fun z ↦ deriv f z₀ * φ z) := by
    filter_upwards [Metric.ball_mem_nhds z₀ hr'] with z hz
    have hzB : z ∈ B := Metric.ball_subset_ball (min_le_left r δ) hz
    have hfzB : f z ∈ B := hδB (Metric.ball_subset_ball (min_le_right r δ) hz)
    have ht_sub : Tendsto (fun k : ℕ ↦ Ψ (σ k) (f z) - deriv f z₀ * Ψ (σ k) z) atTop
        (𝓝 (φ (f z) - deriv f z₀ * φ z)) :=
      (hφ_conv.tendsto_at hfzB).sub ((hφ_conv.tendsto_at hzB).const_mul (deriv f z₀))
    have hzr' : ‖z - z₀‖ < r' := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have ht_zero : Tendsto (fun k : ℕ ↦ Ψ (σ k) (f z) - deriv f z₀ * Ψ (σ k) z) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun k : ℕ ↦ (M + r') / ((σ k + 1 : ℕ) : ℝ)) ?_ ?_
      · refine Eventually.of_forall fun k ↦ ?_
        let N : ℕ := σ k + 1
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos (σ k))
        have htel : Ψ (σ k) (f z) - deriv f z₀ * Ψ (σ k) z =
            (deriv f z₀ / (N : ℂ)) * ((deriv f z₀)⁻¹ ^ N * (f^[N] z - z₀) - (z - z₀)) :=
          bochnerCesaroApprox_comp_sub_mul hd_ne z
        rw [htel, norm_mul, norm_div, hnorm, Complex.norm_natCast]
        have hinner : ‖(deriv f z₀)⁻¹ ^ N * (f^[N] z - z₀) - (z - z₀)‖ ≤ M + r' :=
          (norm_sub_le _ _).trans (by
            simpa [norm_pow, hnorm] using add_le_add ((hiter N).2 z hzB) hzr'.le)
        calc
          1 / (N : ℝ) * ‖(deriv f z₀)⁻¹ ^ N * (f^[N] z - z₀) - (z - z₀)‖
              ≤ 1 / (N : ℝ) * (M + r') := by gcongr
          _ = (M + r') / (N : ℝ) := by ring
      · have hinv : Tendsto (fun n : ℕ ↦ (M + r') / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
          have h0 : Tendsto (fun n : ℕ ↦ (M + r') * (1 / ((n : ℝ) + 1))) atTop
              (𝓝 ((M + r') * 0)) :=
            tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
          rw [mul_zero] at h0
          exact h0.congr fun n ↦ by rw [Nat.cast_add, Nat.cast_one, mul_one_div]
        exact hinv.comp hσ.tendsto_atTop
    have hdiff0 : φ (f z) - deriv f z₀ * φ z = 0 := tendsto_nhds_unique ht_sub ht_zero
    exact sub_eq_zero.mp hdiff0
  exact ⟨φ, hφ_an, hφ_zero, hφ_deriv, hconj⟩

/-- **Bochner–Montel characterization of indifferent holomorphic linearization**: for an analytic
germ `f : ℂ → ℂ` at an indifferent fixed point `z₀`, Koenigs linearizability, existence of a local
analytic rotation disk, existence of a bounded `f`-invariant open neighborhood on which `f` is
analytic, and uniform boundedness of all analytic iterates `f^[n]` on a ball around `z₀` are
equivalent. -/
theorem tfae_linearizable {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hind : IsIndifferentFixedPt f z₀) :
    List.TFAE
      [∃ φ : ℂ → ℂ, IsKoenigsLinearizer f φ z₀,
       ∃ (r₀ : ℝ) (ψ : ℂ → ℂ), IsLocalRotationDisk f ψ z₀ r₀,
       ∃ U : Set ℂ,
         IsOpen U ∧ Bornology.IsBounded U ∧ z₀ ∈ U ∧ AnalyticOnNhd ℂ f U ∧ Set.MapsTo f U U,
       ∃ r > 0, ∃ M ≥ 0, ∀ n : ℕ,
         AnalyticOnNhd ℂ (f^[n]) (Metric.ball z₀ r) ∧
           ∀ z ∈ Metric.ball z₀ r, ‖f^[n] z - z₀‖ ≤ M] := by
  tfae_have 1 → 2 := fun ⟨φ, hφ⟩ ↦ hind.exists_isLocalRotationDisk_of_isKoenigsLinearizer hf hφ
  tfae_have 2 → 3 := fun ⟨_, _, hψ⟩ ↦
    hind.exists_bounded_invariant_open_of_isLocalRotationDisk hf hψ
  tfae_have 3 → 4 := fun ⟨_, hUo, hUb, hz₀, hfU, hmaps⟩ ↦
    exists_ball_iterate_bounded_of_bounded_invariant_open hUo hUb hz₀ hfU hmaps
  tfae_have 4 → 1 := fun ⟨_, hr, _, _, hiter⟩ ↦
    hind.exists_isKoenigsLinearizer_of_ball_iterate_bounded hf hr hiter
  tfae_finish

/-- At an indifferent fixed point of an analytic germ `f`, existence of a normalized Koenigs
linearizer is equivalent to existence of a local analytic rotation disk. -/
theorem exists_isKoenigsLinearizer_iff_exists_isLocalRotationDisk {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hind : IsIndifferentFixedPt f z₀) :
    (∃ φ : ℂ → ℂ, IsKoenigsLinearizer f φ z₀) ↔
      ∃ (r₀ : ℝ) (ψ : ℂ → ℂ), IsLocalRotationDisk f ψ z₀ r₀ :=
  (hind.tfae_linearizable hf).out 1 2

/-- At an indifferent fixed point of an analytic germ `f`, existence of a normalized Koenigs
linearizer is equivalent to existence of a bounded `f`-invariant open neighborhood on which `f` is
analytic. -/
theorem exists_isKoenigsLinearizer_iff_exists_bounded_invariant_open {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hind : IsIndifferentFixedPt f z₀) :
    (∃ φ : ℂ → ℂ, IsKoenigsLinearizer f φ z₀) ↔
      ∃ U : Set ℂ,
        IsOpen U ∧ Bornology.IsBounded U ∧ z₀ ∈ U ∧ AnalyticOnNhd ℂ f U ∧ Set.MapsTo f U U :=
  (hind.tfae_linearizable hf).out 1 3

/-- At an indifferent fixed point of an analytic germ `f`, existence of a normalized Koenigs
linearizer is equivalent to uniform boundedness and analyticity of all forward iterates on an open
ball around `z₀`. -/
theorem exists_isKoenigsLinearizer_iff_exists_ball_iterate_bounded {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hind : IsIndifferentFixedPt f z₀) :
    (∃ φ : ℂ → ℂ, IsKoenigsLinearizer f φ z₀) ↔
      ∃ r > 0, ∃ M ≥ 0, ∀ n : ℕ,
        AnalyticOnNhd ℂ (f^[n]) (Metric.ball z₀ r) ∧
          ∀ z ∈ Metric.ball z₀ r, ‖f^[n] z - z₀‖ ≤ M :=
  (hind.tfae_linearizable hf).out 1 4

private lemma exists_ball_iterate_bounded_of_mem_fatouSet {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : Differentiable ℂ f) (hfix : IsFixedPt f z₀) (hfatou : z₀ ∈ fatouSet f) :
    ∃ r > 0, ∃ M ≥ 0, ∀ n : ℕ,
      AnalyticOnNhd ℂ (f^[n]) (Metric.ball z₀ r) ∧
        ∀ z ∈ Metric.ball z₀ r, ‖f^[n] z - z₀‖ ≤ M := by
  obtain ⟨V, hVo, _, hz₀V, hVext⟩ := mem_fatouSet_iff.mp hfatou
  have hnormV : IsNormalFamilyOn (Set.range fun n : ℕ ↦ f^[n]) V := by
    intro g hg
    obtain ⟨σ, hσ, ⟨h, hh_diff, hh_conv⟩ | hesc⟩ := hVext g hg
    · exact ⟨σ, h, hσ, hh_diff, hh_conv⟩
    · exfalso
      obtain ⟨k, hk⟩ :=
        (hesc {z₀} (Set.singleton_subset_iff.mpr hz₀V) isCompact_singleton (‖z₀‖ + 1)).exists
      obtain ⟨m, hm⟩ := hg (σ k)
      have hle : ‖z₀‖ + 1 ≤ ‖g (σ k) z₀‖ := hk z₀ (Set.mem_singleton z₀)
      have hgm : g (σ k) z₀ = z₀ := by
        have hfn : f^[m] z₀ = g (σ k) z₀ := congrFun hm z₀
        rw [← hfn, (hfix.iterate m).eq]
      rw [hgm] at hle
      linarith
  have hbddV : TauCeti.IsLocallyBoundedOn
      (fun g : Set.range (fun n : ℕ ↦ f^[n]) ↦ (g : ℂ → ℂ)) V :=
    (isNormalFamilyOn_iff_isLocallyBoundedOn hVo
      (by rintro _ ⟨n, rfl⟩; exact (hf.iterate n).differentiableOn)).mp hnormV
  obtain ⟨δ, hδ, hδV⟩ :=
    isCompact_singleton.exists_cthickening_subset_open hVo (Set.singleton_subset_iff.mpr hz₀V)
  have hcb_sub : Metric.closedBall z₀ δ ⊆ V :=
    (Metric.closedBall_subset_cthickening (Set.mem_singleton z₀) δ).trans hδV
  obtain ⟨C, hC⟩ :=
    TauCeti.isLocallyBoundedOn_def.mp hbddV (Metric.closedBall z₀ δ) hcb_sub
      (isCompact_closedBall z₀ δ)
  let M : ℝ := max (C + ‖z₀‖) 0
  refine ⟨δ, hδ, M, le_max_right _ _, fun n ↦
    ⟨((hf.iterate n).differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _),
      fun z hz ↦ ?_⟩⟩
  have hfn : ‖f^[n] z‖ ≤ C :=
    hC ⟨f^[n], ⟨n, rfl⟩⟩ z (Metric.ball_subset_closedBall hz)
  have hsub : ‖f^[n] z - z₀‖ ≤ C + ‖z₀‖ := (norm_sub_le _ _).trans (by linarith)
  exact hsub.trans (le_max_left _ _)

/-- **Entire Bochner–Montel Fatou characterization**: for an entire map `f : ℂ → ℂ` at an
indifferent fixed point `z₀`, `f` admits a normalized Koenigs linearizer at `z₀` if and only if
`z₀ ∈ fatouSet f`. -/
theorem exists_isKoenigsLinearizer_iff_mem_fatouSet {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : Differentiable ℂ f) (hind : IsIndifferentFixedPt f z₀) :
    (∃ φ : ℂ → ℂ, IsKoenigsLinearizer f φ z₀) ↔ z₀ ∈ fatouSet f := by
  have hf_an : AnalyticAt ℂ f z₀ :=
    (hf.differentiableOn.analyticOnNhd isOpen_univ) z₀ (Set.mem_univ z₀)
  rw [hind.exists_isKoenigsLinearizer_iff_exists_ball_iterate_bounded hf_an]
  constructor
  · rintro ⟨r, hr, M, _, hiter⟩
    refine subset_fatouSet_of_mapsTo_bounded (B := Metric.closedBall z₀ M) hf isOpen_ball
      Metric.isBounded_closedBall (fun n z hz ↦ ?_) (Metric.mem_ball_self hr)
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hiter n).2 z hz
  · exact exists_ball_iterate_bounded_of_mem_fatouSet hf (isIndifferentFixedPt_iff.mp hind).1

/-- **Entire Bochner–Montel Julia characterization**: for an entire map `f : ℂ → ℂ` at an
indifferent fixed point `z₀`, `f` fails to admit a normalized Koenigs linearizer at `z₀` if and only
if `z₀ ∈ juliaSet f`. -/
theorem not_exists_isKoenigsLinearizer_iff_mem_juliaSet {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : Differentiable ℂ f) (hind : IsIndifferentFixedPt f z₀) :
    (¬ ∃ φ : ℂ → ℂ, IsKoenigsLinearizer f φ z₀) ↔ z₀ ∈ juliaSet f := by
  rw [mem_juliaSet_iff, hind.exists_isKoenigsLinearizer_iff_mem_fatouSet hf]

/-- **5-way Bochner–Montel equivalence for entire maps**: for an entire map `f : ℂ → ℂ` at an
indifferent fixed point `z₀`, Koenigs linearizability, existence of a local rotation disk, existence
of a bounded invariant open neighborhood, uniform boundedness of iterates on a ball, and membership
`z₀ ∈ fatouSet f` are all equivalent. -/
theorem tfae_linearizable_entire {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : Differentiable ℂ f) (hind : IsIndifferentFixedPt f z₀) :
    List.TFAE
      [∃ φ : ℂ → ℂ, IsKoenigsLinearizer f φ z₀,
       ∃ (r₀ : ℝ) (ψ : ℂ → ℂ), IsLocalRotationDisk f ψ z₀ r₀,
       ∃ U : Set ℂ,
         IsOpen U ∧ Bornology.IsBounded U ∧ z₀ ∈ U ∧ AnalyticOnNhd ℂ f U ∧ Set.MapsTo f U U,
       ∃ r > 0, ∃ M ≥ 0, ∀ n : ℕ,
         AnalyticOnNhd ℂ (f^[n]) (Metric.ball z₀ r) ∧
           ∀ z ∈ Metric.ball z₀ r, ‖f^[n] z - z₀‖ ≤ M,
       z₀ ∈ fatouSet f] := by
  have hf_an : AnalyticAt ℂ f z₀ :=
    (hf.differentiableOn.analyticOnNhd isOpen_univ) z₀ (Set.mem_univ z₀)
  have h4 := hind.tfae_linearizable hf_an
  tfae_have 1 ↔ 2 := h4.out 1 2
  tfae_have 1 ↔ 3 := h4.out 1 3
  tfae_have 1 ↔ 4 := h4.out 1 4
  tfae_have 1 ↔ 5 := hind.exists_isKoenigsLinearizer_iff_mem_fatouSet hf
  tfae_finish

end IsIndifferentFixedPt

end BochnerMontel

/-! ### Domain-authentic positive and negative witnesses on `ℂ` -/

section Witnesses

/-- For any nonzero multiplier `c : ℂ` (`c ≠ 0`), every Bochner Cesàro average of `z ↦ c * z` at
`0` of order `N ≥ 1` equals `id`. -/
@[simp]
theorem bochnerCesaroApprox_const_mul {c : ℂ} (hc : c ≠ 0) {N : ℕ} (hN : 1 ≤ N) (z : ℂ) :
    bochnerCesaroApprox (fun w : ℂ ↦ c * w) 0 N z = z := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [bochnerCesaroApprox_eq_sum_koenigsApprox]
  simp [koenigsApprox_const_mul hc, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hN_ne]

/-- Positive rotation witness: the quarter-turn rotation `z ↦ Complex.I * z` has an indifferent
fixed point at `0`. -/
theorem isIndifferentFixedPt_mul_I_zero :
    IsIndifferentFixedPt (fun z : ℂ ↦ Complex.I * z) 0 :=
  isParabolicFixedPt_mul_I_zero.isIndifferentFixedPt

/-- Positive rotation-disk witness: the identity map `id` parametrizes a local analytic rotation
disk of radius `1` for `z ↦ Complex.I * z` around `0`. -/
theorem isLocalRotationDisk_mul_I_id_zero_one :
    IsLocalRotationDisk (fun z : ℂ ↦ Complex.I * z) id 0 1 := by
  have hd : deriv (fun z : ℂ ↦ Complex.I * z) 0 = Complex.I := by simp
  refine ⟨zero_lt_one, analyticOnNhd_id, Set.injOn_id _, rfl, deriv_id (0 : ℂ), fun w _ ↦ ?_⟩
  simp [hd]

/-- Positive Koenigs witness: `id` is a normalized Koenigs linearizer of `z ↦ Complex.I * z` at
`0`. -/
theorem isKoenigsLinearizer_mul_I_id_zero :
    IsKoenigsLinearizer (fun z : ℂ ↦ Complex.I * z) id 0 :=
  isKoenigsLinearizer_id_const_mul Complex.I

/-- Positive Fatou witness: `(0 : ℂ) ∈ fatouSet (fun z ↦ Complex.I * z)`. -/
theorem zero_mem_fatouSet_mul_I :
    (0 : ℂ) ∈ fatouSet (fun z : ℂ ↦ Complex.I * z) := by
  have hf : Differentiable ℂ (fun z : ℂ ↦ Complex.I * z) :=
    differentiable_id.const_mul Complex.I
  exact (isIndifferentFixedPt_mul_I_zero.exists_isKoenigsLinearizer_iff_mem_fatouSet hf).mp
    ⟨id, isKoenigsLinearizer_mul_I_id_zero⟩

private lemma hasDerivAt_add_sq_zero :
    HasDerivAt (fun z : ℂ ↦ z + z ^ 2) 1 0 := by
  have hsq : HasDerivAt (fun z : ℂ ↦ z ^ 2) ((2 : ℂ) * (0 : ℂ) ^ (2 - 1)) 0 :=
    hasDerivAt_pow 2 (0 : ℂ)
  simpa using (hasDerivAt_id (0 : ℂ)).fun_add hsq

/-- The parabolic polynomial `z ↦ z + z ^ 2` has an indifferent fixed point at `0`. -/
theorem isIndifferentFixedPt_add_sq_zero :
    IsIndifferentFixedPt (fun z : ℂ ↦ z + z ^ 2) 0 := by
  rw [isIndifferentFixedPt_iff]
  refine ⟨by simp [IsFixedPt], hasDerivAt_add_sq_zero.differentiableAt, ?_⟩
  rw [hasDerivAt_add_sq_zero.deriv, norm_one]

/-- Negative Koenigs witness: the parabolic polynomial `z ↦ z + z ^ 2` admits no normalized Koenigs
linearizer at `0` (canceling `φ z` in `φ (z + z ^ 2) = φ z` and dividing by `z ^ 2` forces
`deriv φ 0 = 0`, contradicting `deriv φ 0 = 1`). -/
theorem not_exists_isKoenigsLinearizer_add_sq_zero :
    ¬ ∃ φ : ℂ → ℂ, IsKoenigsLinearizer (fun z : ℂ ↦ z + z ^ 2) φ 0 := by
  rintro ⟨φ, hφ⟩
  let f : ℂ → ℂ := fun z ↦ z + z ^ 2
  have hf_deriv : deriv f 0 = 1 := hasDerivAt_add_sq_zero.deriv
  have hf_cont : ContinuousAt f 0 := continuousAt_id.add (continuousAt_id.pow 2)
  have hfix : IsFixedPt f 0 := by simp [IsFixedPt, f]
  have hft : Tendsto f (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by simpa [hfix.eq] using hf_cont.tendsto
  let g : ℂ → ℂ := dslope φ 0
  have hg_an : AnalyticAt ℂ g 0 := hφ.analyticAt.dslope 0
  have hg0 : g 0 = 1 := by dsimp [g]; rw [dslope_same]; exact hφ.deriv_eq_one
  have hmul_g : ∀ w : ℂ, w * g w = φ w := fun w ↦ by
    simpa [g, hφ.map_eq_zero] using sub_smul_dslope φ 0 w
  let h : ℂ → ℂ := dslope g 0
  have hh_cont : ContinuousAt h 0 := (hg_an.dslope 0).continuousAt
  have hmul_h : ∀ w : ℂ, g w = 1 + w * h w := fun w ↦ by
    have hsub : w * h w = g w - 1 := by simpa [h, hg0] using sub_smul_dslope g 0 w
    linear_combination -hsub
  have hφ_exp : ∀ w : ℂ, φ w = w + w ^ 2 * h w := fun w ↦ by
    have h1 := hmul_g w
    rw [hmul_h w] at h1
    linear_combination -h1
  have heq_nhds : ∀ᶠ z in 𝓝 (0 : ℂ), φ (f z) = φ z := by
    filter_upwards [hφ.comp_eventuallyEq] with z hz
    simpa [Function.comp_apply, f, hf_deriv] using hz
  have hrel_punct : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (0 : ℂ) = 1 + (1 + z) ^ 2 * h (f z) - h z := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [heq_nhds] with z hz hzne
    have hexp : f z + (f z) ^ 2 * h (f z) = z + z ^ 2 * h z := by
      rw [← hφ_exp (f z), ← hφ_exp z, hz]
    have hpoly : z ^ 2 * (1 + (1 + z) ^ 2 * h (f z) - h z) = 0 := by
      dsimp only [f] at hexp ⊢; linear_combination hexp
    exact ((mul_eq_zero.mp hpoly).resolve_left (pow_ne_zero 2 hzne)).symm
  have h_lim : Tendsto (fun z : ℂ ↦ 1 + (1 + z) ^ 2 * h (f z) - h z) (𝓝 (0 : ℂ)) (𝓝 (1 : ℂ)) := by
    have h3 : Tendsto (fun z : ℂ ↦ 1 + (1 + z) ^ 2 * h (f z) - h z) (𝓝 (0 : ℂ))
        (𝓝 (1 + (1 + (0 : ℂ)) ^ 2 * h 0 - h 0)) :=
      (tendsto_const_nhds.add (((continuousAt_const.add continuousAt_id).pow 2).tendsto.mul
        (hh_cont.tendsto.comp hft))).sub hh_cont.tendsto
    rwa [show (1 : ℂ) + (1 + (0 : ℂ)) ^ 2 * h 0 - h 0 = 1 by ring] at h3
  exact one_ne_zero (tendsto_nhds_unique (h_lim.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' hrel_punct))

/-- Negative rotation-disk witness: the parabolic polynomial `z ↦ z + z ^ 2` admits no local
analytic rotation disk around `0`. -/
theorem not_exists_isLocalRotationDisk_add_sq_zero :
    ¬ ∃ (r₀ : ℝ) (ψ : ℂ → ℂ), IsLocalRotationDisk (fun z : ℂ ↦ z + z ^ 2) ψ 0 r₀ := by
  have hf : AnalyticAt ℂ (fun z : ℂ ↦ z + z ^ 2) 0 := analyticAt_id.add (analyticAt_id.pow 2)
  rw [← isIndifferentFixedPt_add_sq_zero.exists_isKoenigsLinearizer_iff_exists_isLocalRotationDisk
    hf]
  exact not_exists_isKoenigsLinearizer_add_sq_zero

/-- Direct negative witness for `Dynamics.IsLocalRotationDisk`: no map `ψ` and radius `r₀`
parametrize a local analytic rotation disk for `z ↦ z + z ^ 2` around `0`. -/
theorem not_isLocalRotationDisk_add_sq_zero (ψ : ℂ → ℂ) (r₀ : ℝ) :
    ¬ IsLocalRotationDisk (fun z : ℂ ↦ z + z ^ 2) ψ 0 r₀ :=
  fun h ↦ not_exists_isLocalRotationDisk_add_sq_zero ⟨r₀, ψ, h⟩

/-- Negative Fatou / positive Julia witness: `(0 : ℂ) ∈ juliaSet (fun z ↦ z + z ^ 2)`. -/
theorem zero_mem_juliaSet_add_sq :
    (0 : ℂ) ∈ juliaSet (fun z : ℂ ↦ z + z ^ 2) := by
  have hf : Differentiable ℂ (fun z : ℂ ↦ z + z ^ 2) :=
    differentiable_id.add (differentiable_id.pow 2)
  exact (isIndifferentFixedPt_add_sq_zero.not_exists_isKoenigsLinearizer_iff_mem_juliaSet hf).mp
    not_exists_isKoenigsLinearizer_add_sq_zero

end Witnesses

end Dynamics
