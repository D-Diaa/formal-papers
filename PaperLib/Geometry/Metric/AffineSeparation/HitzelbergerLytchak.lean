module

public import PaperLib.Geometry.Metric.AffineSeparation.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The Hitzelberger--Lytchak Normed-Space Isometric Embedding Theorems

This module proves Theorem 1.1 and Corollary 1.4 of Hitzelberger and Lytchak (2007, *Proc. Amer.
Math. Soc.* **135**(7), 2263--2271) under standard Lean axioms, together with universe-polymorphic
injective pullback flatness corollaries:

1. **Banach characterization for reversible bicombings**
   (`Metric.ReversibleBicombing.isIsometricToBanachLinearSubset_iff_affine_separates`):
   a metric space `M` with a reversible geodesic bicombing `ℬ` embeds isometrically onto a convex
   subset of a real Banach space `B` sending `ℬ`-segments to affine segments if and only if
   `ℬ`-affine functions `M → ℝ` separate points of `M`.
2. **Strictly convex normed characterization for geodesic spaces**
   (`Metric.isIsometricToStrictlyConvexSubset_iff_affine_separates`):
   a geodesic metric space `M` embeds isometrically onto a convex subset of a strictly convex real
   normed space `V` if and only if geodesically affine functions `M → ℝ` separate points of `M`.
3. **Injective pullback flatness**
   (`Metric.isIsometricToStrictlyConvexSubset_of_injective_isGeodesicPreserving`,
   `Metric.IsIsometricToStrictlyConvexSubset.of_injective_isGeodesicPreserving`,
   `Metric.ReversibleBicombing.isIsometricToBanachLinearSubset_of_injective_mapsTo`,
   `Metric.ReversibleBicombing.IsIsometricToBanachLinearSubset.of_injective_mapsTo`).

## Proof overview

Given point-separation by `ℬ`-affine functions and a basepoint `x₀ : M`, evaluation `x ↦ (E ↦
E x - E x₀)` embeds `M` injectively into the vector space `𝒜_ℬ(M) → ℝ`, mapping `ℬ`-segments to
convex combinations. For any `z, p, q : M`, the clamped two-ray distance function
`g(A, B) = dist (ℬ z p Ã) (ℬ z q B̃)` on `ℝ × ℝ` is globally Lipschitz and hence Fréchet
differentiable almost everywhere by Rademacher's theorem. At every interior differentiability point
`(A₀, B₀) ∈ (0, 1)²`, a two-leg triangle-inequality detour through perturbed midpoints yields
Euler's degree-1 homogeneity identity `Dg(A₀, B₀)(A₀, B₀) = g(A₀, B₀)`. Integrating along rays
`t ↦ (r * t, t)` via Tonelli/Fubini and absolute-continuity constancy establishes homothety scaling
`dist (ℬ z p t) (ℬ z q t) = t * dist p q`, midpoint translation invariance, a canonical norm on
`Submodule.span ℝ (Set.range ι)`, Banach completion via `UniformSpace.Completion.toComplₗᵢ`, and
strict convexity via a parallelogram bent-geodesic contradiction when all minimizing geodesics are
unique.

## Main declarations

- `Metric.ReversibleBicombing.isIsometricToBanachLinearSubset_iff_affine_separates`
- `Metric.isIsometricToStrictlyConvexSubset_iff_affine_separates`
- `Metric.isIsometricToStrictlyConvexSubset_of_injective_isGeodesicPreserving`
- `Metric.IsIsometricToStrictlyConvexSubset.of_injective_isGeodesicPreserving`
- `Metric.ReversibleBicombing.isIsometricToBanachLinearSubset_of_injective_mapsTo`
- `Metric.ReversibleBicombing.IsIsometricToBanachLinearSubset.of_injective_mapsTo`
-/

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal

universe u v w

namespace Metric

/-! ### 1. Clamped Two-Ray Distance Function and Euler Homogeneity -/

section HomothetyRigidity

private def clampUnit (s : ℝ) : ℝ := max 0 (min s 1)

private lemma clampUnit_mem_Icc (s : ℝ) : clampUnit s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private lemma clampUnit_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : clampUnit s = s := by
  simp only [clampUnit, min_eq_left hs.2, max_eq_right hs.1]

private lemma abs_clampUnit_sub_le (s t : ℝ) : |clampUnit s - clampUnit t| ≤ |s - t| := by
  simp only [clampUnit]
  rcases le_total s 1 with hs1 | hs1 <;> rcases le_total t 1 with ht1 | ht1 <;>
    simp only [min_eq_left, min_eq_right, hs1, ht1] <;>
    rcases le_total 0 s with hs0 | hs0 <;> rcases le_total 0 t with ht0 | ht0 <;>
    simp only [max_eq_left, max_eq_right, hs0, ht0, max_eq_right (zero_le_one (α := ℝ))] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (s - t), neg_le_abs (s - t)]

private def rayDist {M : Type*} [PseudoMetricSpace M] (ℬ : ReversibleBicombing M)
    (z p q : M) (x : ℝ × ℝ) : ℝ :=
  dist (ℬ z p (clampUnit x.1)) (ℬ z q (clampUnit x.2))

private lemma rayDist_of_mem {M : Type*} [PseudoMetricSpace M] (ℬ : ReversibleBicombing M)
    (z p q : M) {A B : ℝ} (hA : A ∈ Icc (0 : ℝ) 1) (hB : B ∈ Icc (0 : ℝ) 1) :
    rayDist ℬ z p q (A, B) = dist (ℬ z p A) (ℬ z q B) := by
  simp only [rayDist, clampUnit_of_mem hA, clampUnit_of_mem hB]

private lemma lipschitzWith_rayDist {M : Type*} [PseudoMetricSpace M] (ℬ : ReversibleBicombing M)
    (z p q : M) :
    LipschitzWith ⟨dist z p + dist z q, add_nonneg dist_nonneg dist_nonneg⟩
      (rayDist ℬ z p q) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq]
  have h1 : dist (ℬ z p (clampUnit x.1)) (ℬ z p (clampUnit y.1)) ≤ dist x y * dist z p := by
    rw [ℬ.dist_apply_eq (clampUnit_mem_Icc x.1) (clampUnit_mem_Icc y.1)]
    refine mul_le_mul_of_nonneg_right ((abs_clampUnit_sub_le x.1 y.1).trans ?_) dist_nonneg
    rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
  have h2 : dist (ℬ z q (clampUnit x.2)) (ℬ z q (clampUnit y.2)) ≤ dist x y * dist z q := by
    rw [ℬ.dist_apply_eq (clampUnit_mem_Icc x.2) (clampUnit_mem_Icc y.2)]
    refine mul_le_mul_of_nonneg_right ((abs_clampUnit_sub_le x.2 y.2).trans ?_) dist_nonneg
    rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
  have htri1 : rayDist ℬ z p q x - rayDist ℬ z p q y ≤
      dist (ℬ z p (clampUnit x.1)) (ℬ z p (clampUnit y.1)) +
        dist (ℬ z q (clampUnit x.2)) (ℬ z q (clampUnit y.2)) := by
    simp only [rayDist]
    linarith [dist_triangle (ℬ z p (clampUnit x.1)) (ℬ z p (clampUnit y.1))
        (ℬ z q (clampUnit x.2)),
      dist_triangle (ℬ z p (clampUnit y.1)) (ℬ z q (clampUnit y.2))
        (ℬ z q (clampUnit x.2)),
      dist_comm (ℬ z q (clampUnit y.2)) (ℬ z q (clampUnit x.2))]
  have htri2 : rayDist ℬ z p q y - rayDist ℬ z p q x ≤
      dist (ℬ z p (clampUnit x.1)) (ℬ z p (clampUnit y.1)) +
        dist (ℬ z q (clampUnit x.2)) (ℬ z q (clampUnit y.2)) := by
    simp only [rayDist]
    linarith [dist_triangle (ℬ z p (clampUnit y.1)) (ℬ z p (clampUnit x.1))
        (ℬ z q (clampUnit y.2)),
      dist_triangle (ℬ z p (clampUnit x.1)) (ℬ z q (clampUnit x.2))
        (ℬ z q (clampUnit y.2)),
      dist_comm (ℬ z p (clampUnit y.1)) (ℬ z p (clampUnit x.1))]
  rw [abs_le]
  change -((dist z p + dist z q) * dist x y) ≤ _ ∧ _ ≤ (dist z p + dist z q) * dist x y
  exact ⟨by linarith, by linarith⟩

private lemma iota_bicombing_seg {W₀ : Type*} [AddCommGroup W₀] [Module ℝ W₀]
    {M : Type*} [PseudoMetricSpace M] (ℬ : ReversibleBicombing M) {ι : M → W₀}
    (hlin : ∀ (x y : M) ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → ι (ℬ x y t) = (1 - t) • ι x + t • ι y)
    (z p q : M) {A B u : ℝ} (hA : A ∈ Icc (0 : ℝ) 1) (hB : B ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    ι (ℬ (ℬ z p A) (ℬ z q B) u) =
      (1 - (1 - u) * A - u * B) • ι z + ((1 - u) * A) • ι p + (u * B) • ι q := by
  rw [hlin _ _ hu, hlin z p hA, hlin z q hB]
  module

/-- Triangle-inequality local minimum at `δ = 0` for the two-leg midpoint detour functional. -/
private lemma isLocalMin_detour {W₀ : Type*} [AddCommGroup W₀] [Module ℝ W₀]
    {M : Type*} [MetricSpace M] (ℬ : ReversibleBicombing M) {ι : M → W₀}
    (hι_inj : Function.Injective ι)
    (hlin : ∀ (x y : M) ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → ι (ℬ x y t) = (1 - t) • ι x + t • ι y)
    (z p q : M) {A₀ B₀ : ℝ} (hA₀ : A₀ ∈ Ioo (0 : ℝ) 1) (hB₀ : B₀ ∈ Ioo (0 : ℝ) 1) :
    IsLocalMin (fun δ : ℝ ↦
      ((B₀ / 4 + δ) / (B₀ + 3 * δ)) *
        rayDist ℬ z p q (A₀ * (B₀ + 3 * δ) / (B₀ + 4 * δ), B₀ + 3 * δ) +
      ((B₀ / 4 - δ) / (B₀ - δ)) *
        rayDist ℬ z p q (A₀ * (B₀ - δ) / (B₀ - 4 * δ), B₀ - δ)) 0 := by
  have hB₀_ne : B₀ ≠ 0 := hB₀.1.ne'
  have hA₀_Icc : A₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hA₀
  have hB₀_Icc : B₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hB₀
  set w₁ : ℝ → ℝ := fun δ ↦ (B₀ / 4 + δ) / (B₀ + 3 * δ)
  set A₁ : ℝ → ℝ := fun δ ↦ A₀ * (B₀ + 3 * δ) / (B₀ + 4 * δ)
  set B₁ : ℝ → ℝ := fun δ ↦ B₀ + 3 * δ
  set w₂ : ℝ → ℝ := fun δ ↦ (B₀ / 4 - δ) / (B₀ - δ)
  set A₂ : ℝ → ℝ := fun δ ↦ A₀ * (B₀ - δ) / (B₀ - 4 * δ)
  set B₂ : ℝ → ℝ := fun δ ↦ B₀ - δ
  set u₁m : ℝ → ℝ := fun δ ↦ (B₀ / 4) / (B₀ + 3 * δ)
  set u₁z : ℝ → ℝ := fun δ ↦ (B₀ / 2 + δ) / (B₀ + 3 * δ)
  set u₂z : ℝ → ℝ := fun δ ↦ (B₀ / 2 + δ) / (B₀ - δ)
  set u₂p : ℝ → ℝ := fun δ ↦ (3 * B₀ / 4) / (B₀ - δ)
  set p_minus : M := ℬ (ℬ z p A₀) (ℬ z q B₀) (1 / 4)
  set p_plus : M := ℬ (ℬ z p A₀) (ℬ z q B₀) (3 / 4)
  have hd_pm : dist p_minus p_plus = (1 / 2) * rayDist ℬ z p q (A₀, B₀) := by
    rw [ℬ.dist_apply_eq ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩,
      rayDist_of_mem ℬ z p q hA₀_Icc hB₀_Icc]
    norm_num
  have hmem_nhds (f : ℝ → ℝ) (hf : ContinuousAt f 0) (hf0 : f 0 ∈ Ioo (0 : ℝ) 1) :
      ∀ᶠ δ in 𝓝 0, f δ ∈ Ioo (0 : ℝ) 1 := hf.eventually (isOpen_Ioo.mem_nhds hf0)
  have hcA₁ : ContinuousAt A₁ 0 := ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hB₀_ne])
  have hcA₂ : ContinuousAt A₂ 0 := ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hB₀_ne])
  have hcu₁m : ContinuousAt u₁m 0 := ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hB₀_ne])
  have hcu₁z : ContinuousAt u₁z 0 := ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hB₀_ne])
  have hcu₂z : ContinuousAt u₂z 0 := ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hB₀_ne])
  have hcu₂p : ContinuousAt u₂p 0 := ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hB₀_ne])
  have hA₁0 : A₁ 0 = A₀ := by dsimp only [A₁]; field_simp [hB₀_ne]; ring
  have hA₂0 : A₂ 0 = A₀ := by dsimp only [A₂]; field_simp [hB₀_ne]; ring
  have hu₁m0 : u₁m 0 = 1 / 4 := by dsimp only [u₁m]; field_simp [hB₀_ne]; ring
  have hu₁z0 : u₁z 0 = 1 / 2 := by dsimp only [u₁z]; field_simp [hB₀_ne]; ring
  have hu₂z0 : u₂z 0 = 1 / 2 := by dsimp only [u₂z]; field_simp [hB₀_ne]; ring
  have hu₂p0 : u₂p 0 = 3 / 4 := by dsimp only [u₂p]; field_simp [hB₀_ne]; ring
  filter_upwards [(continuous_abs.continuousAt).eventually
      (isOpen_Iio.mem_nhds (by simp [hB₀.1] : |(0 : ℝ)| < B₀ / 8)),
    hmem_nhds A₁ hcA₁ (hA₁0.symm ▸ hA₀),
    hmem_nhds B₁ (by fun_prop) (by simpa only [B₁, mul_zero, add_zero] using hB₀),
    hmem_nhds A₂ hcA₂ (hA₂0.symm ▸ hA₀),
    hmem_nhds B₂ (by fun_prop) (by simpa only [B₂, sub_zero] using hB₀),
    hmem_nhds u₁m hcu₁m (by rw [hu₁m0]; constructor <;> norm_num),
    hmem_nhds u₁z hcu₁z (by rw [hu₁z0]; constructor <;> norm_num),
    hmem_nhds u₂z hcu₂z (by rw [hu₂z0]; constructor <;> norm_num),
    hmem_nhds u₂p hcu₂p (by rw [hu₂p0]; constructor <;> norm_num)]
    with δ hδ hA₁m hB₁m hA₂m hB₂m hu₁mm hu₁zm hu₂zm hu₂pm
  change |δ| < B₀ / 8 at hδ; rw [abs_lt] at hδ
  have hB3 : B₀ + 3 * δ ≠ 0 := by linarith [hB₀.1, hδ.1]
  have hB4 : B₀ + 4 * δ ≠ 0 := by linarith [hB₀.1, hδ.1]
  have hBm1 : B₀ - δ ≠ 0 := by linarith [hB₀.1, hδ.2]
  have hBm4 : B₀ - 4 * δ ≠ 0 := by linarith [hB₀.1, hδ.2]
  have hA₁I := Ioo_subset_Icc_self hA₁m; have hB₁I := Ioo_subset_Icc_self hB₁m
  have hA₂I := Ioo_subset_Icc_self hA₂m; have hB₂I := Ioo_subset_Icc_self hB₂m
  have hu₁mI := Ioo_subset_Icc_self hu₁mm; have hu₁zI := Ioo_subset_Icc_self hu₁zm
  have hu₂zI := Ioo_subset_Icc_self hu₂zm; have hu₂pI := Ioo_subset_Icc_self hu₂pm
  set q₁m := ℬ (ℬ z p (A₁ δ)) (ℬ z q (B₁ δ)) (u₁m δ)
  set q₁z := ℬ (ℬ z p (A₁ δ)) (ℬ z q (B₁ δ)) (u₁z δ)
  set q₂z := ℬ (ℬ z p (A₂ δ)) (ℬ z q (B₂ δ)) (u₂z δ)
  set q₂p := ℬ (ℬ z p (A₂ δ)) (ℬ z q (B₂ δ)) (u₂p δ)
  have hfrac {N D₁ D₂ : ℝ} (hD₁ : D₁ ≠ 0) (hD₂ : D₂ ≠ 0) :
      (1 - N / D₁) * (A₀ * D₁ / D₂) = A₀ * (D₁ - N) / D₂ := by
    apply mul_right_cancel₀ hD₂
    rw [mul_assoc, div_mul_cancel₀ _ hD₂, div_mul_cancel₀ _ hD₂, mul_comm _ (A₀ * D₁),
      mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ hD₁]
  have hq₁m_eq : q₁m = p_minus := hι_inj <| by
    rw [iota_bicombing_seg ℬ hlin z p q hA₁I hB₁I hu₁mI,
      iota_bicombing_seg ℬ hlin z p q hA₀_Icc hB₀_Icc ⟨by norm_num, by norm_num⟩]
    have hc1 : (1 - u₁m δ) * A₁ δ = (1 - 1 / 4) * A₀ := by
      dsimp only [u₁m, A₁]; rw [hfrac hB3 hB4,
        show A₀ * (B₀ + 3 * δ - B₀ / 4) = (1 - 1 / 4) * A₀ * (B₀ + 4 * δ) by ring,
        mul_div_cancel_right₀ _ hB4]
    have hc2 : u₁m δ * B₁ δ = (1 / 4) * B₀ := by
      dsimp only [u₁m, B₁]; rw [div_mul_cancel₀ _ hB3]; ring
    rw [hc1, hc2]
  have hqz_eq : q₁z = q₂z := hι_inj <| by
    rw [iota_bicombing_seg ℬ hlin z p q hA₁I hB₁I hu₁zI,
      iota_bicombing_seg ℬ hlin z p q hA₂I hB₂I hu₂zI]
    have hc1l : (1 - u₁z δ) * A₁ δ = A₀ / 2 := by
      dsimp only [u₁z, A₁]; rw [hfrac hB3 hB4,
        show A₀ * (B₀ + 3 * δ - (B₀ / 2 + δ)) = (A₀ / 2) * (B₀ + 4 * δ) by ring,
        mul_div_cancel_right₀ _ hB4]
    have hc1r : (1 - u₂z δ) * A₂ δ = A₀ / 2 := by
      dsimp only [u₂z, A₂]; rw [hfrac hBm1 hBm4,
        show A₀ * (B₀ - δ - (B₀ / 2 + δ)) = (A₀ / 2) * (B₀ - 4 * δ) by ring,
        mul_div_cancel_right₀ _ hBm4]
    have hc2 : u₁z δ * B₁ δ = u₂z δ * B₂ δ := by
      dsimp only [u₁z, B₁, u₂z, B₂]; rw [div_mul_cancel₀ _ hB3, div_mul_cancel₀ _ hBm1]
    rw [hc1l, hc1r, hc2]
  have hq₂p_eq : q₂p = p_plus := hι_inj <| by
    rw [iota_bicombing_seg ℬ hlin z p q hA₂I hB₂I hu₂pI,
      iota_bicombing_seg ℬ hlin z p q hA₀_Icc hB₀_Icc ⟨by norm_num, by norm_num⟩]
    have hc1 : (1 - u₂p δ) * A₂ δ = (1 - 3 / 4) * A₀ := by
      dsimp only [u₂p, A₂]; rw [hfrac hBm1 hBm4,
        show A₀ * (B₀ - δ - 3 * B₀ / 4) = (1 - 3 / 4) * A₀ * (B₀ - 4 * δ) by ring,
        mul_div_cancel_right₀ _ hBm4]
    have hc2 : u₂p δ * B₂ δ = (3 / 4) * B₀ := by
      dsimp only [u₂p, B₂]; rw [div_mul_cancel₀ _ hBm1]; ring
    rw [hc1, hc2]
  have hd1 : dist p_minus q₁z = w₁ δ * rayDist ℬ z p q (A₁ δ, B₁ δ) := by
    rw [← hq₁m_eq, ℬ.dist_apply_eq hu₁mI hu₁zI, ← rayDist_of_mem ℬ z p q hA₁I hB₁I,
      abs_sub_comm, show u₁z δ - u₁m δ = w₁ δ by
        dsimp only [u₁z, u₁m, w₁]; rw [← sub_div]; congr 1; ring,
      abs_of_pos (div_pos (by linarith [hB₀.1, hδ.1]) (by linarith [hB₀.1, hδ.1]))]
  have hd2 : dist q₁z p_plus = w₂ δ * rayDist ℬ z p q (A₂ δ, B₂ δ) := by
    rw [hqz_eq, ← hq₂p_eq, ℬ.dist_apply_eq hu₂zI hu₂pI, ← rayDist_of_mem ℬ z p q hA₂I hB₂I,
      abs_sub_comm, show u₂p δ - u₂z δ = w₂ δ by
        dsimp only [u₂p, u₂z, w₂]; rw [← sub_div]; congr 1; ring,
      abs_of_pos (div_pos (by linarith [hB₀.1, hδ.2]) (by linarith [hB₀.1, hδ.2]))]
  have h0_eq : ((B₀ / 4 + 0) / (B₀ + 3 * 0)) *
      rayDist ℬ z p q (A₀ * (B₀ + 3 * 0) / (B₀ + 4 * 0), B₀ + 3 * 0) +
    ((B₀ / 4 - 0) / (B₀ - 0)) *
      rayDist ℬ z p q (A₀ * (B₀ - 0) / (B₀ - 4 * 0), B₀ - 0) = dist p_minus p_plus := by
    simp only [mul_zero, add_zero, sub_zero, mul_div_cancel_right₀ A₀ hB₀_ne, hd_pm]
    rw [div_div, mul_comm 4 B₀, div_mul_cancel_left₀ hB₀_ne]; ring
  rw [h0_eq]
  exact (dist_triangle p_minus q₁z p_plus).trans_eq (by rw [hd1, hd2])

/-- Detour local-minimum derivative identity: at any interior point `(A₀, B₀) ∈ (0, 1)²` where
`rayDist ℬ z p q` is Fréchet differentiable, Euler's homogeneity identity
`fderiv ℝ (rayDist ℬ z p q) (A₀, B₀) (A₀, B₀) = rayDist ℬ z p q (A₀, B₀)` holds. -/
private lemma fderiv_rayDist_self_eq {W₀ : Type*} [AddCommGroup W₀] [Module ℝ W₀]
    {M : Type*} [MetricSpace M] (ℬ : ReversibleBicombing M) {ι : M → W₀}
    (hι_inj : Function.Injective ι)
    (hlin : ∀ (x y : M) ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → ι (ℬ x y t) = (1 - t) • ι x + t • ι y)
    (z p q : M) {A₀ B₀ : ℝ} (hA₀ : A₀ ∈ Ioo (0 : ℝ) 1) (hB₀ : B₀ ∈ Ioo (0 : ℝ) 1)
    (hdiff : DifferentiableAt ℝ (rayDist ℬ z p q) (A₀, B₀)) :
    fderiv ℝ (rayDist ℬ z p q) (A₀, B₀) (A₀, B₀) = rayDist ℬ z p q (A₀, B₀) := by
  set g := rayDist ℬ z p q
  set L := fderiv ℝ g (A₀, B₀)
  have hB₀_ne : B₀ ≠ 0 := hB₀.1.ne'
  set w₁ : ℝ → ℝ := fun δ ↦ (B₀ / 4 + δ) / (B₀ + 3 * δ)
  set A₁ : ℝ → ℝ := fun δ ↦ A₀ * (B₀ + 3 * δ) / (B₀ + 4 * δ)
  set B₁ : ℝ → ℝ := fun δ ↦ B₀ + 3 * δ
  set w₂ : ℝ → ℝ := fun δ ↦ (B₀ / 4 - δ) / (B₀ - δ)
  set A₂ : ℝ → ℝ := fun δ ↦ A₀ * (B₀ - δ) / (B₀ - 4 * δ)
  set B₂ : ℝ → ℝ := fun δ ↦ B₀ - δ
  set F : ℝ → ℝ := fun δ ↦ w₁ δ * g (A₁ δ, B₁ δ) + w₂ δ * g (A₂ δ, B₂ δ)
  have hw₁0 : w₁ 0 = 1 / 4 := by simp [w₁]; field_simp [hB₀_ne]
  have hw₂0 : w₂ 0 = 1 / 4 := by simp [w₂]; field_simp [hB₀_ne]
  have hA₁0 : A₁ 0 = A₀ := by simp [A₁]; field_simp [hB₀_ne]
  have hB₁0 : B₁ 0 = B₀ := by simp [B₁]
  have hA₂0 : A₂ 0 = A₀ := by simp [A₂]; field_simp [hB₀_ne]
  have hB₂0 : B₂ 0 = B₀ := by simp [B₂]
  have hloc : IsLocalMin F 0 := isLocalMin_detour ℬ hι_inj hlin z p q hA₀ hB₀
  have hlin_deriv (a b : ℝ) : HasDerivAt (fun δ : ℝ ↦ a + b * δ) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a
  have hdw₁ : HasDerivAt w₁ (1 / (4 * B₀)) 0 := by
    convert (by simpa using hlin_deriv (B₀ / 4) 1 : HasDerivAt (fun δ ↦ B₀ / 4 + δ) 1 0).div
      (hlin_deriv B₀ 3) (by simp [hB₀_ne]) using 1
    field_simp [hB₀_ne]; ring
  have hdw₂ : HasDerivAt w₂ (-3 / (4 * B₀)) 0 := by
    have hnum : HasDerivAt (fun δ : ℝ ↦ B₀ / 4 - δ) (-1) 0 := by
      simpa [sub_eq_add_neg] using hlin_deriv (B₀ / 4) (-1)
    have hden : HasDerivAt (fun δ : ℝ ↦ B₀ - δ) (-1) 0 := by
      simpa [sub_eq_add_neg] using hlin_deriv B₀ (-1)
    convert hnum.div hden (by simp [hB₀_ne]) using 1
    field_simp [hB₀_ne]; ring
  have hdA₁ : HasDerivAt A₁ (-A₀ / B₀) 0 := by
    have hnum : HasDerivAt (fun δ : ℝ ↦ A₀ * (B₀ + 3 * δ)) (3 * A₀) 0 := by
      simpa [mul_comm] using (hlin_deriv B₀ 3).const_mul A₀
    convert hnum.div (hlin_deriv B₀ 4) (by simp [hB₀_ne]) using 1
    field_simp [hB₀_ne]; ring
  have hdB₁ : HasDerivAt B₁ 3 0 := hlin_deriv B₀ 3
  have hdA₂ : HasDerivAt A₂ (3 * A₀ / B₀) 0 := by
    have h1 : HasDerivAt (fun δ : ℝ ↦ B₀ - δ) (-1) 0 := by
      simpa [sub_eq_add_neg] using hlin_deriv B₀ (-1)
    have hnum : HasDerivAt (fun δ : ℝ ↦ A₀ * (B₀ - δ)) (-A₀) 0 := by
      simpa using h1.const_mul A₀
    have hden : HasDerivAt (fun δ : ℝ ↦ B₀ - 4 * δ) (-4) 0 := by
      simpa [sub_eq_add_neg] using hlin_deriv B₀ (-4)
    convert hnum.div hden (by simp [hB₀_ne]) using 1
    field_simp [hB₀_ne]; ring
  have hdB₂ : HasDerivAt B₂ (-1) 0 := by
    simpa [B₂, sub_eq_add_neg] using hlin_deriv B₀ (-1)
  have hdg₁ : HasDerivAt (fun δ : ℝ ↦ g (A₁ δ, B₁ δ)) (L (-A₀ / B₀, 3)) 0 := by
    have hf : HasFDerivAt g L (A₁ 0, B₁ 0) := by
      simpa only [hA₁0, hB₁0] using hdiff.hasFDerivAt
    exact hf.comp_hasDerivAt 0 (hdA₁.prodMk hdB₁)
  have hdg₂ : HasDerivAt (fun δ : ℝ ↦ g (A₂ δ, B₂ δ)) (L (3 * A₀ / B₀, -1)) 0 := by
    have hf : HasFDerivAt g L (A₂ 0, B₂ 0) := by
      simpa only [hA₂0, hB₂0] using hdiff.hasFDerivAt
    exact hf.comp_hasDerivAt 0 (hdA₂.prodMk hdB₂)
  have hdF : HasDerivAt F
      ((1 / (4 * B₀)) * g (A₀, B₀) + (1 / 4) * L (-A₀ / B₀, 3) +
        ((-3 / (4 * B₀)) * g (A₀, B₀) + (1 / 4) * L (3 * A₀ / B₀, -1))) 0 := by
    have h1 := hdw₁.fun_mul hdg₁; have h2 := hdw₂.fun_mul hdg₂
    simp only [hA₁0, hB₁0, hA₂0, hB₂0, hw₁0, hw₂0] at h1 h2
    exact h1.fun_add h2
  have hzero := hloc.hasDerivAt_eq_zero hdF
  have hL_comb : (1 / 4) * L (-A₀ / B₀, 3) + (1 / 4) * L (3 * A₀ / B₀, -1) =
      (1 / (2 * B₀)) * L (A₀, B₀) := by
    have hv : (1 / 4 : ℝ) • (-A₀ / B₀, (3 : ℝ)) + (1 / 4 : ℝ) • (3 * A₀ / B₀, (-1 : ℝ)) =
        (1 / (2 * B₀)) • (A₀, B₀) := by
      ext <;> simp <;> field_simp [hB₀_ne] <;> ring
    simpa only [map_add, map_smul, smul_eq_mul] using congrArg L hv
  have hlin_eq : (1 / (4 * B₀)) * g (A₀, B₀) + (-3 / (4 * B₀)) * g (A₀, B₀) +
      (1 / (2 * B₀)) * L (A₀, B₀) = 0 := by linarith [hzero, hL_comb]
  field_simp [hB₀_ne] at hlin_eq
  linarith

/-- Fubini and one-dimensional ray rescaling: if `g : ℝ × ℝ → ℝ` is differentiable almost
everywhere with respect to two-dimensional Lebesgue measure, then for almost every `r : ℝ`, `g` is
differentiable at `(r * t, t)` for almost every `t > 0`. -/
private lemma ae_ae_differentiableAt_ray {g : ℝ × ℝ → ℝ}
    (hg : ∀ᵐ x : ℝ × ℝ ∂volume, DifferentiableAt ℝ g x) :
    ∀ᵐ r : ℝ ∂volume, ∀ᵐ t : ℝ ∂volume, 0 < t → DifferentiableAt ℝ g (r * t, t) := by
  have hprod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  set S : Set (ℝ × ℝ) := {x | DifferentiableAt ℝ g x}
  set N : Set (ℝ × ℝ) := toMeasurable (volume.prod volume) Sᶜ
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hS_sub : Sᶜ ⊆ N := subset_toMeasurable _ _
  have hN_zero : (volume.prod volume) N = 0 := by
    rw [measure_toMeasurable, ← hprod]; exact ae_iff.1 hg
  have hswap_eq : Measure.map (@Prod.swap ℝ ℝ) ((volume : Measure ℝ).prod (volume : Measure ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure ℝ) :=
    @Measure.prod_swap ℝ ℝ _ _ volume volume _ _
  have hswap_zero : (volume.prod volume) (Prod.swap ⁻¹' N) = 0 := by
    have hs := congrArg (fun μ : Measure (ℝ × ℝ) ↦ μ N) hswap_eq
    rwa [Measure.map_apply measurable_swap hN_meas, hN_zero] at hs
  have hae_slice : ∀ᵐ t : ℝ ∂volume, ∀ᵐ A : ℝ ∂volume, (A, t) ∉ N := by
    refine Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (p := fun z : ℝ × ℝ ↦ (z.2, z.1) ∉ N) ?_
    rw [ae_iff, show {a : ℝ × ℝ | ¬ (a.2, a.1) ∉ N} = Prod.swap ⁻¹' N by ext ⟨_, _⟩; simp]
    exact hswap_zero
  have hae_ray_tr : ∀ᵐ t : ℝ ∂volume, ∀ᵐ r : ℝ ∂volume, 0 < t → (r * t, t) ∉ N := by
    filter_upwards [hae_slice] with t ht
    by_cases ht0 : 0 < t
    · have ht_null : volume {A : ℝ | (A, t) ∈ N} = 0 := by
        simpa only [ae_iff, Classical.not_not] using ht
      rw [ae_iff, show {r : ℝ | ¬ (0 < t → (r * t, t) ∉ N)} =
          (fun r : ℝ ↦ r * t) ⁻¹' {A : ℝ | (A, t) ∈ N} by ext r; simp [ht0],
        Real.volume_preimage_mul_right ht0.ne', ht_null, mul_zero]
    · exact Filter.Eventually.of_forall fun _ hr ↦ (ht0 hr).elim
  set M₀ : Set (ℝ × ℝ) := {q | 0 < q.1 → (q.2 * q.1, q.1) ∉ N}
  have hM₀_meas : MeasurableSet M₀ := by
    rw [← compl_compl M₀]; refine MeasurableSet.compl ?_
    rw [show M₀ᶜ = {q : ℝ × ℝ | 0 < q.1} ∩ (fun q : ℝ × ℝ ↦ (q.2 * q.1, q.1)) ⁻¹' N by
      ext q; simp [M₀]]
    exact (measurableSet_Ioi.preimage measurable_fst).inter
      (hN_meas.preimage ((measurable_snd.mul measurable_fst).prodMk measurable_fst))
  have hprod_tr : ∀ᵐ q : ℝ × ℝ ∂volume.prod volume, q ∈ M₀ :=
    (Measure.ae_prod_mem_iff_ae_ae_mem hM₀_meas).2 hae_ray_tr
  have hprod_rt : ∀ᵐ q : ℝ × ℝ ∂volume.prod volume, Prod.swap q ∈ M₀ := by
    rw [ae_iff]
    have hs := congrArg (fun μ : Measure (ℝ × ℝ) ↦ μ M₀ᶜ) hswap_eq
    rw [Measure.map_apply measurable_swap hM₀_meas.compl] at hs
    exact hs.trans (ae_iff.1 hprod_tr)
  filter_upwards [Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) hprod_rt] with r hr
  filter_upwards [hr] with t ht ht_pos
  by_contra hndiff; exact ht ht_pos (hS_sub hndiff)

/-- Homothety scaling (Hitzelberger--Lytchak 2007, Proposition 3.3): if `ι : M → W₀` is injective
and maps `ℬ`-segments to affine segments, then `dist (ℬ z p t) (ℬ z q t) = t * dist p q` for all
`z, p, q : M` and `t ∈ [0, 1]`. -/
private lemma dist_bicombing_homothety {W₀ : Type*} [AddCommGroup W₀] [Module ℝ W₀]
    {M : Type*} [MetricSpace M] (ℬ : ReversibleBicombing M) {ι : M → W₀}
    (hι_inj : Function.Injective ι)
    (hlin : ∀ (x y : M) ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → ι (ℬ x y t) = (1 - t) • ι x + t • ι y)
    (z p q : M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (ℬ z p t) (ℬ z q t) = t * dist p q := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simp
  set g := rayDist ℬ z p q
  have hg_lip := lipschitzWith_rayDist ℬ z p q
  have hg_cont : Continuous g := hg_lip.continuous
  let _ : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hae_r := ae_ae_differentiableAt_ray (g := g) (hg_lip.ae_differentiableAt (μ := volume))
  have hconst_ray : ∀ᶠ r in ae (volume : Measure ℝ), r ∈ Ioo (0 : ℝ) 1 →
      ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < 1 → g (r * a, a) / a = g (r * b, b) / b := by
    filter_upwards [hae_r] with r hr hr_mem a b ha0 hab hb1
    set hr_fun : ℝ → ℝ := fun s ↦ g (r * s, s) * s⁻¹
    have hray_lip : LipschitzWith (⟨dist z p + dist z q, add_nonneg dist_nonneg dist_nonneg⟩ *
        ⟨max |r| 1, le_max_of_le_right zero_le_one⟩) (fun s : ℝ ↦ g (r * s, s)) := by
      refine hg_lip.comp (LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_)
      simp only [Prod.dist_eq, Real.dist_eq]
      rw [show r * s₁ - r * s₂ = r * (s₁ - s₂) by ring, abs_mul]
      refine max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)) ?_
      change |s₁ - s₂| ≤ max |r| 1 * |s₁ - s₂|
      nlinarith [le_max_right |r| 1, abs_nonneg (s₁ - s₂)]
    have hac_g : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ g (r * s, s)) a b :=
      hray_lip.lipschitzOnWith.absolutelyContinuousOnInterval
    have hac_inv : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s⁻¹) a b := by
      have hlip_inv : LipschitzOnWith ⟨a⁻¹ ^ 2, by positivity⟩ (fun s : ℝ ↦ s⁻¹) (uIcc a b) := by
        refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
        rw [uIcc_of_le hab] at hs₁ hs₂
        have hs₁0 : 0 < s₁ := ha0.trans_le hs₁.1; have hs₂0 : 0 < s₂ := ha0.trans_le hs₂.1
        change dist s₁⁻¹ s₂⁻¹ ≤ a⁻¹ ^ 2 * dist s₁ s₂
        rw [Real.dist_eq, Real.dist_eq, inv_sub_inv hs₁0.ne' hs₂0.ne', abs_div,
          abs_sub_comm, abs_of_pos (mul_pos hs₁0 hs₂0), div_eq_mul_inv, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [sq, ← mul_inv]
        exact inv_anti₀ (mul_pos ha0 ha0) (mul_le_mul hs₁.1 hs₂.1 ha0.le hs₁0.le)
      exact hlip_inv.absolutelyContinuousOnInterval
    have hac : AbsolutelyContinuousOnInterval hr_fun a b := hac_g.mul hac_inv
    have hne_a : ∀ᵐ s : ℝ ∂volume, s ≠ a := by simp [ae_iff, measure_singleton]
    have hne_b : ∀ᵐ s : ℝ ∂volume, s ≠ b := by simp [ae_iff, measure_singleton]
    have hae_zero : ∀ᵐ s : ℝ ∂volume, s ∈ uIcc a b → HasDerivAt hr_fun 0 s := by
      filter_upwards [hr, hne_a, hne_b] with s hs hsa hsb hs_mem
      rw [uIcc_of_le hab] at hs_mem
      have hs_oo : s ∈ Ioo a b :=
        ⟨lt_of_le_of_ne hs_mem.1 (Ne.symm hsa), lt_of_le_of_ne hs_mem.2 hsb⟩
      have hs_pos : 0 < s := ha0.trans hs_oo.1; have hs_lt1 : s < 1 := hs_oo.2.trans hb1
      have hrs_oo : r * s ∈ Ioo (0 : ℝ) 1 :=
        ⟨mul_pos hr_mem.1 hs_pos,
          (mul_lt_mul_of_pos_right hr_mem.2 hs_pos).trans_eq (one_mul s) |>.trans hs_lt1⟩
      have hdiff_s : DifferentiableAt ℝ g (r * s, s) := hs hs_pos
      have heuler : fderiv ℝ g (r * s, s) (r * s, s) = g (r * s, s) :=
        fderiv_rayDist_self_eq ℬ hι_inj hlin z p q hrs_oo ⟨hs_pos, hs_lt1⟩ hdiff_s
      set L := fderiv ℝ g (r * s, s)
      have hL_s : s * L (r, 1) = g (r * s, s) := by
        rw [← smul_eq_mul, ← L.map_smul]
        simpa [Prod.smul_mk, smul_eq_mul, mul_comm] using heuler
      have hd_pair : HasDerivAt (fun u : ℝ ↦ (r * u, u)) (r, 1) s :=
        ((hasDerivAt_id s).const_mul r |>.congr_deriv (mul_one r)).prodMk (hasDerivAt_id s)
      have hd_ray : HasDerivAt (fun u : ℝ ↦ g (r * u, u)) (L (r, 1)) s :=
        HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ ↦ (r * u, u)) s hdiff_s.hasFDerivAt hd_pair
      have hd_div : HasDerivAt (fun u : ℝ ↦ g (r * u, u) / u) 0 s :=
        (hd_ray.fun_div (hasDerivAt_id s) hs_pos.ne').congr_deriv
          (by dsimp only [id]; rw [mul_one, mul_comm (L (r, 1)) s, hL_s, sub_self, zero_div])
      simpa only [hr_fun, div_eq_mul_inv] using hd_div
    obtain ⟨C, hC⟩ := hac.const_of_ae_hasDerivAt_zero hae_zero
    have ha_eq := hC a (by simp)
    have hb_eq := hC b (by simp)
    simpa only [hr_fun, div_eq_mul_inv] using ha_eq.trans hb_eq.symm
  have hdiag_const : ∀ b ∈ Ioo t 1, g (t, t) / t = g (b, b) / b := by
    intro b hb
    have hex_r (n : ℕ) : ∃ r ∈ Ioo (max 0 (1 - 1 / ((n : ℝ) + 1))) 1,
        g (r * t, t) / t = g (r * b, b) / b := by
      set c := max (0 : ℝ) (1 - 1 / ((n : ℝ) + 1))
      have hc1 : c < 1 := max_lt zero_lt_one (sub_lt_self 1 (by positivity))
      have hvol : volume (Ioo c 1) ≠ 0 := by
        rw [Real.volume_Ioo]
        exact (ENNReal.ofReal_pos.2 (sub_pos.2 hc1)).ne'
      obtain ⟨r, hrI, hrc⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol
        (ae_restrict_of_ae hconst_ray)
      exact ⟨r, hrI, hrc ⟨(le_max_left 0 _).trans_lt hrI.1, hrI.2⟩ ht0 hb.1.le hb.2⟩
    choose rseq hr_mem hr_eq using hex_r
    have hr_lim : Tendsto rseq atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) (h := fun _ : ℕ ↦ (1 : ℝ)) ?_
        tendsto_const_nhds (fun n ↦ (le_max_right _ _).trans (hr_mem n).1.le)
        (fun n ↦ (hr_mem n).2.le)
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [sub_zero] using hsub
    have hlim_t : Tendsto (fun n : ℕ ↦ g (rseq n * t, t) / t) atTop (𝓝 (g (t, t) / t)) := by
      refine Tendsto.div_const ?_ t
      have hp : Tendsto (fun n : ℕ ↦ (rseq n * t, t)) atTop (𝓝 (t, t)) := by
        simpa only [one_mul] using (hr_lim.mul_const t).prodMk_nhds tendsto_const_nhds
      exact (hg_cont.tendsto (t, t)).comp hp
    have hlim_b : Tendsto (fun n : ℕ ↦ g (rseq n * b, b) / b) atTop (𝓝 (g (b, b) / b)) := by
      refine Tendsto.div_const ?_ b
      have hp : Tendsto (fun n : ℕ ↦ (rseq n * b, b)) atTop (𝓝 (b, b)) := by
        simpa only [one_mul] using (hr_lim.mul_const b).prodMk_nhds tendsto_const_nhds
      exact (hg_cont.tendsto (b, b)).comp hp
    exact tendsto_nhds_unique hlim_t (hlim_b.congr fun n ↦ (hr_eq n).symm)
  set bseq : ℕ → ℝ := fun n ↦ 1 - (1 - t) / ((n : ℝ) + 2)
  have hb_mem (n : ℕ) : bseq n ∈ Ioo t 1 := by
    have hpos : 0 < 1 - t := sub_pos.2 ht1
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by linarith [div_lt_self hpos hden], sub_lt_self 1 (div_pos hpos (by positivity))⟩
  have hb_lim : Tendsto bseq atTop (𝓝 1) := by
    have hdiv0 : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have h1 : Tendsto (fun n : ℕ ↦ 1 - (1 - t) * (1 / (((n + 1 : ℕ) : ℝ) + 1))) atTop
        (𝓝 (1 - (1 - t) * 0)) := tendsto_const_nhds.sub (tendsto_const_nhds.mul hdiv0)
    rw [mul_zero, sub_zero] at h1
    exact h1.congr fun n ↦ by simp only [bseq, Nat.cast_add, Nat.cast_one]; ring
  have hgb_lim : Tendsto (fun n ↦ g (bseq n, bseq n) / bseq n) atTop (𝓝 (g (1, 1) / 1)) :=
    ((hg_cont.tendsto (1, 1)).comp (hb_lim.prodMk_nhds hb_lim)).div hb_lim one_ne_zero
  have heq_lim : g (t, t) / t = g (1, 1) / 1 :=
    tendsto_nhds_unique tendsto_const_nhds
      (hgb_lim.congr fun n ↦ (hdiag_const (bseq n) (hb_mem n)).symm)
  have hg_tt : g (t, t) = dist (ℬ z p t) (ℬ z q t) :=
    rayDist_of_mem ℬ z p q ⟨ht0.le, ht1.le⟩ ⟨ht0.le, ht1.le⟩
  have hg_11 : g (1, 1) = dist p q := by
    simpa only [ℬ.apply_one] using
      rayDist_of_mem ℬ z p q ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩
  rw [← hg_tt, ← hg_11]
  field_simp [ht0.ne'] at heq_lim; linarith

end HomothetyRigidity

/-! ### 2. Translation Invariance and Normed Span Construction -/

section SpanNormConstruction

private lemma dist_eq_of_sub_eq {W₀ : Type*} [AddCommGroup W₀] [Module ℝ W₀]
    {M : Type*} [MetricSpace M] (ℬ : ReversibleBicombing M) {ι : M → W₀}
    (hι_inj : Function.Injective ι)
    (hlin : ∀ (x y : M) ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → ι (ℬ x y t) = (1 - t) • ι x + t • ι y)
    {p q p' q' : M} (hsub : ι p - ι q = ι p' - ι q') :
    dist p q = dist p' q' := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmid_eq : ℬ p q' (1 / 2) = ℬ p' q (1 / 2) := hι_inj <| by
    rw [hlin p q' hhalf, hlin p' q hhalf]
    have hadd : ι p + ι q' = ι p' + ι q := by
      calc ι p + ι q' = (ι p - ι q) + (ι q + ι q') := by abel
        _ = (ι p' - ι q') + (ι q + ι q') := by rw [hsub]
        _ = ι p' + ι q := by abel
    calc (1 - 1 / 2 : ℝ) • ι p + (1 / 2 : ℝ) • ι q'
        = (1 / 2 : ℝ) • (ι p + ι q') := by module
      _ = (1 / 2 : ℝ) • (ι p' + ι q) := by rw [hadd]
      _ = (1 - 1 / 2 : ℝ) • ι p' + (1 / 2 : ℝ) • ι q := by module
  have h1 := dist_bicombing_homothety ℬ hι_inj hlin p q' p' hhalf
  have h2 := dist_bicombing_homothety ℬ hι_inj hlin p' q p hhalf
  rw [hmid_eq, ℬ.midpoint_comm p' p, dist_comm q' p'] at h1
  rw [dist_comm q p] at h2
  linarith

private lemma mem_span_range_iff_pos_smul_sub {W₀ : Type*} [AddCommGroup W₀] [Module ℝ W₀]
    {M : Type*} [PseudoMetricSpace M] (ℬ : ReversibleBicombing M) {ι : M → W₀}
    (hlin : ∀ (x y : M) ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → ι (ℬ x y t) = (1 - t) • ι x + t • ι y)
    {x₀ : M} (hx₀ : ι x₀ = 0) (w : W₀) :
    w ∈ Submodule.span ℝ (Set.range ι) ↔ ∃ r : ℝ, 0 < r ∧ ∃ p q : M, w = r • (ι p - ι q) := by
  let S : Submodule ℝ W₀ :=
    { carrier := {v : W₀ | ∃ r : ℝ, 0 < r ∧ ∃ p q : M, v = r • (ι p - ι q)}
      zero_mem' := ⟨1, zero_lt_one, x₀, x₀, by simp⟩
      add_mem' := by
        rintro v₁ v₂ ⟨r₁, hr₁, p₁, q₁, rfl⟩ ⟨r₂, hr₂, p₂, q₂, rfl⟩
        set R := r₁ + r₂
        have hR : 0 < R := add_pos hr₁ hr₂
        set t₂ := r₂ / R
        have ht₂ : t₂ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr₂.le hR.le,
          (div_le_one hR).2 (by linarith)⟩
        have ht₁ : 1 - t₂ = r₁ / R := by simp only [t₂, R]; field_simp [hR.ne']; ring
        refine ⟨R, hR, ℬ p₁ p₂ t₂, ℬ q₁ q₂ t₂, ?_⟩
        rw [hlin p₁ p₂ ht₂, hlin q₁ q₂ ht₂, ht₁]
        have hr₁_eq : R * (r₁ / R) = r₁ := mul_div_cancel₀ r₁ hR.ne'
        have hr₂_eq : R * t₂ = r₂ := mul_div_cancel₀ r₂ hR.ne'
        calc r₁ • (ι p₁ - ι q₁) + r₂ • (ι p₂ - ι q₂)
            = (R * (r₁ / R)) • (ι p₁ - ι q₁) + (R * t₂) • (ι p₂ - ι q₂) := by rw [hr₁_eq, hr₂_eq]
          _ = R • (((r₁ / R) • ι p₁ + t₂ • ι p₂) - ((r₁ / R) • ι q₁ + t₂ • ι q₂)) := by module
      smul_mem' := by
        rintro c v ⟨r, hr, p, q, rfl⟩
        rcases lt_trichotomy c 0 with hc | rfl | hc
        · exact ⟨(-c) * r, mul_pos (neg_pos.2 hc) hr, q, p, by module⟩
        · exact ⟨1, zero_lt_one, x₀, x₀, by simp⟩
        · exact ⟨c * r, mul_pos hc hr, p, q, by rw [smul_smul]⟩ }
  have hle : Submodule.span ℝ (Set.range ι) ≤ S := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨1, zero_lt_one, p, x₀, by simp [hx₀]⟩
  have hge : S ≤ Submodule.span ℝ (Set.range ι) := by
    rintro v ⟨r, -, p, q, rfl⟩
    exact Submodule.smul_mem _ r
      (Submodule.sub_mem _ (Submodule.subset_span ⟨p, rfl⟩) (Submodule.subset_span ⟨q, rfl⟩))
  exact Set.ext_iff.1 (congrArg SetLike.coe (le_antisymm hle hge)) w

private lemma smul_dist_well_defined {W₀ : Type*} [AddCommGroup W₀] [Module ℝ W₀]
    {M : Type*} [MetricSpace M] (ℬ : ReversibleBicombing M) {ι : M → W₀}
    (hι_inj : Function.Injective ι)
    (hlin : ∀ (x y : M) ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → ι (ℬ x y t) = (1 - t) • ι x + t • ι y)
    {x₀ : M} (hx₀ : ι x₀ = 0) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {p₁ q₁ p₂ q₂ : M} (heq : r₁ • (ι p₁ - ι q₁) = r₂ • (ι p₂ - ι q₂)) :
    r₁ * dist p₁ q₁ = r₂ * dist p₂ q₂ := by
  set R := r₁ + r₂
  have hR : 0 < R := add_pos hr₁ hr₂
  set t₁ := r₁ / R
  set t₂ := r₂ / R
  have ht₁ : t₁ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr₁.le hR.le, (div_le_one hR).2 (by linarith)⟩
  have ht₂ : t₂ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr₂.le hR.le, (div_le_one hR).2 (by linarith)⟩
  have hsub : ι (ℬ x₀ p₁ t₁) - ι (ℬ x₀ q₁ t₁) = ι (ℬ x₀ p₂ t₂) - ι (ℬ x₀ q₂ t₂) := by
    rw [hlin x₀ p₁ ht₁, hlin x₀ q₁ ht₁, hlin x₀ p₂ ht₂, hlin x₀ q₂ ht₂, hx₀]
    simp only [smul_zero, zero_add]
    have hsmul := congrArg (fun v : W₀ ↦ R⁻¹ • v) heq
    simpa only [smul_smul, div_eq_inv_mul, smul_sub, t₁, t₂] using hsmul
  have hd := dist_eq_of_sub_eq ℬ hι_inj hlin hsub
  rw [dist_bicombing_homothety ℬ hι_inj hlin x₀ p₁ q₁ ht₁,
    dist_bicombing_homothety ℬ hι_inj hlin x₀ p₂ q₂ ht₂] at hd
  simp only [t₁, t₂] at hd
  field_simp [hR.ne'] at hd
  linarith

/-- Wrapper type around `↥(Submodule.span ℝ (Set.range ι))` carrying no preexisting topology or
metric, allowing `NormedAddCommGroup.ofCore` and `NormedSpace.ofCore` to install the span norm
without instance diamonds. -/
private structure SpanCarrier {W₀ : Type u} [AddCommGroup W₀] [Module ℝ W₀]
    {M : Type u} (ι : M → W₀) : Type u where
  val : Submodule.span ℝ (Set.range ι)

private theorem SpanCarrier.ext {W₀ : Type u} [AddCommGroup W₀] [Module ℝ W₀]
    {M : Type u} {ι : M → W₀} {a b : SpanCarrier ι} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

private instance SpanCarrier.instAddCommGroup {W₀ : Type u} [AddCommGroup W₀] [Module ℝ W₀]
    {M : Type u} {ι : M → W₀} : AddCommGroup (SpanCarrier ι) where
  zero := ⟨0⟩; add a b := ⟨a.val + b.val⟩; neg a := ⟨-a.val⟩; sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩; zsmul n a := ⟨n • a.val⟩
  add_assoc _ _ _ := SpanCarrier.ext (add_assoc _ _ _)
  zero_add _ := SpanCarrier.ext (zero_add _); add_zero _ := SpanCarrier.ext (add_zero _)
  nsmul_zero _ := SpanCarrier.ext (zero_smul _ _)
  nsmul_succ n a := SpanCarrier.ext (succ_nsmul a.val n)
  sub_eq_add_neg _ _ := SpanCarrier.ext (sub_eq_add_neg _ _)
  zsmul_zero' a := SpanCarrier.ext (zero_smul _ a.val)
  zsmul_succ' n a := SpanCarrier.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := SpanCarrier.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := SpanCarrier.ext (neg_add_cancel a.val)
  add_comm _ _ := SpanCarrier.ext (add_comm _ _)

private instance SpanCarrier.instModule {W₀ : Type u} [AddCommGroup W₀] [Module ℝ W₀]
    {M : Type u} {ι : M → W₀} : Module ℝ (SpanCarrier ι) where
  smul c a := ⟨c • a.val⟩; one_smul a := SpanCarrier.ext (one_smul ℝ a.val)
  mul_smul c d a := SpanCarrier.ext (mul_smul c d a.val)
  smul_zero c := SpanCarrier.ext (smul_zero c); zero_smul a := SpanCarrier.ext (zero_smul ℝ a.val)
  smul_add c a b := SpanCarrier.ext (smul_add c a.val b.val)
  add_smul c d a := SpanCarrier.ext (add_smul c d a.val)

@[simp] private lemma SpanCarrier.val_zero {W₀ : Type u} [AddCommGroup W₀] [Module ℝ W₀]
    {M : Type u} {ι : M → W₀} : (0 : SpanCarrier ι).val = 0 := rfl

@[simp] private lemma SpanCarrier.val_smul {W₀ : Type u} [AddCommGroup W₀] [Module ℝ W₀]
    {M : Type u} {ι : M → W₀} (c : ℝ) (a : SpanCarrier ι) : (c • a).val = c • a.val := rfl

/-- Core normed-span theorem: if `ℬ`-affine functions separate points of a nonempty metric space
`M : Type u`, then there exist a real normed space `V : Type u` and an isometric map `φ : M → V`
such that `Convex ℝ (Set.range φ)`, `φ (ℬ x y t) = (1 - t) • φ x + t • φ y` on `[0, 1]`, and every
vector in `V` has the form `r • (φ p - φ q)` with `0 < r`. -/
private theorem exists_normed_span_embedding {M : Type u} [MetricSpace M]
    (ℬ : ReversibleBicombing M) (x₀ : M)
    (hsep : ∀ ⦃x y : M⦄, x ≠ y → ∃ E : M → ℝ, ℬ.IsAffine E ∧ E x ≠ E y) :
    ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (φ : M → V),
      Isometry φ ∧ Convex ℝ (Set.range φ) ∧
        (∀ (x y : M) ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → φ (ℬ x y t) = (1 - t) • φ x + t • φ y) ∧
        (∀ u : V, ∃ r : ℝ, 0 < r ∧ ∃ p q : M, u = r • (φ p - φ q)) := by
  let W₀ : Type u := ℬ.affineSubmodule → ℝ
  let ι : M → W₀ := fun x E ↦ E.1 x - E.1 x₀
  have hx₀ : ι x₀ = 0 := funext fun E ↦ sub_self _
  have hι_inj : Function.Injective ι := fun x y hxy ↦ by
    by_contra hne
    obtain ⟨E, hE, hExy⟩ := hsep hne
    have hval := congrFun hxy ⟨E, hE⟩; dsimp only [ι] at hval; exact hExy (by linarith)
  have hlin : ∀ (x y : M) ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → ι (ℬ x y t) = (1 - t) • ι x + t • ι y := by
    intro x y t ht; funext E
    change E.1 (ℬ x y t) - E.1 x₀ = (1 - t) * (E.1 x - E.1 x₀) + t * (E.1 y - E.1 x₀)
    rw [E.2 x y ht]; ring
  let V : Type u := SpanCarrier ι
  have hcone (u : V) : ∃ r : ℝ, 0 < r ∧ ∃ p q : M, (u.val : W₀) = r • (ι p - ι q) :=
    (mem_span_range_iff_pos_smul_sub ℬ hlin hx₀ u.val.1).1 u.val.2
  let vNorm : V → ℝ := fun u ↦
    let hr := (hcone u).choose_spec
    (hcone u).choose * dist hr.2.choose hr.2.choose_spec.choose
  have hvNorm_eq {u : V} {r : ℝ} (hr : 0 < r) {p q : M}
      (hu : (u.val : W₀) = r • (ι p - ι q)) : vNorm u = r * dist p q :=
    smul_dist_well_defined ℬ hι_inj hlin hx₀ (hcone u).choose_spec.1 hr
      ((hcone u).choose_spec.2.choose_spec.choose_spec.symm.trans hu)
  let _ : Norm V := ⟨vNorm⟩
  have hcore : NormedSpace.Core ℝ V :=
    { norm_nonneg := fun u ↦ by
        obtain ⟨r, hr, p, q, hu⟩ := hcone u
        change 0 ≤ vNorm u; rw [hvNorm_eq hr hu]; exact mul_nonneg hr.le dist_nonneg
      norm_smul := fun c u ↦ by
        obtain ⟨r, hr, p, q, hu⟩ := hcone u
        change vNorm (c • u) = ‖c‖ * vNorm u; rw [hvNorm_eq hr hu, Real.norm_eq_abs]
        rcases lt_trichotomy c 0 with hc | rfl | hc
        · have hcu : (((c • u : V).val : W₀)) = ((-c) * r) • (ι q - ι p) := by
            change c • (u.val : W₀) = _; rw [hu]; module
          rw [hvNorm_eq (mul_pos (neg_pos.2 hc) hr) hcu, abs_of_neg hc, dist_comm q p, mul_assoc]
        · have h0 : ((((0 : ℝ) • u : V).val : W₀)) = (1 : ℝ) • (ι x₀ - ι x₀) := by simp
          rw [hvNorm_eq (u := (0 : ℝ) • u) zero_lt_one h0]; simp
        · have hcu : (((c • u : V).val : W₀)) = (c * r) • (ι p - ι q) := by
            change c • (u.val : W₀) = _; rw [hu, smul_smul]
          rw [hvNorm_eq (mul_pos hc hr) hcu, abs_of_pos hc, mul_assoc]
      norm_triangle := fun u₁ u₂ ↦ by
        obtain ⟨r₁, hr₁, p₁, q₁, hu₁⟩ := hcone u₁; obtain ⟨r₂, hr₂, p₂, q₂, hu₂⟩ := hcone u₂
        change vNorm (u₁ + u₂) ≤ vNorm u₁ + vNorm u₂; rw [hvNorm_eq hr₁ hu₁, hvNorm_eq hr₂ hu₂]
        set R := r₁ + r₂; have hR : 0 < R := add_pos hr₁ hr₂; set t₂ := r₂ / R
        have ht₂ : t₂ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr₂.le hR.le, (div_le_one hR).2 (by linarith)⟩
        have ht₁_eq : 1 - t₂ = r₁ / R := by simp only [t₂, R]; field_simp [hR.ne']; ring
        have ht₁ : 1 - t₂ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht₂.2, sub_le_self 1 ht₂.1⟩
        set w₁ := ℬ p₁ p₂ t₂; set m := ℬ q₁ p₂ t₂; set w₂ := ℬ q₁ q₂ t₂
        have hsum : (((u₁ + u₂ : V).val : W₀)) = R • (ι w₁ - ι w₂) := by
          change (u₁.val : W₀) + (u₂.val : W₀) = _
          rw [hu₁, hu₂, hlin p₁ p₂ ht₂, hlin q₁ q₂ ht₂, ht₁_eq]
          have hr₁_eq : R * (r₁ / R) = r₁ := mul_div_cancel₀ r₁ hR.ne'
          have hr₂_eq : R * t₂ = r₂ := mul_div_cancel₀ r₂ hR.ne'
          calc r₁ • (ι p₁ - ι q₁) + r₂ • (ι p₂ - ι q₂)
              = (R * (r₁ / R)) • (ι p₁ - ι q₁) + (R * t₂) • (ι p₂ - ι q₂) := by rw [hr₁_eq, hr₂_eq]
            _ = R • (((r₁ / R) • ι p₁ + t₂ • ι p₂) - ((r₁ / R) • ι q₁ + t₂ • ι q₂)) := by module
        have hd_w₁m : dist w₁ m = (1 - t₂) * dist p₁ q₁ := by
          have hsub : ι w₁ - ι m = ι (ℬ x₀ p₁ (1 - t₂)) - ι (ℬ x₀ q₁ (1 - t₂)) := by
            rw [hlin p₁ p₂ ht₂, hlin q₁ p₂ ht₂, hlin x₀ p₁ ht₁, hlin x₀ q₁ ht₁, hx₀]; module
          rw [dist_eq_of_sub_eq ℬ hι_inj hlin hsub]
          exact dist_bicombing_homothety ℬ hι_inj hlin x₀ p₁ q₁ ht₁
        have hd_mw₂ : dist m w₂ = t₂ * dist p₂ q₂ := by
          have hsub : ι m - ι w₂ = ι (ℬ x₀ p₂ t₂) - ι (ℬ x₀ q₂ t₂) := by
            rw [hlin q₁ p₂ ht₂, hlin q₁ q₂ ht₂, hlin x₀ p₂ ht₂, hlin x₀ q₂ ht₂, hx₀]; module
          rw [dist_eq_of_sub_eq ℬ hι_inj hlin hsub]
          exact dist_bicombing_homothety ℬ hι_inj hlin x₀ p₂ q₂ ht₂
        rw [hvNorm_eq hR hsum]
        have htri := mul_le_mul_of_nonneg_left (dist_triangle w₁ m w₂) hR.le
        rw [mul_add, hd_w₁m, hd_mw₂, ht₁_eq] at htri
        have hr₁_eq : R * (r₁ / R * dist p₁ q₁) = r₁ * dist p₁ q₁ := by field_simp [hR.ne']
        have hr₂_eq : R * (t₂ * dist p₂ q₂) = r₂ * dist p₂ q₂ := by
          simp only [t₂]; field_simp [hR.ne']
        linarith
      norm_eq_zero_iff := fun u ↦ by
        obtain ⟨r, hr, p, q, hu⟩ := hcone u
        change vNorm u = 0 ↔ u = 0; rw [hvNorm_eq hr hu]
        refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
        · have hpq : p = q := dist_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hr.ne')
          apply SpanCarrier.ext; apply Subtype.ext; simpa [hpq] using hu
        · subst h0
          have hpq : ι p = ι q := sub_eq_zero.1 ((smul_eq_zero.1 hu.symm).resolve_left hr.ne')
          rw [hι_inj hpq, dist_self, mul_zero] }
  let instNACG : NormedAddCommGroup V := NormedAddCommGroup.ofCore hcore
  let instNS : NormedSpace ℝ V := NormedSpace.ofCore hcore
  let φ : M → V := fun x ↦ ⟨⟨ι x, Submodule.subset_span ⟨x, rfl⟩⟩⟩
  have hφ_iso : Isometry φ := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm]; change vNorm (φ x - φ y) = dist x y
    have hsub : (((φ x - φ y : V).val : W₀)) = (1 : ℝ) • (ι x - ι y) := by
      change ι x - ι y = _; rw [one_smul]
    rw [hvNorm_eq (u := φ x - φ y) zero_lt_one hsub, one_mul]
  have hφ_lin : ∀ (x y : M) ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → φ (ℬ x y t) = (1 - t) • φ x + t • φ y :=
    fun x y t ht ↦ SpanCarrier.ext (Subtype.ext (hlin x y ht))
  have hφ_conv : Convex ℝ (Set.range φ) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hab
    have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    rw [show a = 1 - b by linarith, ← hφ_lin x y hb_mem]; exact ⟨ℬ x y b, rfl⟩
  have hφ_span : ∀ u : V, ∃ r : ℝ, 0 < r ∧ ∃ p q : M, u = r • (φ p - φ q) := fun u ↦ by
    obtain ⟨r, hr, p, q, hu⟩ := hcone u
    exact ⟨r, hr, p, q, SpanCarrier.ext (Subtype.ext hu)⟩
  exact ⟨V, instNACG, instNS, φ, hφ_iso, hφ_conv, hφ_lin, hφ_span⟩

end SpanNormConstruction

end Metric

public section

namespace Metric

/-! ### 3. Main Hitzelberger--Lytchak Characterizations and Injective Pullbacks -/

/-- **Hitzelberger--Lytchak Banach characterization for reversible bicombings**
(Hitzelberger & Lytchak 2007, Corollary 1.4): a metric space `M` equipped with a reversible
geodesic bicombing `ℬ` is `ℬ`-linearly isometric to a convex subset of a real Banach space if and
only if `ℬ`-affine functions `M → ℝ` separate every pair of distinct points of `M`. -/
theorem ReversibleBicombing.isIsometricToBanachLinearSubset_iff_affine_separates
    {M : Type u} [MetricSpace M] (ℬ : ReversibleBicombing M) :
    ℬ.IsIsometricToBanachLinearSubset ↔
      ∀ ⦃x y : M⦄, x ≠ y → ∃ E : M → ℝ, ℬ.IsAffine E ∧ E x ≠ E y := by
  refine ⟨fun ⟨_, _, _, _, _, hφ, _, hlin⟩ _ _ hxy ↦
    ℬ.exists_isAffine_ne_of_isometry_normed hφ hlin hxy, fun hsep ↦ ?_⟩
  by_cases hne_M : Nonempty M
  · obtain ⟨x₀⟩ := hne_M
    obtain ⟨V, hNACG, hNS, φ₀, hφ₀_iso, -, hφ₀_lin, -⟩ :=
      exists_normed_span_embedding ℬ x₀ hsep
    let _ : NormedAddCommGroup V := hNACG
    let _ : NormedSpace ℝ V := hNS
    let B : Type u := UniformSpace.Completion V
    let j : V →ₗᵢ[ℝ] B := UniformSpace.Completion.toComplₗᵢ
    let φ : M → B := j ∘ φ₀
    have hφ_iso : Isometry φ := j.isometry.comp hφ₀_iso
    have hφ_lin : ∀ (x y : M) ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        φ (ℬ x y t) = (1 - t) • φ x + t • φ y := fun x y t ht ↦ by
      simp only [φ, Function.comp_apply, hφ₀_lin x y ht, map_add, map_smul]
    have hφ_conv : Convex ℝ (Set.range φ) := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hab
      have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
      rw [show a = 1 - b by linarith, ← hφ_lin x y hb_mem]
      exact ⟨ℬ x y b, rfl⟩
    exact ⟨B, inferInstance, inferInstance, inferInstance, φ, hφ_iso, hφ_conv, hφ_lin⟩
  · have hE : IsEmpty M := not_nonempty_iff.1 hne_M
    let B : Type u := EuclideanSpace ℝ PEmpty.{u + 1}
    refine ⟨B, inferInstance, inferInstance, inferInstance, hE.elim, fun x ↦ hE.elim x, ?_,
      fun x ↦ hE.elim x⟩
    have hempty : Set.range (hE.elim : M → B) = ∅ :=
      eq_empty_of_forall_notMem fun _ hy ↦ hE.elim hy.choose
    rw [hempty]; exact convex_empty

/-- **Hitzelberger--Lytchak strictly convex characterization for geodesic spaces**
(Hitzelberger & Lytchak 2007, Theorem 1.1): a geodesic metric space `M` is isometric to a convex
subset of a strictly convex real normed space if and only if geodesically affine functions `M → ℝ`
separate every pair of distinct points of `M`. -/
theorem isIsometricToStrictlyConvexSubset_iff_affine_separates
    {M : Type u} [MetricSpace M] [TauCeti.IsGeodesicSpace M] :
    IsIsometricToStrictlyConvexSubset M ↔
      ∀ ⦃x y : M⦄, x ≠ y → ∃ E : M → ℝ, IsGeodesicallyAffine E ∧ E x ≠ E y := by
  refine ⟨fun ⟨_, _, _, _, _, hφ, _⟩ _ _ hxy ↦
    exists_isGeodesicallyAffine_ne_of_isometry_strictConvex hφ hxy, fun hsep ↦ ?_⟩
  by_cases hne_M : Nonempty M
  · obtain ⟨x₀⟩ := hne_M
    have huniq : ∀ {γ₁ γ₂ : ℝ → M} {x y : M},
        TauCeti.IsGeodesicSegment γ₁ x y → TauCeti.IsGeodesicSegment γ₂ x y →
          EqOn γ₁ γ₂ (Icc 0 1) :=
      fun h₁ h₂ ↦ eqOn_Icc_of_geodesicallyAffine_separates hsep h₁ h₂
    let ℬ : ReversibleBicombing M := ReversibleBicombing.ofUniqueGeodesics M huniq
    have hsep_B : ∀ ⦃x y : M⦄, x ≠ y → ∃ E : M → ℝ, ℬ.IsAffine E ∧ E x ≠ E y := fun x y hxy ↦ by
      obtain ⟨E, hE, hne⟩ := hsep hxy
      exact ⟨E, hE.isAffine ℬ, hne⟩
    obtain ⟨V, hNACG, hNS, φ, hφ_iso, hφ_conv, hφ_lin, hφ_span⟩ :=
      exists_normed_span_embedding ℬ x₀ hsep_B
    let _ : NormedAddCommGroup V := hNACG
    let _ : NormedSpace ℝ V := hNS
    have hSC : StrictConvexSpace ℝ V := by
      refine StrictConvexSpace.of_norm_add_ne_two fun u v hu hv huv hnorm2 ↦ huv ?_
      obtain ⟨r₁, hr₁, p₁, q₁, rfl⟩ := hφ_span u
      obtain ⟨r₂, hr₂, p₂, q₂, rfl⟩ := hφ_span v
      set R := r₁ + r₂
      have hR : 0 < R := add_pos hr₁ hr₂
      set β := r₂ / R
      have hβ : β ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr₂.le hR.le, (div_le_one hR).2 (by linarith)⟩
      have hα : 1 - β = r₁ / R := by simp only [β, R]; field_simp [hR.ne']; ring
      set x := ℬ q₁ q₂ β; set z := ℬ p₁ q₂ β; set y := ℬ p₁ p₂ β
      have hzx : φ z - φ x = R⁻¹ • (r₁ • (φ p₁ - φ q₁)) := by
        rw [hφ_lin p₁ q₂ hβ, hφ_lin q₁ q₂ hβ, hα, smul_smul, inv_mul_eq_div]; module
      have hyz : φ y - φ z = R⁻¹ • (r₂ • (φ p₂ - φ q₂)) := by
        rw [hφ_lin p₁ p₂ hβ, hφ_lin p₁ q₂ hβ, smul_smul, ← div_eq_inv_mul]; module
      have hyx : φ y - φ x = R⁻¹ • (r₁ • (φ p₁ - φ q₁) + r₂ • (φ p₂ - φ q₂)) := by
        rw [show φ y - φ x = (φ z - φ x) + (φ y - φ z) by abel, hzx, hyz, ← smul_add]
      have hdxz : dist x z = R⁻¹ := by
        rw [← hφ_iso.dist_eq x z, dist_comm, dist_eq_norm, hzx, norm_smul, hu, mul_one,
          Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
      have hdzy : dist z y = R⁻¹ := by
        rw [← hφ_iso.dist_eq z y, dist_comm, dist_eq_norm, hyz, norm_smul, hv, mul_one,
          Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
      have hdxy : dist x y = 2 * R⁻¹ := by
        rw [← hφ_iso.dist_eq x y, dist_comm, dist_eq_norm, hyx, norm_smul, hnorm2,
          Real.norm_of_nonneg (inv_nonneg.2 hR.le), mul_comm]
      have hcat := Metric.isGeodesicSegment_concat_half (ℬ.isGeodesicSegment x z)
        (ℬ.isGeodesicSegment z y)
        (by rw [hdxz, hdxy]; ring) (by rw [hdzy, hdxy]; ring)
      have hhalf_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hmid_eq := huniq hcat (ℬ.isGeodesicSegment x y) hhalf_mem
      simp only [le_rfl, ↓reduceIte, show (2 : ℝ) * (1 / 2) = 1 by ring, ℬ.apply_one] at hmid_eq
      have hφz := congrArg φ hmid_eq
      rw [hφ_lin x y hhalf_mem] at hφz
      have hhalf_eq : φ z - φ x = (1 / 2 : ℝ) • (φ y - φ x) := by rw [hφz]; module
      rw [hzx, hyx] at hhalf_eq
      have h2eq : (2 : ℝ) • (r₁ • (φ p₁ - φ q₁)) =
          r₁ • (φ p₁ - φ q₁) + r₂ • (φ p₂ - φ q₂) := by
        have hm := congrArg (fun w : V ↦ R • w) hhalf_eq
        rw [smul_inv_smul₀ hR.ne', smul_comm R (1 / 2 : ℝ), smul_inv_smul₀ hR.ne'] at hm
        nth_rw 1 [hm]
        rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
      calc r₁ • (φ p₁ - φ q₁)
          = (2 : ℝ) • (r₁ • (φ p₁ - φ q₁)) - r₁ • (φ p₁ - φ q₁) := by module
        _ = (r₁ • (φ p₁ - φ q₁) + r₂ • (φ p₂ - φ q₂)) - r₁ • (φ p₁ - φ q₁) := by rw [h2eq]
        _ = r₂ • (φ p₂ - φ q₂) := by abel
    exact ⟨V, hNACG, hNS, hSC, φ, hφ_iso, hφ_conv⟩
  · have hE : IsEmpty M := not_nonempty_iff.1 hne_M
    let V : Type u := EuclideanSpace ℝ PEmpty.{u + 1}
    refine ⟨V, inferInstance, inferInstance, inferInstance, hE.elim, fun x ↦ hE.elim x, ?_⟩
    have hempty : Set.range (hE.elim : M → V) = ∅ :=
      eq_empty_of_forall_notMem fun _ hy ↦ hE.elim hy.choose
    rw [hempty]; exact convex_empty

/-- Universe-polymorphic injective pullback flatness for geodesic spaces: if `M : Type u` is a
geodesic metric space admitting an injective geodesic-preserving map `f : M → M'` into
`M' : Type v`, and `M'` admits an isometric map `φ' : M' → W` into a strictly convex real normed
space `W : Type w`, then `M` is isometric to a convex subset of a strictly convex real normed space
in `Type u`. -/
theorem isIsometricToStrictlyConvexSubset_of_injective_isGeodesicPreserving
    {M : Type u} {M' : Type v} {W : Type w}
    [MetricSpace M] [TauCeti.IsGeodesicSpace M] [MetricSpace M']
    [NormedAddCommGroup W] [NormedSpace ℝ W] [StrictConvexSpace ℝ W]
    {φ' : M' → W} (hφ' : Isometry φ') {f : M → M'}
    (hf_inj : Function.Injective f) (hf_geo : IsGeodesicPreserving f) :
    IsIsometricToStrictlyConvexSubset M := by
  rw [isIsometricToStrictlyConvexSubset_iff_affine_separates]
  intro x y hxy
  obtain ⟨E', hE', hne⟩ :=
    exists_isGeodesicallyAffine_ne_of_isometry_strictConvex hφ' (hf_inj.ne hxy)
  exact ⟨E' ∘ f, hE'.comp_isGeodesicPreserving hf_geo, hne⟩

/-- Corollary: if `M : Type u` is a geodesic metric space admitting an injective
geodesic-preserving map into `M' : Type v` where `IsIsometricToStrictlyConvexSubset M'` holds, then
`IsIsometricToStrictlyConvexSubset M` holds. -/
theorem IsIsometricToStrictlyConvexSubset.of_injective_isGeodesicPreserving
    {M : Type u} {M' : Type v}
    [MetricSpace M] [TauCeti.IsGeodesicSpace M] [MetricSpace M']
    (hM' : IsIsometricToStrictlyConvexSubset M') {f : M → M'}
    (hf_inj : Function.Injective f) (hf_geo : IsGeodesicPreserving f) :
    IsIsometricToStrictlyConvexSubset M := by
  obtain ⟨W, _, _, _, φ', hφ', -⟩ := hM'
  exact isIsometricToStrictlyConvexSubset_of_injective_isGeodesicPreserving hφ' hf_inj hf_geo

/-- Universe-polymorphic injective pullback flatness for reversible bicombings: if `M : Type u`
carries `ℬ : ReversibleBicombing M` and admits an injective map `f : M → M'` intertwining `ℬ` with
`ℬ' : ReversibleBicombing M'` (`M' : Type v`), where `(M', ℬ')` admits a `ℬ'`-linear isometric map
into a real normed space `W : Type w`, then `ℬ.IsIsometricToBanachLinearSubset` holds. -/
theorem ReversibleBicombing.isIsometricToBanachLinearSubset_of_injective_mapsTo
    {M : Type u} {M' : Type v} {W : Type w}
    [MetricSpace M] [MetricSpace M'] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ℬ : ReversibleBicombing M) (ℬ' : ReversibleBicombing M')
    {φ' : M' → W} (hφ' : Isometry φ')
    (hlin' : ∀ (a b : M') ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
      φ' (ℬ' a b t) = (1 - t) • φ' a + t • φ' b)
    {f : M → M'} (hf_inj : Function.Injective f) (hf_map : ℬ.MapsTo ℬ' f) :
    ℬ.IsIsometricToBanachLinearSubset := by
  rw [ℬ.isIsometricToBanachLinearSubset_iff_affine_separates]
  intro x y hxy
  obtain ⟨E', hE', hne⟩ :=
    ℬ'.exists_isAffine_ne_of_isometry_normed hφ' hlin' (hf_inj.ne hxy)
  exact ⟨E' ∘ f, hE'.comp_mapsTo hf_map, hne⟩

/-- Corollary: if `ℬ : ReversibleBicombing M` (`M : Type u`) admits an injective intertwining map
into `ℬ' : ReversibleBicombing M'` (`M' : Type v`) where `ℬ'.IsIsometricToBanachLinearSubset`
holds, then `ℬ.IsIsometricToBanachLinearSubset` holds. -/
theorem ReversibleBicombing.IsIsometricToBanachLinearSubset.of_injective_mapsTo
    {M : Type u} {M' : Type v} [MetricSpace M] [MetricSpace M']
    {ℬ : ReversibleBicombing M} {ℬ' : ReversibleBicombing M'}
    (hℬ' : ℬ'.IsIsometricToBanachLinearSubset)
    {f : M → M'} (hf_inj : Function.Injective f) (hf_map : ℬ.MapsTo ℬ' f) :
    ℬ.IsIsometricToBanachLinearSubset := by
  obtain ⟨B, _, _, _, φ', hφ', -, hlin'⟩ := hℬ'
  exact ℬ.isIsometricToBanachLinearSubset_of_injective_mapsTo ℬ' hφ' hlin' hf_inj hf_map

end Metric
