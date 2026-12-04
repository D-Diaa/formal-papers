/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.PolyLaplacian.Shifted
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity

/-!
# Shifted Polyharmonic Sobolev Forms, `L^p` Poly-Laplacian Closure Spaces, and Weak Solutions

Functional-analytic Sobolev and distributional weak-solution theory for the shifted polyharmonic
operator `(Δ_g + α)^k` on a smooth Riemannian manifold `(M, g)`:

1. Continuous shifted polyharmonic bilinear form `polyShiftedBilinForm` on `SobolevHp0 I Ω k`,
   higher-order Green identity, coercivity for `α > 0`, and Lax–Milgram weak solvability.
2. Higher-order `L^p` poly-Laplacian Sobolev norm `polyLaplacianSobolevNorm` and closure space
   `MemPolyLaplacianSobolev` (`0 < p`, with `L^p` integrability of approximating smooth functions
   and their half-order Laplacians), vector-space closure properties, and embedding of
   `SobolevHp0 I (⊤ : Opens M) k`.
3. Distributional weak solutions `IsWeakPolyShiftedSolution` tested against compactly supported
   smooth functions `C^∞_c(M)`, linearity on general manifolds, classical compatibility, uniqueness
   of smooth weak solutions, Green's representation formula, and `H^k_0` weak solvability for `L²`
   data.

All results are proved under standard Lean axioms (`0` `sorry`, `0` custom axioms).
-/

noncomputable section

open Bundle MeasureTheory Set TopologicalSpace
open _root_.Manifold TauCeti.Manifold
open TauCeti (riemannianVolume)
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace PaperLib.Manifold

/-! ### 1. Shifted Polyharmonic Bilinear Form and Lax–Milgram Weak Solvability -/

section PolyShiftedBilinForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Continuous shifted polyharmonic bilinear form associated to `(Δ_g + α)^k` on
`SobolevHp0 I Ω k`: `B_{k,α}(u, v) = ∑_{l=0}^k C(k, l) α^{k-l} E_l(u, v)`. -/
public def polyShiftedBilinForm (Ω : Opens M) (k : ℕ) (α : ℝ) :
    SobolevHp0 I Ω k →L[ℝ] SobolevHp0 I Ω k →L[ℝ] ℝ :=
  ∑ l : Fin (k + 1),
    ((k.choose l.1 : ℝ) * α ^ (k - l.1)) •
      SobolevHp0.orderEnergyForm (I := I) (Ω := Ω) (p := k) l.1 (Nat.le_of_lt_succ l.2)

/-- Definitional formula for `polyShiftedBilinForm`. -/
public theorem polyShiftedBilinForm_def (Ω : Opens M) (k : ℕ) (α : ℝ) (u v : SobolevHp0 I Ω k) :
    polyShiftedBilinForm I Ω k α u v =
      (∑ l : Fin (k + 1), ((k.choose l.1 : ℝ) * α ^ (k - l.1)) •
        SobolevHp0.orderEnergyForm (I := I) (Ω := Ω) (p := k) l.1 (Nat.le_of_lt_succ l.2)) u v := by
  rfl

/-- Evaluation formula for `polyShiftedBilinForm`. -/
@[simp]
public theorem polyShiftedBilinForm_apply (Ω : Opens M) (k : ℕ) (α : ℝ) (u v : SobolevHp0 I Ω k) :
    polyShiftedBilinForm I Ω k α u v =
      ∑ l : Fin (k + 1), (k.choose l.1 : ℝ) * α ^ (k - l.1) *
        SobolevHp0.orderEnergyForm l.1 (Nat.le_of_lt_succ l.2) u v := by
  rw [polyShiftedBilinForm_def, sum_apply, sum_apply]
  exact Finset.sum_congr rfl fun l _ ↦ by simp only [smul_apply, smul_eq_mul]

/-- Symmetry of `polyShiftedBilinForm`. -/
public theorem polyShiftedBilinForm_comm (Ω : Opens M) (k : ℕ) (α : ℝ) (u v : SobolevHp0 I Ω k) :
    polyShiftedBilinForm I Ω k α u v = polyShiftedBilinForm I Ω k α v u := by
  simp only [polyShiftedBilinForm_apply]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [SobolevHp0.orderEnergyForm_comm]

/-- Nonnegativity of `polyShiftedBilinForm I Ω k α w w` for `0 ≤ α`. -/
public theorem polyShiftedBilinForm_self_nonneg (Ω : Opens M) (k : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (w : SobolevHp0 I Ω k) : 0 ≤ polyShiftedBilinForm I Ω k α w w := by
  rw [polyShiftedBilinForm_apply]
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg hα _)) (SobolevHp0.orderEnergyForm_self_nonneg _ _ w)

/-- Coercivity of `polyShiftedBilinForm` on `SobolevHp0 I Ω k` when `1 ≤ α`. -/
public theorem coercivity_polyShiftedBilinForm_of_one_le (Ω : Opens M) (k : ℕ) {α : ℝ}
    (hα : 1 ≤ α) (w : SobolevHp0 I Ω k) : ‖w‖ ^ 2 ≤ polyShiftedBilinForm I Ω k α w w := by
  rw [SobolevHp0.norm_sq_eq_sum_orderEnergyForm, polyShiftedBilinForm_apply]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have hch : (1 : ℝ) ≤ (k.choose l.1 : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ l.2)
  have hcoeff : (1 : ℝ) ≤ (k.choose l.1 : ℝ) * α ^ (k - l.1) :=
    one_le_mul_of_one_le_of_one_le hch (one_le_pow₀ hα)
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hcoeff (SobolevHp0.orderEnergyForm_self_nonneg _ _ w)

/-- Coercivity of `polyShiftedBilinForm` on `SobolevHp0 I Ω k` when `0 < α < 1`. -/
public theorem coercivity_polyShiftedBilinForm_of_lt_one (Ω : Opens M) (k : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (w : SobolevHp0 I Ω k) :
    ‖w‖ ^ 2 ≤ α⁻¹ ^ k * polyShiftedBilinForm I Ω k α w w := by
  have hbound : α ^ k * ‖w‖ ^ 2 ≤ polyShiftedBilinForm I Ω k α w w := by
    rw [SobolevHp0.norm_sq_eq_sum_orderEnergyForm, polyShiftedBilinForm_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hch : (1 : ℝ) ≤ (k.choose l.1 : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ l.2)
    have hpow : α ^ k ≤ α ^ (k - l.1) := pow_le_pow_of_le_one hα0.le hα1.le (Nat.sub_le k l.1)
    have hcoeff : α ^ k ≤ (k.choose l.1 : ℝ) * α ^ (k - l.1) :=
      hpow.trans (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hch (pow_nonneg hα0.le _))
    exact mul_le_mul_of_nonneg_right hcoeff (SobolevHp0.orderEnergyForm_self_nonneg _ _ w)
  have hmul := mul_le_mul_of_nonneg_left hbound (pow_nonneg (inv_nonneg.mpr hα0.le) k)
  rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hα0.ne', one_pow, one_mul] at hmul

/-- Unified coercivity bound for `polyShiftedBilinForm` on `SobolevHp0 I Ω k` for all `α > 0`. -/
public theorem coercivity_polyShiftedBilinForm (Ω : Opens M) (k : ℕ) {α : ℝ} (hα : 0 < α)
    (w : SobolevHp0 I Ω k) : min 1 (α ^ k) * ‖w‖ ^ 2 ≤ polyShiftedBilinForm I Ω k α w w := by
  rcases le_or_gt 1 α with h1 | h1
  · rw [min_eq_left (one_le_pow₀ h1), one_mul]
    exact coercivity_polyShiftedBilinForm_of_one_le I Ω k h1 w
  · rw [min_eq_right (pow_le_one₀ hα.le h1.le)]
    have hmul := mul_le_mul_of_nonneg_left
      (coercivity_polyShiftedBilinForm_of_lt_one I Ω k hα h1 w) (pow_nonneg hα.le k)
    rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hα.ne', one_pow, one_mul] at hmul

/-- Coercivity predicate `IsCoercive (polyShiftedBilinForm I Ω k α)` for `0 < α`. -/
public theorem isCoercive_polyShiftedBilinForm (Ω : Opens M) (k : ℕ) {α : ℝ} (hα : 0 < α) :
    IsCoercive (polyShiftedBilinForm I Ω k α) :=
  ⟨min 1 (α ^ k), lt_min zero_lt_one (pow_pos hα k), fun w ↦ by
    simpa only [sq, mul_assoc] using coercivity_polyShiftedBilinForm I Ω k hα w⟩

/-- Lax–Milgram continuous linear equivalence
`SobolevHp0 I Ω k ≃L[ℝ] StrongDual ℝ (SobolevHp0 I Ω k)` induced by `polyShiftedBilinForm I Ω k α`
for `0 < α`. -/
public def polyShiftedWeakEquiv (Ω : Opens M) (k : ℕ) {α : ℝ} (hα : 0 < α) :
    SobolevHp0 I Ω k ≃L[ℝ] StrongDual ℝ (SobolevHp0 I Ω k) :=
  (isCoercive_polyShiftedBilinForm I Ω k hα).continuousLinearEquivOfBilin.trans
    (InnerProductSpace.toDual ℝ (SobolevHp0 I Ω k)).toContinuousLinearEquiv

/-- Definitional formula for `polyShiftedWeakEquiv`. -/
public theorem polyShiftedWeakEquiv_def (Ω : Opens M) (k : ℕ) {α : ℝ} (hα : 0 < α)
    (u : SobolevHp0 I Ω k) :
    polyShiftedWeakEquiv I Ω k hα u =
      ((isCoercive_polyShiftedBilinForm I Ω k hα).continuousLinearEquivOfBilin.trans
        (InnerProductSpace.toDual ℝ (SobolevHp0 I Ω k)).toContinuousLinearEquiv) u := by
  rfl

/-- Evaluation of `polyShiftedWeakEquiv` recovers `polyShiftedBilinForm`. -/
@[simp]
public theorem polyShiftedWeakEquiv_apply (Ω : Opens M) (k : ℕ) {α : ℝ} (hα : 0 < α)
    (u v : SobolevHp0 I Ω k) :
    polyShiftedWeakEquiv I Ω k hα u v = polyShiftedBilinForm I Ω k α u v := by
  rw [polyShiftedWeakEquiv_def, ContinuousLinearEquiv.trans_apply]
  exact (isCoercive_polyShiftedBilinForm I Ω k hα).continuousLinearEquivOfBilin_apply u v

/-- **Lax–Milgram weak solvability**: for `0 < α` and `f ∈ L²(M)`, there exists a unique
`u ∈ SobolevHp0 I Ω k` satisfying `B_{k,α}(u, v) = ⟪f, toLp v⟫_ℝ` for all `v ∈ SobolevHp0 I Ω k`. -/
public theorem existsUnique_polyShiftedBilinForm_eq_inner_toLp (Ω : Opens M) (k : ℕ) {α : ℝ}
    (hα : 0 < α) (f : Lp ℝ 2 (riemannianVolume I M)) :
    ∃! u : SobolevHp0 I Ω k, ∀ v : SobolevHp0 I Ω k,
      polyShiftedBilinForm I Ω k α u v = ⟪f, SobolevHp0.toLp v⟫_ℝ := by
  let ℓ : StrongDual ℝ (SobolevHp0 I Ω k) :=
    (InnerProductSpace.toDual ℝ (Lp ℝ 2 (riemannianVolume I M)) f).comp SobolevHp0.toLp
  have hℓ (v : SobolevHp0 I Ω k) : ℓ v = ⟪f, SobolevHp0.toLp v⟫_ℝ := by simp [ℓ]
  refine ⟨(polyShiftedWeakEquiv I Ω k hα).symm ℓ, fun v ↦ ?_, fun u' hu' ↦ ?_⟩
  · rw [← polyShiftedWeakEquiv_apply I Ω k hα, ContinuousLinearEquiv.apply_symm_apply, hℓ]
  · apply (polyShiftedWeakEquiv I Ω k hα).injective; ext v
    rw [polyShiftedWeakEquiv_apply, ContinuousLinearEquiv.apply_symm_apply, hℓ, hu' v]

end PolyShiftedBilinForm

section PolyShiftedBilinFormGreen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Higher-order Green identity for `polyShiftedBilinForm` on smooth compactly supported
functions: `B_{k,α}(u, v) = ∫ u · (Δ_g + α)^k v dV`. -/
public theorem polyShiftedBilinForm_ofSmoothCompact (Ω : Opens M) (k : ℕ) (α : ℝ)
    (u v : SmoothCompactSupport I Ω) :
    polyShiftedBilinForm I Ω k α (SobolevHp0.ofSmoothCompact u) (SobolevHp0.ofSmoothCompact v) =
      ∫ x, (u : M → ℝ) x * polyShiftedLaplaceBeltrami I k α (v : M → ℝ) x
        ∂riemannianVolume I M := by
  rw [polyShiftedBilinForm_apply]
  have hint (l : ℕ) : Integrable (fun x ↦ (k.choose l : ℝ) * α ^ (k - l) *
      ((u : M → ℝ) x * iteratedNegLaplaceBeltrami I l (v : M → ℝ) x)) (riemannianVolume I M) :=
    (continuous_const.mul (u.continuous.mul
      (contMDiff_iteratedNegLaplaceBeltrami v.contMDiff l).continuous)
      ).integrable_of_hasCompactSupport u.hasCompactSupport.mul_right.mul_left
  have hsum : ∑ l : Fin (k + 1), (k.choose l.1 : ℝ) * α ^ (k - l.1) *
        SobolevHp0.orderEnergyForm l.1 (Nat.le_of_lt_succ l.2)
          (SobolevHp0.ofSmoothCompact u) (SobolevHp0.ofSmoothCompact v) =
      ∑ l ∈ Finset.range (k + 1), ∫ x, (k.choose l : ℝ) * α ^ (k - l) *
        ((u : M → ℝ) x * iteratedNegLaplaceBeltrami I l (v : M → ℝ) x) ∂riemannianVolume I M := by
    simp only [SobolevHp0.orderEnergyForm_ofSmoothCompact,
      orderEnergyBilinForm_eq_integral_mul_iteratedNegLaplace]
    rw [Fin.sum_univ_eq_sum_range (fun l ↦ (k.choose l : ℝ) * α ^ (k - l) *
      ∫ x, (u : M → ℝ) x * iteratedNegLaplaceBeltrami I l (v : M → ℝ) x ∂riemannianVolume I M)]
    exact Finset.sum_congr rfl fun l _ ↦ (integral_const_mul _ _).symm
  rw [hsum, ← integral_finsetSum _ fun l _ ↦ hint l]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [polyShiftedLaplaceBeltrami_eq_sum I k α v.contMDiff x, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

end PolyShiftedBilinFormGreen

/-! ### 2. Higher-Order `L^p` Poly-Laplacian Sobolev Norm and Closure Space -/

section PolyLaplacianSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Higher-order `L^p` poly-Laplacian Sobolev norm
`(∑_{m=0}^l ∫ |Δ_g^{m/2} f|^p dV)^{1/p}`. -/
public def polyLaplacianSobolevNorm (l : ℕ) (p : ℝ) (f : M → ℝ) : ℝ :=
  (halfIteratedLaplacianLpPow I l p f) ^ p⁻¹

/-- Definitional formula for `polyLaplacianSobolevNorm`. -/
public theorem polyLaplacianSobolevNorm_def (l : ℕ) (p : ℝ) (f : M → ℝ) :
    polyLaplacianSobolevNorm I l p f = (halfIteratedLaplacianLpPow I l p f) ^ p⁻¹ := by
  rfl

/-- Nonnegativity of `polyLaplacianSobolevNorm`. -/
public theorem polyLaplacianSobolevNorm_nonneg (l : ℕ) (p : ℝ) (f : M → ℝ) :
    0 ≤ polyLaplacianSobolevNorm I l p f :=
  Real.rpow_nonneg (halfIteratedLaplacianLpPow_nonneg I l p f) p⁻¹

/-- Raising `polyLaplacianSobolevNorm` to the `p`-th power recovers `halfIteratedLaplacianLpPow`
for `0 < p`. -/
public theorem polyLaplacianSobolevNorm_rpow_eq (l : ℕ) {p : ℝ} (hp : 0 < p) (f : M → ℝ) :
    polyLaplacianSobolevNorm I l p f ^ p = halfIteratedLaplacianLpPow I l p f := by
  rw [polyLaplacianSobolevNorm_def, ← Real.rpow_mul (halfIteratedLaplacianLpPow_nonneg I l p f),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- At `p = 2`, the squared `polyLaplacianSobolevNorm` of a smooth compactly supported function
equals its squared `H^k_0` Sobolev norm. -/
public theorem polyLaplacianSobolevNorm_two_sq_eq_sobolevHp0 (k : ℕ)
    (u : SmoothCompactSupport I (⊤ : Opens M)) :
    polyLaplacianSobolevNorm I k 2 (u : M → ℝ) ^ 2 =
      ‖SobolevHp0.ofSmoothCompact (I := I) (Ω := (⊤ : Opens M)) (p := k) u‖ ^ 2 := by
  rw [← Real.rpow_two, polyLaplacianSobolevNorm_rpow_eq I k (by norm_num),
    halfIteratedLaplacianLpPow_two_eq_sobolevHp0_norm_sq]

end PolyLaplacianSobolev

section HalfIteratedNormHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Compact support is preserved by `halfIteratedLaplacianNorm I m`. -/
public theorem hasCompactSupport_halfIteratedLaplacianNorm (m : ℕ) {f : M → ℝ}
    (hf : HasCompactSupport f) :
    HasCompactSupport (halfIteratedLaplacianNorm I m f) := by
  have hcomp : HasCompactSupport (iteratedNegLaplaceBeltrami I (m / 2) f) :=
    hasCompactSupport_iteratedNegLaplaceBeltrami hf (m / 2)
  by_cases hm : m % 2 = 0
  · have heq : halfIteratedLaplacianNorm I m f =
        fun x ↦ |iteratedNegLaplaceBeltrami I (m / 2) f x| := by
      funext x; simp [halfIteratedLaplacianNorm_def, hm]
    rw [heq]
    exact hcomp.comp_left abs_zero
  · have heq : halfIteratedLaplacianNorm I m f =
        fun x ↦ ‖mgradient I (iteratedNegLaplaceBeltrami I (m / 2) f) x‖ := by
      funext x; simp [halfIteratedLaplacianNorm_def, hm]
    rw [heq]
    have hsupp :
        Function.support (fun x ↦ ‖mgradient I (iteratedNegLaplaceBeltrami I (m / 2) f) x‖) =
          Function.support (mgradient I (iteratedNegLaplaceBeltrami I (m / 2) f)) := by
      ext x; simp only [Function.mem_support, norm_ne_zero_iff]; rfl
    change IsCompact (tsupport _)
    rw [tsupport, hsupp]
    exact (hcomp.mgradient I).isCompact

private theorem halfIteratedLaplacianNorm_zero_fun (m : ℕ) (x : M) :
    halfIteratedLaplacianNorm I m (0 : M → ℝ) x = 0 := by
  rw [halfIteratedLaplacianNorm_def]
  split_ifs
  · simp [iteratedNegLaplaceBeltrami_zero]
  · have h0 : iteratedNegLaplaceBeltrami I (m / 2) (0 : M → ℝ) = (0 : ℝ) • (0 : M → ℝ) := by
      funext y; simp [iteratedNegLaplaceBeltrami_zero]
    rw [h0, mgradient_smul, Pi.smul_apply, zero_smul, norm_zero]

private theorem halfIteratedLaplacianNorm_smul (m : ℕ) (c : ℝ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    halfIteratedLaplacianNorm I m (c • f) x = |c| * halfIteratedLaplacianNorm I m f x := by
  rw [halfIteratedLaplacianNorm_def, halfIteratedLaplacianNorm_def]
  split_ifs
  · rw [iteratedNegLaplaceBeltrami_smul c hf, abs_mul]
  · have hfun : iteratedNegLaplaceBeltrami I (m / 2) (c • f) =
        c • iteratedNegLaplaceBeltrami I (m / 2) f := by
      funext y; exact iteratedNegLaplaceBeltrami_smul c hf (m / 2) y
    rw [hfun, mgradient_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs]

private theorem halfIteratedLaplacianNorm_add_le (m : ℕ) {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g) (x : M) :
    halfIteratedLaplacianNorm I m (f + g) x ≤
      halfIteratedLaplacianNorm I m f x + halfIteratedLaplacianNorm I m g x := by
  rw [halfIteratedLaplacianNorm_def, halfIteratedLaplacianNorm_def, halfIteratedLaplacianNorm_def]
  split_ifs
  · rw [iteratedNegLaplaceBeltrami_add hf hg]
    exact abs_add_le _ _
  · have hfun : iteratedNegLaplaceBeltrami I (m / 2) (f + g) =
        iteratedNegLaplaceBeltrami I (m / 2) f + iteratedNegLaplaceBeltrami I (m / 2) g := by
      funext y; exact iteratedNegLaplaceBeltrami_add hf hg (m / 2) y
    have hf_d : MDifferentiable I 𝓘(ℝ) (iteratedNegLaplaceBeltrami I (m / 2) f) :=
      (contMDiff_iteratedNegLaplaceBeltrami hf (m / 2)).mdifferentiable (by simp)
    have hg_d : MDifferentiable I 𝓘(ℝ) (iteratedNegLaplaceBeltrami I (m / 2) g) :=
      (contMDiff_iteratedNegLaplaceBeltrami hg (m / 2)).mdifferentiable (by simp)
    rw [hfun, mgradient_add hf_d hg_d, Pi.add_apply]
    exact norm_add_le _ _

end HalfIteratedNormHelpers

section PolyLaplacianSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Membership predicate for the `L^p` poly-Laplacian Sobolev closure space `W^{l,p}(M)`:
for `0 < p`, functions in `L^p(M)` approximated in `L^p` by a smooth sequence `seq` whose
half-iterated Laplacian norms up to order `l` and differences `seq j - u` are `p`-th power
integrable, and which is Cauchy for `halfIteratedLaplacianLpPow I l p`. -/
public def MemPolyLaplacianSobolev (l : ℕ) (p : ℝ) (u : M → ℝ) : Prop :=
  0 < p ∧
    AEStronglyMeasurable u (riemannianVolume I M) ∧
    Integrable (fun x ↦ |u x| ^ p) (riemannianVolume I M) ∧
    ∃ seq : ℕ → M → ℝ,
      (∀ j, ContMDiff I 𝓘(ℝ) ∞ (seq j)) ∧
      (∀ j, ∀ m ≤ l,
        Integrable (fun x ↦ halfIteratedLaplacianNorm I m (seq j) x ^ p)
          (riemannianVolume I M)) ∧
      (∀ j, Integrable (fun x ↦ |seq j x - u x| ^ p) (riemannianVolume I M)) ∧
      (∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, halfIteratedLaplacianLpPow I l p (seq i - seq j) < ε) ∧
      Filter.Tendsto (fun j ↦ ∫ x, |seq j x - u x| ^ p ∂riemannianVolume I M)
        Filter.atTop (nhds 0)

/-- Definitional formula for `MemPolyLaplacianSobolev`. -/
public theorem memPolyLaplacianSobolev_def (l : ℕ) (p : ℝ) (u : M → ℝ) :
    MemPolyLaplacianSobolev I l p u =
      (0 < p ∧
        AEStronglyMeasurable u (riemannianVolume I M) ∧
        Integrable (fun x ↦ |u x| ^ p) (riemannianVolume I M) ∧
        ∃ seq : ℕ → M → ℝ,
          (∀ j, ContMDiff I 𝓘(ℝ) ∞ (seq j)) ∧
          (∀ j, ∀ m ≤ l,
            Integrable (fun x ↦ halfIteratedLaplacianNorm I m (seq j) x ^ p)
              (riemannianVolume I M)) ∧
          (∀ j, Integrable (fun x ↦ |seq j x - u x| ^ p) (riemannianVolume I M)) ∧
          (∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, halfIteratedLaplacianLpPow I l p (seq i - seq j) < ε) ∧
          Filter.Tendsto (fun j ↦ ∫ x, |seq j x - u x| ^ p ∂riemannianVolume I M)
            Filter.atTop (nhds 0)) := by
  rfl

/-- Characterization of `MemPolyLaplacianSobolev`. -/
public theorem memPolyLaplacianSobolev_iff (l : ℕ) (p : ℝ) (u : M → ℝ) :
    MemPolyLaplacianSobolev I l p u ↔
      0 < p ∧
        AEStronglyMeasurable u (riemannianVolume I M) ∧
        Integrable (fun x ↦ |u x| ^ p) (riemannianVolume I M) ∧
        ∃ seq : ℕ → M → ℝ,
          (∀ j, ContMDiff I 𝓘(ℝ) ∞ (seq j)) ∧
          (∀ j, ∀ m ≤ l,
            Integrable (fun x ↦ halfIteratedLaplacianNorm I m (seq j) x ^ p)
              (riemannianVolume I M)) ∧
          (∀ j, Integrable (fun x ↦ |seq j x - u x| ^ p) (riemannianVolume I M)) ∧
          (∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, halfIteratedLaplacianLpPow I l p (seq i - seq j) < ε) ∧
          Filter.Tendsto (fun j ↦ ∫ x, |seq j x - u x| ^ p ∂riemannianVolume I M)
            Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Membership in `MemPolyLaplacianSobolev I l p` implies `0 < p`. -/
public theorem memPolyLaplacianSobolev_pos {l : ℕ} {p : ℝ} {u : M → ℝ}
    (hu : MemPolyLaplacianSobolev I l p u) : 0 < p :=
  hu.1

private theorem rpow_add_le_two_rpow_mul {p a b : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  have hmax : a + b ≤ 2 * max a b := by
    rcases le_total a b with hab | hab <;> simp [hab] <;> linarith
  have hp1 : (a + b) ^ p ≤ (2 * max a b) ^ p :=
    Real.rpow_le_rpow (add_nonneg ha hb) hmax hp
  rw [Real.mul_rpow (by positivity) (le_max_of_le_left ha)] at hp1
  refine hp1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total a b with hab | hab
  · simp [hab, Real.rpow_nonneg ha p]
  · simp [hab, Real.rpow_nonneg hb p]

private theorem halfIteratedLaplacianLpPow_zero_fun (l : ℕ) {p : ℝ} (hp : 0 < p) :
    halfIteratedLaplacianLpPow I l p (0 : M → ℝ) = 0 := by
  rw [halfIteratedLaplacianLpPow_def]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hfun : (fun x ↦ halfIteratedLaplacianNorm I m (0 : M → ℝ) x ^ p) = fun _ ↦ 0 := by
    funext x
    rw [halfIteratedLaplacianNorm_zero_fun, Real.zero_rpow hp.ne']
  rw [hfun, integral_zero]

private theorem halfIteratedLaplacianLpPow_smul (l : ℕ) (p c : ℝ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    halfIteratedLaplacianLpPow I l p (c • f) = |c| ^ p * halfIteratedLaplacianLpPow I l p f := by
  rw [halfIteratedLaplacianLpPow_def, halfIteratedLaplacianLpPow_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hfun : (fun x ↦ halfIteratedLaplacianNorm I m (c • f) x ^ p) =
      fun x ↦ |c| ^ p * halfIteratedLaplacianNorm I m f x ^ p := by
    funext x
    rw [halfIteratedLaplacianNorm_smul I m c hf x,
      Real.mul_rpow (abs_nonneg c) (halfIteratedLaplacianNorm_nonneg I m f x)]
  rw [hfun, integral_const_mul]

private theorem integrable_halfIteratedLaplacianNorm_add_rpow (m : ℕ) {p : ℝ} (hp : 0 < p)
    {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (hif : Integrable (fun x ↦ halfIteratedLaplacianNorm I m f x ^ p) (riemannianVolume I M))
    (hig : Integrable (fun x ↦ halfIteratedLaplacianNorm I m g x ^ p) (riemannianVolume I M)) :
    Integrable (fun x ↦ halfIteratedLaplacianNorm I m (f + g) x ^ p) (riemannianVolume I M) := by
  refine ((hif.add hig).const_mul ((2 : ℝ) ^ p)).mono'
    ((continuous_halfIteratedLaplacianNorm I m (hf.add hg)).rpow_const
      (fun _ ↦ Or.inr hp.le)).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hnonneg : 0 ≤ halfIteratedLaplacianNorm I m (f + g) x ^ p :=
    Real.rpow_nonneg (halfIteratedLaplacianNorm_nonneg I m (f + g) x) p
  rw [Real.norm_of_nonneg hnonneg]
  have h1 : halfIteratedLaplacianNorm I m (f + g) x ^ p ≤
      (halfIteratedLaplacianNorm I m f x + halfIteratedLaplacianNorm I m g x) ^ p :=
    Real.rpow_le_rpow (halfIteratedLaplacianNorm_nonneg I m (f + g) x)
      (halfIteratedLaplacianNorm_add_le I m hf hg x) hp.le
  exact h1.trans (rpow_add_le_two_rpow_mul hp.le
    (halfIteratedLaplacianNorm_nonneg I m f x) (halfIteratedLaplacianNorm_nonneg I m g x))

private theorem halfIteratedLaplacianLpPow_add_le (l : ℕ) {p : ℝ} (hp : 0 < p) {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (hif : ∀ m ≤ l,
      Integrable (fun x ↦ halfIteratedLaplacianNorm I m f x ^ p) (riemannianVolume I M))
    (hig : ∀ m ≤ l,
      Integrable (fun x ↦ halfIteratedLaplacianNorm I m g x ^ p) (riemannianVolume I M)) :
    halfIteratedLaplacianLpPow I l p (f + g) ≤
      (2 : ℝ) ^ p *
        (halfIteratedLaplacianLpPow I l p f + halfIteratedLaplacianLpPow I l p g) := by
  rw [halfIteratedLaplacianLpPow_def, halfIteratedLaplacianLpPow_def,
    halfIteratedLaplacianLpPow_def, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  have hm_le : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [← integral_add (hif m hm_le) (hig m hm_le), ← integral_const_mul]
  refine integral_mono
    (integrable_halfIteratedLaplacianNorm_add_rpow I m hp hf hg (hif m hm_le) (hig m hm_le))
    (((hif m hm_le).add (hig m hm_le)).const_mul ((2 : ℝ) ^ p)) fun x ↦ ?_
  have h1 : halfIteratedLaplacianNorm I m (f + g) x ^ p ≤
      (halfIteratedLaplacianNorm I m f x + halfIteratedLaplacianNorm I m g x) ^ p :=
    Real.rpow_le_rpow (halfIteratedLaplacianNorm_nonneg I m (f + g) x)
      (halfIteratedLaplacianNorm_add_le I m hf hg x) hp.le
  exact h1.trans (rpow_add_le_two_rpow_mul hp.le
    (halfIteratedLaplacianNorm_nonneg I m f x) (halfIteratedLaplacianNorm_nonneg I m g x))

/-- Every smooth compactly supported function belongs to `MemPolyLaplacianSobolev I l p` for
`0 < p` on any smooth Riemannian manifold. -/
public theorem memPolyLaplacianSobolev_of_smoothCompactSupport (l : ℕ) {p : ℝ} (hp : 0 < p)
    (u : SmoothCompactSupport I (⊤ : Opens M)) :
    MemPolyLaplacianSobolev I l p (u : M → ℝ) := by
  have hint_u : Integrable (fun x ↦ |(u : M → ℝ) x| ^ p) (riemannianVolume I M) :=
    ((u.continuous.abs.rpow_const (fun _ ↦ Or.inr hp.le)).integrable_of_hasCompactSupport
      ((u.hasCompactSupport.comp_left abs_zero).comp_left (g := (· ^ p)) (Real.zero_rpow hp.ne')))
  have hint_norm (m : ℕ) :
      Integrable (fun x ↦ halfIteratedLaplacianNorm I m (u : M → ℝ) x ^ p)
        (riemannianVolume I M) :=
    (((continuous_halfIteratedLaplacianNorm I m u.contMDiff).rpow_const
      (fun _ ↦ Or.inr hp.le)).integrable_of_hasCompactSupport
      ((hasCompactSupport_halfIteratedLaplacianNorm I m u.hasCompactSupport).comp_left
        (g := (· ^ p)) (Real.zero_rpow hp.ne')))
  refine ⟨hp, u.continuous.aestronglyMeasurable, hint_u, fun _ ↦ (u : M → ℝ),
    fun _ ↦ u.contMDiff, fun _ m _ ↦ hint_norm m, fun _ ↦ ?_,
    fun ε hε ↦ ⟨0, fun _ _ _ _ ↦ ?_⟩, ?_⟩
  · have h0 : (fun x ↦ |(u : M → ℝ) x - (u : M → ℝ) x| ^ p) = 0 := by
      funext x; simp [Real.zero_rpow hp.ne']
    rw [h0]; exact integrable_zero _ _ _
  · rwa [sub_self, halfIteratedLaplacianLpPow_zero_fun I l hp]
  · have h0 : (fun _ : ℕ ↦ ∫ x, |(u : M → ℝ) x - (u : M → ℝ) x| ^ p ∂riemannianVolume I M) =
        fun _ ↦ 0 := by
      funext _; simp [Real.zero_rpow hp.ne']
    rw [h0]; exact tendsto_const_nhds

/-- On a compact smooth Riemannian manifold, every smooth function belongs to
`MemPolyLaplacianSobolev I l p` for `0 < p`. -/
public theorem memPolyLaplacianSobolev_of_contMDiff [CompactSpace M] (l : ℕ) {p : ℝ} (hp : 0 < p)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    MemPolyLaplacianSobolev I l p f := by
  let u : SmoothCompactSupport I (⊤ : Opens M) :=
    ⟨⟨f, hf⟩, mem_smoothCompactSupport_iff.mpr ⟨HasCompactSupport.of_compactSpace f, subset_univ _⟩⟩
  exact memPolyLaplacianSobolev_of_smoothCompactSupport I l hp u

/-- The zero function belongs to `MemPolyLaplacianSobolev I l p` for `0 < p`. -/
public theorem memPolyLaplacianSobolev_zero (l : ℕ) {p : ℝ} (hp : 0 < p) :
    MemPolyLaplacianSobolev I l p (0 : M → ℝ) := by
  refine ⟨hp, aestronglyMeasurable_zero, ?_, fun _ ↦ 0, fun _ ↦ contMDiff_const,
    fun _ m _ ↦ ?_, fun _ ↦ ?_, fun ε hε ↦ ⟨0, fun _ _ _ _ ↦ ?_⟩, ?_⟩
  · have h0 : (fun x : M ↦ |(0 : M → ℝ) x| ^ p) = 0 := by
      funext x; simp [Real.zero_rpow hp.ne']
    rw [h0]; exact integrable_zero _ _ _
  · have h0 : (fun x : M ↦ halfIteratedLaplacianNorm I m (0 : M → ℝ) x ^ p) = 0 := by
      funext x; simp [halfIteratedLaplacianNorm_zero_fun, Real.zero_rpow hp.ne']
    rw [h0]; exact integrable_zero _ _ _
  · have h0 : (fun x : M ↦ |(0 : M → ℝ) x - (0 : M → ℝ) x| ^ p) = 0 := by
      funext x; simp [Real.zero_rpow hp.ne']
    rw [h0]; exact integrable_zero _ _ _
  · rwa [sub_self, halfIteratedLaplacianLpPow_zero_fun I l hp]
  · have h0 : (fun _ : ℕ ↦ ∫ x, |(0 : M → ℝ) x - (0 : M → ℝ) x| ^ p ∂riemannianVolume I M) =
        fun _ ↦ 0 := by funext _; simp [Real.zero_rpow hp.ne']
    rw [h0]; exact tendsto_const_nhds

/-- Negation invariance of `MemPolyLaplacianSobolev`. -/
public theorem memPolyLaplacianSobolev_neg (l : ℕ) (p : ℝ) {u : M → ℝ}
    (hu : MemPolyLaplacianSobolev I l p u) : MemPolyLaplacianSobolev I l p (-u) := by
  rcases hu with ⟨hp, hmeas, hint, seq, hseq, hint_seq, hint_diff, hcauchy, htend⟩
  refine ⟨hp, hmeas.neg, by simpa only [Pi.neg_apply, abs_neg] using hint,
    fun j ↦ -seq j, fun j ↦ (hseq j).neg, fun j m hm ↦ ?_, fun j ↦ ?_, fun ε hε ↦ ?_, ?_⟩
  · have heq : (fun x ↦ halfIteratedLaplacianNorm I m (-seq j) x ^ p) =
        fun x ↦ halfIteratedLaplacianNorm I m (seq j) x ^ p := by
      funext x
      rw [show (-seq j : M → ℝ) = (-1 : ℝ) • seq j by funext y; simp,
        halfIteratedLaplacianNorm_smul I m (-1 : ℝ) (hseq j) x, abs_neg, abs_one, one_mul]
    rw [heq]
    exact hint_seq j m hm
  · have heq : (fun x ↦ |(-seq j) x - (-u) x| ^ p) = fun x ↦ |seq j x - u x| ^ p := by
      funext x
      simp only [Pi.neg_apply]
      rw [show -seq j x - -u x = -(seq j x - u x) by ring, abs_neg]
    rw [heq]
    exact hint_diff j
  · obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have hsub : -seq i - -seq j = (-1 : ℝ) • (seq i - seq j) := by
      funext x; simp [sub_eq_add_neg]; ring
    have hdiff : ContMDiff I 𝓘(ℝ) ∞ (seq i - seq j) := (hseq i).sub (hseq j)
    rw [hsub, halfIteratedLaplacianLpPow_smul I l p (-1 : ℝ) hdiff,
      abs_neg, abs_one, Real.one_rpow, one_mul]
    exact hN i hi j hj
  · refine htend.congr fun j ↦ integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.neg_apply]
    rw [show -seq j x - -u x = -(seq j x - u x) by ring, abs_neg]

/-- Scalar multiplication invariance of `MemPolyLaplacianSobolev`. -/
public theorem memPolyLaplacianSobolev_smul (l : ℕ) (p c : ℝ) {u : M → ℝ}
    (hu : MemPolyLaplacianSobolev I l p u) : MemPolyLaplacianSobolev I l p (c • u) := by
  have hp : 0 < p := hu.1
  by_cases hc : c = 0
  · subst hc; simpa only [zero_smul] using memPolyLaplacianSobolev_zero I l hp
  · rcases hu with ⟨_, hmeas, hint, seq, hseq, hint_seq, hint_diff, hcauchy, htend⟩
    have hcpos : 0 < |c| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hc) p
    refine ⟨hp, hmeas.const_smul c, ?_, fun j ↦ c • seq j, fun j ↦ (hseq j).const_smul c,
      fun j m hm ↦ ?_, fun j ↦ ?_, ?_, ?_⟩
    · have hfun : (fun x ↦ |(c • u) x| ^ p) = fun x ↦ |c| ^ p * |u x| ^ p := by
        funext x; simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
        exact Real.mul_rpow (abs_nonneg c) (abs_nonneg (u x))
      rw [hfun]; exact hint.const_mul (|c| ^ p)
    · have hfun : (fun x ↦ halfIteratedLaplacianNorm I m (c • seq j) x ^ p) =
          fun x ↦ |c| ^ p * halfIteratedLaplacianNorm I m (seq j) x ^ p := by
        funext x
        rw [halfIteratedLaplacianNorm_smul I m c (hseq j) x,
          Real.mul_rpow (abs_nonneg c) (halfIteratedLaplacianNorm_nonneg I m (seq j) x)]
      rw [hfun]; exact (hint_seq j m hm).const_mul (|c| ^ p)
    · have hfun : (fun x ↦ |(c • seq j) x - (c • u) x| ^ p) =
          fun x ↦ |c| ^ p * |seq j x - u x| ^ p := by
        funext x; simp only [Pi.smul_apply, smul_eq_mul]
        rw [← mul_sub, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
      rw [hfun]; exact (hint_diff j).const_mul (|c| ^ p)
    · intro ε hε
      obtain ⟨N, hN⟩ := hcauchy (ε / |c| ^ p) (div_pos hε hcpos)
      refine ⟨N, fun i hi j hj ↦ ?_⟩
      have hdiff : ContMDiff I 𝓘(ℝ) ∞ (seq i - seq j) := (hseq i).sub (hseq j)
      rw [← smul_sub, halfIteratedLaplacianLpPow_smul I l p c hdiff]
      exact (mul_lt_mul_of_pos_left (hN i hi j hj) hcpos).trans_eq (mul_div_cancel₀ ε hcpos.ne')
    · have heq : (fun j ↦ ∫ x, |(c • seq j) x - (c • u) x| ^ p ∂riemannianVolume I M) =
          fun j ↦ |c| ^ p * ∫ x, |seq j x - u x| ^ p ∂riemannianVolume I M := by
        funext j; rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [← mul_sub, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
      rw [heq]; simpa only [mul_zero] using htend.const_mul (|c| ^ p)

/-- Additivity of `MemPolyLaplacianSobolev`. -/
public theorem memPolyLaplacianSobolev_add (l : ℕ) (p : ℝ) {u₁ u₂ : M → ℝ}
    (hu₁ : MemPolyLaplacianSobolev I l p u₁) (hu₂ : MemPolyLaplacianSobolev I l p u₂) :
    MemPolyLaplacianSobolev I l p (u₁ + u₂) := by
  rcases hu₁ with ⟨hp, hm₁, hi₁, seq₁, hs₁, his₁, hid₁, hc₁, ht₁⟩
  rcases hu₂ with ⟨_, hm₂, hi₂, seq₂, hs₂, his₂, hid₂, hc₂, ht₂⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  refine ⟨hp, hm₁.add hm₂, ?_, fun j ↦ seq₁ j + seq₂ j, fun j ↦ (hs₁ j).add (hs₂ j),
    fun j m hm ↦ integrable_halfIteratedLaplacianNorm_add_rpow I m hp (hs₁ j) (hs₂ j)
      (his₁ j m hm) (his₂ j m hm),
    fun j ↦ ?_, fun ε hε ↦ ?_, ?_⟩
  · refine ((hi₁.add hi₂).const_mul ((2 : ℝ) ^ p)).mono'
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).comp_aestronglyMeasurable (hm₁.add hm₂))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hp.le).trans
      (rpow_add_le_two_rpow_mul hp.le (abs_nonneg _) (abs_nonneg _))
  · refine ((hid₁ j).add (hid₂ j) |>.const_mul ((2 : ℝ) ^ p)).mono'
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).comp_aestronglyMeasurable
        (((hs₁ j).continuous.add (hs₂ j).continuous).aestronglyMeasurable.sub (hm₁.add hm₂)))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    have htri : |(seq₁ j + seq₂ j) x - (u₁ + u₂) x| ≤ |seq₁ j x - u₁ x| + |seq₂ j x - u₂ x| := by
      simpa only [Pi.add_apply, add_sub_add_comm] using
        abs_add_le (seq₁ j x - u₁ x) (seq₂ j x - u₂ x)
    exact (Real.rpow_le_rpow (abs_nonneg _) htri hp.le).trans
      (rpow_add_le_two_rpow_mul hp.le (abs_nonneg _) (abs_nonneg _))
  · obtain ⟨N₁, hN₁⟩ := hc₁ (ε / (2 * (2 : ℝ) ^ p)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hc₂ (ε / (2 * (2 : ℝ) ^ p)) (by positivity)
    refine ⟨max N₁ N₂, fun i hi j hj ↦ ?_⟩
    have hsub : (seq₁ i + seq₂ i) - (seq₁ j + seq₂ j) = (seq₁ i - seq₁ j) + (seq₂ i - seq₂ j) := by
      funext x; simp; ring
    have h1 := halfIteratedLaplacianLpPow_add_le I l hp ((hs₁ i).sub (hs₁ j)) ((hs₂ i).sub (hs₂ j))
      (fun m hm ↦ ?_) (fun m hm ↦ ?_)
    · rw [hsub]
      refine h1.trans_lt ?_
      have hlt₁ := hN₁ i (le_trans (le_max_left N₁ N₂) hi) j (le_trans (le_max_left N₁ N₂) hj)
      have hlt₂ := hN₂ i (le_trans (le_max_right N₁ N₂) hi) j (le_trans (le_max_right N₁ N₂) hj)
      calc
        (2 : ℝ) ^ p * (halfIteratedLaplacianLpPow I l p (seq₁ i - seq₁ j) +
            halfIteratedLaplacianLpPow I l p (seq₂ i - seq₂ j))
          < (2 : ℝ) ^ p * (ε / (2 * (2 : ℝ) ^ p) + ε / (2 * (2 : ℝ) ^ p)) :=
            mul_lt_mul_of_pos_left (add_lt_add hlt₁ hlt₂) h2pos
        _ = ε := by field_simp; norm_num
    · change Integrable (fun x ↦ halfIteratedLaplacianNorm I m (seq₁ i + -seq₁ j) x ^ p)
        (riemannianVolume I M)
      refine integrable_halfIteratedLaplacianNorm_add_rpow I m hp (hs₁ i) (hs₁ j).neg
        (his₁ i m hm) ?_
      have heq : (fun x ↦ halfIteratedLaplacianNorm I m (-seq₁ j) x ^ p) =
          fun x ↦ halfIteratedLaplacianNorm I m (seq₁ j) x ^ p := by
        funext x
        rw [show (-seq₁ j : M → ℝ) = (-1 : ℝ) • seq₁ j by funext y; simp,
          halfIteratedLaplacianNorm_smul I m (-1 : ℝ) (hs₁ j) x, abs_neg, abs_one, one_mul]
      rw [heq]; exact his₁ j m hm
    · change Integrable (fun x ↦ halfIteratedLaplacianNorm I m (seq₂ i + -seq₂ j) x ^ p)
        (riemannianVolume I M)
      refine integrable_halfIteratedLaplacianNorm_add_rpow I m hp (hs₂ i) (hs₂ j).neg
        (his₂ i m hm) ?_
      have heq : (fun x ↦ halfIteratedLaplacianNorm I m (-seq₂ j) x ^ p) =
          fun x ↦ halfIteratedLaplacianNorm I m (seq₂ j) x ^ p := by
        funext x
        rw [show (-seq₂ j : M → ℝ) = (-1 : ℝ) • seq₂ j by funext y; simp,
          halfIteratedLaplacianNorm_smul I m (-1 : ℝ) (hs₂ j) x, abs_neg, abs_one, one_mul]
      rw [heq]; exact his₂ j m hm
  · have hbound : ∀ j,
        ∫ x, |(seq₁ j + seq₂ j) x - (u₁ + u₂) x| ^ p ∂riemannianVolume I M ≤
          (2 : ℝ) ^ p * (∫ x, |seq₁ j x - u₁ x| ^ p ∂riemannianVolume I M +
            ∫ x, |seq₂ j x - u₂ x| ^ p ∂riemannianVolume I M) := fun j ↦ by
      rw [← integral_add (hid₁ j) (hid₂ j), ← integral_const_mul]
      refine integral_mono ?_ (((hid₁ j).add (hid₂ j)).const_mul ((2 : ℝ) ^ p)) fun x ↦ ?_
      · refine ((hid₁ j).add (hid₂ j) |>.const_mul ((2 : ℝ) ^ p)).mono'
          ((continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).comp_aestronglyMeasurable
            (((hs₁ j).continuous.add (hs₂ j).continuous).aestronglyMeasurable.sub (hm₁.add hm₂)))
          (Filter.Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
        have htri : |(seq₁ j + seq₂ j) y - (u₁ + u₂) y| ≤
            |seq₁ j y - u₁ y| + |seq₂ j y - u₂ y| := by
          simpa only [Pi.add_apply, add_sub_add_comm] using
            abs_add_le (seq₁ j y - u₁ y) (seq₂ j y - u₂ y)
        exact (Real.rpow_le_rpow (abs_nonneg _) htri hp.le).trans
          (rpow_add_le_two_rpow_mul hp.le (abs_nonneg _) (abs_nonneg _))
      · have htri : |(seq₁ j + seq₂ j) x - (u₁ + u₂) x| ≤
            |seq₁ j x - u₁ x| + |seq₂ j x - u₂ x| := by
          simpa only [Pi.add_apply, add_sub_add_comm] using
            abs_add_le (seq₁ j x - u₁ x) (seq₂ j x - u₂ x)
        exact (Real.rpow_le_rpow (abs_nonneg _) htri hp.le).trans
          (rpow_add_le_two_rpow_mul hp.le (abs_nonneg _) (abs_nonneg _))
    have ht_upper : Filter.Tendsto
        (fun j ↦ (2 : ℝ) ^ p * (∫ x, |seq₁ j x - u₁ x| ^ p ∂riemannianVolume I M +
          ∫ x, |seq₂ j x - u₂ x| ^ p ∂riemannianVolume I M))
        Filter.atTop (nhds 0) := by
      simpa only [add_zero, mul_zero] using (ht₁.add ht₂).const_mul ((2 : ℝ) ^ p)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_upper
      (fun j ↦ integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) p) hbound

/-- Subtractivity of `MemPolyLaplacianSobolev`. -/
public theorem memPolyLaplacianSobolev_sub (l : ℕ) (p : ℝ) {u₁ u₂ : M → ℝ}
    (hu₁ : MemPolyLaplacianSobolev I l p u₁) (hu₂ : MemPolyLaplacianSobolev I l p u₂) :
    MemPolyLaplacianSobolev I l p (u₁ - u₂) := by
  simpa only [sub_eq_add_neg] using
    memPolyLaplacianSobolev_add I l p hu₁ (memPolyLaplacianSobolev_neg I l p hu₂)

/-- Every element of `SobolevHp0 I (⊤ : Opens M) k` belongs to `MemPolyLaplacianSobolev I k 2`. -/
public theorem SobolevHp0.memPolyLaplacianSobolev_toLp (k : ℕ) (w : SobolevHp0 I (⊤ : Opens M) k) :
    MemPolyLaplacianSobolev I k 2 (SobolevHp0.toLp w) := by
  have hint_sq : Integrable (fun x ↦ |(SobolevHp0.toLp w) x| ^ (2 : ℝ)) (riemannianVolume I M) :=
    (Lp.memLp (SobolevHp0.toLp w)).integrable_sq.congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [Real.rpow_two, sq_abs])
  have hex : ∀ j : ℕ, ∃ u : SmoothCompactSupport I (⊤ : Opens M),
      ‖SobolevHp0.ofSmoothCompact (I := I) (Ω := (⊤ : Opens M)) (p := k) u - w‖ <
        ((j : ℝ) + 1)⁻¹ := fun j ↦ by
    obtain ⟨u, hu⟩ := Metric.denseRange_iff.mp
      (SobolevHp0.denseRange_ofSmoothCompact (I := I) (Ω := (⊤ : Opens M)) (p := k))
      w ((j : ℝ) + 1)⁻¹ (by positivity)
    rw [dist_eq_norm, norm_sub_rev] at hu; exact ⟨u, hu⟩
  choose seq_s hseq_s using hex
  have htend_w : Filter.Tendsto
      (fun j ↦ SobolevHp0.ofSmoothCompact (I := I) (Ω := (⊤ : Opens M)) (p := k) (seq_s j))
      Filter.atTop (nhds w) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun j hj ↦ ?_⟩
    rw [dist_eq_norm]
    have hjpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    refine (hseq_s j).trans ?_
    rw [inv_lt_comm₀ hjpos hε]
    exact lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hj)
  refine ⟨by norm_num, Lp.aestronglyMeasurable (SobolevHp0.toLp w), hint_sq,
    fun j ↦ (seq_s j : M → ℝ), fun j ↦ (seq_s j).contMDiff, fun j m _ ↦ ?_, fun j ↦ ?_, ?_, ?_⟩
  · exact ((continuous_halfIteratedLaplacianNorm I m (seq_s j).contMDiff).rpow_const
      (fun _ ↦ Or.inr (by norm_num))).integrable_of_hasCompactSupport
      ((hasCompactSupport_halfIteratedLaplacianNorm I m (seq_s j).hasCompactSupport).comp_left
        (g := (· ^ (2 : ℝ))) (Real.zero_rpow (by norm_num)))
  · have hmem_seq : MemLp (seq_s j : M → ℝ) 2 (riemannianVolume I M) :=
      (seq_s j).continuous.memLp_of_hasCompactSupport (seq_s j).hasCompactSupport
    have hmem_diff : MemLp (fun x ↦ (seq_s j : M → ℝ) x - (SobolevHp0.toLp w) x) 2
        (riemannianVolume I M) :=
      hmem_seq.sub (Lp.memLp (SobolevHp0.toLp w))
    exact hmem_diff.integrable_sq.congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [Real.rpow_two, sq_abs])
  · intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp htend_w.cauchySeq (Real.sqrt ε)
      (Real.sqrt_pos.mpr hε)
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have hsub : ((seq_s i : M → ℝ) - (seq_s j : M → ℝ)) =
        ((seq_s i - seq_s j : SmoothCompactSupport I (⊤ : Opens M)) : M → ℝ) := rfl
    rw [hsub, halfIteratedLaplacianLpPow_two_eq_sobolevHp0_norm_sq, map_sub]
    have hdist : ‖SobolevHp0.ofSmoothCompact (p := k) (seq_s i) -
        SobolevHp0.ofSmoothCompact (p := k) (seq_s j)‖ < Real.sqrt ε := by
      simpa only [dist_eq_norm] using hN i hi j hj
    exact (pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero).trans_eq (Real.sq_sqrt hε.le)
  · have h1 : Filter.Tendsto
        (fun j ↦ SobolevHp0.toLp (SobolevHp0.ofSmoothCompact (p := k) (seq_s j)))
        Filter.atTop (nhds (SobolevHp0.toLp w)) :=
      (SobolevHp0.toLp.continuous.tendsto w).comp htend_w
    have hc : Filter.Tendsto (fun _ : ℕ ↦ SobolevHp0.toLp w)
        Filter.atTop (nhds (SobolevHp0.toLp w)) := tendsto_const_nhds
    have htend_lp : Filter.Tendsto
        (fun j ↦ ‖SobolevHp0.toLp (SobolevHp0.ofSmoothCompact (p := k) (seq_s j)) -
          SobolevHp0.toLp w‖ ^ 2) Filter.atTop (nhds 0) := by
      simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using (h1.sub hc).norm.pow 2
    refine htend_lp.congr fun j ↦ ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (SobolevHp0.toLp (SobolevHp0.ofSmoothCompact (p := k) (seq_s j)))
      (SobolevHp0.toLp w), SobolevHp0.toLp_ofSmoothCompact_ae_eq (p := k) (seq_s j)] with x h1 h2
    simp only [RCLike.inner_apply, conj_trivial, h1, Pi.sub_apply, h2, Real.rpow_two, sq_abs]
    rw [sq]

end PolyLaplacianSobolev

/-! ### 3. Distributional Weak Solutions to `(Δ_g + α)^k u = f` -/

section WeakPolyShiftedSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Distributional weak solution predicate for `(Δ_g + α)^k u = f`, tested against compactly
supported smooth functions `φ ∈ C^∞_c(M)`. -/
public def IsWeakPolyShiftedSolution (k : ℕ) (α : ℝ) (u f : M → ℝ) : Prop :=
  Integrable u (riemannianVolume I M) ∧ Integrable f (riemannianVolume I M) ∧
    ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      ∫ x, u x * polyShiftedLaplaceBeltrami I k α φ x ∂riemannianVolume I M =
        ∫ x, f x * φ x ∂riemannianVolume I M

/-- Definitional formula for `IsWeakPolyShiftedSolution`. -/
public theorem isWeakPolyShiftedSolution_def (k : ℕ) (α : ℝ) (u f : M → ℝ) :
    IsWeakPolyShiftedSolution I k α u f =
      (Integrable u (riemannianVolume I M) ∧ Integrable f (riemannianVolume I M) ∧
        ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
          ∫ x, u x * polyShiftedLaplaceBeltrami I k α φ x ∂riemannianVolume I M =
            ∫ x, f x * φ x ∂riemannianVolume I M) := by
  rfl

/-- Characterization of `IsWeakPolyShiftedSolution`. -/
public theorem isWeakPolyShiftedSolution_iff (k : ℕ) (α : ℝ) (u f : M → ℝ) :
    IsWeakPolyShiftedSolution I k α u f ↔
      Integrable u (riemannianVolume I M) ∧ Integrable f (riemannianVolume I M) ∧
        ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
          ∫ x, u x * polyShiftedLaplaceBeltrami I k α φ x ∂riemannianVolume I M =
            ∫ x, f x * φ x ∂riemannianVolume I M :=
  Iff.rfl

/-- Scalar homogeneity of `IsWeakPolyShiftedSolution`. -/
public theorem IsWeakPolyShiftedSolution.smul {k : ℕ} {α : ℝ} {u f : M → ℝ}
    (h : IsWeakPolyShiftedSolution I k α u f) (c : ℝ) :
    IsWeakPolyShiftedSolution I k α (c • u) (c • f) := by
  rcases h with ⟨hu, hf, heq⟩
  refine ⟨hu.smul c, hf.smul c, fun φ hφ hφc ↦ ?_⟩
  have h1 : (fun x ↦ (c • u) x * polyShiftedLaplaceBeltrami I k α φ x) =
      fun x ↦ c * (u x * polyShiftedLaplaceBeltrami I k α φ x) := by
    funext x; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have h2 : (fun x ↦ (c • f) x * φ x) = fun x ↦ c * (f x * φ x) := by
    funext x; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [h1, h2, integral_const_mul, integral_const_mul, heq φ hφ hφc]

/-- Green's representation formula for smooth solutions: if `G` is a polyharmonic Green's
function for `(Δ_g + α)^k` and `u` is smooth with `(Δ_g + α)^k u = f`, then
`u(x) = ∫ G(x, y) f(y) dV(y)`. -/
public theorem IsPolyharmonicGreenFunction.repr_of_contMDiff {k : ℕ} {α : ℝ} {G : M → M → ℝ}
    (hG : IsPolyharmonicGreenFunction I k α G) {u f : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (heq : polyShiftedLaplaceBeltrami I k α u = f) (x : M) :
    u x = ∫ y, G x y * f y ∂riemannianVolume I M := by
  rw [← heq, hG.integral_eq I x hu]

end WeakPolyShiftedSolutions

section HasCompactSupportLaplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Compact support is preserved by `negLaplaceBeltrami`. -/
public theorem hasCompactSupport_negLaplaceBeltrami {f : M → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (negLaplaceBeltrami I f) := by
  have heq : negLaplaceBeltrami I f = -laplaceBeltrami I f := by
    funext x; exact negLaplaceBeltrami_def I f x
  rw [heq]
  exact (hf.laplaceBeltrami I).neg

/-- Compact support is preserved by `shiftedLaplaceBeltrami`. -/
public theorem hasCompactSupport_shiftedLaplaceBeltrami (α : ℝ) {f : M → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (shiftedLaplaceBeltrami I α f) := by
  have heq : shiftedLaplaceBeltrami I α f = negLaplaceBeltrami I f + α • f := by
    funext x; simp [shiftedLaplaceBeltrami_def]
  rw [heq]
  exact (hasCompactSupport_negLaplaceBeltrami I hf).add (hf.comp_left (smul_zero α))

/-- Compact support is preserved by `polyShiftedLaplaceBeltrami`. -/
public theorem hasCompactSupport_polyShiftedLaplaceBeltrami (k : ℕ) (α : ℝ) {f : M → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (polyShiftedLaplaceBeltrami I k α f) := by
  induction k with
  | zero => simpa only [polyShiftedLaplaceBeltrami_zero] using hf
  | succ k ih =>
    rw [polyShiftedLaplaceBeltrami_succ]
    exact hasCompactSupport_shiftedLaplaceBeltrami I α ih

end HasCompactSupportLaplacian

section GeneralLinearityWeakPolyShiftedSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem integrable_mul_of_continuous_hasCompactSupport {u g : M → ℝ}
    (hu : Integrable u (riemannianVolume I M)) (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable (fun x ↦ u x * g x) (riemannianVolume I M) := by
  obtain ⟨C, hC⟩ := hgc.isCompact.exists_bound_of_continuousOn hg.continuousOn
  have hbound : ∀ x, ‖g x‖ ≤ max C 0 := fun x ↦ by
    by_cases hx : x ∈ tsupport g
    · exact (hC x hx).trans (le_max_left C 0)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right C 0
  exact (hu.bdd_mul hg.aestronglyMeasurable (Filter.Eventually.of_forall hbound)).congr
    (Filter.Eventually.of_forall fun x ↦ mul_comm (g x) (u x))

/-- Additivity of `IsWeakPolyShiftedSolution` on an arbitrary smooth Riemannian manifold. -/
public theorem IsWeakPolyShiftedSolution.add {k : ℕ} {α : ℝ} {u₁ u₂ f₁ f₂ : M → ℝ}
    (h₁ : IsWeakPolyShiftedSolution I k α u₁ f₁) (h₂ : IsWeakPolyShiftedSolution I k α u₂ f₂) :
    IsWeakPolyShiftedSolution I k α (u₁ + u₂) (f₁ + f₂) := by
  rcases h₁ with ⟨hu₁, hf₁, heq₁⟩
  rcases h₂ with ⟨hu₂, hf₂, heq₂⟩
  refine ⟨hu₁.add hu₂, hf₁.add hf₂, fun φ hφ hφc ↦ ?_⟩
  have hLcont : Continuous (polyShiftedLaplaceBeltrami I k α φ) :=
    (contMDiff_polyShiftedLaplaceBeltrami I k α hφ).continuous
  have hLsupp : HasCompactSupport (polyShiftedLaplaceBeltrami I k α φ) :=
    hasCompactSupport_polyShiftedLaplaceBeltrami I k α hφc
  have h1 : (fun x ↦ (u₁ + u₂) x * polyShiftedLaplaceBeltrami I k α φ x) =
      fun x ↦ u₁ x * polyShiftedLaplaceBeltrami I k α φ x +
        u₂ x * polyShiftedLaplaceBeltrami I k α φ x := by
    funext x; simp only [Pi.add_apply, add_mul]
  have h2 : (fun x ↦ (f₁ + f₂) x * φ x) = fun x ↦ f₁ x * φ x + f₂ x * φ x := by
    funext x; simp only [Pi.add_apply, add_mul]
  rw [h1, h2,
    integral_add (integrable_mul_of_continuous_hasCompactSupport I hu₁ hLcont hLsupp)
      (integrable_mul_of_continuous_hasCompactSupport I hu₂ hLcont hLsupp),
    integral_add (integrable_mul_of_continuous_hasCompactSupport I hf₁ hφ.continuous hφc)
      (integrable_mul_of_continuous_hasCompactSupport I hf₂ hφ.continuous hφc),
    heq₁ φ hφ hφc, heq₂ φ hφ hφc]

/-- Subtractivity of `IsWeakPolyShiftedSolution` on an arbitrary smooth Riemannian manifold. -/
public theorem IsWeakPolyShiftedSolution.sub {k : ℕ} {α : ℝ} {u₁ u₂ f₁ f₂ : M → ℝ}
    (h₁ : IsWeakPolyShiftedSolution I k α u₁ f₁) (h₂ : IsWeakPolyShiftedSolution I k α u₂ f₂) :
    IsWeakPolyShiftedSolution I k α (u₁ - u₂) (f₁ - f₂) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using h₁.add I (h₂.smul I (-1 : ℝ))

end GeneralLinearityWeakPolyShiftedSolutions

section CompactWeakPolyShiftedSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Every classical smooth solution to `(Δ_g + α)^k u = f` on a compact boundaryless Riemannian
manifold is a distributional weak solution. -/
public theorem isWeakPolyShiftedSolution_of_contMDiff [T2Space M] [I.Boundaryless] {k : ℕ} {α : ℝ}
    {u f : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (heq : polyShiftedLaplaceBeltrami I k α u = f) :
    IsWeakPolyShiftedSolution I k α u f := by
  refine ⟨hu.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_,
    fun φ hφ _ ↦ ?_⟩
  · rw [← heq]
    exact (contMDiff_polyShiftedLaplaceBeltrami I k α hu).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · rw [integral_mul_polyShiftedLaplaceBeltrami_right_eq_left I k α hu hφ, heq]

/-- Uniqueness of smooth homogeneous weak solutions for `0 < α` on a compact boundaryless
Riemannian manifold: if `u` is smooth and weakly solves `(Δ_g + α)^k u = 0`, then `u = 0`. -/
public theorem IsWeakPolyShiftedSolution.eq_zero_of_contMDiff [T2Space M] [I.Boundaryless]
    {k : ℕ} {α : ℝ} (hα : 0 < α) {u : M → ℝ} (h : IsWeakPolyShiftedSolution I k α u (0 : M → ℝ))
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) : u = 0 := by
  have hint_zero : ∫ x, u x * polyShiftedLaplaceBeltrami I k α u x ∂riemannianVolume I M = 0 := by
    simpa only [Pi.zero_apply, zero_mul, integral_zero] using
      h.2.2 u hu (HasCompactSupport.of_compactSpace u)
  have hcoerc := coercivity_polyShiftedLaplaceBeltrami I k hα hu
  rw [hint_zero] at hcoerc
  have hsum_le : ∑ l ∈ Finset.range (k + 1), halfIteratedLaplacianL2Sq I l u ≤ 0 :=
    nonpos_of_mul_nonpos_right hcoerc (lt_min zero_lt_one (pow_pos hα k))
  have h0_eq : halfIteratedLaplacianL2Sq I 0 u = 0 := le_antisymm
    ((Finset.single_le_sum (fun l _ ↦ halfIteratedLaplacianL2Sq_nonneg I l u)
      (Finset.mem_range.mpr (Nat.zero_lt_succ k))).trans hsum_le)
    (halfIteratedLaplacianL2Sq_nonneg I 0 u)
  have hsq_zero : ∫ x, u x ^ 2 ∂riemannianVolume I M = 0 := by
    rw [halfIteratedLaplacianL2Sq_def] at h0_eq
    simpa only [halfIteratedLaplacianNorm_zero, sq_abs] using h0_eq
  have hint_sq : Integrable (fun x ↦ u x ^ 2) (riemannianVolume I M) :=
    (hu.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  funext x; by_contra hux
  have hpos : 0 < ∫⁻ y, ENNReal.ofReal (u y ^ 2) ∂riemannianVolume I M :=
    TauCeti.lintegral_riemannianVolume_pos (I := I) (hu.continuous.pow 2)
      ⟨x, sq_pos_of_ne_zero hux⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sq
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), hsq_zero, ENNReal.ofReal_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Uniqueness of smooth weak solutions to `(Δ_g + α)^k u = f` for `0 < α` on a compact
boundaryless Riemannian manifold. -/
public theorem IsWeakPolyShiftedSolution.eq_of_contMDiff [T2Space M] [I.Boundaryless]
    {k : ℕ} {α : ℝ} (hα : 0 < α) {u₁ u₂ f : M → ℝ}
    (h₁ : IsWeakPolyShiftedSolution I k α u₁ f) (h₂ : IsWeakPolyShiftedSolution I k α u₂ f)
    (hu₁ : ContMDiff I 𝓘(ℝ) ∞ u₁) (hu₂ : ContMDiff I 𝓘(ℝ) ∞ u₂) : u₁ = u₂ := by
  have hsub : IsWeakPolyShiftedSolution I k α (u₁ - u₂) (0 : M → ℝ) := by
    simpa only [sub_self] using h₁.sub I h₂
  exact sub_eq_zero.mp (hsub.eq_zero_of_contMDiff I hα (hu₁.sub hu₂))

private theorem polyShiftedBilinForm_eq_integral_toLp [T2Space M] [I.Boundaryless] (k : ℕ)
    (α : ℝ) (w : SobolevHp0 I (⊤ : Opens M) k) (φ : SmoothCompactSupport I (⊤ : Opens M)) :
    polyShiftedBilinForm I (⊤ : Opens M) k α w (SobolevHp0.ofSmoothCompact φ) =
      ∫ x, (SobolevHp0.toLp w) x * polyShiftedLaplaceBeltrami I k α (φ : M → ℝ) x
        ∂riemannianVolume I M := by
  let ψ : M → ℝ := polyShiftedLaplaceBeltrami I k α (φ : M → ℝ)
  have hψ_lp : MemLp ψ 2 (riemannianVolume I M) :=
    (contMDiff_polyShiftedLaplaceBeltrami I k α φ.contMDiff).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hinner (z : SobolevHp0 I (⊤ : Opens M) k) :
      ⟪SobolevHp0.toLp z, hψ_lp.toLp ψ⟫_ℝ =
        ∫ x, (SobolevHp0.toLp z) x * ψ x ∂riemannianVolume I M := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψ_lp.coeFn_toLp] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  rw [← hinner w]
  induction w using SobolevHp0.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h u =>
    rw [polyShiftedBilinForm_ofSmoothCompact, hinner]
    refine integral_congr_ae ?_
    filter_upwards [SobolevHp0.toLp_ofSmoothCompact_ae_eq (p := k) u] with x hx
    rw [hx]

/-- **Existence and uniqueness of `H^k_0` distributional weak solutions**: on a compact
boundaryless Riemannian manifold with `0 < α` and `f ∈ L²(M)`, there exists a unique
`w ∈ SobolevHp0 I (⊤ : Opens M) k` solving the Lax–Milgram variational equation, and its
`L²` representative `SobolevHp0.toLp w` is a distributional weak solution of
`(Δ_g + α)^k u = f`. -/
public theorem exists_sobolevHp0_isWeakPolyShiftedSolution [T2Space M] [I.Boundaryless] (k : ℕ)
    {α : ℝ} (hα : 0 < α) {f : M → ℝ} (hf : MemLp f 2 (riemannianVolume I M)) :
    ∃! w : SobolevHp0 I (⊤ : Opens M) k,
      (∀ v : SobolevHp0 I (⊤ : Opens M) k,
        polyShiftedBilinForm I (⊤ : Opens M) k α w v = ⟪hf.toLp f, SobolevHp0.toLp v⟫_ℝ) ∧
      IsWeakPolyShiftedSolution I k α (SobolevHp0.toLp w) f := by
  have hfin : IsFiniteMeasure (riemannianVolume I M) := ⟨isCompact_univ.measure_lt_top⟩
  obtain ⟨w, hw, hw_uniq⟩ :=
    existsUnique_polyShiftedBilinForm_eq_inner_toLp I (⊤ : Opens M) k hα (hf.toLp f)
  refine ⟨w, ⟨hw, (Lp.memLp (SobolevHp0.toLp w)).integrable one_le_two,
    hf.integrable one_le_two, fun φ hφ hφc ↦ ?_⟩, fun w' hw' ↦ hw_uniq w' hw'.1⟩
  let φ_s : SmoothCompactSupport I (⊤ : Opens M) :=
    ⟨⟨φ, hφ⟩, mem_smoothCompactSupport_iff.mpr ⟨hφc, subset_univ _⟩⟩
  have hφ_coe : (φ_s : M → ℝ) = φ := rfl
  have hvar := hw (SobolevHp0.ofSmoothCompact φ_s)
  rw [polyShiftedBilinForm_eq_integral_toLp I k α w φ_s, hφ_coe] at hvar
  rw [hvar, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, SobolevHp0.toLp_ofSmoothCompact_ae_eq (p := k) φ_s] with x hfx hφx
  simp only [RCLike.inner_apply, conj_trivial, hfx, hφx, hφ_coe]
  exact mul_comm _ _

/-- On a compact boundaryless Riemannian manifold, for `α ≠ 0` and `c : ℝ`, the constant function
`fun _ ↦ (α ^ k)⁻¹ * c` is a distributional weak solution to `(Δ_g + α)^k u = c`. -/
public theorem isWeakPolyShiftedSolution_const [T2Space M] [I.Boundaryless] (k : ℕ) {α : ℝ}
    (hα : α ≠ 0) (c : ℝ) :
    IsWeakPolyShiftedSolution I (M := M) k α (fun _ ↦ (α ^ k)⁻¹ * c) (fun _ ↦ c) := by
  refine isWeakPolyShiftedSolution_of_contMDiff I contMDiff_const ?_
  funext x
  rw [polyShiftedLaplaceBeltrami_const, mul_inv_cancel_left₀ (pow_ne_zero k hα)]

/-- On a nonempty compact Riemannian manifold, the zero function is not a distributional weak
solution to `(Δ_g + α)^k u = 1`. -/
public theorem not_isWeakPolyShiftedSolution_zero_one [Nonempty M] (k : ℕ) (α : ℝ) :
    ¬ IsWeakPolyShiftedSolution I (M := M) k α (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
  intro h
  have htest := h.2.2 (fun _ : M ↦ (1 : ℝ)) contMDiff_const (HasCompactSupport.of_compactSpace _)
  simp only [zero_mul, integral_zero, mul_one] at htest
  have hint : Integrable (fun _ : M ↦ (1 : ℝ)) (riemannianVolume I M) :=
    continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpos : 0 < ∫⁻ _ : M, ENNReal.ofReal (1 : ℝ) ∂riemannianVolume I M :=
    TauCeti.lintegral_riemannianVolume_pos (I := I) continuous_const
      ⟨Classical.arbitrary M, zero_lt_one⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ zero_le_one), ← htest, ENNReal.ofReal_zero] at hpos
  exact lt_irrefl 0 hpos

end CompactWeakPolyShiftedSolutions

/-! ### 4. Unconditional Non-Vacuity Checks -/

section NonVacuityExamples

example (n k l : ℕ) {α p : ℝ} (hα : 0 < α) (hp : 0 < p) (c : ℝ) :
    let I := ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)
    let M := UnitAddTorus.FlatRiemannian n
    IsWeakPolyShiftedSolution I (M := M) k α (fun _ ↦ (α ^ k)⁻¹ * c) (fun _ ↦ c) ∧
      MemPolyLaplacianSobolev I (M := M) l p (fun _ ↦ c) ∧
      ¬ IsWeakPolyShiftedSolution I (M := M) k α (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
  intro I M
  let _ : I.Boundaryless := ⟨by ext x; exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ⟨x, rfl⟩⟩⟩
  exact ⟨isWeakPolyShiftedSolution_const I k hα.ne' c,
    memPolyLaplacianSobolev_of_contMDiff I l hp contMDiff_const,
    not_isWeakPolyShiftedSolution_zero_one I k α⟩

end NonVacuityExamples

end PaperLib.Manifold
