/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.GodementJacquetZeta.TruncatedZeta

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Godement–Jacquet Entire Continuation, Splitting, Uniqueness, and Boundary Poles

Completed entire continuation, functional equation, measure-preserving Poisson unfolding,
identity-principle uniqueness, and non-cuspidal boundary-pole sharpness for Godement–Jacquet
standard zeta integrals (Godement–Jacquet 1972, Theorem 13.8, and Bump 1997, Section 3.3),
building on `PaperLib.NumberTheory.Automorphic.GodementJacquetZeta.TruncatedZeta`.

Combining `upperZetaIntegral` at `(K, φ, s)` with its contragredient partner at
`(KDual, φDual, n - s)` defines the entire completed extension `completedZetaExt`, which satisfies
the exact Godement–Jacquet functional equation on `ℂ`, agrees with `globalZetaIntegral` on the
convergence half-plane `{s | n < Re(s)}` under measure-preserving inversion and cuspidal Poisson
unfolding, and is uniquely determined among all entire functions by the complex identity principle.
Subtracting boundary polar terms `- R₀ / s - Rₙ / (n - s)` models the non-cuspidal boundary
contributions (`meromorphicZetaWithPoles`): we prove holomorphicity away from `{0, n}` and show
that any non-zero residue at `0` or `n` (for `1 ≤ n`) destroys continuity at that boundary point
and obstructs entire continuation from `{s | n < Re(s)}`. Finally, we exhibit concrete non-zero
entire and pole-obstructed witnesses on `(ℝ, volume)` and on `(Set.Ioi 0, mulHaarPos)` under
standard Lean axioms.

## Main declarations

- `GodementJacquet.MellinContinuation.completedZetaExt`,
  `GodementJacquet.MellinContinuation.hasDerivAt_completedZetaExt`,
  `GodementJacquet.MellinContinuation.differentiable_completedZetaExt`,
  `GodementJacquet.MellinContinuation.completedZetaExt_functional_equation`,
  `GodementJacquet.MellinContinuation.completedZetaExt_self_dual`,
  `GodementJacquet.MellinContinuation.norm_completedZetaExt_le`
- `GodementJacquet.MellinContinuation.lower_twisted_integral_eq_upperZetaIntegral`,
  `GodementJacquet.MellinContinuation.globalZetaIntegral_eq_completedZetaExt_add_boundary`,
  `GodementJacquet.MellinContinuation.globalZetaIntegral_eq_completedZetaExt_of_poisson_unfolding`,
  `GodementJacquet.MellinContinuation.globalZetaIntegral_eq_completedZetaExt_of_theta_inversion`
- `GodementJacquet.MellinContinuation.eq_of_differentiable_of_eqOn_halfPlane`,
  `GodementJacquet.MellinContinuation.eq_completedZetaExt_of_differentiable_of_eqOn_halfPlane`
- `GodementJacquet.MellinContinuation.meromorphicZetaWithPoles`,
  `GodementJacquet.MellinContinuation.meromorphicZetaWithPoles_functional_equation`,
  `GodementJacquet.MellinContinuation.differentiableAt_meromorphicZetaWithPoles`,
  `GodementJacquet.MellinContinuation.not_continuousAt_meromorphicZetaWithPoles_zero`,
  `GodementJacquet.MellinContinuation.not_continuousAt_meromorphicZetaWithPoles_nat`,
  `GodementJacquet.MellinContinuation.residues_eq_zero_of_entire_eqOn_halfPlane`,
  `GodementJacquet.MellinContinuation.exists_entire_eqOn_halfPlane_iff`,
  `GodementJacquet.MellinContinuation.not_exists_entire_extension_of_nonzero_residue`
- `GodementJacquet.MellinContinuation.completedZetaExt_archimedeanGaussian_ne_zero`,
  `GodementJacquet.MellinContinuation.not_exists_entire_archimedeanGaussian_with_pole`,
  `GodementJacquet.MellinContinuation.mulHaarPos`,
  `GodementJacquet.MellinContinuation.posInv`,
  `GodementJacquet.MellinContinuation.cuspidalGaussianKernel`,
  `GodementJacquet.MellinContinuation.hasRapidNormDecay_cuspidalGaussianKernel`,
  `GodementJacquet.MellinContinuation.globalZetaIntegral_cuspidalGaussian_eq_completedZetaExt`,
  `GodementJacquet.MellinContinuation.completedZetaExt_cuspidalGaussianKernel_ne_zero`
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace PaperLib.GodementJacquet.MellinContinuation

/-! ### Completed entire extension, splitting, functional equation, and uniqueness -/

section CompletedZeta

variable {X : Type*} [MeasurableSpace X]

/-- The Godement–Jacquet completed entire extension for rank `n : ℕ`, combining the upper-truncated
zeta integral of `(K, φ)` at `s` with the upper-truncated zeta integral of the contragredient
pair `(KDual, φDual)` at `(n : ℂ) - s`. -/
@[expose]
noncomputable def completedZetaExt (μ : Measure X) (N : X → ℝ) (n : ℕ)
    (K KDual φ φDual : X → ℂ) (s : ℂ) : ℂ :=
  upperZetaIntegral μ N K φ s + upperZetaIntegral μ N KDual φDual ((n : ℂ) - s)

/-- Definitional unfolding of `completedZetaExt`. -/
theorem completedZetaExt_def (μ : Measure X) (N : X → ℝ) (n : ℕ)
    (K KDual φ φDual : X → ℂ) (s : ℂ) :
    completedZetaExt μ N n K KDual φ φDual s =
      upperZetaIntegral μ N K φ s + upperZetaIntegral μ N KDual φDual ((n : ℂ) - s) := rfl

/-- Complex derivative of `completedZetaExt` at every `s : ℂ`. -/
theorem hasDerivAt_completedZetaExt {μ : Measure X} {N : X → ℝ} {n : ℕ}
    {K KDual φ φDual : X → ℂ} {M MDual : ℝ}
    (hK : HasRapidNormDecay μ N K) (hKDual : HasRapidNormDecay μ N KDual)
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ_bdd : ∀ x, ‖φ x‖ ≤ M)
    (hφDual_meas : AEStronglyMeasurable φDual μ) (hφDual_bdd : ∀ x, ‖φDual x‖ ≤ MDual)
    (s : ℂ) :
    HasDerivAt (completedZetaExt μ N n K KDual φ φDual)
      ((∫ x in upperRegion N, K x * φ x * (Real.log (N x) : ℂ) * normPower (N x) s ∂μ) -
        ∫ x in upperRegion N,
          KDual x * φDual x * (Real.log (N x) : ℂ) * normPower (N x) ((n : ℂ) - s) ∂μ) s := by
  let d₁ : ℂ := ∫ x in upperRegion N, K x * φ x * (Real.log (N x) : ℂ) * normPower (N x) s ∂μ
  let d₂ : ℂ := ∫ x in upperRegion N,
      KDual x * φDual x * (Real.log (N x) : ℂ) * normPower (N x) ((n : ℂ) - s) ∂μ
  have hd₁ : HasDerivAt (upperZetaIntegral μ N K φ) d₁ s :=
    hasDerivAt_upperZetaIntegral hK hφ_meas hφ_bdd s
  have hsub : HasDerivAt (fun z : ℂ ↦ (n : ℂ) - z) (-1) s :=
    (hasDerivAt_id s).const_sub (n : ℂ)
  have hd₂_raw : HasDerivAt (fun z : ℂ ↦ upperZetaIntegral μ N KDual φDual ((n : ℂ) - z))
      (d₂ * (-1)) s :=
    (hasDerivAt_upperZetaIntegral hKDual hφDual_meas hφDual_bdd ((n : ℂ) - s)).comp s hsub
  rw [mul_neg_one] at hd₂_raw
  have hsum : HasDerivAt
      (fun z : ℂ ↦ upperZetaIntegral μ N K φ z +
        upperZetaIntegral μ N KDual φDual ((n : ℂ) - z))
      (d₁ + -d₂) s :=
    hd₁.add hd₂_raw
  rwa [← sub_eq_add_neg] at hsum

/-- When both `(K, φ)` and `(KDual, φDual)` satisfy rapid norm decay and uniform boundedness,
`completedZetaExt μ N n K KDual φ φDual` is entire on all of `ℂ`. -/
theorem differentiable_completedZetaExt {μ : Measure X} {N : X → ℝ} (n : ℕ)
    {K KDual φ φDual : X → ℂ} {M MDual : ℝ}
    (hK : HasRapidNormDecay μ N K) (hKDual : HasRapidNormDecay μ N KDual)
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ_bdd : ∀ x, ‖φ x‖ ≤ M)
    (hφDual_meas : AEStronglyMeasurable φDual μ) (hφDual_bdd : ∀ x, ‖φDual x‖ ≤ MDual) :
    Differentiable ℂ (completedZetaExt μ N n K KDual φ φDual) :=
  fun s ↦ (hasDerivAt_completedZetaExt
    hK hKDual hφ_meas hφ_bdd hφDual_meas hφDual_bdd s).differentiableAt

/-- `completedZetaExt` is complex analytic on all of `ℂ` (`AnalyticOnNhd ℂ _ Set.univ`). -/
theorem analyticOnNhd_completedZetaExt {μ : Measure X} {N : X → ℝ} (n : ℕ)
    {K KDual φ φDual : X → ℂ} {M MDual : ℝ}
    (hK : HasRapidNormDecay μ N K) (hKDual : HasRapidNormDecay μ N KDual)
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ_bdd : ∀ x, ‖φ x‖ ≤ M)
    (hφDual_meas : AEStronglyMeasurable φDual μ) (hφDual_bdd : ∀ x, ‖φDual x‖ ≤ MDual) :
    AnalyticOnNhd ℂ (completedZetaExt μ N n K KDual φ φDual) Set.univ :=
  fun s _ ↦ (differentiable_completedZetaExt
    n hK hKDual hφ_meas hφ_bdd hφDual_meas hφDual_bdd).analyticAt s

/-- Exact Godement–Jacquet functional equation on all of `ℂ`:
`completedZetaExt μ N n K KDual φ φDual s = completedZetaExt μ N n KDual K φDual φ (n - s)`. -/
theorem completedZetaExt_functional_equation (μ : Measure X) (N : X → ℝ) (n : ℕ)
    (K KDual φ φDual : X → ℂ) (s : ℂ) :
    completedZetaExt μ N n K KDual φ φDual s =
      completedZetaExt μ N n KDual K φDual φ ((n : ℂ) - s) := by
  rw [completedZetaExt_def, completedZetaExt_def, sub_sub_cancel, add_comm]

/-- Self-dual specialization of the Godement–Jacquet functional equation when `(KDual, φDual)`
coincides with `(K, φ)`. -/
theorem completedZetaExt_self_dual (μ : Measure X) (N : X → ℝ) (n : ℕ)
    (K φ : X → ℂ) (s : ℂ) :
    completedZetaExt μ N n K K φ φ s = completedZetaExt μ N n K K φ φ ((n : ℂ) - s) :=
  completedZetaExt_functional_equation μ N n K K φ φ s

/-- Vertical-strip bound for `completedZetaExt μ N n K KDual φ φDual s` on `A ≤ s.re ≤ B`. -/
theorem norm_completedZetaExt_le {μ : Measure X} {N : X → ℝ} (n : ℕ)
    {K KDual φ φDual : X → ℂ} {M MDual A B : ℝ}
    (hK : HasRapidNormDecay μ N K) (hKDual : HasRapidNormDecay μ N KDual)
    (hM : 0 ≤ M) (hMDual : 0 ≤ MDual)
    (hφ_bdd : ∀ x, ‖φ x‖ ≤ M) (hφDual_bdd : ∀ x, ‖φDual x‖ ≤ MDual)
    {s : ℂ} (hA : A ≤ s.re) (hB : s.re ≤ B) :
    ‖completedZetaExt μ N n K KDual φ φDual s‖ ≤
      M * (∫ x in upperRegion N, ‖K x‖ * (N x) ^ B ∂μ) +
        MDual * (∫ x in upperRegion N, ‖KDual x‖ * (N x) ^ ((n : ℝ) - A) ∂μ) := by
  have hsub_re : ((n : ℂ) - s).re ≤ (n : ℝ) - A := by
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  exact (norm_add_le _ _).trans (add_le_add
    (norm_upperZetaIntegral_le hK hM hφ_bdd hB)
    (norm_upperZetaIntegral_le hKDual hMDual hφDual_bdd hsub_re))

/-! ### Measure-preserving inversion unfolding on `lowerRegion N` -/

private lemma preimage_strictUpper_eq_lowerRegion {N : X → ℝ} (ι : X ≃ᵐ X)
    (hι_norm : ∀ x, 0 < N x → N (ι x) = (N x)⁻¹)
    (hι_pos : ∀ x, 0 < N (ι x) → 0 < N x) :
    ι ⁻¹' {y : X | 1 < N y} = lowerRegion N := by
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_lowerRegion_iff]
  constructor
  · intro hx
    have hx_pos : 0 < N x := hι_pos x (lt_trans zero_lt_one hx)
    rw [hι_norm x hx_pos, one_lt_inv₀ hx_pos] at hx
    exact ⟨hx_pos, hx⟩
  · rintro ⟨hx_pos, hx_lt⟩
    rw [hι_norm x hx_pos, one_lt_inv₀ hx_pos]
    exact hx_lt

private lemma strictUpper_ae_eq_upperRegion {μ : Measure X} {N : X → ℝ}
    (h_unit : μ {x : X | N x = 1} = 0) :
    ({y : X | 1 < N y} : Set X) =ᵐ[μ] upperRegion N := by
  have hsub : {y : X | 1 < N y} ⊆ upperRegion N :=
    fun _ hy ↦ mem_upperRegion_iff.mpr hy.le
  have hdiff_sub : upperRegion N \ {y : X | 1 < N y} ⊆ {x : X | N x = 1} := by
    rintro x ⟨hx_ge, hx_nlt⟩
    exact le_antisymm (not_lt.mp hx_nlt) (mem_upperRegion_iff.mp hx_ge)
  have hdiff_zero : μ (upperRegion N \ {y : X | 1 < N y}) = 0 :=
    measure_mono_null hdiff_sub h_unit
  have hemp : μ ({y : X | 1 < N y} \ upperRegion N) = 0 := by
    rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  rw [Filter.eventuallyEqSet_iff, ae_iff]
  have hsymm : {a : X | ¬(a ∈ {y : X | 1 < N y} ↔ a ∈ upperRegion N)} =
      ({y : X | 1 < N y} \ upperRegion N) ∪ (upperRegion N \ {y : X | 1 < N y}) := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_upperRegion_iff, Set.mem_union, Set.mem_sdiff]
    tauto
  rw [hsymm]
  exact measure_union_null hemp hdiff_zero

/-- Under a measure-preserving measurable equivalence `ι : X ≃ᵐ X` inverting `N` on `posRegion N`
(`N (ι x) = (N x)⁻¹` for `0 < N x` and `0 < N (ι x) → 0 < N x`) with Haar-null norm-`1` fiber
`μ {x | N x = 1} = 0`, the twisted contragredient integral over `lowerRegion N` is integrable and
equals `upperZetaIntegral μ N KDual φDual ((n : ℂ) - s)`. -/
theorem lower_twisted_integral_eq_upperZetaIntegral {μ : Measure X} {N : X → ℝ}
    (ι : X ≃ᵐ X) (hι_mp : MeasurePreserving ι μ μ)
    (hι_norm : ∀ x, 0 < N x → N (ι x) = (N x)⁻¹)
    (hι_pos : ∀ x, 0 < N (ι x) → 0 < N x)
    (h_unit : μ {x : X | N x = 1} = 0)
    {KDual φDual : X → ℂ} {MDual : ℝ}
    (hKDual : HasRapidNormDecay μ N KDual)
    (hφDual_meas : AEStronglyMeasurable φDual μ)
    (hφDual_bdd : ∀ x, ‖φDual x‖ ≤ MDual)
    (n : ℕ) (s : ℂ) :
    IntegrableOn
      (fun x ↦ normPower (N x) (-(n : ℂ)) * (KDual (ι x) * φDual (ι x)) * normPower (N x) s)
      (lowerRegion N) μ ∧
    (∫ x in lowerRegion N,
        normPower (N x) (-(n : ℂ)) * (KDual (ι x) * φDual (ι x)) * normPower (N x) s ∂μ) =
      upperZetaIntegral μ N KDual φDual ((n : ℂ) - s) := by
  let g : X → ℂ := fun y ↦ KDual y * φDual y * normPower (N y) ((n : ℂ) - s)
  have hg_up : IntegrableOn g (upperRegion N) μ :=
    integrableOn_upperZetaIntegrand hKDual hφDual_meas hφDual_bdd ((n : ℂ) - s)
  have hg_strict : IntegrableOn g {y : X | 1 < N y} μ :=
    hg_up.mono_set (fun _ hy ↦ mem_upperRegion_iff.mpr hy.le)
  have hpre : ι ⁻¹' {y : X | 1 < N y} = lowerRegion N :=
    preimage_strictUpper_eq_lowerRegion ι hι_norm hι_pos
  have hg_comp : IntegrableOn (fun x ↦ g (ι x)) (lowerRegion N) μ := by
    rw [← hpre]
    exact (hι_mp.integrableOn_comp_preimage ι.measurableEmbedding).mpr hg_strict
  have hcongr : EqOn
      (fun x ↦ normPower (N x) (-(n : ℂ)) * (KDual (ι x) * φDual (ι x)) * normPower (N x) s)
      (fun x ↦ g (ι x)) (lowerRegion N) := by
    intro x hx
    dsimp only [g]
    have hx_pos : 0 < N x := (mem_lowerRegion_iff.mp hx).1
    have hpow : normPower (N (ι x)) ((n : ℂ) - s) =
        normPower (N x) (-(n : ℂ)) * normPower (N x) s := by
      rw [hι_norm x hx_pos, normPower_inv hx_pos, ← normPower_add]
      congr 1
      ring
    rw [hpow]
    ring
  refine ⟨IntegrableOn.congr_fun hg_comp hcongr.symm (measurableSet_lowerRegion hKDual.1), ?_⟩
  calc
    (∫ x in lowerRegion N,
        normPower (N x) (-(n : ℂ)) * (KDual (ι x) * φDual (ι x)) * normPower (N x) s ∂μ)
        = ∫ x in lowerRegion N, g (ι x) ∂μ :=
          setIntegral_congr_fun (measurableSet_lowerRegion hKDual.1) hcongr
    _ = ∫ x in ι ⁻¹' {y : X | 1 < N y}, g (ι x) ∂μ := by rw [hpre]
    _ = ∫ y in {y : X | 1 < N y}, g y ∂μ :=
          hι_mp.setIntegral_preimage_emb ι.measurableEmbedding g {y : X | 1 < N y}
    _ = ∫ y in upperRegion N, g y ∂μ :=
          setIntegral_congr_set (strictUpper_ae_eq_upperRegion h_unit)
    _ = upperZetaIntegral μ N KDual φDual ((n : ℂ) - s) := rfl

/-- Under measure-preserving inversion `ι : X ≃ᵐ X` and Poisson unfolding on `lowerRegion N`
`K x * φ x = N(x)^{-n} KDual(ι x) φDual(ι x) + B_sing x` with integrable singular boundary term
`B_sing`, `globalZetaIntegral` splits into `completedZetaExt` plus the lower singular integral. -/
theorem globalZetaIntegral_eq_completedZetaExt_add_boundary {μ : Measure X} {N : X → ℝ}
    (ι : X ≃ᵐ X) (hι_mp : MeasurePreserving ι μ μ)
    (hι_norm : ∀ x, 0 < N x → N (ι x) = (N x)⁻¹)
    (hι_pos : ∀ x, 0 < N (ι x) → 0 < N x)
    (h_unit : μ {x : X | N x = 1} = 0)
    {K KDual φ φDual B_sing : X → ℂ} {M MDual : ℝ} {n : ℕ} {s : ℂ}
    (hK : HasRapidNormDecay μ N K) (hKDual : HasRapidNormDecay μ N KDual)
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ_bdd : ∀ x, ‖φ x‖ ≤ M)
    (hφDual_meas : AEStronglyMeasurable φDual μ) (hφDual_bdd : ∀ x, ‖φDual x‖ ≤ MDual)
    (h_poisson : ∀ x ∈ lowerRegion N,
      K x * φ x = normPower (N x) (-(n : ℂ)) * (KDual (ι x) * φDual (ι x)) + B_sing x)
    (hB_int : IntegrableOn (fun x ↦ B_sing x * normPower (N x) s) (lowerRegion N) μ) :
    globalZetaIntegral μ N K φ s =
      completedZetaExt μ N n K KDual φ φDual s +
        ∫ x in lowerRegion N, B_sing x * normPower (N x) s ∂μ := by
  obtain ⟨htwist_int, htwist_eq⟩ := lower_twisted_integral_eq_upperZetaIntegral
    ι hι_mp hι_norm hι_pos h_unit hKDual hφDual_meas hφDual_bdd n s
  have hcongr : EqOn
      (fun x ↦ K x * φ x * normPower (N x) s)
      (fun x ↦ normPower (N x) (-(n : ℂ)) * (KDual (ι x) * φDual (ι x)) * normPower (N x) s +
        B_sing x * normPower (N x) s)
      (lowerRegion N) := by
    intro x hx
    dsimp only
    rw [h_poisson x hx, add_mul]
  have hlow_int : IntegrableOn
      (fun x ↦ K x * φ x * normPower (N x) s) (lowerRegion N) μ :=
    IntegrableOn.congr_fun (htwist_int.add hB_int) hcongr.symm (measurableSet_lowerRegion hK.1)
  have hup_int : IntegrableOn
      (fun x ↦ K x * φ x * normPower (N x) s) (upperRegion N) μ :=
    integrableOn_upperZetaIntegrand hK hφ_meas hφ_bdd s
  rw [globalZetaIntegral_eq_lower_add_upper hK.1 hlow_int hup_int,
    setIntegral_congr_fun (measurableSet_lowerRegion hK.1) hcongr,
    integral_add htwist_int hB_int, htwist_eq, completedZetaExt_def]
  ring

/-- Cuspidal Poisson unfolding with vanishing singular boundary integral on `{0 < N x < 1}`:
for every `s` in the convergence half-plane `(n : ℝ) < s.re`, `globalZetaIntegral μ N K φ s`
agrees with the entire completed extension `completedZetaExt μ N n K KDual φ φDual s`. -/
theorem globalZetaIntegral_eq_completedZetaExt_of_poisson_unfolding {μ : Measure X} {N : X → ℝ}
    (ι : X ≃ᵐ X) (hι_mp : MeasurePreserving ι μ μ)
    (hι_norm : ∀ x, 0 < N x → N (ι x) = (N x)⁻¹)
    (hι_pos : ∀ x, 0 < N (ι x) → 0 < N x)
    (h_unit : μ {x : X | N x = 1} = 0)
    {K KDual φ φDual B_sing : X → ℂ} {M MDual : ℝ} {n : ℕ}
    (hK : HasRapidNormDecay μ N K) (hKDual : HasRapidNormDecay μ N KDual)
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ_bdd : ∀ x, ‖φ x‖ ≤ M)
    (hφDual_meas : AEStronglyMeasurable φDual μ) (hφDual_bdd : ∀ x, ‖φDual x‖ ≤ MDual)
    (h_poisson : ∀ x ∈ lowerRegion N,
      K x * φ x = normPower (N x) (-(n : ℂ)) * (KDual (ι x) * φDual (ι x)) + B_sing x)
    (hB_int : ∀ s : ℂ, (n : ℝ) < s.re →
      IntegrableOn (fun x ↦ B_sing x * normPower (N x) s) (lowerRegion N) μ)
    (hB_vanish : ∀ s : ℂ, (n : ℝ) < s.re →
      (∫ x in lowerRegion N, B_sing x * normPower (N x) s ∂μ) = 0)
    {s : ℂ} (hs : (n : ℝ) < s.re) :
    globalZetaIntegral μ N K φ s = completedZetaExt μ N n K KDual φ φDual s := by
  rw [globalZetaIntegral_eq_completedZetaExt_add_boundary ι hι_mp hι_norm hι_pos h_unit
    hK hKDual hφ_meas hφ_bdd hφDual_meas hφDual_bdd h_poisson (hB_int s hs)]
  rw [hB_vanish s hs, add_zero]

/-- Pointwise cuspidal theta-inversion specialization (`B_sing = 0` on `lowerRegion N`):
when `K x * φ x = normPower (N x) (-n) * (KDual (ι x) * φDual (ι x))` for all `x ∈ lowerRegion N`,
`globalZetaIntegral μ N K φ s = completedZetaExt μ N n K KDual φ φDual s` holds for all `s : ℂ`. -/
theorem globalZetaIntegral_eq_completedZetaExt_of_theta_inversion {μ : Measure X} {N : X → ℝ}
    (ι : X ≃ᵐ X) (hι_mp : MeasurePreserving ι μ μ)
    (hι_norm : ∀ x, 0 < N x → N (ι x) = (N x)⁻¹)
    (hι_pos : ∀ x, 0 < N (ι x) → 0 < N x)
    (h_unit : μ {x : X | N x = 1} = 0)
    {K KDual φ φDual : X → ℂ} {M MDual : ℝ} {n : ℕ}
    (hK : HasRapidNormDecay μ N K) (hKDual : HasRapidNormDecay μ N KDual)
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ_bdd : ∀ x, ‖φ x‖ ≤ M)
    (hφDual_meas : AEStronglyMeasurable φDual μ) (hφDual_bdd : ∀ x, ‖φDual x‖ ≤ MDual)
    (h_theta : ∀ x ∈ lowerRegion N,
      K x * φ x = normPower (N x) (-(n : ℂ)) * (KDual (ι x) * φDual (ι x)))
    (s : ℂ) :
    globalZetaIntegral μ N K φ s = completedZetaExt μ N n K KDual φ φDual s := by
  have h_poisson : ∀ x ∈ lowerRegion N,
      K x * φ x = normPower (N x) (-(n : ℂ)) * (KDual (ι x) * φDual (ι x)) + (0 : X → ℂ) x := by
    intro x hx
    simp [h_theta x hx]
  have h0_int : IntegrableOn (fun x : X ↦ (0 : ℂ) * normPower (N x) s) (lowerRegion N) μ := by
    simp
  have h := globalZetaIntegral_eq_completedZetaExt_add_boundary ι hι_mp hι_norm hι_pos h_unit
    hK hKDual hφ_meas hφ_bdd hφDual_meas hφDual_bdd h_poisson h0_int
  simpa using h

/-! ### Identity-theorem uniqueness of entire continuation from a right half-plane -/

/-- Complex identity-principle uniqueness from an open right half-plane: any two entire functions
`F, G : ℂ → ℂ` that agree on `halfPlane σ = {s : ℂ | σ < s.re}` are equal at every `s : ℂ`. -/
theorem eq_of_differentiable_of_eqOn_halfPlane {F G : ℂ → ℂ} {σ : ℝ}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hFG : EqOn F G (halfPlane σ)) (s : ℂ) :
    F s = G s := by
  let s₀ : ℂ := (σ : ℂ) + 1
  have hF_an : AnalyticOnNhd ℂ F Set.univ := fun z _ ↦ hF.analyticAt z
  have hG_an : AnalyticOnNhd ℂ G Set.univ := fun z _ ↦ hG.analyticAt z
  have hs₀_mem : halfPlane σ ∈ 𝓝 s₀ :=
    (isOpen_halfPlane σ).mem_nhds (ofReal_add_one_mem_halfPlane σ)
  have hev : F =ᶠ[𝓝 s₀] G :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨halfPlane σ, hs₀_mem, hFG⟩
  exact hF_an.eqOn_of_preconnected_of_eventuallyEq
    hG_an isPreconnected_univ (Set.mem_univ s₀) hev (Set.mem_univ s)

/-- Uniqueness of the Godement–Jacquet entire continuation: if `completedZetaExt` agrees with
`globalZetaIntegral` on the convergence half-plane `{s : ℂ | (n : ℝ) < s.re}`, then *any* entire
function `F : ℂ → ℂ` agreeing with `globalZetaIntegral μ N K φ` on `{s : ℂ | (n : ℝ) < s.re}`
equals `completedZetaExt μ N n K KDual φ φDual` at every `s : ℂ`. -/
theorem eq_completedZetaExt_of_differentiable_of_eqOn_halfPlane {μ : Measure X} {N : X → ℝ}
    {n : ℕ} {K KDual φ φDual : X → ℂ} {M MDual : ℝ} {F : ℂ → ℂ}
    (hK : HasRapidNormDecay μ N K) (hKDual : HasRapidNormDecay μ N KDual)
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ_bdd : ∀ x, ‖φ x‖ ≤ M)
    (hφDual_meas : AEStronglyMeasurable φDual μ) (hφDual_bdd : ∀ x, ‖φDual x‖ ≤ MDual)
    (h_ext : EqOn (globalZetaIntegral μ N K φ)
      (completedZetaExt μ N n K KDual φ φDual) (halfPlane (n : ℝ)))
    (hF_diff : Differentiable ℂ F)
    (hF_eq : EqOn F (globalZetaIntegral μ N K φ) (halfPlane (n : ℝ)))
    (s : ℂ) :
    F s = completedZetaExt μ N n K KDual φ φDual s := by
  have h_ext_diff : Differentiable ℂ (completedZetaExt μ N n K KDual φ φDual) :=
    differentiable_completedZetaExt n hK hKDual hφ_meas hφ_bdd hφDual_meas hφDual_bdd
  exact eq_of_differentiable_of_eqOn_halfPlane hF_diff h_ext_diff
    (fun z hz ↦ (hF_eq hz).trans (h_ext hz)) s

end CompletedZeta

/-! ### Meromorphic boundary-pole model and non-cuspidal sharpness at `s = 0` and `s = n` -/

section MeromorphicBoundaryPoles

variable {X : Type*} [MeasurableSpace X]

/-- Meromorphic zeta extension with boundary simple-pole terms `- R₀ / s - Rₙ / (n - s)` modeling
the non-cuspidal boundary contributions at `s = 0` and `s = n`. -/
@[expose]
noncomputable def meromorphicZetaWithPoles (μ : Measure X) (N : X → ℝ) (n : ℕ)
    (K KDual φ φDual : X → ℂ) (R₀ Rₙ : ℂ) (s : ℂ) : ℂ :=
  completedZetaExt μ N n K KDual φ φDual s - R₀ / s - Rₙ / ((n : ℂ) - s)

/-- Definitional unfolding of `meromorphicZetaWithPoles`. -/
theorem meromorphicZetaWithPoles_def (μ : Measure X) (N : X → ℝ) (n : ℕ)
    (K KDual φ φDual : X → ℂ) (R₀ Rₙ : ℂ) (s : ℂ) :
    meromorphicZetaWithPoles μ N n K KDual φ φDual R₀ Rₙ s =
      completedZetaExt μ N n K KDual φ φDual s - R₀ / s - Rₙ / ((n : ℂ) - s) := rfl

/-- When both boundary residues vanish (`R₀ = 0` and `Rₙ = 0`), `meromorphicZetaWithPoles`
reduces identically to the entire extension `completedZetaExt`. -/
@[simp]
theorem meromorphicZetaWithPoles_zero_residues (μ : Measure X) (N : X → ℝ) (n : ℕ)
    (K KDual φ φDual : X → ℂ) (s : ℂ) :
    meromorphicZetaWithPoles μ N n K KDual φ φDual 0 0 s =
      completedZetaExt μ N n K KDual φ φDual s := by
  simp [meromorphicZetaWithPoles]

/-- Non-cuspidal functional equation swapping `(K, φ, R₀, s)` and `(KDual, φDual, Rₙ, n - s)`
across all `s : ℂ`. -/
theorem meromorphicZetaWithPoles_functional_equation (μ : Measure X) (N : X → ℝ) (n : ℕ)
    (K KDual φ φDual : X → ℂ) (R₀ Rₙ : ℂ) (s : ℂ) :
    meromorphicZetaWithPoles μ N n K KDual φ φDual R₀ Rₙ s =
      meromorphicZetaWithPoles μ N n KDual K φDual φ Rₙ R₀ ((n : ℂ) - s) := by
  rw [meromorphicZetaWithPoles_def, meromorphicZetaWithPoles_def,
    completedZetaExt_functional_equation μ N n K KDual φ φDual s, sub_sub_cancel]
  ring

/-- `meromorphicZetaWithPoles` is complex differentiable at every point `s : ℂ` away from the
two boundary points `s = 0` and `s = (n : ℂ)`. -/
theorem differentiableAt_meromorphicZetaWithPoles {μ : Measure X} {N : X → ℝ} {n : ℕ}
    {K KDual φ φDual : X → ℂ} {M MDual : ℝ} (R₀ Rₙ : ℂ)
    (hK : HasRapidNormDecay μ N K) (hKDual : HasRapidNormDecay μ N KDual)
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ_bdd : ∀ x, ‖φ x‖ ≤ M)
    (hφDual_meas : AEStronglyMeasurable φDual μ) (hφDual_bdd : ∀ x, ‖φDual x‖ ≤ MDual)
    {s : ℂ} (hs₀ : s ≠ 0) (hsn : s ≠ (n : ℂ)) :
    DifferentiableAt ℂ (meromorphicZetaWithPoles μ N n K KDual φ φDual R₀ Rₙ) s := by
  have h_entire : DifferentiableAt ℂ (completedZetaExt μ N n K KDual φ φDual) s :=
    differentiable_completedZetaExt n hK hKDual hφ_meas hφ_bdd hφDual_meas hφDual_bdd s
  have hp₀ : DifferentiableAt ℂ (fun z : ℂ ↦ R₀ / z) s :=
    (differentiableAt_const R₀).div differentiableAt_id hs₀
  have hpn : DifferentiableAt ℂ (fun z : ℂ ↦ Rₙ / ((n : ℂ) - z)) s :=
    (differentiableAt_const Rₙ).div
      ((differentiableAt_const (n : ℂ)).sub differentiableAt_id) (sub_ne_zero.mpr hsn.symm)
  exact (h_entire.sub hp₀).sub hpn

private lemma tendsto_inv_nat_add_one_complex :
    Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹ : ℂ)) atTop (𝓝 (0 : ℂ)) := by
  have hreal : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hcomp : Tendsto (fun k : ℕ ↦ (((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ))) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hreal
  simpa using hcomp

/-- Sharpness at `s = 0`: for `1 ≤ n` and `R₀ ≠ 0`, `meromorphicZetaWithPoles` is NOT continuous
at `s = 0`. -/
theorem not_continuousAt_meromorphicZetaWithPoles_zero {μ : Measure X} {N : X → ℝ} {n : ℕ}
    {K KDual φ φDual : X → ℂ} {M MDual : ℝ} {R₀ : ℂ} (Rₙ : ℂ)
    (hn : 1 ≤ n) (hR₀ : R₀ ≠ 0)
    (hK : HasRapidNormDecay μ N K) (hKDual : HasRapidNormDecay μ N KDual)
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ_bdd : ∀ x, ‖φ x‖ ≤ M)
    (hφDual_meas : AEStronglyMeasurable φDual μ) (hφDual_bdd : ∀ x, ‖φDual x‖ ≤ MDual) :
    ¬ ContinuousAt (meromorphicZetaWithPoles μ N n K KDual φ φDual R₀ Rₙ) 0 := by
  intro hcont
  let E : ℂ → ℂ := completedZetaExt μ N n K KDual φ φDual
  let G : ℂ → ℂ := meromorphicZetaWithPoles μ N n K KDual φ φDual R₀ Rₙ
  let a : ℕ → ℂ := fun k ↦ (((k : ℝ) + 1)⁻¹ : ℂ)
  have hE_cont : ContinuousAt E 0 :=
    (differentiable_completedZetaExt n hK hKDual hφ_meas hφ_bdd hφDual_meas hφDual_bdd
      0).continuousAt
  have hn_ne : (n : ℂ) - 0 ≠ 0 := by
    have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn
    simp [Nat.ne_of_gt hn_pos]
  have hpn_cont : ContinuousAt (fun z : ℂ ↦ Rₙ / ((n : ℂ) - z)) 0 :=
    continuousAt_const.div (continuousAt_const.sub continuousAt_id) hn_ne
  have hcomb_cont : ContinuousAt (fun z : ℂ ↦ E z - Rₙ / ((n : ℂ) - z) - G z) 0 :=
    (hE_cont.sub hpn_cont).sub hcont
  let L : ℂ := E 0 - Rₙ / ((n : ℂ) - 0) - G 0
  have htend_L : Tendsto (fun k : ℕ ↦ E (a k) - Rₙ / ((n : ℂ) - a k) - G (a k)) atTop (𝓝 L) :=
    hcomb_cont.tendsto.comp tendsto_inv_nat_add_one_complex
  have hpole_eq : (fun k : ℕ ↦ E (a k) - Rₙ / ((n : ℂ) - a k) - G (a k)) =
      fun k : ℕ ↦ R₀ * ((k : ℝ) + 1 : ℂ) := by
    funext k
    have hdiv : R₀ / a k = R₀ * ((k : ℝ) + 1 : ℂ) := by
      dsimp [a]
      rw [div_inv_eq_mul]
    have hG_def : G (a k) = E (a k) - R₀ / a k - Rₙ / ((n : ℂ) - a k) := rfl
    rw [hG_def]
    linear_combination hdiv
  rw [hpole_eq] at htend_L
  have hlt_ev : ∀ᶠ k : ℕ in atTop, ‖R₀ * ((k : ℝ) + 1 : ℂ)‖ < ‖L‖ + 1 :=
    htend_L.norm.eventually (gt_mem_nhds (lt_add_one ‖L‖))
  rw [Filter.eventually_atTop] at hlt_ev
  obtain ⟨N₀, hN₀⟩ := hlt_ev
  have hR₀_pos : 0 < ‖R₀‖ := norm_pos_iff.mpr hR₀
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt ((‖L‖ + 1) / ‖R₀‖)
  let m : ℕ := max N₀ K₁
  have hm_lt : ‖R₀ * ((m : ℝ) + 1 : ℂ)‖ < ‖L‖ + 1 := hN₀ m (le_max_left N₀ K₁)
  have hm_norm : ‖R₀ * ((m : ℝ) + 1 : ℂ)‖ = ‖R₀‖ * ((m : ℝ) + 1) := by
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    have hm_cast : ((m : ℝ) + 1 : ℂ) = (((m : ℝ) + 1 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [norm_mul, hm_cast, Complex.norm_real, Real.norm_of_nonneg hm_nonneg]
  rw [hm_norm] at hm_lt
  have hK₁_le : (K₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right N₀ K₁
  have hdiv_lt : (‖L‖ + 1) / ‖R₀‖ < (m : ℝ) + 1 := by linarith
  have hgt : ‖L‖ + 1 < ((m : ℝ) + 1) * ‖R₀‖ := (div_lt_iff₀ hR₀_pos).mp hdiv_lt
  linarith

/-- Sharpness at `s = n`: for `1 ≤ n` and `Rₙ ≠ 0`, `meromorphicZetaWithPoles` is NOT continuous
at `s = (n : ℂ)`. -/
theorem not_continuousAt_meromorphicZetaWithPoles_nat {μ : Measure X} {N : X → ℝ} {n : ℕ}
    {K KDual φ φDual : X → ℂ} {M MDual : ℝ} (R₀ : ℂ) {Rₙ : ℂ}
    (hn : 1 ≤ n) (hRₙ : Rₙ ≠ 0)
    (hK : HasRapidNormDecay μ N K) (hKDual : HasRapidNormDecay μ N KDual)
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ_bdd : ∀ x, ‖φ x‖ ≤ M)
    (hφDual_meas : AEStronglyMeasurable φDual μ) (hφDual_bdd : ∀ x, ‖φDual x‖ ≤ MDual) :
    ¬ ContinuousAt (meromorphicZetaWithPoles μ N n K KDual φ φDual R₀ Rₙ) (n : ℂ) := by
  intro hcont
  have hsub_cont : ContinuousAt (fun z : ℂ ↦ (n : ℂ) - z) 0 :=
    continuousAt_const.sub continuousAt_id
  have hcont_at : ContinuousAt
      (meromorphicZetaWithPoles μ N n K KDual φ φDual R₀ Rₙ) ((n : ℂ) - 0) := by
    rwa [sub_zero]
  have hcomp : ContinuousAt
      (meromorphicZetaWithPoles μ N n K KDual φ φDual R₀ Rₙ ∘ fun z : ℂ ↦ (n : ℂ) - z) 0 :=
    ContinuousAt.comp hcont_at hsub_cont
  have hfun_eq :
      (meromorphicZetaWithPoles μ N n K KDual φ φDual R₀ Rₙ ∘ fun z : ℂ ↦ (n : ℂ) - z) =
        meromorphicZetaWithPoles μ N n KDual K φDual φ Rₙ R₀ := by
    funext z
    dsimp only [Function.comp_def]
    rw [meromorphicZetaWithPoles_functional_equation μ N n K KDual φ φDual R₀ Rₙ ((n : ℂ) - z)]
    rw [sub_sub_cancel]
  rw [hfun_eq] at hcomp
  exact not_continuousAt_meromorphicZetaWithPoles_zero R₀ hn hRₙ
    hKDual hK hφDual_meas hφDual_bdd hφ_meas hφ_bdd hcomp

/-- Residue determination theorem: for `1 ≤ n`, if *any* entire function `F : ℂ → ℂ` agrees with
`meromorphicZetaWithPoles μ N n K KDual φ φDual R₀ Rₙ` on `{s : ℂ | (n : ℝ) < s.re}`, then both
boundary residues vanish (`R₀ = 0 ∧ Rₙ = 0`). -/
theorem residues_eq_zero_of_entire_eqOn_halfPlane {μ : Measure X} {N : X → ℝ} {n : ℕ}
    {K KDual φ φDual : X → ℂ} {M MDual : ℝ} {R₀ Rₙ : ℂ} {F : ℂ → ℂ}
    (hn : 1 ≤ n)
    (hK : HasRapidNormDecay μ N K) (hKDual : HasRapidNormDecay μ N KDual)
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ_bdd : ∀ x, ‖φ x‖ ≤ M)
    (hφDual_meas : AEStronglyMeasurable φDual μ) (hφDual_bdd : ∀ x, ‖φDual x‖ ≤ MDual)
    (hF_diff : Differentiable ℂ F)
    (hF_eq : EqOn F (meromorphicZetaWithPoles μ N n K KDual φ φDual R₀ Rₙ) (halfPlane (n : ℝ))) :
    R₀ = 0 ∧ Rₙ = 0 := by
  let E : ℂ → ℂ := completedZetaExt μ N n K KDual φ φDual
  let P : ℂ → ℂ := fun s ↦ s * ((n : ℂ) - s) * (E s - F s)
  let Q : ℂ → ℂ := fun s ↦ R₀ * ((n : ℂ) - s) + Rₙ * s
  have hE_diff : Differentiable ℂ E :=
    differentiable_completedZetaExt n hK hKDual hφ_meas hφ_bdd hφDual_meas hφDual_bdd
  have hP_diff : Differentiable ℂ P :=
    (differentiable_id.mul ((differentiable_const (n : ℂ)).sub differentiable_id)).mul
      (hE_diff.sub hF_diff)
  have hQ_diff : Differentiable ℂ Q :=
    ((differentiable_const R₀).mul ((differentiable_const (n : ℂ)).sub differentiable_id)).add
      ((differentiable_const Rₙ).mul differentiable_id)
  have hPQ_half : EqOn P Q (halfPlane (n : ℝ)) := by
    intro s hs
    have hs_gt : (n : ℝ) < s.re := mem_halfPlane_iff.mp hs
    have hs_re_pos : 0 < s.re := lt_of_le_of_lt (Nat.cast_nonneg n) hs_gt
    have hs_ne : s ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hs_re_pos
      exact lt_irrefl 0 hs_re_pos
    have hsub_ne : (n : ℂ) - s ≠ 0 := by
      intro hsub
      have hre : ((n : ℂ) - s).re = 0 := by rw [hsub, Complex.zero_re]
      simp only [Complex.sub_re, Complex.natCast_re] at hre
      linarith
    have hdiff_s : E s - F s = R₀ / s + Rₙ / ((n : ℂ) - s) := by
      rw [hF_eq hs, meromorphicZetaWithPoles_def]
      dsimp only [E]
      ring
    dsimp [P, Q]
    rw [hdiff_s, mul_add]
    have hterm₁ : s * ((n : ℂ) - s) * (R₀ / s) = R₀ * ((n : ℂ) - s) := by
      calc
        s * ((n : ℂ) - s) * (R₀ / s) = ((n : ℂ) - s) * (s * (R₀ / s)) := by ring
        _ = ((n : ℂ) - s) * R₀ := by rw [mul_div_cancel₀ R₀ hs_ne]
        _ = R₀ * ((n : ℂ) - s) := by ring
    have hterm₂ : s * ((n : ℂ) - s) * (Rₙ / ((n : ℂ) - s)) = Rₙ * s := by
      calc
        s * ((n : ℂ) - s) * (Rₙ / ((n : ℂ) - s))
            = s * (((n : ℂ) - s) * (Rₙ / ((n : ℂ) - s))) := by ring
        _ = s * Rₙ := by rw [mul_div_cancel₀ Rₙ hsub_ne]
        _ = Rₙ * s := by ring
    rw [hterm₁, hterm₂]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hn))
  have h0 : P 0 = Q 0 := eq_of_differentiable_of_eqOn_halfPlane hP_diff hQ_diff hPQ_half 0
  have hn_eval : P (n : ℂ) = Q (n : ℂ) :=
    eq_of_differentiable_of_eqOn_halfPlane hP_diff hQ_diff hPQ_half (n : ℂ)
  have hR₀_mul : R₀ * (n : ℂ) = 0 := by simpa [P, Q] using h0.symm
  have hRₙ_mul : Rₙ * (n : ℂ) = 0 := by simpa [P, Q] using hn_eval.symm
  exact ⟨(mul_eq_zero.mp hR₀_mul).resolve_right hn_ne,
    (mul_eq_zero.mp hRₙ_mul).resolve_right hn_ne⟩

/-- Exact characterization of entire extendability: for `1 ≤ n`, `meromorphicZetaWithPoles`
admits an entire extension agreeing with it on `{s : ℂ | (n : ℝ) < s.re}` if and only if
both boundary residues `R₀` and `Rₙ` vanish. -/
theorem exists_entire_eqOn_halfPlane_iff {μ : Measure X} {N : X → ℝ} {n : ℕ}
    {K KDual φ φDual : X → ℂ} {M MDual : ℝ} {R₀ Rₙ : ℂ}
    (hn : 1 ≤ n)
    (hK : HasRapidNormDecay μ N K) (hKDual : HasRapidNormDecay μ N KDual)
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ_bdd : ∀ x, ‖φ x‖ ≤ M)
    (hφDual_meas : AEStronglyMeasurable φDual μ) (hφDual_bdd : ∀ x, ‖φDual x‖ ≤ MDual) :
    (∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      EqOn F (meromorphicZetaWithPoles μ N n K KDual φ φDual R₀ Rₙ) (halfPlane (n : ℝ))) ↔
      (R₀ = 0 ∧ Rₙ = 0) := by
  constructor
  · rintro ⟨F, hF_diff, hF_eq⟩
    exact residues_eq_zero_of_entire_eqOn_halfPlane
      hn hK hKDual hφ_meas hφ_bdd hφDual_meas hφDual_bdd hF_diff hF_eq
  · rintro ⟨rfl, rfl⟩
    refine ⟨completedZetaExt μ N n K KDual φ φDual,
      differentiable_completedZetaExt n hK hKDual hφ_meas hφ_bdd hφDual_meas hφDual_bdd, ?_⟩
    intro s _
    simp [meromorphicZetaWithPoles]

/-- Non-cuspidal boundary-pole obstruction theorem: if `1 ≤ n` and either `R₀ ≠ 0` or `Rₙ ≠ 0`,
no entire function `F : ℂ → ℂ` can agree with `meromorphicZetaWithPoles` on
`{s : ℂ | (n : ℝ) < s.re}`. -/
theorem not_exists_entire_extension_of_nonzero_residue {μ : Measure X} {N : X → ℝ} {n : ℕ}
    {K KDual φ φDual : X → ℂ} {M MDual : ℝ} {R₀ Rₙ : ℂ}
    (hn : 1 ≤ n) (hR : R₀ ≠ 0 ∨ Rₙ ≠ 0)
    (hK : HasRapidNormDecay μ N K) (hKDual : HasRapidNormDecay μ N KDual)
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ_bdd : ∀ x, ‖φ x‖ ≤ M)
    (hφDual_meas : AEStronglyMeasurable φDual μ) (hφDual_bdd : ∀ x, ‖φDual x‖ ≤ MDual) :
    ¬ ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      EqOn F (meromorphicZetaWithPoles μ N n K KDual φ φDual R₀ Rₙ) (halfPlane (n : ℝ)) := by
  rw [exists_entire_eqOn_halfPlane_iff hn hK hKDual hφ_meas hφ_bdd hφDual_meas hφDual_bdd]
  rintro ⟨hR₀, hRₙ⟩
  rcases hR with h0 | hn'
  · exact h0 hR₀
  · exact hn' hRₙ

end MeromorphicBoundaryPoles

/-! ### Concrete Archimedean Gaussian and multiplicative-Haar cuspidal witnesses -/

section CuspidalAndPoleWitnesses

/-- For every `n : ℕ`, the completed entire Gaussian zeta function
`completedZetaExt volume abs n archimedeanGaussian archimedeanGaussian 1 1` is entire and
strictly non-zero (evaluated at `s = 0`). -/
theorem completedZetaExt_archimedeanGaussian_ne_zero (n : ℕ) :
    Differentiable ℂ
      (completedZetaExt MeasureTheory.volume abs n
        archimedeanGaussian archimedeanGaussian (fun _ ↦ 1) (fun _ ↦ 1)) ∧
    completedZetaExt MeasureTheory.volume abs n
      archimedeanGaussian archimedeanGaussian (fun _ ↦ 1) (fun _ ↦ 1) 0 ≠ 0 := by
  refine ⟨differentiable_completedZetaExt (M := 1) (MDual := 1) n
      hasRapidNormDecay_archimedeanGaussian hasRapidNormDecay_archimedeanGaussian
      aestronglyMeasurable_const (fun _ ↦ by norm_num)
      aestronglyMeasurable_const (fun _ ↦ by norm_num), ?_⟩
  intro hzero
  have hre0 :
      (completedZetaExt MeasureTheory.volume abs n
        archimedeanGaussian archimedeanGaussian (fun _ ↦ 1) (fun _ ↦ 1) 0).re = 0 := by
    rw [hzero, Complex.zero_re]
  have hpos₁ := re_upperZetaIntegral_archimedeanGaussian_pos (r := 0) le_rfl
  have hpos₂ := re_upperZetaIntegral_archimedeanGaussian_pos (r := (n : ℝ)) (Nat.cast_nonneg n)
  simp only [completedZetaExt_def, sub_zero, Complex.add_re] at hre0
  simp only [Complex.ofReal_zero, Complex.ofReal_natCast] at hpos₁ hpos₂
  linarith

/-- Concrete non-cuspidal boundary-pole witness on `(ℝ, volume)`: for `1 ≤ n` and any non-zero
boundary residue pair (`R₀ ≠ 0 ∨ Rₙ ≠ 0`), the Gaussian meromorphic zeta function has no entire
extension agreeing with it on `{s : ℂ | (n : ℝ) < s.re}`. -/
theorem not_exists_entire_archimedeanGaussian_with_pole {n : ℕ} (hn : 1 ≤ n)
    {R₀ Rₙ : ℂ} (hR : R₀ ≠ 0 ∨ Rₙ ≠ 0) :
    ¬ ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      EqOn F
        (meromorphicZetaWithPoles MeasureTheory.volume abs n
          archimedeanGaussian archimedeanGaussian (fun _ ↦ 1) (fun _ ↦ 1) R₀ Rₙ)
        (halfPlane (n : ℝ)) :=
  not_exists_entire_extension_of_nonzero_residue (M := 1) (MDual := 1) hn hR
    hasRapidNormDecay_archimedeanGaussian hasRapidNormDecay_archimedeanGaussian
    aestronglyMeasurable_const (fun _ ↦ by norm_num)
    aestronglyMeasurable_const (fun _ ↦ by norm_num)

/-- Measurable equivalence `ℝ ≃ᵐ Set.Ioi (0 : ℝ)` via `u ↦ exp u` and `x ↦ log x`. -/
@[expose]
noncomputable def expMeasEquiv : ℝ ≃ᵐ Set.Ioi (0 : ℝ) where
  toFun u := ⟨Real.exp u, Real.exp_pos u⟩
  invFun x := Real.log (x : ℝ)
  left_inv u := Real.log_exp u
  right_inv x := Subtype.ext (Real.exp_log x.2)
  measurable_toFun := Real.measurable_exp.subtype_mk
  measurable_invFun := Real.measurable_log.comp continuous_subtype_val.measurable

/-- Multiplicative Haar measure `dx / x` on `Set.Ioi (0 : ℝ)` realized as the pushforward of
Lebesgue measure on `ℝ` along `expMeasEquiv`. -/
@[expose]
noncomputable def mulHaarPos : Measure (Set.Ioi (0 : ℝ)) :=
  Measure.map expMeasEquiv MeasureTheory.volume

/-- Canonical positive norm map `x ↦ (x : ℝ)` on `Set.Ioi (0 : ℝ)`. -/
@[expose]
def posNorm (x : Set.Ioi (0 : ℝ)) : ℝ := (x : ℝ)

/-- Measurable inversion `x ↦ x⁻¹` on `Set.Ioi (0 : ℝ)`. -/
@[expose]
noncomputable def posInv : Set.Ioi (0 : ℝ) ≃ᵐ Set.Ioi (0 : ℝ) where
  toFun x := ⟨(x : ℝ)⁻¹, inv_pos.mpr x.2⟩
  invFun x := ⟨(x : ℝ)⁻¹, inv_pos.mpr x.2⟩
  left_inv x := Subtype.ext (inv_inv (x : ℝ))
  right_inv x := Subtype.ext (inv_inv (x : ℝ))
  measurable_toFun := continuous_subtype_val.measurable.inv.subtype_mk
  measurable_invFun := continuous_subtype_val.measurable.inv.subtype_mk

/-- `posInv` inverts `posNorm` at every point of `Set.Ioi (0 : ℝ)`. -/
@[simp]
theorem posNorm_posInv (x : Set.Ioi (0 : ℝ)) : posNorm (posInv x) = (posNorm x)⁻¹ := rfl

/-- `posNorm` is strictly positive everywhere on `Set.Ioi (0 : ℝ)`. -/
theorem posNorm_pos (x : Set.Ioi (0 : ℝ)) : 0 < posNorm x := x.2

/-- `posInv` preserves the multiplicative Haar measure `mulHaarPos`. -/
theorem measurePreserving_posInv : MeasurePreserving posInv mulHaarPos mulHaarPos := by
  refine ⟨posInv.measurable, ?_⟩
  dsimp [mulHaarPos]
  rw [Measure.map_map posInv.measurable expMeasEquiv.measurable]
  have hcomp : posInv ∘ expMeasEquiv = expMeasEquiv ∘ Neg.neg := by
    funext u
    apply Subtype.ext
    change (Real.exp u)⁻¹ = Real.exp (-u)
    exact (Real.exp_neg u).symm
  rw [hcomp, ← Measure.map_map expMeasEquiv.measurable measurable_neg]
  rw [(Measure.measurePreserving_neg MeasureTheory.volume).map_eq]

/-- The unit-norm singleton `{x | posNorm x = 1}` has measure zero under `mulHaarPos`. -/
theorem mulHaarPos_unit_eq_zero :
    mulHaarPos {x : Set.Ioi (0 : ℝ) | posNorm x = 1} = 0 := by
  dsimp [mulHaarPos]
  have hmeas_set : MeasurableSet {x : Set.Ioi (0 : ℝ) | posNorm x = 1} :=
    measurableSet_eq_fun continuous_subtype_val.measurable measurable_const
  rw [Measure.map_apply expMeasEquiv.measurable hmeas_set]
  have hpre : expMeasEquiv ⁻¹' {x : Set.Ioi (0 : ℝ) | posNorm x = 1} = ({0} : Set ℝ) := by
    ext u
    simp [expMeasEquiv, posNorm]
  rw [hpre]
  exact measure_singleton (0 : ℝ)

/-- Self-dual Bessel-type cuspidal Gaussian kernel `x ↦ x^{-n/2} exp (-π (x² + x⁻²))` on
`Set.Ioi (0 : ℝ)`, satisfying exact theta inversion of weight `n` with zero singular residues. -/
@[expose]
noncomputable def cuspidalGaussianKernel (n : ℕ) (x : Set.Ioi (0 : ℝ)) : ℂ :=
  normPower (posNorm x) (-((n : ℂ) / 2)) *
    Complex.exp (-(Real.pi : ℂ) * ((posNorm x : ℂ) ^ 2 + ((posNorm x : ℂ)⁻¹) ^ 2))

/-- Exact pointwise theta-inversion identity for `cuspidalGaussianKernel n` under `posInv`. -/
theorem cuspidalGaussianKernel_theta_inversion (n : ℕ) (x : Set.Ioi (0 : ℝ)) :
    cuspidalGaussianKernel n x =
      normPower (posNorm x) (-(n : ℂ)) * cuspidalGaussianKernel n (posInv x) := by
  have hx_pos : 0 < posNorm x := x.2
  dsimp [cuspidalGaussianKernel]
  rw [normPower_inv hx_pos, neg_neg, Complex.ofReal_inv, inv_inv]
  rw [← mul_assoc, ← normPower_add]
  have hexp_eq : -(n : ℂ) + (n : ℂ) / 2 = -((n : ℂ) / 2) := by ring
  rw [hexp_eq]
  congr 2
  ring

/-- `cuspidalGaussianKernel n` satisfies `HasRapidNormDecay` on `(Set.Ioi 0, mulHaarPos)` with
norm `posNorm`. -/
theorem hasRapidNormDecay_cuspidalGaussianKernel (n : ℕ) :
    HasRapidNormDecay mulHaarPos posNorm (cuspidalGaussianKernel n) := by
  have hN_meas : Measurable posNorm := continuous_subtype_val.measurable
  have hK_cont : Continuous (cuspidalGaussianKernel n) := by
    have hlog : Continuous (fun x : Set.Ioi (0 : ℝ) ↦
        (-((n : ℂ) / 2)) * (Real.log (posNorm x) : ℂ)) :=
      continuous_const.mul
        (Complex.continuous_ofReal.comp
          (Real.continuousOn_log.comp_continuous continuous_subtype_val (fun x ↦ x.2.ne')))
    have hc : Continuous (fun x : Set.Ioi (0 : ℝ) ↦ (posNorm x : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_subtype_val
    have hinv : Continuous (fun x : Set.Ioi (0 : ℝ) ↦ (posNorm x : ℂ)⁻¹) :=
      hc.inv₀ (fun x ↦ Complex.ofReal_ne_zero.mpr x.2.ne')
    exact (Complex.continuous_exp.comp hlog).mul
      (Complex.continuous_exp.comp (continuous_const.mul ((hc.pow 2).add (hinv.pow 2))))
  rw [hasRapidNormDecay_iff]
  refine ⟨hN_meas, hK_cont.aestronglyMeasurable, fun B ↦ ?_⟩
  have hmp_exp : MeasurePreserving expMeasEquiv MeasureTheory.volume mulHaarPos :=
    ⟨expMeasEquiv.measurable, rfl⟩
  have hpre_up : expMeasEquiv ⁻¹' (upperRegion posNorm) = Set.Ici (0 : ℝ) := by
    ext u
    simp [expMeasEquiv, posNorm]
  rw [← (hmp_exp.integrableOn_comp_preimage expMeasEquiv.measurableEmbedding), hpre_up]
  let c : ℝ := Real.exp (B ^ 2 / (4 * Real.pi))
  have hdom_Ici : IntegrableOn
      (fun u : ℝ ↦ c * Real.exp (-Real.pi * (u - B / (2 * Real.pi)) ^ 2))
      (Set.Ici 0) MeasureTheory.volume :=
    (((integrable_exp_neg_mul_sq Real.pi_pos).comp_sub_right
      (B / (2 * Real.pi))).const_mul c).integrableOn
  have hmeas_pull : Measurable
      (fun u : ℝ ↦ ‖cuspidalGaussianKernel n (expMeasEquiv u)‖ *
        (posNorm (expMeasEquiv u)) ^ B) :=
    (hK_cont.norm.measurable.comp expMeasEquiv.measurable).mul
      ((hN_meas.comp expMeasEquiv.measurable).pow_const B)
  refine hdom_Ici.mono' hmeas_pull.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
  dsimp only [Function.comp_def]
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hexp_ge1 : 1 ≤ Real.exp u := Real.one_le_exp hu
  have hnorm_K : ‖cuspidalGaussianKernel n (expMeasEquiv u)‖ ≤ Real.exp (-Real.pi * u ^ 2) := by
    dsimp [cuspidalGaussianKernel, expMeasEquiv, posNorm]
    rw [norm_mul, norm_normPower hexp_pos]
    have hre_neg : (-((n : ℂ) / 2)).re ≤ 0 := by
      simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.natCast_re]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
      linarith
    have hrpow_le1 : (Real.exp u) ^ (-((n : ℂ) / 2)).re ≤ 1 := by
      calc
        (Real.exp u) ^ (-((n : ℂ) / 2)).re ≤ (Real.exp u) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hexp_ge1 hre_neg
        _ = 1 := Real.rpow_zero _
    have hcexp_eq :
        Complex.exp (-(Real.pi : ℂ) * ((Real.exp u : ℂ) ^ 2 + ((Real.exp u : ℂ)⁻¹) ^ 2)) =
          ((Real.exp (-Real.pi * ((Real.exp u) ^ 2 + ((Real.exp u)⁻¹) ^ 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      push_cast
      ring
    rw [hcexp_eq, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hu_le_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hsq_le : u ^ 2 ≤ (Real.exp u) ^ 2 + ((Real.exp u)⁻¹) ^ 2 := by
      have h1 : u ^ 2 ≤ (Real.exp u) ^ 2 := pow_le_pow_left₀ hu hu_le_exp 2
      have h2 : 0 ≤ ((Real.exp u)⁻¹) ^ 2 := sq_nonneg _
      linarith
    have hexp_bound :
        Real.exp (-Real.pi * ((Real.exp u) ^ 2 + ((Real.exp u)⁻¹) ^ 2)) ≤
          Real.exp (-Real.pi * u ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [Real.pi_pos, hsq_le]
    calc
      (Real.exp u) ^ (-((n : ℂ) / 2)).re *
          Real.exp (-Real.pi * ((Real.exp u) ^ 2 + ((Real.exp u)⁻¹) ^ 2))
          ≤ 1 * Real.exp (-Real.pi * u ^ 2) :=
        mul_le_mul hrpow_le1 hexp_bound (Real.exp_pos _).le zero_le_one
      _ = Real.exp (-Real.pi * u ^ 2) := one_mul _
  have hrpow_u : (posNorm (expMeasEquiv u)) ^ B = Real.exp (B * u) := by
    dsimp [expMeasEquiv, posNorm]
    rw [Real.rpow_def_of_pos hexp_pos, Real.log_exp, mul_comm]
  have hnonneg :
      0 ≤ ‖cuspidalGaussianKernel n (expMeasEquiv u)‖ * (posNorm (expMeasEquiv u)) ^ B :=
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hexp_pos.le B)
  rw [Real.norm_of_nonneg hnonneg, hrpow_u]
  have hquad_id :
      Real.exp (-Real.pi * u ^ 2) * Real.exp (B * u) =
        c * Real.exp (-Real.pi * (u - B / (2 * Real.pi)) ^ 2) := by
    dsimp [c]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  calc
    ‖cuspidalGaussianKernel n (expMeasEquiv u)‖ * Real.exp (B * u)
        ≤ Real.exp (-Real.pi * u ^ 2) * Real.exp (B * u) :=
          mul_le_mul_of_nonneg_right hnorm_K (Real.exp_pos _).le
    _ = c * Real.exp (-Real.pi * (u - B / (2 * Real.pi)) ^ 2) := hquad_id

/-- Unconditional agreement on `(Set.Ioi 0, mulHaarPos)` between `globalZetaIntegral` and the
entire extension `completedZetaExt` for `cuspidalGaussianKernel n`. -/
theorem globalZetaIntegral_cuspidalGaussian_eq_completedZetaExt (n : ℕ) (s : ℂ) :
    globalZetaIntegral mulHaarPos posNorm (cuspidalGaussianKernel n) (fun _ ↦ 1) s =
      completedZetaExt mulHaarPos posNorm n
        (cuspidalGaussianKernel n) (cuspidalGaussianKernel n) (fun _ ↦ 1) (fun _ ↦ 1) s := by
  refine globalZetaIntegral_eq_completedZetaExt_of_theta_inversion (M := 1) (MDual := 1)
    posInv measurePreserving_posInv
    (fun x _ ↦ posNorm_posInv x)
    (fun x _ ↦ posNorm_pos x)
    mulHaarPos_unit_eq_zero
    (hasRapidNormDecay_cuspidalGaussianKernel n)
    (hasRapidNormDecay_cuspidalGaussianKernel n)
    aestronglyMeasurable_const (fun _ ↦ by norm_num)
    aestronglyMeasurable_const (fun _ ↦ by norm_num)
    (fun x _ ↦ ?_) s
  simpa using cuspidalGaussianKernel_theta_inversion n x

/-- Non-vanishing of the cuspidal Gaussian completed zeta integral at `s = (n : ℂ) / 2`, confirming
that the self-dual cuspidal witness is a genuinely non-zero entire function on `ℂ`. -/
theorem completedZetaExt_cuspidalGaussianKernel_ne_zero (n : ℕ) :
    completedZetaExt mulHaarPos posNorm n
      (cuspidalGaussianKernel n) (cuspidalGaussianKernel n)
      (fun _ ↦ 1) (fun _ ↦ 1) ((n : ℂ) / 2) ≠ 0 := by
  let s₀ : ℂ := (n : ℂ) / 2
  have hsub : (n : ℂ) - s₀ = s₀ := by
    dsimp [s₀]
    ring
  have hmp_exp : MeasurePreserving expMeasEquiv MeasureTheory.volume mulHaarPos :=
    ⟨expMeasEquiv.measurable, rfl⟩
  have hpre_up : expMeasEquiv ⁻¹' (upperRegion posNorm) = Set.Ici (0 : ℝ) := by
    ext u
    simp [expMeasEquiv, posNorm]
  have h_int : IntegrableOn
      (fun x ↦ cuspidalGaussianKernel n x * (1 : ℂ) * normPower (posNorm x) s₀)
      (upperRegion posNorm) mulHaarPos :=
    integrableOn_upperZetaIntegrand (M := 1) (hasRapidNormDecay_cuspidalGaussianKernel n)
      aestronglyMeasurable_const (fun _ ↦ by norm_num) s₀
  let g : ℝ → ℝ := fun u ↦ Real.exp (-Real.pi * ((Real.exp u) ^ 2 + ((Real.exp u)⁻¹) ^ 2))
  have hpull_pt : ∀ u : ℝ,
      cuspidalGaussianKernel n (expMeasEquiv u) * 1 *
        normPower (posNorm (expMeasEquiv u)) s₀ = ((g u : ℝ) : ℂ) := by
    intro u
    dsimp [cuspidalGaussianKernel, expMeasEquiv, posNorm, s₀, g]
    rw [mul_one, mul_comm (normPower _ _), mul_assoc, ← normPower_add]
    have hzero : -((n : ℂ) / 2) + (n : ℂ) / 2 = 0 := by ring
    rw [hzero, normPower_zero_right, mul_one, Complex.ofReal_exp]
    push_cast
    ring
  have hc : IntegrableOn
      (fun u : ℝ ↦ cuspidalGaussianKernel n (expMeasEquiv u) * 1 *
        normPower (posNorm (expMeasEquiv u)) s₀)
      (Set.Ici (0 : ℝ)) MeasureTheory.volume := by
    rw [← hpre_up]
    exact (hmp_exp.integrableOn_comp_preimage expMeasEquiv.measurableEmbedding).mpr h_int
  have hre_pull :
      (upperZetaIntegral mulHaarPos posNorm (cuspidalGaussianKernel n) (fun _ ↦ 1) s₀).re =
        ∫ u in Set.Ici (0 : ℝ), g u := by
    rw [upperZetaIntegral_comp_equiv expMeasEquiv hmp_exp, hpre_up,
      ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hc]
    refine setIntegral_congr_fun measurableSet_Ici (fun u _ ↦ ?_)
    change (cuspidalGaussianKernel n (expMeasEquiv u) * 1 *
      normPower (posNorm (expMeasEquiv u)) s₀).re = g u
    rw [hpull_pt u, Complex.ofReal_re]
  have hg_int : IntegrableOn g (Set.Ici (0 : ℝ)) MeasureTheory.volume := by
    have hre_int : IntegrableOn
        (fun u : ℝ ↦
          Complex.reCLM (cuspidalGaussianKernel n (expMeasEquiv u) * 1 *
            normPower (posNorm (expMeasEquiv u)) s₀))
        (Set.Ici (0 : ℝ)) MeasureTheory.volume :=
      Complex.reCLM.integrable_comp hc
    refine IntegrableOn.congr_fun hre_int (fun u _ ↦ ?_) measurableSet_Ici
    change (cuspidalGaussianKernel n (expMeasEquiv u) * 1 *
      normPower (posNorm (expMeasEquiv u)) s₀).re = g u
    rw [hpull_pt u, Complex.ofReal_re]
  have h_ae_nonneg : (0 : ℝ → ℝ) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))] g :=
    Eventually.of_forall (fun _ ↦ (Real.exp_pos _).le)
  have hmono_set : (∫ u in Set.Icc (0 : ℝ) 1, g u) ≤ ∫ u in Set.Ici (0 : ℝ), g u :=
    setIntegral_mono_set hg_int h_ae_nonneg (Eventually.of_forall (fun _ hu ↦ hu.1))
  let c₀ : ℝ := Real.exp (-Real.pi * ((Real.exp 1) ^ 2 + 1))
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ c₀) (Set.Icc (0 : ℝ) 1) MeasureTheory.volume := by
    rw [integrableOn_const_iff]
    right
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hlow_pt : ∀ u ∈ Set.Icc (0 : ℝ) 1, c₀ ≤ g u := by
    intro u hu
    have hsq₁ : (Real.exp u) ^ 2 ≤ (Real.exp 1) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos u).le (Real.exp_le_exp.mpr hu.2) 2
    have hinv_le1 : (Real.exp u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_exp hu.1)
    have hsq₂ : ((Real.exp u)⁻¹) ^ 2 ≤ 1 := by
      calc
        ((Real.exp u)⁻¹) ^ 2 ≤ (1 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos u).le) hinv_le1 2
        _ = 1 := one_pow 2
    dsimp [c₀, g]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [Real.pi_pos, hsq₁, hsq₂]
  have hmono_pt : (∫ _ in Set.Icc (0 : ℝ) 1, c₀) ≤ ∫ u in Set.Icc (0 : ℝ) 1, g u :=
    setIntegral_mono_on hconst_int (hg_int.mono_set (fun _ hu ↦ hu.1)) measurableSet_Icc hlow_pt
  have hval : (∫ _ in Set.Icc (0 : ℝ) 1, c₀) = c₀ := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one]
    norm_num
  have hre_pos :
      0 < (upperZetaIntegral mulHaarPos posNorm (cuspidalGaussianKernel n) (fun _ ↦ 1) s₀).re := by
    rw [hre_pull]
    linarith
  intro hzero
  have hre_tot :
      (completedZetaExt mulHaarPos posNorm n
        (cuspidalGaussianKernel n) (cuspidalGaussianKernel n)
        (fun _ ↦ 1) (fun _ ↦ 1) s₀).re = 0 := by
    rw [hzero, Complex.zero_re]
  rw [completedZetaExt_def, hsub, Complex.add_re] at hre_tot
  linarith [hre_pos]

end CuspidalAndPoleWitnesses

end PaperLib.GodementJacquet.MellinContinuation

end
