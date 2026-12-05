/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Sets.Opens

/-!
# Complex Linear ODEs on Star-Shaped Domains

This module develops global existence, uniqueness, analytic continuation, and finite-dimensionality
for first-order holomorphic linear ODE systems `y'(z) = A(z) y(z)` (and `m`-th order scalar linear
ODEs via their companion system) on star-shaped open subsets of `ℂ`.

## Main definitions and results

* `PaperLib.Hypergeometric.IsStarShapedAt`: an open subset `Ω ⊆ ℂ` is star-shaped at `z₀ ∈ Ω`.
* `PaperLib.Hypergeometric.LinearODESol`: the `ℂ`-vector space of holomorphic solutions `y` on `Ω`
  to `y'(z) = A(z) *ᵥ y(z)`, normalized to vanish outside `Ω`.
* `PaperLib.Hypergeometric.LinearODESol.evalEquiv`: for any open star-shaped domain `(Ω, z₀)` and
  holomorphic matrix `A` on `Ω`, evaluation at `z₀` is a `ℂ`-linear equivalence
  `LinearODESol Ω A ≃ₗ[ℂ] (Fin m → ℂ)`.
* `PaperLib.Hypergeometric.LinearODESol.restrictEquiv`: restriction from a star-shaped open domain
  `Ω` to any star-shaped open subset `U ⊆ Ω` is a `ℂ`-linear equivalence
  `LinearODESol Ω A ≃ₗ[ℂ] LinearODESol U A` (global analytic continuation).
* `PaperLib.Hypergeometric.odeCompanionMatrix` and `PaperLib.Hypergeometric.LinearODESol.ofScalar`:
  correspondence between scalar `m`-th order linear ODEs and their companion first-order systems.

## References

* E. A. Coddington and N. Levinson, *Theory of Ordinary Differential Equations*, McGraw-Hill,
  New York, 1955, Chapter 3.
* E. Hille, *Ordinary Differential Equations in the Complex Domain*, John Wiley & Sons,
  New York, 1976, Chapter 2.
-/

public section

open Set Metric Filter MeasureTheory
open scoped Matrix

namespace PaperLib.Hypergeometric

/-- A subset `Ω ⊆ ℂ` is star-shaped at `z₀` if `z₀ ∈ Ω` and the closed segment `[z₀, z]` lies in
`Ω` for every `z ∈ Ω`. -/
@[expose] def IsStarShapedAt (Ω : Set ℂ) (z₀ : ℂ) : Prop :=
  z₀ ∈ Ω ∧ ∀ z ∈ Ω, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → z₀ + (t : ℂ) * (z - z₀) ∈ Ω

/-- A convex set containing `z₀` is star-shaped at `z₀`. -/
lemma IsStarShapedAt.of_convex {Ω : Set ℂ} (hconv : Convex ℝ Ω) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    IsStarShapedAt Ω z₀ := by
  refine ⟨hz₀, fun z hz t ht0 ht1 ↦ ?_⟩
  have hmem := hconv hz₀ hz (sub_nonneg.mpr ht1) ht0 (by ring)
  have heq : (1 - t) • z₀ + t • z = z₀ + (t : ℂ) * (z - z₀) := by
    simp only [Complex.real_smul]
    push_cast
    ring
  rwa [heq] at hmem

/-- A star-shaped set is path-connected, hence preconnected. -/
lemma IsStarShapedAt.isPreconnected {Ω : Set ℂ} {z₀ : ℂ} (hstar : IsStarShapedAt Ω z₀) :
    IsPreconnected Ω := by
  have hpc : IsPathConnected Ω := by
    refine ⟨z₀, hstar.1, fun z hz ↦ ?_⟩
    refine ⟨{
      toFun := fun t ↦ z₀ + ((t : ℝ) : ℂ) * (z - z₀)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }, fun t ↦ hstar.2 z hz t.1 t.2.1 t.2.2⟩
  exact hpc.isConnected.isPreconnected

/-- Entrywise holomorphicity of a matrix-valued function `A : ℂ → Matrix (Fin m) (Fin m) ℂ` on
`Ω`. -/
def MatrixDiffOn {m : ℕ} (A : ℂ → Matrix (Fin m) (Fin m) ℂ) (Ω : Set ℂ) : Prop :=
  ∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ A z i j) Ω

lemma MatrixDiffOn.mono {m : ℕ} {A : ℂ → Matrix (Fin m) (Fin m) ℂ} {U Ω : Set ℂ}
    (hA : MatrixDiffOn A Ω) (hU : U ⊆ Ω) : MatrixDiffOn A U :=
  fun i j ↦ (hA i j).mono hU

section Picard

private lemma exists_cone_ball {Ω : Set ℂ} {z₀ : ℂ} (hΩ : IsOpen Ω) (hstar : IsStarShapedAt Ω z₀)
    {w : ℂ} (hw : w ∈ Ω) :
    ∃ r > 0, ∀ z ∈ closedBall w r, ∀ t ∈ Icc (0 : ℝ) 1, z₀ + (t : ℂ) * (z - z₀) ∈ Ω := by
  let seg : Set ℂ := (fun t : ℝ ↦ z₀ + (t : ℂ) * (w - z₀)) '' Icc (0 : ℝ) 1
  have hseg_sub : seg ⊆ Ω := by
    rintro _ ⟨t, ht, rfl⟩
    exact hstar.2 w hw t ht.1 ht.2
  have hseg_compact : IsCompact seg :=
    isCompact_Icc.image (by fun_prop)
  obtain ⟨r, hr_pos, hr_sub⟩ := hseg_compact.exists_thickening_subset_open hΩ hseg_sub
  refine ⟨r / 2, half_pos hr_pos, fun z hz t ht ↦ ?_⟩
  apply hr_sub
  rw [Metric.mem_thickening_iff]
  refine ⟨z₀ + (t : ℂ) * (w - z₀), ⟨t, ht, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hsub : (z₀ + (t : ℂ) * (z - z₀)) - (z₀ + (t : ℂ) * (w - z₀)) = (t : ℂ) * (z - w) := by ring
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  have hzw : ‖z - w‖ ≤ r / 2 := by simpa [dist_eq_norm] using mem_closedBall.mp hz
  calc t * ‖z - w‖ ≤ 1 * (r / 2) := mul_le_mul ht.2 hzw (norm_nonneg _) zero_le_one
    _ < r := by linarith

private lemma exists_mulVec_bound_on_compact {m : ℕ} {A : ℂ → Matrix (Fin m) (Fin m) ℂ}
    {Ω K : Set ℂ} (hA : MatrixDiffOn A Ω) (hK : IsCompact K) (hKsub : K ⊆ Ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, ∀ v : Fin m → ℂ, ‖A z *ᵥ v‖ ≤ M * ‖v‖ := by
  have hcont : ∀ i j : Fin m, ContinuousOn (fun z ↦ ‖A z i j‖) K := fun i j ↦
    ((hA i j).continuousOn.mono hKsub).norm
  have hbdd : ∀ i j : Fin m, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ‖A z i j‖ ≤ C := by
    intro i j
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, fun _ h ↦ False.elim h⟩
    · obtain ⟨zₘ, hzₘ, hmax⟩ := hK.exists_isMaxOn hne (hcont i j)
      exact ⟨‖A zₘ i j‖, norm_nonneg _, fun z hz ↦ hmax hz⟩
  choose C hC_nn hC_le using hbdd
  let M : ℝ := ∑ i : Fin m, ∑ j : Fin m, C i j
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC_nn i j
  refine ⟨M, hM_nn, fun z hz v ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hM_nn (norm_nonneg v))]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j : Fin m, ‖A z i j * v j‖
      = ∑ j : Fin m, ‖A z i j‖ * ‖v j‖ := by simp only [norm_mul]
    _ ≤ ∑ j : Fin m, C i j * ‖v‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul (hC_le i j z hz) (norm_le_pi_norm v j) (norm_nonneg _) (hC_nn i j)
    _ = (∑ j : Fin m, C i j) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ M * ‖v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
        exact Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ hC_nn i' j)
          (Finset.mem_univ i)

private lemma mulVec_differentiableOn {m : ℕ} {A : ℂ → Matrix (Fin m) (Fin m) ℂ}
    {y : ℂ → Fin m → ℂ} {Ω : Set ℂ} (hA : MatrixDiffOn A Ω) (hy : DifferentiableOn ℂ y Ω) :
    DifferentiableOn ℂ (fun z ↦ A z *ᵥ y z) Ω := by
  rw [differentiableOn_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact DifferentiableOn.fun_sum fun j _ ↦
    (hA i j).mul ((differentiableOn_pi.mp hy) j)

private lemma hasDerivAt_comp_ofReal {m : ℕ} {y : ℂ → Fin m → ℂ} {γ : ℝ → ℂ}
    {y' : Fin m → ℂ} {v : ℂ} {t : ℝ}
    (hy : HasDerivAt y y' (γ t)) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s : ℝ ↦ y (γ s)) (v • y') t := by
  have hf := (hy.hasFDerivAt.restrictScalars ℝ).comp t hγ.hasFDerivAt
  rw [hasDerivAt_iff_hasFDerivAt]
  have hclm : ContinuousLinearMap.toSpanSingleton ℝ (v • y') =
      (ContinuousLinearMap.toSpanSingleton ℂ y').restrictScalars ℝ ∘L
        ContinuousLinearMap.toSpanSingleton ℝ v := by
    ext s
    simp
  rw [hclm]
  exact hf

/-- The `k`-th Picard iterate on a star-shaped domain centered at `z₀`. -/
private noncomputable def picardIter {m : ℕ} (A : ℂ → Matrix (Fin m) (Fin m) ℂ) (z₀ : ℂ)
    (y₀ : Fin m → ℂ) : ℕ → ℂ → Fin m → ℂ
  | 0, _ => y₀
  | k + 1, z =>
      ∫ t in (0 : ℝ)..1,
        (z - z₀) • (A (z₀ + (t : ℂ) * (z - z₀)) *ᵥ picardIter A z₀ y₀ k (z₀ + (t : ℂ) * (z - z₀)))

private lemma picardIter_differentiableOn {m : ℕ} {A : ℂ → Matrix (Fin m) (Fin m) ℂ}
    {Ω : Set ℂ} {z₀ : ℂ} (hΩ : IsOpen Ω) (hstar : IsStarShapedAt Ω z₀)
    (hA : MatrixDiffOn A Ω) (y₀ : Fin m → ℂ) :
    ∀ k : ℕ, DifferentiableOn ℂ (picardIter A z₀ y₀ k) Ω := by
  intro k
  induction k with
  | zero => exact differentiableOn_const y₀
  | succ k ih =>
    intro w hw
    obtain ⟨r, hr_pos, hr_cone⟩ := exists_cone_ball hΩ hstar hw
    let g : ℂ → Fin m → ℂ := fun u ↦ A u *ᵥ picardIter A z₀ y₀ k u
    have hg_diff : DifferentiableOn ℂ g Ω := mulVec_differentiableOn hA ih
    have hg_an : AnalyticOnNhd ℂ g Ω := (Complex.analyticOnNhd_iff_differentiableOn hΩ).mpr hg_diff
    have hg_cont : ContinuousOn g Ω := hg_diff.continuousOn
    have hg'_cont : ContinuousOn (deriv g) Ω := hg_an.deriv.continuousOn
    let F : ℂ → ℝ → Fin m → ℂ := fun z t ↦ (z - z₀) • g (z₀ + (t : ℂ) * (z - z₀))
    let u : Set ℂ := ball w r
    have hu_nhds : u ∈ nhds w := ball_mem_nhds w hr_pos
    have hcone_u : ∀ p ∈ u ×ˢ uIcc (0 : ℝ) 1, z₀ + (p.2 : ℂ) * (p.1 - z₀) ∈ Ω := by
      rintro ⟨z, t⟩ ⟨hz, ht⟩
      rw [uIcc_of_le zero_le_one] at ht
      exact hr_cone z (ball_subset_closedBall hz) t ht
    have hF1 : ContinuousOn F.uncurry (u ×ˢ uIcc (0 : ℝ) 1) := by
      have hmap : ContinuousOn (fun p : ℂ × ℝ ↦ z₀ + (p.2 : ℂ) * (p.1 - z₀))
          (u ×ˢ uIcc (0 : ℝ) 1) := by fun_prop
      have hcomp : ContinuousOn (fun p : ℂ × ℝ ↦ g (z₀ + (p.2 : ℂ) * (p.1 - z₀)))
          (u ×ˢ uIcc (0 : ℝ) 1) := hg_cont.comp hmap hcone_u
      have hsc : ContinuousOn (fun p : ℂ × ℝ ↦ p.1 - z₀) (u ×ˢ uIcc (0 : ℝ) 1) := by fun_prop
      exact hsc.smul hcomp
    have hF_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, ∀ z ∈ u,
        HasDerivAt (fun x ↦ F x t)
          (g (z₀ + (t : ℂ) * (z - z₀)) +
            ((z - z₀) * (t : ℂ)) • deriv g (z₀ + (t : ℂ) * (z - z₀))) z := by
      intro t ht z hz
      have hmem : z₀ + (t : ℂ) * (z - z₀) ∈ Ω := hcone_u ⟨z, t⟩ ⟨hz, ht⟩
      have hlin : HasDerivAt (fun x : ℂ ↦ z₀ + (t : ℂ) * (x - z₀)) (t : ℂ) z := by
        simpa using ((hasDerivAt_id z).sub_const z₀).const_mul (t : ℂ) |>.const_add z₀
      have hg_at : HasDerivAt g (deriv g (z₀ + (t : ℂ) * (z - z₀))) (z₀ + (t : ℂ) * (z - z₀)) :=
        (hg_diff.differentiableAt (hΩ.mem_nhds hmem)).hasDerivAt
      have hcomp : HasDerivAt (fun x : ℂ ↦ g (z₀ + (t : ℂ) * (x - z₀)))
          ((t : ℂ) • deriv g (z₀ + (t : ℂ) * (z - z₀))) z :=
        show HasDerivAt (g ∘ fun x : ℂ ↦ z₀ + (t : ℂ) * (x - z₀)) _ z from hg_at.scomp z hlin
      have hsmul := ((hasDerivAt_id z).sub_const z₀).smul hcomp
      change HasDerivAt (fun x ↦ F x t) _ z at hsmul
      simpa only [id_eq, one_smul, smul_smul, add_comm] using hsmul
    have hF2 : ∀ t ∈ uIcc (0 : ℝ) 1, DifferentiableOn ℂ (fun x ↦ F x t) u := fun t ht z hz ↦
      (hF_deriv t ht z hz).differentiableAt.differentiableWithinAt
    have hF3 : ContinuousOn (fun p : ℂ × ℝ ↦ fderiv ℂ (fun y ↦ F y p.2) p.1)
        (u ×ˢ uIcc (0 : ℝ) 1) := by
      have heq : EqOn (fun p : ℂ × ℝ ↦ fderiv ℂ (fun y ↦ F y p.2) p.1)
          (fun p : ℂ × ℝ ↦
            (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
              (g (z₀ + (p.2 : ℂ) * (p.1 - z₀)) +
                ((p.1 - z₀) * (p.2 : ℂ)) • deriv g (z₀ + (p.2 : ℂ) * (p.1 - z₀)))))
          (u ×ˢ uIcc (0 : ℝ) 1) := by
        rintro ⟨z, t⟩ ⟨hz, ht⟩
        exact (hF_deriv t ht z hz).hasFDerivAt.fderiv
      refine ContinuousOn.congr ?_ heq
      have hmap : ContinuousOn (fun p : ℂ × ℝ ↦ z₀ + (p.2 : ℂ) * (p.1 - z₀))
          (u ×ˢ uIcc (0 : ℝ) 1) := by fun_prop
      have h1 : ContinuousOn (fun p : ℂ × ℝ ↦ g (z₀ + (p.2 : ℂ) * (p.1 - z₀)))
          (u ×ˢ uIcc (0 : ℝ) 1) := hg_cont.comp hmap hcone_u
      have h2 : ContinuousOn (fun p : ℂ × ℝ ↦ deriv g (z₀ + (p.2 : ℂ) * (p.1 - z₀)))
          (u ×ˢ uIcc (0 : ℝ) 1) := hg'_cont.comp hmap hcone_u
      have hsc : ContinuousOn (fun p : ℂ × ℝ ↦ (p.1 - z₀) * (p.2 : ℂ))
          (u ×ˢ uIcc (0 : ℝ) 1) := by fun_prop
      have h3 : ContinuousOn (fun p : ℂ × ℝ ↦
          g (z₀ + (p.2 : ℂ) * (p.1 - z₀)) +
            ((p.1 - z₀) * (p.2 : ℂ)) • deriv g (z₀ + (p.2 : ℂ) * (p.1 - z₀)))
          (u ×ˢ uIcc (0 : ℝ) 1) := h1.add (hsc.smul h2)
      exact (ContinuousLinearMap.smulRightL ℂ ℂ (Fin m → ℂ) 1).continuous.comp_continuousOn h3
    have hfderiv := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (μ := volume) hu_nhds hF1 hF2 hF3
    exact hfderiv.differentiableAt.differentiableWithinAt

private lemma picardIter_norm_le {m : ℕ} {A : ℂ → Matrix (Fin m) (Fin m) ℂ}
    {z₀ : ℂ} (y₀ : Fin m → ℂ) {M : ℝ} (hM : 0 ≤ M) {z : ℂ}
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : Fin m → ℂ,
      ‖A (z₀ + (t : ℂ) * (z - z₀)) *ᵥ v‖ ≤ M * ‖v‖) :
    ∀ k : ℕ, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖picardIter A z₀ y₀ k (z₀ + (s : ℂ) * (z - z₀))‖ ≤
        ‖y₀‖ * (M * ‖z - z₀‖ * s) ^ k / (k.factorial : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro s _
    simp [picardIter]
  | succ k ih =>
    intro s hs
    have hnorm_step : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖((s : ℂ) * (z - z₀)) •
          (A (z₀ + ((t * s : ℝ) : ℂ) * (z - z₀)) *ᵥ
            picardIter A z₀ y₀ k (z₀ + ((t * s : ℝ) : ℂ) * (z - z₀)))‖ ≤
          (‖y₀‖ * (M * ‖z - z₀‖ * s) ^ (k + 1) / (k.factorial : ℝ)) * t ^ k := by
      intro t ht
      have hts : t * s ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg ht.1 hs.1, (mul_le_mul ht.2 hs.2 hs.1 zero_le_one).trans_eq (mul_one 1)⟩
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      have h1 := hbound (t * s) hts (picardIter A z₀ y₀ k (z₀ + ((t * s : ℝ) : ℂ) * (z - z₀)))
      have h2 := ih (t * s) hts
      have h3 : (s * ‖z - z₀‖) * ‖A (z₀ + ((t * s : ℝ) : ℂ) * (z - z₀)) *ᵥ
          picardIter A z₀ y₀ k (z₀ + ((t * s : ℝ) : ℂ) * (z - z₀))‖ ≤
          (s * ‖z - z₀‖) * (M * (‖y₀‖ * (M * ‖z - z₀‖ * (t * s)) ^ k / (k.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hM))
          (mul_nonneg hs.1 (norm_nonneg _))
      refine h3.trans_eq ?_
      have hpow : (M * ‖z - z₀‖ * (t * s)) ^ k = (M * ‖z - z₀‖ * s) ^ k * t ^ k := by
        rw [← mul_pow]; congr 1; ring
      rw [hpow, pow_succ]
      ring
    have heq_iter : picardIter A z₀ y₀ (k + 1) (z₀ + (s : ℂ) * (z - z₀)) =
        ∫ t in (0 : ℝ)..1, ((s : ℂ) * (z - z₀)) •
          (A (z₀ + ((t * s : ℝ) : ℂ) * (z - z₀)) *ᵥ
            picardIter A z₀ y₀ k (z₀ + ((t * s : ℝ) : ℂ) * (z - z₀))) := by
      simp only [picardIter, add_sub_cancel_left]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have harg : z₀ + (t : ℂ) * ((s : ℂ) * (z - z₀)) = z₀ + ((t * s : ℝ) : ℂ) * (z - z₀) := by
        push_cast; ring
      rw [harg]
    rw [heq_iter]
    have hg_cont : Continuous (fun t : ℝ ↦
        (‖y₀‖ * (M * ‖z - z₀‖ * s) ^ (k + 1) / (k.factorial : ℝ)) * t ^ k) := by fun_prop
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le
      (μ := volume) (a := (0 : ℝ)) (b := 1) zero_le_one
      (f := fun t : ℝ ↦ ((s : ℂ) * (z - z₀)) •
        (A (z₀ + ((t * s : ℝ) : ℂ) * (z - z₀)) *ᵥ
          picardIter A z₀ y₀ k (z₀ + ((t * s : ℝ) : ℂ) * (z - z₀))))
      (g := fun t : ℝ ↦ (‖y₀‖ * (M * ‖z - z₀‖ * s) ^ (k + 1) / (k.factorial : ℝ)) * t ^ k)
      (ae_of_all _ fun t ht ↦ hnorm_step t ⟨ht.1.le, ht.2⟩)
      (hg_cont.intervalIntegrable (μ := volume) 0 1)
    refine hint_le.trans ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
      one_pow, sub_zero]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk_ne, hk1_ne]
    exact le_rfl

/-- Global existence of a holomorphic solution on a star-shaped open set `(Ω, z₀)` with prescribed
initial value `y₀` at `z₀`. -/
theorem exists_holomorphic_ode_sol {m : ℕ} {A : ℂ → Matrix (Fin m) (Fin m) ℂ}
    {Ω : Set ℂ} {z₀ : ℂ} (hΩ : IsOpen Ω) (hstar : IsStarShapedAt Ω z₀)
    (hA : MatrixDiffOn A Ω) (y₀ : Fin m → ℂ) :
    ∃ y : ℂ → Fin m → ℂ, DifferentiableOn ℂ y Ω ∧ y z₀ = y₀ ∧
      ∀ z ∈ Ω, deriv y z = A z *ᵥ y z := by
  let y : ℂ → Fin m → ℂ := fun z ↦ ∑' k : ℕ, picardIter A z₀ y₀ k z
  have hy_ball : ∀ w ∈ Ω, ∃ r > 0, ∃ M ≥ 0, ∃ R ≥ 0,
      (∀ z ∈ closedBall w r, ∀ t ∈ Icc (0 : ℝ) 1, z₀ + (t : ℂ) * (z - z₀) ∈ Ω) ∧
      (∀ z ∈ closedBall w r, ‖z - z₀‖ ≤ R) ∧
      (∀ z ∈ closedBall w r, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : Fin m → ℂ,
        ‖A (z₀ + (t : ℂ) * (z - z₀)) *ᵥ v‖ ≤ M * ‖v‖) := by
    intro w hw
    obtain ⟨r, hr_pos, hr_cone⟩ := exists_cone_ball hΩ hstar hw
    let K : Set ℂ :=
      (fun p : ℂ × ℝ ↦ z₀ + (p.2 : ℂ) * (p.1 - z₀)) '' (closedBall w r ×ˢ Icc (0 : ℝ) 1)
    have hK_comp : IsCompact K :=
      ((isCompact_closedBall w r).prod isCompact_Icc).image (by fun_prop)
    have hK_sub : K ⊆ Ω := by
      rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      exact hr_cone z hz t ht
    obtain ⟨M, hM_nn, hM_le⟩ := exists_mulVec_bound_on_compact hA hK_comp hK_sub
    let R : ℝ := ‖w - z₀‖ + r
    have hR_nn : 0 ≤ R := by positivity
    refine ⟨r, hr_pos, M, hM_nn, R, hR_nn, hr_cone, fun z hz ↦ ?_, fun z hz t ht v ↦ ?_⟩
    · have hzw : ‖z - w‖ ≤ r := by simpa [dist_eq_norm] using mem_closedBall.mp hz
      calc ‖z - z₀‖ = ‖(z - w) + (w - z₀)‖ := by ring_nf
        _ ≤ ‖z - w‖ + ‖w - z₀‖ := norm_add_le _ _
        _ ≤ r + ‖w - z₀‖ := by linarith
        _ = R := by ring
    · exact hM_le _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩ v
  have hy_diff : DifferentiableOn ℂ y Ω := by
    intro w hw
    obtain ⟨r, hr_pos, M, hM_nn, R, hR_nn, hr_cone, hR_le, hM_le⟩ := hy_ball w hw
    let u : ℕ → ℝ := fun k ↦ ‖y₀‖ * (M * R) ^ k / (k.factorial : ℝ)
    have hu_sum : Summable u := by
      have h1 : Summable fun k : ℕ ↦ (M * R) ^ k / (k.factorial : ℝ) :=
        Real.summable_pow_div_factorial (M * R)
      simpa [u, mul_div_assoc] using h1.mul_left ‖y₀‖
    have hbound : ∀ k : ℕ, ∀ z ∈ ball w r, ‖picardIter A z₀ y₀ k z‖ ≤ u k := by
      intro k z hz
      have h1 := picardIter_norm_le y₀ hM_nn
        (hM_le z (ball_subset_closedBall hz)) k 1 ⟨zero_le_one, le_rfl⟩
      simp only [Complex.ofReal_one, one_mul, add_sub_cancel, mul_one] at h1
      refine h1.trans ?_
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ (mul_nonneg hM_nn (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hR_le z (ball_subset_closedBall hz)) hM_nn) k
    have hdiff_ball : DifferentiableOn ℂ y (ball w r) :=
      Complex.differentiableOn_tsum_of_summable_norm hu_sum
        (fun k ↦ (picardIter_differentiableOn hΩ hstar hA y₀ k).mono fun z hz ↦ by
          simpa using hr_cone z (ball_subset_closedBall hz) 1 ⟨zero_le_one, le_rfl⟩)
        isOpen_ball hbound
    exact (hdiff_ball.differentiableAt (ball_mem_nhds w hr_pos)).differentiableWithinAt
  have hy_z0 : y z₀ = y₀ := by
    have hterm : ∀ k : ℕ, picardIter A z₀ y₀ k z₀ = if k = 0 then y₀ else 0 := by
      intro k
      cases k with
      | zero => simp [picardIter]
      | succ k => simp [picardIter]
    simp [y, hterm]
  have hy_volterra : ∀ z ∈ Ω, y z = y₀ +
      ∫ t in (0 : ℝ)..1,
        (z - z₀) • (A (z₀ + (t : ℂ) * (z - z₀)) *ᵥ y (z₀ + (t : ℂ) * (z - z₀))) := by
    intro z hz
    obtain ⟨r, hr_pos, M, hM_nn, R, hR_nn, hr_cone, hR_le, hM_le⟩ := hy_ball z hz
    have hbound_seg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : Fin m → ℂ,
        ‖A (z₀ + (t : ℂ) * (z - z₀)) *ᵥ v‖ ≤ M * ‖v‖ := hM_le z (mem_closedBall_self hr_pos.le)
    have hsum_z : Summable fun k : ℕ ↦ picardIter A z₀ y₀ k z := by
      refine Summable.of_norm_bounded
        (g := fun k : ℕ ↦ ‖y₀‖ * (M * ‖z - z₀‖) ^ k / (k.factorial : ℝ))
        (by
          simpa [mul_div_assoc] using
            (Real.summable_pow_div_factorial (M * ‖z - z₀‖)).mul_left ‖y₀‖)
        fun k ↦ ?_
      have h := picardIter_norm_le y₀ hM_nn hbound_seg k 1 ⟨zero_le_one, le_rfl⟩
      simpa using h
    have htsum_split : y z = y₀ + ∑' k : ℕ, picardIter A z₀ y₀ (k + 1) z := by
      dsimp only [y]
      rw [hsum_z.tsum_eq_zero_add]
      rfl
    rw [htsum_split]
    congr 1
    let F : ℕ → ℝ → Fin m → ℂ := fun k t ↦
      (z - z₀) • (A (z₀ + (t : ℂ) * (z - z₀)) *ᵥ picardIter A z₀ y₀ k (z₀ + (t : ℂ) * (z - z₀)))
    have hF_cont : ∀ k : ℕ, ContinuousOn (F k) (Icc (0 : ℝ) 1) := fun k ↦ by
      have hmap : ContinuousOn (fun t : ℝ ↦ z₀ + (t : ℂ) * (z - z₀)) (Icc (0 : ℝ) 1) := by fun_prop
      have hsub : MapsTo (fun t : ℝ ↦ z₀ + (t : ℂ) * (z - z₀)) (Icc (0 : ℝ) 1) Ω :=
        fun t ht ↦ hstar.2 z hz t ht.1 ht.2
      have hdiff_k := mulVec_differentiableOn hA (picardIter_differentiableOn hΩ hstar hA y₀ k)
      exact (hdiff_k.continuousOn.comp hmap hsub).const_smul (z - z₀)
    have hF_norm : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖F k t‖ ≤ ‖z - z₀‖ * M * (‖y₀‖ * (M * ‖z - z₀‖) ^ k / (k.factorial : ℝ)) := by
      intro k t ht
      dsimp only [F]
      rw [norm_smul]
      have h1 := hbound_seg t ht (picardIter A z₀ y₀ k (z₀ + (t : ℂ) * (z - z₀)))
      have h2 := picardIter_norm_le y₀ hM_nn hbound_seg k t ht
      have h3 : (M * ‖z - z₀‖ * t) ^ k ≤ (M * ‖z - z₀‖) ^ k :=
        pow_le_pow_left₀ (mul_nonneg (mul_nonneg hM_nn (norm_nonneg _)) ht.1)
          (mul_le_of_le_one_right (mul_nonneg hM_nn (norm_nonneg _)) ht.2) k
      have h4 : ‖y₀‖ * (M * ‖z - z₀‖ * t) ^ k / (k.factorial : ℝ) ≤
          ‖y₀‖ * (M * ‖z - z₀‖) ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
          (Nat.cast_nonneg _)
      calc ‖z - z₀‖ * ‖A (z₀ + (t : ℂ) * (z - z₀)) *ᵥ _‖
          ≤ ‖z - z₀‖ * (M * (‖y₀‖ * (M * ‖z - z₀‖) ^ k / (k.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (h2.trans h4) hM_nn))
              (norm_nonneg _)
        _ = ‖z - z₀‖ * M * (‖y₀‖ * (M * ‖z - z₀‖) ^ k / (k.factorial : ℝ)) := by ring
    have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioc (0 : ℝ) 1)) := fun k ↦
      (hF_cont k).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hF_sum : Summable fun k : ℕ ↦ ∫ t in Ioc (0 : ℝ) 1, ‖F k t‖ := by
      refine Summable.of_nonneg_of_le
        (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_)
        (by
          have h := (Real.summable_pow_div_factorial (M * ‖z - z₀‖)).mul_left (‖z - z₀‖ * M * ‖y₀‖)
          simpa [mul_div_assoc, mul_assoc] using h)
      have hle : ∫ t in Ioc (0 : ℝ) 1, ‖F k t‖ ≤
          ∫ _t in Ioc (0 : ℝ) 1,
            (‖z - z₀‖ * M * (‖y₀‖ * (M * ‖z - z₀‖) ^ k / (k.factorial : ℝ))) :=
        setIntegral_mono_on (hF_int k).norm (integrableOn_const (by simp)) measurableSet_Ioc
          fun t ht ↦ hF_norm k t (Ioc_subset_Icc_self ht)
      simpa [Real.volume_Ioc, mul_assoc, mul_div_assoc] using hle
    have hhasSum := hasSum_integral_of_summable_integral_norm hF_int hF_sum
    have htsum_eq : ∑' k : ℕ, ∫ t in (0 : ℝ)..1, F k t =
        ∫ t in (0 : ℝ)..1, ∑' k : ℕ, F k t := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      exact hhasSum.tsum_eq
    rw [show (∑' k : ℕ, picardIter A z₀ y₀ (k + 1) z) = ∑' k : ℕ, ∫ t in (0 : ℝ)..1, F k t from rfl,
      htsum_eq]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hsum_t : Summable fun k : ℕ ↦ picardIter A z₀ y₀ k (z₀ + (t : ℂ) * (z - z₀)) := by
      refine Summable.of_norm_bounded
        (g := fun k : ℕ ↦ ‖y₀‖ * (M * ‖z - z₀‖ * t) ^ k / (k.factorial : ℝ))
        (by simpa [mul_div_assoc] using
          (Real.summable_pow_div_factorial (M * ‖z - z₀‖ * t)).mul_left ‖y₀‖)
        fun k ↦ picardIter_norm_le y₀ hM_nn hbound_seg k t ht
    let L : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) :=
      ((z - z₀) • (A (z₀ + (t : ℂ) * (z - z₀))).mulVecLin).toContinuousLinearMap
    have hL : ∀ v : Fin m → ℂ, L v = (z - z₀) • (A (z₀ + (t : ℂ) * (z - z₀)) *ᵥ v) := fun _ ↦ rfl
    simpa [F, hL, y] using (L.map_tsum hsum_t).symm
  have hy_ode_ne : ∀ z ∈ Ω, z ≠ z₀ → deriv y z = A z *ᵥ y z := by
    intro z hz hzne
    let γ : ℝ → ℂ := fun s ↦ z₀ + (s : ℂ) * (z - z₀)
    let g : ℝ → Fin m → ℂ := fun s ↦ (z - z₀) • (A (γ s) *ᵥ y (γ s))
    have hray : ∀ s ∈ Icc (0 : ℝ) 1, y (γ s) = y₀ + ∫ u in (0 : ℝ)..s, g u := by
      intro s hs
      have hγs : γ s ∈ Ω := hstar.2 z hz s hs.1 hs.2
      rw [hy_volterra (γ s) hγs]
      congr 1
      have harg : ∀ t : ℝ, γ s - z₀ = (s : ℂ) * (z - z₀) := fun _ ↦ by dsimp [γ]; ring
      have hstep : ∫ t in (0 : ℝ)..1,
            (γ s - z₀) • (A (z₀ + (t : ℂ) * (γ s - z₀)) *ᵥ y (z₀ + (t : ℂ) * (γ s - z₀))) =
          s • ∫ t in (0 : ℝ)..1, g (s * t) := by
        rw [← intervalIntegral.integral_smul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        have h1 : z₀ + (t : ℂ) * (γ s - z₀) = γ (s * t) := by dsimp [γ]; push_cast; ring
        rw [h1, harg t]
        dsimp only [g]
        rw [← smul_smul, Complex.coe_smul]
      rw [hstep, intervalIntegral.smul_integral_comp_mul_left]
      simp
    have hγ_open : γ ⁻¹' Ω ∈ nhds (1 : ℝ) := by
      have hγ1 : γ 1 = z := by simp [γ]
      exact (show Continuous γ by fun_prop).continuousAt.preimage_mem_nhds (hγ1 ▸ hΩ.mem_nhds hz)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hγ_open
    have hg_cont_ray : ContinuousOn g (Icc (0 : ℝ) 1) := by
      have hmap : ContinuousOn γ (Icc (0 : ℝ) 1) := by fun_prop
      have hsub : MapsTo γ (Icc (0 : ℝ) 1) Ω := fun s hs ↦ hstar.2 z hz s hs.1 hs.2
      exact ((mulVec_differentiableOn hA hy_diff).continuousOn.comp hmap hsub).const_smul (z - z₀)
    have hcont_ball : ContinuousOn g (ball (1 : ℝ) δ) := by
      have hmap : ContinuousOn γ (ball (1 : ℝ) δ) := by fun_prop
      exact ((mulVec_differentiableOn hA hy_diff).continuousOn.comp hmap
        fun s hs ↦ hδ_sub hs).const_smul (z - z₀)
    have hg_cont_at1 : ContinuousAt g 1 := hcont_ball.continuousAt (ball_mem_nhds 1 hδ_pos)
    have hg_meas : StronglyMeasurableAtFilter g (nhds (1 : ℝ)) :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_ball hcont_ball 1 (mem_ball_self hδ_pos)
    have hRHS_deriv : HasDerivAt (fun s : ℝ ↦ y₀ + ∫ u in (0 : ℝ)..s, g u) (g 1) 1 := by
      have hftc := intervalIntegral.integral_hasDerivAt_right
        (hg_cont_ray.intervalIntegrable_of_Icc zero_le_one) hg_meas hg_cont_at1
      simpa using hftc.const_add y₀
    have hLHS_deriv : HasDerivAt (fun s : ℝ ↦ y (γ s)) ((z - z₀) • deriv y z) 1 := by
      have hy_at : HasDerivAt y (deriv y z) z :=
        (hy_diff.differentiableAt (hΩ.mem_nhds hz)).hasDerivAt
      have hγ_at : HasDerivAt γ (z - z₀) (1 : ℝ) := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 (1 : ℝ) := Complex.ofRealCLM.hasDerivAt
        have h2 := (h1.mul_const (z - z₀)).const_add z₀
        simpa [γ] using h2
      have hγ1 : γ 1 = z := by simp [γ]
      exact hasDerivAt_comp_ofReal (hγ1.symm ▸ hy_at) hγ_at
    have hLHS_within : HasDerivWithinAt (fun s : ℝ ↦ y (γ s)) ((z - z₀) • deriv y z)
        (Icc (0 : ℝ) 1) 1 := hLHS_deriv.hasDerivWithinAt
    have hRHS_within : HasDerivWithinAt (fun s : ℝ ↦ y₀ + ∫ u in (0 : ℝ)..s, g u) (g 1)
        (Icc (0 : ℝ) 1) 1 := hRHS_deriv.hasDerivWithinAt
    have hEq_within : HasDerivWithinAt (fun s : ℝ ↦ y (γ s)) (g 1) (Icc (0 : ℝ) 1) 1 :=
      hRHS_within.congr hray (hray 1 ⟨zero_le_one, le_rfl⟩)
    have huniq := UniqueDiffWithinAt.eq_deriv (Icc (0 : ℝ) 1)
      (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one)) hLHS_within hEq_within
    have hg1 : g 1 = (z - z₀) • (A z *ᵥ y z) := by simp [g, γ]
    rw [hg1] at huniq
    exact smul_right_injective (Fin m → ℂ) (sub_ne_zero.mpr hzne) huniq
  have hy_ode : ∀ z ∈ Ω, deriv y z = A z *ᵥ y z := by
    intro z hz
    rcases eq_or_ne z z₀ with rfl | hzne
    · have hderiv_cont : ContinuousAt (deriv y) z :=
        (((Complex.analyticOnNhd_iff_differentiableOn hΩ).mpr hy_diff).deriv.continuousOn
          ).continuousAt (hΩ.mem_nhds hz)
      have hrhs_cont : ContinuousAt (fun w ↦ A w *ᵥ y w) z :=
        (mulVec_differentiableOn hA hy_diff).continuousOn.continuousAt (hΩ.mem_nhds hz)
      have hseq : Tendsto (fun n : ℕ ↦ z + (((n : ℝ) + 1 : ℝ) : ℂ)⁻¹) atTop (nhds z) := by
        have h1 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1 : ℝ) : ℂ)⁻¹) atTop (nhds 0) := by
          have hreal : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [Function.comp_def, Complex.ofReal_inv] using
            (Complex.continuous_ofReal.tendsto 0).comp hreal
        simpa using h1.const_add z
      have hval_eq : ∀ᶠ n : ℕ in atTop,
          A (z + (((n : ℝ) + 1 : ℝ) : ℂ)⁻¹) *ᵥ y (z + (((n : ℝ) + 1 : ℝ) : ℂ)⁻¹) =
            deriv y (z + (((n : ℝ) + 1 : ℝ) : ℂ)⁻¹) := by
        filter_upwards [hseq.eventually (hΩ.mem_nhds hz)] with n hn
        refine (hy_ode_ne _ hn fun h ↦ ?_).symm
        have hinv : (((n : ℝ) + 1 : ℝ) : ℂ)⁻¹ = 0 := by simpa using sub_eq_zero.mpr h
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') hinv
      exact tendsto_nhds_unique (hderiv_cont.tendsto.comp hseq)
        ((hrhs_cont.tendsto.comp hseq).congr' hval_eq)
    · exact hy_ode_ne z hz hzne
  exact ⟨y, hy_diff, hy_z0, hy_ode⟩

/-- Uniqueness of holomorphic solutions on a star-shaped open set `(Ω, z₀)`: any solution
vanishing at `z₀` vanishes identically on `Ω`. -/
theorem eq_zero_of_ode_of_eval_zero {m : ℕ} {A : ℂ → Matrix (Fin m) (Fin m) ℂ}
    {Ω : Set ℂ} {z₀ : ℂ} (hΩ : IsOpen Ω) (hstar : IsStarShapedAt Ω z₀)
    (hA : MatrixDiffOn A Ω) {y : ℂ → Fin m → ℂ} (hy : DifferentiableOn ℂ y Ω)
    (hode : ∀ z ∈ Ω, deriv y z = A z *ᵥ y z) (hy0 : y z₀ = 0) :
    ∀ z ∈ Ω, y z = 0 := by
  intro z hz
  let γ : ℝ → ℂ := fun s ↦ z₀ + (s : ℂ) * (z - z₀)
  let seg : Set ℂ := γ '' Icc (0 : ℝ) 1
  have hseg_comp : IsCompact seg := isCompact_Icc.image (by fun_prop)
  have hseg_sub : seg ⊆ Ω := by rintro _ ⟨s, hs, rfl⟩; exact hstar.2 z hz s hs.1 hs.2
  obtain ⟨M, hM_nn, hM_le⟩ := exists_mulVec_bound_on_compact hA hseg_comp hseg_sub
  have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) := by fun_prop
  have hg_cont : ContinuousOn (fun s ↦ ‖y (γ s)‖) (Icc (0 : ℝ) 1) :=
    (hy.continuousOn.comp hγ_cont fun s hs ↦ hstar.2 z hz s hs.1 hs.2).norm
  obtain ⟨sₘ, _, hsₘ⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hg_cont
  let C : ℝ := ‖y (γ sₘ)‖
  have hC_nn : 0 ≤ C := norm_nonneg _
  have hC_le : ∀ s ∈ Icc (0 : ℝ) 1, ‖y (γ s)‖ ≤ C := fun s hs ↦ hsₘ hs
  have hint_eq : ∀ s ∈ Icc (0 : ℝ) 1,
      y (γ s) = ∫ u in (0 : ℝ)..s, (z - z₀) • (A (γ u) *ᵥ y (γ u)) := by
    intro s hs
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) s,
        HasDerivAt (fun t ↦ y (γ t)) ((z - z₀) • (A (γ u) *ᵥ y (γ u))) u := by
      intro u hu
      rw [uIcc_of_le hs.1] at hu
      have hu_mem : γ u ∈ Ω := hstar.2 z hz u hu.1 (hu.2.trans hs.2)
      have hy_at : HasDerivAt y (deriv y (γ u)) (γ u) :=
        (hy.differentiableAt (hΩ.mem_nhds hu_mem)).hasDerivAt
      have hγ_at : HasDerivAt γ (z - z₀) u := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
        simpa [γ] using (h1.mul_const (z - z₀)).const_add z₀
      have hcomp := hasDerivAt_comp_ofReal hy_at hγ_at
      simpa [hode (γ u) hu_mem] using hcomp
    have hcont : ContinuousOn (fun u : ℝ ↦ (z - z₀) • (A (γ u) *ᵥ y (γ u))) (uIcc (0 : ℝ) s) := by
      rw [uIcc_of_le hs.1]
      have hγ_s : ContinuousOn γ (Icc (0 : ℝ) s) := by fun_prop
      exact ((mulVec_differentiableOn hA hy).continuousOn.comp hγ_s
        fun u hu ↦ hstar.2 z hz u hu.1 (hu.2.trans hs.2)).const_smul (z - z₀)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    have hγ0 : y (γ 0) = 0 := by simpa [γ] using hy0
    rw [hftc, hγ0, sub_zero]
  let L : ℝ := ‖z - z₀‖ * M
  have hL_nn : 0 ≤ L := mul_nonneg (norm_nonneg _) hM_nn
  have hbound_k : ∀ k : ℕ, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖y (γ s)‖ ≤ C * (L * s) ^ k / (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero => intro s hs; simpa using hC_le s hs
    | succ k ih =>
      intro s hs
      rw [hint_eq s hs]
      have hstep : ∀ u ∈ Ioc (0 : ℝ) s,
          ‖(z - z₀) • (A (γ u) *ᵥ y (γ u))‖ ≤
            (C * L ^ (k + 1) / (k.factorial : ℝ)) * u ^ k := by
        intro u hu
        have huIcc : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.trans hs.2⟩
        rw [norm_smul]
        have h1 := hM_le (γ u) ⟨u, huIcc, rfl⟩ (y (γ u))
        have h2 := ih u huIcc
        have h3 : ‖z - z₀‖ * ‖A (γ u) *ᵥ y (γ u)‖ ≤
            ‖z - z₀‖ * (M * (C * (L * u) ^ k / (k.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hM_nn)) (norm_nonneg _)
        refine h3.trans_eq ?_
        rw [mul_pow, pow_succ]
        dsimp only [L]
        ring
      have hg_cont' : Continuous (fun u : ℝ ↦ (C * L ^ (k + 1) / (k.factorial : ℝ)) * u ^ k) := by
        fun_prop
      have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hs.1
        (ae_of_all _ hstep) (hg_cont'.intervalIntegrable (μ := volume) 0 s)
      refine hle.trans_eq ?_
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
        sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hk_ne, hk1_ne]
      ring
  have hle0 : ‖y z‖ ≤ 0 := by
    have htend : Tendsto (fun k : ℕ ↦ C * L ^ k / (k.factorial : ℝ)) atTop (nhds 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ L ^ k / (k.factorial : ℝ)) atTop (nhds 0) :=
        (Real.summable_pow_div_factorial L).tendsto_atTop_zero
      simpa [mul_div_assoc, mul_zero] using h0.const_mul C
    refine ge_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
    have h := hbound_k k 1 ⟨zero_le_one, le_rfl⟩
    simpa [γ] using h
  exact norm_le_zero_iff.mp hle0

end Picard

section SolutionSpace

/-- The `ℂ`-vector space of holomorphic solutions `y : ℂ → Fin m → ℂ` on an open set `Ω ⊆ ℂ` to
the first-order linear ODE `y'(z) = A(z) *ᵥ y(z)`, normalized to vanish outside `Ω`. -/
structure LinearODESol {m : ℕ} (Ω : TopologicalSpace.Opens ℂ)
    (A : ℂ → Matrix (Fin m) (Fin m) ℂ) where
  /-- Underlying vector-valued function on `ℂ`, normalized to vanish outside `Ω`. -/
  toFun : ℂ → Fin m → ℂ
  diff : DifferentiableOn ℂ toFun Ω
  ode : ∀ z ∈ Ω, deriv toFun z = A z *ᵥ toFun z
  eq_zero_of_notMem : ∀ z ∉ Ω, toFun z = 0

namespace LinearODESol

variable {m : ℕ} {Ω U : TopologicalSpace.Opens ℂ} {A : ℂ → Matrix (Fin m) (Fin m) ℂ}

instance : CoeFun (LinearODESol Ω A) (fun _ ↦ ℂ → Fin m → ℂ) := ⟨LinearODESol.toFun⟩

@[ext]
theorem ext {y₁ y₂ : LinearODESol Ω A} (h : ∀ z ∈ Ω, y₁ z = y₂ z) : y₁ = y₂ := by
  cases y₁ with | mk f₁ d₁ o₁ e₁ =>
  cases y₂ with | mk f₂ d₂ o₂ e₂ =>
  congr 1
  funext z
  by_cases hz : z ∈ Ω
  · exact h z hz
  · rw [e₁ z hz, e₂ z hz]

/-- Construct a `LinearODESol` from any holomorphic solution on `Ω`, zeroing it outside `Ω`. -/
@[expose] noncomputable def mkOfDiffOn (y : ℂ → Fin m → ℂ)
    (hy : DifferentiableOn ℂ y Ω) (hode : ∀ z ∈ Ω, deriv y z = A z *ᵥ y z) :
    LinearODESol Ω A where
  toFun := Set.indicator (Ω : Set ℂ) y
  diff := hy.congr fun z hz ↦ Set.indicator_of_mem hz y
  ode := fun z hz ↦ by
    have hev : Set.indicator (Ω : Set ℂ) y =ᶠ[nhds z] y :=
      Filter.eventually_of_mem (Ω.isOpen.mem_nhds hz) fun w hw ↦ Set.indicator_of_mem hw y
    rw [hev.deriv_eq, Set.indicator_of_mem hz y, hode z hz]
  eq_zero_of_notMem := fun z hz ↦ Set.indicator_of_notMem hz y

@[simp]
lemma mkOfDiffOn_apply_of_mem (y : ℂ → Fin m → ℂ)
    (hy : DifferentiableOn ℂ y Ω) (hode : ∀ z ∈ Ω, deriv y z = A z *ᵥ y z)
    {z : ℂ} (hz : z ∈ Ω) :
    mkOfDiffOn y hy hode z = y z :=
  Set.indicator_of_mem hz y

noncomputable instance : Zero (LinearODESol Ω A) where
  zero :=
    { toFun := 0
      diff := differentiableOn_const 0
      ode := fun z _ ↦ by simp
      eq_zero_of_notMem := fun _ _ ↦ rfl }

noncomputable instance : Add (LinearODESol Ω A) where
  add y₁ y₂ :=
    { toFun := fun z ↦ y₁ z + y₂ z
      diff := y₁.diff.add y₂.diff
      ode := fun z hz ↦ by
        rw [deriv_fun_add (y₁.diff.differentiableAt (Ω.isOpen.mem_nhds hz))
          (y₂.diff.differentiableAt (Ω.isOpen.mem_nhds hz)),
          y₁.ode z hz, y₂.ode z hz, Matrix.mulVec_add]
      eq_zero_of_notMem := fun z hz ↦ by
        simp [y₁.eq_zero_of_notMem z hz, y₂.eq_zero_of_notMem z hz] }

noncomputable instance : Neg (LinearODESol Ω A) where
  neg y :=
    { toFun := fun z ↦ -y z
      diff := y.diff.neg
      ode := fun z hz ↦ by
        change deriv (-y.toFun) z = _
        rw [deriv.neg, y.ode z hz, Matrix.mulVec_neg]
      eq_zero_of_notMem := fun z hz ↦ by simp [y.eq_zero_of_notMem z hz] }

noncomputable instance : Sub (LinearODESol Ω A) where
  sub y₁ y₂ :=
    { toFun := fun z ↦ y₁ z - y₂ z
      diff := y₁.diff.sub y₂.diff
      ode := fun z hz ↦ by
        rw [deriv_fun_sub (y₁.diff.differentiableAt (Ω.isOpen.mem_nhds hz))
          (y₂.diff.differentiableAt (Ω.isOpen.mem_nhds hz)),
          y₁.ode z hz, y₂.ode z hz, Matrix.mulVec_sub]
      eq_zero_of_notMem := fun z hz ↦ by
        simp [y₁.eq_zero_of_notMem z hz, y₂.eq_zero_of_notMem z hz] }

noncomputable instance : SMul ℂ (LinearODESol Ω A) where
  smul c y :=
    { toFun := fun z ↦ c • y z
      diff := y.diff.const_smul c
      ode := fun z hz ↦ by
        change deriv (c • y.toFun) z = _
        rw [deriv_const_smul c (y.diff.differentiableAt (Ω.isOpen.mem_nhds hz)),
          y.ode z hz, Matrix.mulVec_smul]
      eq_zero_of_notMem := fun z hz ↦ by simp [y.eq_zero_of_notMem z hz] }

@[simp] lemma zero_apply (z : ℂ) : (0 : LinearODESol Ω A) z = 0 := rfl

@[simp] lemma add_apply (y₁ y₂ : LinearODESol Ω A) (z : ℂ) : (y₁ + y₂) z = y₁ z + y₂ z := rfl

@[simp] lemma neg_apply (y : LinearODESol Ω A) (z : ℂ) : (-y) z = -y z := rfl

@[simp] lemma sub_apply (y₁ y₂ : LinearODESol Ω A) (z : ℂ) : (y₁ - y₂) z = y₁ z - y₂ z := rfl

@[simp] lemma smul_apply (c : ℂ) (y : LinearODESol Ω A) (z : ℂ) : (c • y) z = c • y z := rfl

noncomputable instance : AddCommGroup (LinearODESol Ω A) where
  add_assoc _ _ _ := ext fun _ _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ _ ↦ zero_add _
  add_zero _ := ext fun _ _ ↦ add_zero _
  add_comm _ _ := ext fun _ _ ↦ add_comm _ _
  neg_add_cancel _ := ext fun _ _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ _ ↦ sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

noncomputable instance : Module ℂ (LinearODESol Ω A) where
  one_smul _ := ext fun _ _ ↦ one_smul _ _
  mul_smul _ _ _ := ext fun _ _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ _ ↦ smul_zero _
  smul_add _ _ _ := ext fun _ _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ _ ↦ add_smul _ _ _
  zero_smul _ := ext fun _ _ ↦ zero_smul _ _

/-- Evaluation at a point `z₀ ∈ ℂ` as a `ℂ`-linear map. -/
@[expose] noncomputable def evalAt (z₀ : ℂ) : LinearODESol Ω A →ₗ[ℂ] (Fin m → ℂ) where
  toFun y := y z₀
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma evalAt_apply (z₀ : ℂ) (y : LinearODESol Ω A) : evalAt z₀ y = y z₀ := rfl

/-- On an open star-shaped domain `(Ω, z₀)`, evaluation at `z₀` is a `ℂ`-linear equivalence
`LinearODESol Ω A ≃ₗ[ℂ] (Fin m → ℂ)`. -/
@[expose] noncomputable def evalEquiv {z₀ : ℂ} (hstar : IsStarShapedAt (Ω : Set ℂ) z₀)
    (hA : MatrixDiffOn A Ω) :
    LinearODESol Ω A ≃ₗ[ℂ] (Fin m → ℂ) :=
  LinearEquiv.ofBijective (evalAt z₀)
    ⟨fun y₁ y₂ h ↦ by
      have hsub : y₁ - y₂ = 0 :=
        LinearODESol.ext fun z hz ↦
          eq_zero_of_ode_of_eval_zero Ω.isOpen hstar hA (y₁ - y₂).diff (y₁ - y₂).ode
            (sub_eq_zero.mpr h) z hz
      exact sub_eq_zero.mp hsub,
     fun y₀ ↦ by
      obtain ⟨y, hy_diff, hy0, hy_ode⟩ := exists_holomorphic_ode_sol Ω.isOpen hstar hA y₀
      refine ⟨mkOfDiffOn y hy_diff hy_ode, ?_⟩
      change mkOfDiffOn y hy_diff hy_ode z₀ = y₀
      rw [mkOfDiffOn_apply_of_mem y hy_diff hy_ode hstar.1, hy0]⟩

@[simp]
lemma evalEquiv_apply {z₀ : ℂ} (hstar : IsStarShapedAt (Ω : Set ℂ) z₀)
    (hA : MatrixDiffOn A Ω) (y : LinearODESol Ω A) :
    evalEquiv hstar hA y = y z₀ := rfl

/-- The solution space on a star-shaped open domain has dimension `m`. -/
theorem finrank_eq {z₀ : ℂ} (hstar : IsStarShapedAt (Ω : Set ℂ) z₀) (hA : MatrixDiffOn A Ω) :
    Module.finrank ℂ (LinearODESol Ω A) = m := by
  rw [(evalEquiv hstar hA).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Restriction of solutions from `Ω` to an open subset `U ⊆ Ω`. -/
@[expose] noncomputable def restrict (hUΩ : (U : Set ℂ) ⊆ Ω) :
    LinearODESol Ω A →ₗ[ℂ] LinearODESol U A where
  toFun y := mkOfDiffOn y (y.diff.mono hUΩ) fun z hz ↦ y.ode z (hUΩ hz)
  map_add' y₁ y₂ := ext fun z hz ↦ by simp [hz]
  map_smul' c y := ext fun z hz ↦ by simp [hz]

@[simp]
lemma restrict_apply_of_mem (hUΩ : (U : Set ℂ) ⊆ Ω) (y : LinearODESol Ω A)
    {z : ℂ} (hz : z ∈ U) :
    restrict hUΩ y z = y z :=
  mkOfDiffOn_apply_of_mem y (y.diff.mono hUΩ) (fun w hw ↦ y.ode w (hUΩ hw)) hz

/-- Identity theorem for ODE solutions: restriction from a preconnected open set `Ω` to a nonempty
open subset `U ⊆ Ω` is injective. -/
theorem restrict_injective_of_isPreconnected (hUΩ : (U : Set ℂ) ⊆ Ω)
    (hΩ_conn : IsPreconnected (Ω : Set ℂ)) (hU_ne : (U : Set ℂ).Nonempty) :
    Function.Injective (restrict (A := A) hUΩ) := by
  intro y₁ y₂ h
  obtain ⟨z₁, hz₁⟩ := hU_ne
  have han₁ : AnalyticOnNhd ℂ y₁ Ω :=
    (Complex.analyticOnNhd_iff_differentiableOn Ω.isOpen).mpr y₁.diff
  have han₂ : AnalyticOnNhd ℂ y₂ Ω :=
    (Complex.analyticOnNhd_iff_differentiableOn Ω.isOpen).mpr y₂.diff
  have hev : (y₁ : ℂ → Fin m → ℂ) =ᶠ[nhds z₁] y₂ := by
    filter_upwards [U.isOpen.mem_nhds hz₁] with w hw
    have := congrArg (fun s : LinearODESol U A ↦ s w) h
    simpa [restrict_apply_of_mem hUΩ _ hw] using this
  have heqOn := han₁.eqOn_of_preconnected_of_eventuallyEq han₂ hΩ_conn (hUΩ hz₁) hev
  exact ext fun z hz ↦ heqOn hz

/-- **Global analytic continuation**: restriction from a star-shaped open domain `Ω` to any
star-shaped open subset `U ⊆ Ω` is a `ℂ`-linear equivalence. -/
@[expose] noncomputable def restrictEquiv {z₀ z₁ : ℂ} (hUΩ : (U : Set ℂ) ⊆ Ω)
    (hstarΩ : IsStarShapedAt (Ω : Set ℂ) z₀) (hstarU : IsStarShapedAt (U : Set ℂ) z₁)
    (hA : MatrixDiffOn A Ω) :
    LinearODESol Ω A ≃ₗ[ℂ] LinearODESol U A := by
  have hinj : Function.Injective (restrict (A := A) hUΩ) :=
    restrict_injective_of_isPreconnected hUΩ hstarΩ.isPreconnected ⟨z₁, hstarU.1⟩
  let eΩ := evalEquiv hstarΩ hA
  let eU := evalEquiv hstarU (hA.mono hUΩ)
  let Φ : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
    eU.toLinearMap.comp ((restrict hUΩ).comp eΩ.symm.toLinearMap)
  have hΦ_inj : Function.Injective Φ := eU.injective.comp (hinj.comp eΩ.symm.injective)
  have hΦ_surj : Function.Surjective Φ := LinearMap.injective_iff_surjective.mp hΦ_inj
  have hsurj : Function.Surjective (restrict (A := A) hUΩ) := by
    intro u
    obtain ⟨v, hv⟩ := hΦ_surj (eU u)
    exact ⟨eΩ.symm v, eU.injective hv⟩
  exact LinearEquiv.ofBijective (restrict hUΩ) ⟨hinj, hsurj⟩

@[simp]
lemma restrictEquiv_apply_of_mem {z₀ z₁ : ℂ} (hUΩ : (U : Set ℂ) ⊆ Ω)
    (hstarΩ : IsStarShapedAt (Ω : Set ℂ) z₀) (hstarU : IsStarShapedAt (U : Set ℂ) z₁)
    (hA : MatrixDiffOn A Ω) (y : LinearODESol Ω A) {z : ℂ} (hz : z ∈ U) :
    restrictEquiv hUΩ hstarΩ hstarU hA y z = y z :=
  restrict_apply_of_mem hUΩ y hz

end LinearODESol

end SolutionSpace

section CompanionODE

/-- Companion matrix of a scalar `m`-th order linear ODE
`f^{(m)}(z) = ∑_{j=0}^{m-1} c_j(z) f^{(j)}(z)`. -/
def odeCompanionMatrix {m : ℕ} (c : Fin m → ℂ → ℂ) (z : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦
    if i.1 + 1 < m then if j.1 = i.1 + 1 then 1 else 0
    else c j z

lemma odeCompanionMatrix_diffOn {m : ℕ} {c : Fin m → ℂ → ℂ} {Ω : Set ℂ}
    (hc : ∀ j : Fin m, DifferentiableOn ℂ (c j) Ω) :
    MatrixDiffOn (odeCompanionMatrix c) Ω := by
  intro i j
  dsimp only [odeCompanionMatrix, Matrix.of_apply]
  split_ifs
  · exact differentiableOn_const _
  · exact differentiableOn_const _
  · exact hc j

/-- The `m`-jet vector `(f(z), f'(z), ..., f^{(m-1)}(z))` of a scalar function `f : ℂ → ℂ`. -/
noncomputable def jetVec (m : ℕ) (f : ℂ → ℂ) (z : ℂ) : Fin m → ℂ :=
  fun i ↦ iteratedDeriv i.1 f z

private lemma hasDerivAt_pi_iff {m : ℕ} {f : ℂ → Fin m → ℂ} {f' : Fin m → ℂ} {z : ℂ} :
    HasDerivAt f f' z ↔ ∀ i : Fin m, HasDerivAt (fun w ↦ f w i) (f' i) z := by
  simp_rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : ContinuousLinearMap.toSpanSingleton ℂ f' =
      ContinuousLinearMap.pi fun i : Fin m ↦ ContinuousLinearMap.toSpanSingleton ℂ (f' i) := by
    ext w; rfl
  rw [hpi, hasFDerivAt_pi]

namespace LinearODESol

/-- Lift a holomorphic scalar solution `f` of `f^{(m)}(z) = ∑ j, c j z * f^{(j)}(z)` on `Ω` to a
vector solution of the companion system. -/
noncomputable def ofScalar {m : ℕ} {Ω : TopologicalSpace.Opens ℂ} {c : Fin m → ℂ → ℂ}
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f Ω)
    (hode : ∀ z ∈ Ω, iteratedDeriv m f z = ∑ j : Fin m, c j z * iteratedDeriv j.1 f z) :
    LinearODESol Ω (odeCompanionMatrix c) := by
  have han : AnalyticOnNhd ℂ f Ω := (Complex.analyticOnNhd_iff_differentiableOn Ω.isOpen).mpr hf
  have hiter_an : ∀ k : ℕ, AnalyticOnNhd ℂ (iteratedDeriv k f) Ω := fun k ↦ by
    induction k with
    | zero => simpa [iteratedDeriv_zero] using han
    | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv
  have hiter_diff : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k f) Ω := fun k ↦
    (hiter_an k).differentiableOn
  refine mkOfDiffOn (jetVec m f) (differentiableOn_pi.mpr fun i ↦ hiter_diff i.1) fun z hz ↦ ?_
  have hpi : HasDerivAt (jetVec m f) (fun i : Fin m ↦ deriv (iteratedDeriv i.1 f) z) z :=
    hasDerivAt_pi_iff.mpr fun i ↦
      ((hiter_diff i.1).differentiableAt (Ω.isOpen.mem_nhds hz)).hasDerivAt
  rw [hpi.deriv]
  ext i
  rw [← iteratedDeriv_succ]
  simp only [Matrix.mulVec, dotProduct, odeCompanionMatrix, Matrix.of_apply, jetVec]
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩
      (fun j _ hji ↦ by
        have hne : j.1 ≠ i.1 + 1 := fun h ↦ hji (Fin.ext h)
        simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  · have him : i.1 + 1 = m := by omega
    rw [him, hode z hz]

@[simp]
lemma ofScalar_apply_of_mem {m : ℕ} {Ω : TopologicalSpace.Opens ℂ} {c : Fin m → ℂ → ℂ}
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f Ω)
    (hode : ∀ z ∈ Ω, iteratedDeriv m f z = ∑ j : Fin m, c j z * iteratedDeriv j.1 f z)
    {z : ℂ} (hz : z ∈ Ω) (i : Fin m) :
    ofScalar f hf hode z i = iteratedDeriv i.1 f z := by
  simp [ofScalar, hz, jetVec]

/-- Extract the underlying scalar function `z ↦ y z 0` from a solution of a linear ODE system. -/
@[expose] def toScalar {m : ℕ} {Ω : TopologicalSpace.Opens ℂ} {A : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hm : 0 < m) (y : LinearODESol Ω A) : ℂ → ℂ :=
  fun z ↦ y z ⟨0, hm⟩

lemma toScalar_apply {m : ℕ} {Ω : TopologicalSpace.Opens ℂ} {A : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hm : 0 < m) (y : LinearODESol Ω A) (z : ℂ) :
    y.toScalar hm z = y z ⟨0, hm⟩ := rfl

lemma toScalar_diff {m : ℕ} {Ω : TopologicalSpace.Opens ℂ} {A : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hm : 0 < m) (y : LinearODESol Ω A) :
    DifferentiableOn ℂ (y.toScalar hm) Ω :=
  (differentiableOn_pi.mp y.diff) ⟨0, hm⟩

lemma iteratedDeriv_toScalar {m : ℕ} {Ω : TopologicalSpace.Opens ℂ} {c : Fin m → ℂ → ℂ}
    (hm : 0 < m) (y : LinearODESol Ω (odeCompanionMatrix c)) :
    ∀ k : ℕ, ∀ hk : k < m, ∀ z ∈ Ω, iteratedDeriv k (y.toScalar hm) z = y z ⟨k, hk⟩ := by
  intro k
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro hk z hz
    have hkm : k < m := Nat.lt_of_succ_lt hk
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (y.toScalar hm) =ᶠ[nhds z] fun w ↦ y w ⟨k, hkm⟩ :=
      Filter.eventually_of_mem (Ω.isOpen.mem_nhds hz) fun w hw ↦ ih hkm w hw
    rw [hev.deriv_eq]
    have hpi := (y.diff.differentiableAt (Ω.isOpen.mem_nhds hz)).hasDerivAt
    have hcoord : HasDerivAt (fun w ↦ y w ⟨k, hkm⟩) (deriv y z ⟨k, hkm⟩) z :=
      (hasDerivAt_pi_iff.mp hpi) ⟨k, hkm⟩
    rw [hcoord.deriv, y.ode z hz]
    simp only [Matrix.mulVec, dotProduct, odeCompanionMatrix, Matrix.of_apply, hk, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨k + 1, hk⟩
      (fun j _ hjk ↦ by
        have hne : j.1 ≠ k + 1 := fun h ↦ hjk (Fin.ext h)
        simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp

/-- Two solutions of a companion system agree if their scalar components agree on `Ω`. -/
lemma ext_toScalar {m : ℕ} {Ω : TopologicalSpace.Opens ℂ} {c : Fin m → ℂ → ℂ}
    (hm : 0 < m) {y₁ y₂ : LinearODESol Ω (odeCompanionMatrix c)}
    (h : ∀ z ∈ Ω, y₁.toScalar hm z = y₂.toScalar hm z) : y₁ = y₂ := by
  ext z hz i
  have hev : y₁.toScalar hm =ᶠ[nhds z] y₂.toScalar hm :=
    Filter.eventually_of_mem (Ω.isOpen.mem_nhds hz) fun w hw ↦ h w hw
  have hiter : iteratedDeriv i.1 (y₁.toScalar hm) z = iteratedDeriv i.1 (y₂.toScalar hm) z := by
    have h1 : iteratedDeriv i.1 (y₁.toScalar hm) =ᶠ[nhds z] iteratedDeriv i.1 (y₂.toScalar hm) :=
      hev.iteratedDeriv i.1
    exact h1.eq_of_nhds
  rw [← iteratedDeriv_toScalar hm y₁ i.1 i.2 z hz, ← iteratedDeriv_toScalar hm y₂ i.1 i.2 z hz,
    hiter]

end LinearODESol

end CompanionODE

end PaperLib.Hypergeometric
