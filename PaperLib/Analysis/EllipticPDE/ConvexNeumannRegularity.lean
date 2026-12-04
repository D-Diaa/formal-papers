/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.NeumannRegularity
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import PaperLib.Analysis.EllipticBoundarySystems.StokesChart
import PaperLib.Analysis.PDE.CollarCommutator
import PaperLib.Analysis.PolyhedralSteklovRegularity.ConvexDilationLimit
import PaperLib.Analysis.PolyhedralSteklovRegularity.ConvexExhaustion
import PaperLib.Analysis.PolyhedralSteklovRegularity.ConvexTraceLimit
import PaperLib.Analysis.PolyhedralSteklovRegularity.HilbertWeakLimit
import PaperLib.Analysis.PolyhedralSteklovRegularity.SmoothBochnerReilly
import PaperLib.Analysis.PolyhedralSteklovRegularity.SmoothConvexGeometry
import PaperLib.Analysis.PolyhedralSteklovRegularity.SmoothRobinRegularity
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Global `H²` Regularity and Solvability for the Neumann Problem on Convex Domains

This module proves global `W^{2,2}(Ω)` regularity, unique solvability, and the global a priori
`H²` elliptic estimate for the shifted homogeneous Neumann problem `(α I - β Δ) u = f`
(`α > 0`, `β > 0`) on arbitrary bounded nonempty open convex domains
`Ω ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 0`), corresponding to Grisvard's convex elliptic
regularity theory (Theorem 3.2.1.3), completely under standard Lean axioms:

1. **Zero-dimensional case (`d = 0`)**: direct constant-function lift in `W^{2,2}(Ω)`.
2. **Smooth convex exhaustion & Bochner–Reilly `H²` bound for `W^{1,2}` forcing**:
   for a centered bounded convex domain `B(0, r) ⊆ Ω₀ ⊆ B(0, R)` in `ℝ × E`, solving the shifted
   Neumann problem at canonical shift `Λ = robinShift E (r / 2) R 0` on a smooth convex exhaustion
   `Ω_k ↗ Ω₀`, applying the uniform Bochner–Reilly `H²` bound (`norm_hessian_sq_le_of_robin_w32`),
   extracting a Rellich–Kondrachov limit of dilated pullbacks (`dilation_pullback_w22`), and
   assembling a `W^{2,2}(Ω₀)` lift with quantitative bound `‖W‖ ≤ C₀ ‖G‖_{L²(Ω₀)}`.
3. **Dense extension to `L²(Ω₀)` and resolvent shift**: extending by `W^{1,2}_0(Ω₀)` density
   (`W1p0.denseRange_valueL_two`) and completeness of `W^{2,2}(Ω₀)`, shifting from `Λ` to any
   `lam > 0`, and pulling back to an arbitrary bounded nonempty open convex domain `Ω ⊆ ℝᵈ`.
4. **Continuous linear resolvent, a priori `H²` bound, and sharpness witnesses**:
   Closed Graph Theorem construction of `EllipticPDE.neumannResolventW22OfConvex`, unique
   solvability `EllipticPDE.existsUnique_neumann_shiftedLaplacian_of_convex`, a positive
   witness on the non-smooth open hypercube `(-1, 1)^d`, and a negative sharpness witness showing
   non-uniqueness when the positive shift `α > 0` is relaxed to `α = 0`.

## Main declarations

* `EllipticPDE.exists_w22_neumannResolventW1p_of_convex`: global `W^{2,2}(Ω)` regularity of
  `neumannResolventW1p Ω hlam f` on every bounded nonempty open convex domain `Ω ⊆ ℝᵈ`.
* `EllipticPDE.neumannResolventW22OfConvex`,
  `EllipticPDE.firstOrder_neumannResolventW22OfConvex`,
  `EllipticPDE.isNeumannH2_neumannResolventW22OfConvex`,
  `EllipticPDE.smul_value_sub_wkpWeakLaplacian_neumannResolventW22OfConvex`,
  `EllipticPDE.eq_neumannResolventW22OfConvex`: continuous linear `H²` Neumann resolvent
  `L²(Ω) →L[ℝ] W^{2,2}(Ω)` and its uniqueness/PDE API.
* `EllipticPDE.exists_w22_norm_le_laplacian_add_value_of_convex`: global a priori `H²` estimate
  `‖u‖_{W^{2,2}(Ω)} ≤ C (‖Δ_w u‖_{L²(Ω)} + ‖u‖_{L²(Ω)})` for all `u ∈ W^{2,2}(Ω)` with
  `TauCeti.PDE.IsNeumannH2 u`.
* `EllipticPDE.existsUnique_neumann_shiftedLaplacian_of_convex`: unique `W^{2,2}(Ω)` solvability
  of `(α I - β Δ) u = f` (`α > 0`, `β > 0`) with homogeneous Neumann boundary condition.
* `EllipticPDE.existsUnique_neumann_shiftedLaplacian_openBox`: positive witness on the non-smooth
  open hypercube `(-1, 1)^d`.
* `EllipticPDE.not_unique_neumann_laplacian_zero_shift_openBox`: negative sharpness witness on
  `(-1, 1)^d` refuting uniqueness when `α = 0`.
-/

public section

noncomputable section

open Bornology Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set
  PaperLib TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace EllipticPDE

/-! ### Section 1: Zero-dimensional case and centered smooth convex exhaustion -/

section CenteredConvexNeumann

private lemma norm_value_le_w1p_norm {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {Ω : Opens X}
    (u : W1p volume Ω 2) : ‖W1p.value u‖ ≤ ‖u‖ := by
  have hsq := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  have hle : ‖W1p.value u‖ ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖W1p.gradient u‖]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hle

private lemma norm_gradient_le_w1p_norm {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {Ω : Opens X}
    (u : W1p volume Ω 2) : ‖W1p.gradient u‖ ≤ ‖u‖ := by
  have hsq := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  have hle : ‖W1p.gradient u‖ ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖W1p.value u‖]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hle

private lemma l2_inner_eq_integral_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f g : Lp ℝ 2 μ) : ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

private lemma norm_smul_sub_eq_of_eq {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {a : ℝ} (ha : 0 ≤ a) {x y z : V} (hz : z = a • y) :
    ‖a • x - z‖ = a * ‖x - y‖ := by
  rw [hz, ← smul_sub, norm_smul, Real.norm_of_nonneg ha]

/-- Zero-dimensional case (`d = 0`): constant-function `W^{2,2}` lift on a nonempty open set in
`EuclideanSpace ℝ (Fin 0)`. -/
private lemma exists_w22_neumannResolventW1p_zero_dim
    {Ω : Opens (EuclideanSpace ℝ (Fin 0))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 0))).Nonempty)
    {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 0))))) :
    ∃ U : Wkp volume Ω 2 2,
      Wkp.firstOrder 1 U = neumannResolventW1p Ω hlam f ∧
      IsNeumannH2 U ∧
      lam • Wkp.value 2 U - wkpWeakLaplacian U = f := by
  have huniv : (Ω : Set (EuclideanSpace ℝ (Fin 0))) = univ := by
    ext x
    refine ⟨fun _ ↦ mem_univ x, fun _ ↦ ?_⟩
    obtain ⟨y, hy⟩ := hΩ_ne
    rwa [Subsingleton.elim x y]
  let c : ℝ := f 0 / lam
  obtain ⟨U, hU⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω)
    (p := 2) 2 (f := fun _ ↦ c) (U := univ) (K := univ) isOpen_univ
    contDiffOn_const isCompact_univ (subset_univ _) (subset_univ _)
  have hgrad : (W1p.gradient (Wkp.firstOrder 1 U) : _ → _) =ᵐ[volume.restrict (Ω : Set _)]
      (0 : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0)) := by
    rw [Wkp.gradient_firstOrder_one]
    filter_upwards [Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (Wkp.lowerOrder 1 U)
        (contDiffOn_const (c := c) (s := (Ω : Set (EuclideanSpace ℝ (Fin 0)))))
        (by simpa only [Wkp.value_succ] using hU)] with x hx
    rw [hx, iteratedGradientChain_zero, gradient_fun_const]; rfl
  have hlap : (wkpWeakLaplacian U : EuclideanSpace ℝ (Fin 0) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      (0 : EuclideanSpace ℝ (Fin 0) → ℝ) := by
    filter_upwards [wkpWeakLaplacian_ae_eq_of_contDiffOn U contDiffOn_const hU] with x hx
    rw [hx, TauCeti.laplacian_eq_trace_iteratedGradientChain_one, iteratedGradientChain_succ,
      iteratedGradientChain_zero,
      show ∇ (fun _ : EuclideanSpace ℝ (Fin 0) ↦ c) =
          Function.const (EuclideanSpace ℝ (Fin 0)) (0 : EuclideanSpace ℝ (Fin 0)) from
        funext fun y ↦ gradient_fun_const y c,
      fderiv_const, Pi.zero_apply, ContinuousLinearMap.toLinearMap_zero, map_zero]
    rfl
  have hN : IsNeumannH2 U := by
    rw [isNeumannH2_iff]
    intro φ
    have hL : ∫ x in (Ω : Set _), (-wkpWeakLaplacian U x) * W1p.value φ x = 0 := by
      rw [← integral_zero (EuclideanSpace ℝ (Fin 0)) ℝ]
      refine integral_congr_ae (hlap.mono fun x hx ↦ ?_)
      dsimp only; rw [hx, Pi.zero_apply, neg_zero, zero_mul]
    have hR : ∫ x in (Ω : Set _),
        ⟪W1p.gradient (Wkp.firstOrder 1 U) x, W1p.gradient φ x⟫_ℝ = 0 := by
      rw [← integral_zero (EuclideanSpace ℝ (Fin 0)) ℝ]
      refine integral_congr_ae (hgrad.mono fun x hx ↦ ?_)
      dsimp only; rw [hx, Pi.zero_apply, inner_zero_left]
    rw [hL, hR]
  have hpde : lam • Wkp.value 2 U - wkpWeakLaplacian U = f := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (lam • Wkp.value 2 U) (wkpWeakLaplacian U),
      Lp.coeFn_smul lam (Wkp.value 2 U), hU, hlap] with x hsub hsmul hval hlapx
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hval, hlapx, Pi.zero_apply,
      sub_zero, Subsingleton.elim x 0]
    dsimp only [c]
    exact mul_div_cancel₀ _ hlam.ne'
  have hfo : Wkp.firstOrder 1 U = neumannResolventW1p Ω hlam f := by
    have hvar := (isNeumannH2_and_shiftedLaplacian_eq_iff hlam one_pos f U).1
      ⟨hN, by simpa only [one_smul] using hpde⟩
    refine eq_neumannResolventW1p Ω hlam fun φ ↦ ?_
    have hφ := hvar φ
    have hvalU : Wkp.value (1 + 1) U = Wkp.value 2 U := rfl
    rw [neumannForm_eq_setIntegral, Wkp.value_firstOrder 1 U, hvalU, L2.inner_def]
    have hI1 : Integrable (fun x ↦
        ⟪W1p.gradient (Wkp.firstOrder 1 U) x, W1p.gradient φ x⟫_ℝ)
        (volume.restrict (Ω : Set _)) := L2.integrable_inner (𝕜 := ℝ) _ _
    have hI2 : Integrable (fun x ↦ lam * (Wkp.value 2 U x * W1p.value φ x))
        (volume.restrict (Ω : Set _)) :=
      ((Lp.memLp (Wkp.value 2 U)).integrable_mul (Lp.memLp (W1p.value φ))).const_mul lam
    rw [integral_add hI1 hI2, integral_const_mul]
    have hR : ∫ x in (Ω : Set _), ⟪f x, W1p.value φ x⟫_ℝ =
        ∫ x in (Ω : Set _), f x * W1p.value φ x :=
      integral_congr_ae (.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])
    rw [hR]
    linarith
  exact ⟨U, hfo, hN, hpde⟩

section ExhaustionBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Solve the shifted Neumann problem (`σ = 0`) at canonical shift `Λ = robinShift E (r/2) R 0`
on a smooth convex approximating domain `Ωk ⊆ Ω₀` with forcing `G ∈ W^{1,2}(Ω₀)`, obtaining a
`W^{2,2}` solution with uniform `W^{1,2}` and Bochner–Reilly bounds controlled by
`‖W1p.value G‖`. -/
private lemma exists_smooth_neumann_approx_bound
    {Ω₀ Ωk : Opens (WithLp 2 (ℝ × E))} {φ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (hr : 0 < r) (hR : r ≤ R)
    (hsm : IsSmoothConvexDomain Ωk φ (r / 2) R)
    (hΩk : (Ωk : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith 1)
    (hsub : (Ωk : Set (WithLp 2 (ℝ × E))) ⊆ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (G : W1p volume Ω₀ 2) :
    ∃ (uk : W1p volume Ωk 2) (U2 : Wkp volume Ωk 2 2),
      Wkp.lowerOrder 1 U2 = uk ∧
      (∀ v : W1p volume Ωk 2,
        ⟪W1p.gradient uk, W1p.gradient v⟫_ℝ +
          robinShift E (r / 2) R 0 * ⟪W1p.value uk, W1p.value v⟫_ℝ =
        ⟪W1p.value (W1p.restrictL hsub G), W1p.value v⟫_ℝ) ∧
      ‖uk‖ ≤ 2 * ‖W1p.value G‖ ∧
      ‖Wkp.iteratedGradient 1 U2‖ ^ 2 ≤
        (2 * (2 * robinShift E (r / 2) R 0 + 1) ^ 2 +
          bochnerReillyConst E (r / 2) R * 4) * ‖W1p.value G‖ ^ 2 := by
  let Λ : ℝ := robinShift E (r / 2) R 0
  have hr' : 0 < r / 2 := half_pos hr
  have hR0 : 0 < R := lt_of_lt_of_le hr hR
  have hΛ_pos : 0 < Λ := robinShift_pos hr'
  have hBR_pos : 0 < bochnerReillyConst E (r / 2) R := bochnerReillyConst_pos hr' hR0
  let Gk : W1p volume Ωk 2 := W1p.restrictL hsub G
  have hGk_norm : ‖W1p.value Gk‖ ≤ ‖W1p.value G‖ := norm_value_restrictL_le_value hsub G
  obtain ⟨uk, ⟨heq, hbd_raw, Uk, hUval⟩, -⟩ :=
    PaperLib.Analysis.PolyhedralSteklovRegularity.exists_robin_w32_solution hsm hΩk 0 Gk
  have hbd : ‖uk‖ ≤ 2 * ‖W1p.value G‖ :=
    hbd_raw.trans (mul_le_mul_of_nonneg_left hGk_norm (by norm_num))
  have hlow1 : Wkp.lowerOrder 1 (Wkp.lowerOrder 2 Uk) = uk :=
    W1p.ext_value (((Wkp.value_one _).symm.trans (Wkp.value_succ 1 _).symm).trans
      ((Wkp.value_succ 2 Uk).symm.trans hUval))
  have heq' : ∀ v : W1p volume Ωk 2,
      ⟪W1p.gradient uk, W1p.gradient v⟫_ℝ + Λ * ⟪W1p.value uk, W1p.value v⟫_ℝ =
        ⟪W1p.value Gk, W1p.value v⟫_ℝ := fun v ↦ by
    have h1 := heq v
    rw [robinBilinearForm_apply, zero_mul, sub_zero] at h1
    exact h1
  have hbr_raw := hsm.norm_hessian_sq_le_of_robin_w32 hΩk 0 heq Uk hUval
  have hval_u : ‖W1p.value uk‖ ≤ 2 * ‖W1p.value G‖ := (norm_value_le_w1p_norm uk).trans hbd
  have hgrad_u : ‖W1p.gradient uk‖ ≤ 2 * ‖W1p.value G‖ := (norm_gradient_le_w1p_norm uk).trans hbd
  have hdiff : ‖Λ • W1p.value uk - W1p.value Gk‖ ≤ (2 * Λ + 1) * ‖W1p.value G‖ := by
    calc ‖Λ • W1p.value uk - W1p.value Gk‖
        ≤ ‖Λ • W1p.value uk‖ + ‖W1p.value Gk‖ := norm_sub_le _ _
      _ = Λ * ‖W1p.value uk‖ + ‖W1p.value Gk‖ := by
          rw [norm_smul, Real.norm_of_nonneg hΛ_pos.le]
      _ ≤ Λ * (2 * ‖W1p.value G‖) + ‖W1p.value G‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hval_u hΛ_pos.le) hGk_norm
      _ = (2 * Λ + 1) * ‖W1p.value G‖ := by ring
  have hhess : ‖Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 Uk)‖ ^ 2 ≤
      (2 * (2 * Λ + 1) ^ 2 + bochnerReillyConst E (r / 2) R * 4) * ‖W1p.value G‖ ^ 2 := by
    have hmax0 : max (0 : ℝ) 0 = 0 := max_self 0
    rw [hmax0] at hbr_raw
    have h1 : ‖Λ • W1p.value uk - W1p.value Gk‖ ^ 2 ≤
        ((2 * Λ + 1) * ‖W1p.value G‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    have h2 : ‖W1p.gradient uk‖ ^ 2 ≤ (2 * ‖W1p.value G‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hgrad_u 2
    have h3 : 2 * ‖Λ • W1p.value uk - W1p.value Gk‖ ^ 2 +
        bochnerReillyConst E (r / 2) R * (1 + 0) ^ 2 * ‖W1p.gradient uk‖ ^ 2 ≤
        2 * ((2 * Λ + 1) * ‖W1p.value G‖) ^ 2 +
        bochnerReillyConst E (r / 2) R * (1 + 0) ^ 2 * (2 * ‖W1p.value G‖) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul_of_nonneg_left h2 (by positivity))
    refine hbr_raw.trans (h3.trans_eq ?_)
    ring
  exact ⟨uk, Wkp.lowerOrder 2 Uk, hlow1, heq', hbd, hhess⟩

/-- Passing the shifted Neumann weak formulation (`σ = 0`) against a test function `ψ ∈ 𝓓(⊤, ℝ)`
along an exhausting sequence of smooth convex domains. -/
private lemma centered_neumann_limit_test_eq
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} (ex' : SmoothConvexExhaustion Ω₀ r R)
    (hr : 0 < r) (hΩ₀_conv : Convex ℝ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hball : Metric.ball (0 : WithLp 2 (ℝ × E)) r ⊆ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hsub : (Ω₀ : Set (WithLp 2 (ℝ × E))) ⊆ Metric.ball (0 : WithLp 2 (ℝ × E)) R)
    {G u_lim : W1p volume Ω₀ 2}
    {u' : ∀ n, W1p volume (ex'.domain n) 2} {w' : ℕ → W1p volume Ω₀ 2} {B0 : ℝ}
    (hB0_nn : 0 ≤ B0) (hu'_bd : ∀ n, ‖u' n‖ ≤ B0)
    (hu'_eq : ∀ n (v : W1p volume (ex'.domain n) 2),
      ⟪W1p.gradient (u' n), W1p.gradient v⟫_ℝ +
        robinShift E (r / 2) R 0 * ⟪W1p.value (u' n), W1p.value v⟫_ℝ =
      ⟪W1p.value (W1p.restrictL (ex'.subsetDomain n) G), W1p.value v⟫_ℝ)
    (hw'_grad : ∀ n, W1p.gradient (w' n) =ᵐ[volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ ex'.scale n • W1p.gradient (u' n) (ex'.scale n • x))
    (hw'_lim : Tendsto w' atTop (𝓝 u_lim))
    (hu'_cpt : ∀ K : Set (WithLp 2 (ℝ × E)), IsCompact K → K ⊆ (Ω₀ : Set (WithLp 2 (ℝ × E))) →
      Tendsto (fun n ↦ ∫ x in K, (W1p.value (u' n) x - W1p.value u_lim x) ^ 2) atTop (𝓝 0))
    (ψ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    let vψ := W1p.restrictL (le_top : Ω₀ ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
    ⟪W1p.gradient u_lim, W1p.gradient vψ⟫_ℝ +
        robinShift E (r / 2) R 0 * ⟪W1p.value u_lim, W1p.value vψ⟫_ℝ =
      ⟪W1p.value G, W1p.value vψ⟫_ℝ := by
  dsimp only
  have h0 : (0 : WithLp 2 (ℝ × E)) ∈ (Ω₀ : Set (WithLp 2 (ℝ × E))) :=
    hball (Metric.mem_ball_self hr)
  let Λ : ℝ := robinShift E (r / 2) R 0
  let vψ : W1p volume Ω₀ 2 := W1p.restrictL (le_top : Ω₀ ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
  let vψn : ∀ n, W1p volume (ex'.domain n) 2 := fun n ↦ W1p.restrictL (ex'.subsetDomain n) vψ
  have hval_sub_lim : Tendsto (fun n ↦
      ‖W1p.value (u' n) - W1p.value (W1p.restrictL (ex'.subsetDomain n) u_lim)‖) atTop (𝓝 0) :=
    ex'.tendsto_norm_value_sub_restrictL hΩ₀_conv hball hsub hB0_nn hu'_bd hu'_cpt
  have hu'_grad_bd : ∀ n, ‖W1p.gradient (u' n)‖ ≤ B0 := fun n ↦
    (norm_gradient_le_w1p_norm (u' n)).trans (hu'_bd n)
  have hvψ_grad : W1p.gradient vψ =ᵐ[volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ gradient (ψ : WithLp 2 (ℝ × E) → ℝ) x :=
    (W1p.gradient_restrictL_ae (le_top : Ω₀ ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)).trans
      (ae_restrict_of_ae (W1p.gradient_ofTestFunctionₗ_top_ae (p := 2) ψ))
  have hvψn_grad : ∀ n, W1p.gradient (vψn n) =ᵐ[volume.restrict (ex'.domain n : Set _)]
      fun x ↦ gradient (ψ : WithLp 2 (ℝ × E) → ℝ) x := fun n ↦
    (W1p.gradient_restrictL_ae (ex'.subsetDomain n) vψ).trans
      (hvψ_grad.filter_mono (ae_mono (Measure.restrict_mono (ex'.subsetDomain n) le_rfl)))
  have hgrad_lim : Tendsto (fun n ↦ ⟪W1p.gradient (u' n), W1p.gradient (vψn n)⟫_ℝ)
      atTop (𝓝 ⟪W1p.gradient u_lim, W1p.gradient vψ⟫_ℝ) := by
    have hbase := tendsto_inner_gradient_of_dilated ex' hΩ₀_conv h0 hsub hB0_nn hu'_grad_bd
      hw'_grad hw'_lim ψ
    have hR_eq : ⟪W1p.gradient u_lim, W1p.gradient vψ⟫_ℝ =
        ∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
          ⟪W1p.gradient u_lim x, gradient (ψ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ := by
      rw [L2.inner_def]
      exact integral_congr_ae (hvψ_grad.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
    rw [hR_eq]
    refine hbase.congr fun n ↦ ?_
    rw [L2.inner_def]
    exact (integral_congr_ae ((hvψn_grad n).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])).symm
  have hval_lhs_lim : Tendsto (fun n ↦ ⟪W1p.value (u' n), W1p.value (vψn n)⟫_ℝ)
      atTop (𝓝 ⟪W1p.value u_lim, W1p.value vψ⟫_ℝ) := by
    have hpart1 : Tendsto (fun n ↦
        ⟪W1p.value (u' n) - W1p.value (W1p.restrictL (ex'.subsetDomain n) u_lim),
          W1p.value (vψn n)⟫_ℝ) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_)
        (by simpa only [zero_mul] using hval_sub_lim.mul_const ‖W1p.value vψ‖)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (norm_value_restrictL_le_value (ex'.subsetDomain n) vψ) (norm_nonneg _))
    have hpart2 : Tendsto (fun n ↦
        ⟪W1p.value (W1p.restrictL (ex'.subsetDomain n) u_lim), W1p.value (vψn n)⟫_ℝ)
        atTop (𝓝 ⟪W1p.value u_lim, W1p.value vψ⟫_ℝ) := by
      have hbase := tendsto_integral_restrict_domain_mul ex' (W1p.value u_lim) (W1p.value vψ)
      rw [l2_inner_eq_integral_mul (W1p.value u_lim) (W1p.value vψ)]
      refine hbase.congr fun n ↦ ?_
      rw [l2_inner_eq_integral_mul]
      refine (integral_congr_ae ?_).symm
      filter_upwards [W1p.value_restrictL_ae (ex'.subsetDomain n) u_lim,
        W1p.value_restrictL_ae (ex'.subsetDomain n) vψ] with x h1 h2
      rw [h1, h2]
    simpa only [zero_add] using (hpart1.add hpart2).congr fun n ↦ by
      rw [← inner_add_left, sub_add_cancel]
  have hrhs_lim : Tendsto (fun n ↦
      ⟪W1p.value (W1p.restrictL (ex'.subsetDomain n) G), W1p.value (vψn n)⟫_ℝ)
      atTop (𝓝 ⟪W1p.value G, W1p.value vψ⟫_ℝ) := by
    have hbase := tendsto_integral_restrict_domain_mul ex' (W1p.value G) (W1p.value vψ)
    rw [l2_inner_eq_integral_mul (W1p.value G) (W1p.value vψ)]
    refine hbase.congr fun n ↦ ?_
    rw [l2_inner_eq_integral_mul]
    refine (integral_congr_ae ?_).symm
    filter_upwards [W1p.value_restrictL_ae (ex'.subsetDomain n) G,
      W1p.value_restrictL_ae (ex'.subsetDomain n) vψ] with x h1 h2
    rw [h1, h2]
  have hlhs_lim := hgrad_lim.add (hval_lhs_lim.const_mul Λ)
  have hseq_eq : (fun n ↦ ⟪W1p.gradient (u' n), W1p.gradient (vψn n)⟫_ℝ +
        Λ * ⟪W1p.value (u' n), W1p.value (vψn n)⟫_ℝ) =
      fun n ↦ ⟪W1p.value (W1p.restrictL (ex'.subsetDomain n) G), W1p.value (vψn n)⟫_ℝ :=
    funext fun n ↦ hu'_eq n (vψn n)
  rw [hseq_eq] at hlhs_lim
  exact tendsto_nhds_unique hlhs_lim hrhs_lim

/-- **Centered convex dilated approximating sequence**: constructs an inner smooth convex
exhaustion `ex'` and dilated `W^{2,2}(Ω₀)` functions `w' n` converging in `W^{1,2}(Ω₀)` to `u_lim`
with uniform `W^{2,2}` bounds and compact `L²` convergence of the un-dilated solutions `u' n`. -/
private lemma centered_dilated_approx_of_w1p
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (hΩ₀_conv : Convex ℝ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hball : Metric.ball (0 : WithLp 2 (ℝ × E)) r ⊆ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hsub : (Ω₀ : Set (WithLp 2 (ℝ × E))) ⊆ Metric.ball (0 : WithLp 2 (ℝ × E)) R)
    {L : ℝ≥0} (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (G : W1p volume Ω₀ 2) :
    let X := WithLp 2 (ℝ × E)
    let dX : ℕ := Module.finrank ℝ X
    let Λ : ℝ := robinShift E (r / 2) R 0
    let CH : ℝ := 2 * (2 * Λ + 1) ^ 2 + bochnerReillyConst E (r / 2) R * 4
    ∃ (ex' : SmoothConvexExhaustion Ω₀ r R)
      (u' : ∀ n, W1p volume (ex'.domain n) 2)
      (w' : ℕ → Wkp volume Ω₀ 2 2)
      (u_lim : W1p volume Ω₀ 2),
      (∀ n, ‖u' n‖ ≤ 2 * ‖W1p.value G‖) ∧
      (∀ n (v : W1p volume (ex'.domain n) 2),
        ⟪W1p.gradient (u' n), W1p.gradient v⟫_ℝ + Λ * ⟪W1p.value (u' n), W1p.value v⟫_ℝ =
          ⟪W1p.value (W1p.restrictL (ex'.subsetDomain n) G), W1p.value v⟫_ℝ) ∧
      (∀ n, ‖w' n‖ ≤ Real.sqrt ((2 : ℝ) ^ dX * (4 + CH)) * ‖W1p.value G‖) ∧
      (∀ n, ‖Wkp.iteratedGradient 1 (w' n)‖ ^ 2 ≤
        (ex'.scale n) ^ 4 * (((ex'.scale n) ^ dX)⁻¹ * (CH * ‖W1p.value G‖ ^ 2))) ∧
      Tendsto (fun n ↦ (Wkp.lowerOrder 1 (w' n) : W1p volume Ω₀ 2)) atTop (𝓝 u_lim) ∧
      (∀ n, W1p.gradient (Wkp.lowerOrder 1 (w' n)) =ᵐ[volume.restrict (Ω₀ : Set X)]
        fun x ↦ ex'.scale n • W1p.gradient (u' n) (ex'.scale n • x)) ∧
      (∀ K : Set X, IsCompact K → K ⊆ (Ω₀ : Set X) →
        Tendsto (fun n ↦ ∫ x in K, (W1p.value (u' n) x - W1p.value u_lim x) ^ 2)
          atTop (𝓝 0)) := by
  intro X dX Λ CH
  have hr' : 0 < r / 2 := half_pos hr
  have hR0 : 0 < R := lt_of_lt_of_le hr hR
  have hΛ_pos : 0 < Λ := robinShift_pos hr'
  have hBR_pos : 0 < bochnerReillyConst E (r / 2) R := bochnerReillyConst_pos hr' hR0
  have hCH_pos : 0 < CH := by dsimp only [CH]; positivity
  have hb₀ : Bornology.IsBounded (Ω₀ : Set X) := Metric.isBounded_ball.subset hsub
  have h0 : (0 : X) ∈ (Ω₀ : Set X) := hball (Metric.mem_ball_self hr)
  let ex : SmoothConvexExhaustion Ω₀ r R :=
    Classical.choice (exists_smoothConvexExhaustion hΩ₀_conv hr hR hball hsub)
  let hΩk (k : ℕ) := (ex.isSmoothConvex k).isLipschitzDomainWith (L := 1) zero_lt_one
  have hsol := fun k ↦ exists_smooth_neumann_approx_bound hr hR
    (ex.isSmoothConvex k) (hΩk k) (ex.subsetDomain k) G
  choose u U2 hlow1 hu_eq hu_bd hhess_u using hsol
  have hpull := fun k ↦ dilation_pullback_w22
    (lt_of_lt_of_le (by norm_num) (ex.halfLeScale k)) (ex.smulSubset k) (U2 k)
  choose w hw_val hw_grad hw_val_bd hw_grad_bd hw_hess_bd using hpull
  have hw_bd : ∀ k, ‖w k‖ ≤ Real.sqrt ((2 : ℝ) ^ dX * (4 + CH)) * ‖W1p.value G‖ := fun k ↦ by
    have hlam_pos : 0 < ex.scale k := lt_of_lt_of_le (by norm_num) (ex.halfLeScale k)
    have hinv_le : ((ex.scale k) ^ dX)⁻¹ ≤ (2 : ℝ) ^ dX := by
      rw [← inv_pow]
      refine pow_le_pow_left₀ (inv_nonneg.2 hlam_pos.le) ?_ dX
      rw [inv_le_iff_one_le_mul₀ hlam_pos]
      linarith only [ex.halfLeScale k]
    have hnw_sq : ‖w k‖ ^ 2 = ‖W1p.value (Wkp.lowerOrder 1 (w k))‖ ^ 2 +
        ‖W1p.gradient (Wkp.lowerOrder 1 (w k))‖ ^ 2 + ‖Wkp.iteratedGradient 1 (w k)‖ ^ 2 := by
      rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 (w k),
        Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 (Wkp.lowerOrder 1 (w k)),
        Wkp.lowerOrder_zero, Wkp.iteratedGradient_zero]
    have hu_sq : ‖W1p.value (Wkp.lowerOrder 1 (U2 k))‖ ^ 2 +
        ‖W1p.gradient (Wkp.lowerOrder 1 (U2 k))‖ ^ 2 ≤ 4 * ‖W1p.value G‖ ^ 2 := by
      rw [hlow1 k, ← W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u k)]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hu_bd k) 2).trans_eq (by ring)
    have hlam2 : (ex.scale k) ^ 2 ≤ 1 := pow_le_one₀ hlam_pos.le (ex.scaleLtOne k).le
    have hlam4 : (ex.scale k) ^ 4 ≤ 1 := pow_le_one₀ hlam_pos.le (ex.scaleLtOne k).le
    have hvg : ‖W1p.value (Wkp.lowerOrder 1 (w k))‖ ^ 2 +
        ‖W1p.gradient (Wkp.lowerOrder 1 (w k))‖ ^ 2 ≤
        (2 : ℝ) ^ dX * (4 * ‖W1p.value G‖ ^ 2) := by
      calc ‖W1p.value (Wkp.lowerOrder 1 (w k))‖ ^ 2 +
            ‖W1p.gradient (Wkp.lowerOrder 1 (w k))‖ ^ 2
          ≤ ((ex.scale k) ^ dX)⁻¹ * ‖W1p.value (Wkp.lowerOrder 1 (U2 k))‖ ^ 2 +
              1 * (((ex.scale k) ^ dX)⁻¹ * ‖W1p.gradient (Wkp.lowerOrder 1 (U2 k))‖ ^ 2) :=
            add_le_add (hw_val_bd k)
              ((hw_grad_bd k).trans (mul_le_mul_of_nonneg_right hlam2 (by positivity)))
        _ = ((ex.scale k) ^ dX)⁻¹ * (‖W1p.value (Wkp.lowerOrder 1 (U2 k))‖ ^ 2 +
              ‖W1p.gradient (Wkp.lowerOrder 1 (U2 k))‖ ^ 2) := by ring
        _ ≤ (2 : ℝ) ^ dX * (4 * ‖W1p.value G‖ ^ 2) :=
            mul_le_mul hinv_le hu_sq (by positivity) (by positivity)
    have hh : ‖Wkp.iteratedGradient 1 (w k)‖ ^ 2 ≤
        (2 : ℝ) ^ dX * (CH * ‖W1p.value G‖ ^ 2) := by
      calc ‖Wkp.iteratedGradient 1 (w k)‖ ^ 2
          ≤ 1 * (((ex.scale k) ^ dX)⁻¹ * ‖Wkp.iteratedGradient 1 (U2 k)‖ ^ 2) :=
            (hw_hess_bd k).trans (mul_le_mul_of_nonneg_right hlam4 (by positivity))
        _ = ((ex.scale k) ^ dX)⁻¹ * ‖Wkp.iteratedGradient 1 (U2 k)‖ ^ 2 := one_mul _
        _ ≤ (2 : ℝ) ^ dX * (CH * ‖W1p.value G‖ ^ 2) :=
            mul_le_mul hinv_le (hhess_u k) (sq_nonneg _) (by positivity)
    have hsq_le : ‖w k‖ ^ 2 ≤
        (Real.sqrt ((2 : ℝ) ^ dX * (4 + CH)) * ‖W1p.value G‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hnw_sq]
      linarith
    simpa only [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (by positivity : 0 ≤
        Real.sqrt ((2 : ℝ) ^ dX * (4 + CH)) * ‖W1p.value G‖)] using
      Real.sqrt_le_sqrt hsq_le
  obtain ⟨u_lim, φ, hφ, hw_lim⟩ :=
    Wkp.exists_subseq_tendsto_lowerOrder_of_isLipschitzDomainWith hΩ₀ hb₀ 1 hw_bd
  let ex' : SmoothConvexExhaustion Ω₀ r R :=
    { domain := fun n ↦ ex.domain (φ n)
      definingFun := fun n ↦ ex.definingFun (φ n)
      scale := fun n ↦ ex.scale (φ n)
      isSmoothConvex := fun n ↦ ex.isSmoothConvex (φ n)
      subsetDomain := fun n ↦ ex.subsetDomain (φ n)
      closureSubset := fun n ↦ ex.closureSubset (φ n)
      halfLeScale := fun n ↦ ex.halfLeScale (φ n)
      scaleLtOne := fun n ↦ ex.scaleLtOne (φ n)
      tendstoScale := ex.tendstoScale.comp hφ.tendsto_atTop
      smulSubset := fun n ↦ ex.smulSubset (φ n) }
  let u' : ∀ n, W1p volume (ex'.domain n) 2 := fun n ↦ u (φ n)
  let w' : ℕ → Wkp volume Ω₀ 2 2 := fun n ↦ w (φ n)
  have hw'_lim1 : Tendsto (fun n ↦ (Wkp.lowerOrder 1 (w' n) : W1p volume Ω₀ 2)) atTop
      (𝓝 (u_lim : W1p volume Ω₀ 2)) := by
    have ⟨hval, hgrad⟩ := (Wkp.tendsto_iff_lowerOrder_iteratedGradient 0).1 hw_lim
    simp_rw [Wkp.lowerOrder_zero] at hval
    simp_rw [Wkp.iteratedGradient_zero] at hgrad
    exact W1p.tendsto_iff_value_gradient.2 ⟨hval, hgrad⟩
  have hw'_val : ∀ n, W1p.value (Wkp.lowerOrder 1 (w' n)) =ᵐ[volume.restrict (Ω₀ : Set X)]
      fun x ↦ W1p.value (u' n) (ex'.scale n • x) := fun n ↦ by
    have h1 := hw_val (φ n)
    have h2 : W1p.value (Wkp.lowerOrder 1 (U2 (φ n))) = W1p.value (u' n) :=
      congrArg W1p.value (hlow1 (φ n))
    rw [h2] at h1
    exact h1
  have hw'_grad : ∀ n, W1p.gradient (Wkp.lowerOrder 1 (w' n)) =ᵐ[volume.restrict (Ω₀ : Set X)]
      fun x ↦ ex'.scale n • W1p.gradient (u' n) (ex'.scale n • x) := fun n ↦ by
    have h1 := hw_grad (φ n)
    have h2 : W1p.gradient (Wkp.lowerOrder 1 (U2 (φ n))) = W1p.gradient (u' n) :=
      congrArg W1p.gradient (hlow1 (φ n))
    rw [h2] at h1
    exact h1
  refine ⟨ex', u', w', u_lim, fun n ↦ hu_bd (φ n), fun n v ↦ hu_eq (φ n) v,
    fun n ↦ hw_bd (φ n), ?_, hw'_lim1, hw'_grad, fun K hK_cpt hK_sub ↦
      tendsto_compact_l2_of_dilated_tendsto hΩ₀ hb₀ hΩ₀_conv h0 ex'.halfLeScale
        ex'.scaleLtOne ex'.tendstoScale hw'_val
        (W1p.tendsto_iff_value_gradient.1 hw'_lim1).1 hK_cpt hK_sub⟩
  intro n
  exact (hw_hess_bd (φ n)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hhess_u (φ n))
      (inv_nonneg.2 (pow_nonneg (lt_of_lt_of_le (by norm_num) (ex'.halfLeScale n)).le _)))
    (pow_nonneg (lt_of_lt_of_le (by norm_num) (ex'.halfLeScale n)).le 4))

/-- **Centered convex `W^{2,2}` Neumann lift for `W^{1,2}(Ω₀)` forcing**: on a bounded convex
Lipschitz domain `Ω₀ ⊆ ℝ × E` satisfying `B(0, r) ⊆ Ω₀ ⊆ B(0, R)`, for every `G ∈ W^{1,2}(Ω₀)`
there exists `W ∈ W^{2,2}(Ω₀)` whose first-order part solves `(Λ I - Δ) u = G` weakly with
homogeneous Neumann condition (`Λ = robinShift E (r / 2) R 0`) and satisfies
`‖W‖ ≤ C₀ * ‖W1p.value G‖` for a constant `C₀ > 0` depending only on `(E, r, R)`. -/
private lemma centered_exists_w22_neumann_of_w1p
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (hΩ₀_conv : Convex ℝ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hball : Metric.ball (0 : WithLp 2 (ℝ × E)) r ⊆ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hsub : (Ω₀ : Set (WithLp 2 (ℝ × E))) ⊆ Metric.ball (0 : WithLp 2 (ℝ × E)) R)
    {L : ℝ≥0} (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ G : W1p volume Ω₀ 2,
        ∃ W : Wkp volume Ω₀ 2 2,
          (∀ v : W1p volume Ω₀ 2,
            ⟪W1p.gradient (Wkp.lowerOrder 1 W), W1p.gradient v⟫_ℝ +
              robinShift E (r / 2) R 0 *
                ⟪W1p.value (Wkp.lowerOrder 1 W), W1p.value v⟫_ℝ =
            ⟪W1p.value G, W1p.value v⟫_ℝ) ∧
          ‖W‖ ≤ C₀ * ‖W1p.value G‖ := by
  let X := WithLp 2 (ℝ × E)
  let dX : ℕ := Module.finrank ℝ X
  let Λ : ℝ := robinShift E (r / 2) R 0
  let CH : ℝ := 2 * (2 * Λ + 1) ^ 2 + bochnerReillyConst E (r / 2) R * 4
  set C₀ : ℝ :=
    Real.sqrt ((2 : ℝ) ^ dX * (4 + CH)) + Real.sqrt ((dX : ℝ) * CH) with hC₀_def
  have hr' : 0 < r / 2 := half_pos hr
  have hR0 : 0 < R := lt_of_lt_of_le hr hR
  have hΛ_pos : 0 < Λ := robinShift_pos hr'
  have hBR_pos : 0 < bochnerReillyConst E (r / 2) R := bochnerReillyConst_pos hr' hR0
  have hCH_pos : 0 < CH := by dsimp only [CH]; positivity
  have hC₀_pos : 0 < C₀ := by
    have h1 : 0 < Real.sqrt ((2 : ℝ) ^ dX * (4 + CH)) := Real.sqrt_pos.2 (by positivity)
    have h2 : 0 ≤ Real.sqrt ((dX : ℝ) * CH) := Real.sqrt_nonneg _
    linarith [hC₀_def]
  refine ⟨C₀, hC₀_pos, fun G ↦ ?_⟩
  have hb₀ : Bornology.IsBounded (Ω₀ : Set X) := Metric.isBounded_ball.subset hsub
  obtain ⟨ex', u', w', u_lim, hu'_bd, hu'_eq, hw'_bd, hw'_hess, hw'_lim1, hw'_grad, hu'_cpt⟩ :=
    centered_dilated_approx_of_w1p hr hR hΩ₀_conv hball hsub hΩ₀ G
  let B0 : ℝ := 2 * ‖W1p.value G‖
  have hB0_nn : 0 ≤ B0 := by dsimp only [B0]; positivity
  have hlim_eq_test : ∀ ψ : 𝓓((⊤ : Opens X), ℝ),
      let vψ := W1p.restrictL (le_top : Ω₀ ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
      ⟪W1p.gradient u_lim, W1p.gradient vψ⟫_ℝ + Λ * ⟪W1p.value u_lim, W1p.value vψ⟫_ℝ =
        ⟪W1p.value G, W1p.value vψ⟫_ℝ := fun ψ ↦
    centered_neumann_limit_test_eq ex' hr hΩ₀_conv hball hsub hB0_nn
      hu'_bd hu'_eq hw'_grad hw'_lim1 hu'_cpt ψ
  have hlim_eq : ∀ v : W1p volume Ω₀ 2,
      ⟪W1p.gradient u_lim, W1p.gradient v⟫_ℝ + Λ * ⟪W1p.value u_lim, W1p.value v⟫_ℝ =
        ⟪W1p.value G, W1p.value v⟫_ℝ := by
    have hc_val : Continuous (fun v : W1p volume Ω₀ 2 ↦ W1p.value v) :=
      ((W1p.valueL (mu := volume) (Omega := Ω₀) (p := 2)).continuous).congr
        fun v ↦ W1p.valueL_apply v
    have hc_grad : Continuous (fun v : W1p volume Ω₀ 2 ↦ W1p.gradient v) :=
      ((W1p.gradientL (mu := volume) (Omega := Ω₀) (p := 2)).continuous).congr
        fun v ↦ W1p.gradientL_apply v
    have hcL : Continuous fun v : W1p volume Ω₀ 2 ↦
        ⟪W1p.gradient u_lim, W1p.gradient v⟫_ℝ + Λ * ⟪W1p.value u_lim, W1p.value v⟫_ℝ :=
      (continuous_const.inner hc_grad).add
        (continuous_const.mul (continuous_const.inner hc_val))
    have hcR : Continuous fun v : W1p volume Ω₀ 2 ↦ ⟪W1p.value G, W1p.value v⟫_ℝ :=
      continuous_const.inner hc_val
    intro v
    exact (W1p.denseRange_restrictL_ofTestFunctionₗ_top (p := 2) ENNReal.ofNat_ne_top hΩ₀
      hb₀).induction_on v (isClosed_eq hcL hcR) hlim_eq_test
  have ha_lim : Tendsto
      (fun n ↦ (ex'.scale n) ^ 4 * (((ex'.scale n) ^ dX)⁻¹ * (CH * ‖W1p.value G‖ ^ 2)))
      atTop (𝓝 (CH * ‖W1p.value G‖ ^ 2)) := by
    have hscale : Tendsto (fun n ↦ (ex'.scale n) ^ 4) atTop (𝓝 1) := by
      simpa only [one_pow] using ex'.tendstoScale.pow 4
    have hinv : Tendsto (fun n ↦ ((ex'.scale n) ^ dX)⁻¹) atTop (𝓝 1) := by
      simpa only [one_pow, inv_one] using
        (ex'.tendstoScale.pow dX).inv₀ (pow_ne_zero dX one_ne_zero)
    simpa only [one_mul] using hscale.mul (hinv.mul tendsto_const_nhds)
  obtain ⟨W₀, hW₀_low, hW₀_hess⟩ :=
    exists_w22_of_tendsto_lowerOrder_and_hessian_sq_le hw'_lim1 hw'_hess ha_lim
  refine ⟨W₀, ?_, ?_⟩
  · rwa [hW₀_low]
  · have hH_le : ‖Wkp.iteratedGradient 1 W₀‖ ≤
        Real.sqrt ((dX : ℝ) * CH) * ‖W1p.value G‖ := by
      have hsq : ‖Wkp.iteratedGradient 1 W₀‖ ^ 2 ≤
          (Real.sqrt ((dX : ℝ) * CH) * ‖W1p.value G‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        exact hW₀_hess.trans_eq (by ring)
      simpa only [Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt ((dX : ℝ) * CH) * ‖W1p.value G‖)] using
        Real.sqrt_le_sqrt hsq
    have hlow_le : ‖Wkp.lowerOrder 1 W₀‖ ≤
        Real.sqrt ((2 : ℝ) ^ dX * (4 + CH)) * ‖W1p.value G‖ := by
      have h1 : Tendsto (fun n ↦ ‖Wkp.lowerOrder 1 (w' n)‖) atTop (𝓝 ‖u_lim‖) :=
        (continuous_norm.tendsto u_lim).comp hw'_lim1
      have hbd1 : ∀ n, ‖Wkp.lowerOrder 1 (w' n)‖ ≤
          Real.sqrt ((2 : ℝ) ^ dX * (4 + CH)) * ‖W1p.value G‖ := fun n ↦
        (Wkp.norm_lowerOrder_le 1 (w' n)).trans (hw'_bd n)
      rw [hW₀_low]
      exact le_of_tendsto' h1 hbd1
    have hC₀_eq : Real.sqrt ((2 : ℝ) ^ dX * (4 + CH)) * ‖W1p.value G‖ +
        Real.sqrt ((dX : ℝ) * CH) * ‖W1p.value G‖ = C₀ * ‖W1p.value G‖ := by
      rw [hC₀_def]
      ring
    calc ‖W₀‖ ≤ ‖Wkp.lowerOrder 1 W₀‖ + ‖Wkp.iteratedGradient 1 W₀‖ :=
          Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 W₀
      _ ≤ Real.sqrt ((2 : ℝ) ^ dX * (4 + CH)) * ‖W1p.value G‖ +
            Real.sqrt ((dX : ℝ) * CH) * ‖W1p.value G‖ :=
          add_le_add hlow_le hH_le
      _ = C₀ * ‖W1p.value G‖ := hC₀_eq

/-- **Uniqueness of weak `W^{1,2}` Neumann solutions**: coercivity of `neumannForm` implies
that two `W^{1,2}(Ω)` functions satisfying the same shifted Neumann weak formulation coincide. -/
private lemma w1p_neumann_unique {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} {Λ : ℝ} (hΛ : 0 < Λ)
    (f' : Lp ℝ 2 (volume.restrict (Ω : Set F)))
    {u₁ u₂ : W1p volume Ω 2}
    (h1 : ∀ v, ⟪W1p.gradient u₁, W1p.gradient v⟫_ℝ + Λ * ⟪W1p.value u₁, W1p.value v⟫_ℝ =
      ⟪f', W1p.value v⟫_ℝ)
    (h2 : ∀ v, ⟪W1p.gradient u₂, W1p.gradient v⟫_ℝ + Λ * ⟪W1p.value u₂, W1p.value v⟫_ℝ =
      ⟪f', W1p.value v⟫_ℝ) :
    u₁ = u₂ := by
  have h1' : neumannForm Ω Λ u₁ = neumannForm Ω Λ u₂ := by
    ext v
    rw [neumannForm_apply, neumannForm_apply, h1 v, h2 v]
  have hdiff : neumannForm Ω Λ (u₁ - u₂) (u₁ - u₂) = 0 := by
    rw [map_sub (neumannForm Ω Λ) u₁ u₂, sub_apply, h1', sub_self]
  obtain ⟨c, hc_pos, hcoer⟩ := isCoercive_neumannForm Ω hΛ
  have hle : c * ‖u₁ - u₂‖ * ‖u₁ - u₂‖ ≤ 0 := hdiff ▸ hcoer (u₁ - u₂)
  have hsq0 : ‖u₁ - u₂‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))))

/-- **Centered convex `W^{2,2}` Neumann lift for arbitrary `L²(Ω₀)` forcing**: extending from
`W^{1,2}_0(Ω₀)` to all `f₀ ∈ L²(Ω₀)` by density of `W1p0.valueL` and completeness of
`W^{2,2}(Ω₀)`. -/
private lemma centered_exists_w22_neumann_of_l2
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (hΩ₀_conv : Convex ℝ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hball : Metric.ball (0 : WithLp 2 (ℝ × E)) r ⊆ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hsub : (Ω₀ : Set (WithLp 2 (ℝ × E))) ⊆ Metric.ball (0 : WithLp 2 (ℝ × E)) R)
    {L : ℝ≥0} (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (f₀ : Lp ℝ 2 (volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E))))) :
    ∃ W₀ : Wkp volume Ω₀ 2 2,
      ∀ v : W1p volume Ω₀ 2,
        ⟪W1p.gradient (Wkp.lowerOrder 1 W₀), W1p.gradient v⟫_ℝ +
          robinShift E (r / 2) R 0 *
            ⟪W1p.value (Wkp.lowerOrder 1 W₀), W1p.value v⟫_ℝ =
        ⟪f₀, W1p.value v⟫_ℝ := by
  let Λ : ℝ := robinShift E (r / 2) R 0
  have hΛ_pos : 0 < Λ := robinShift_pos (half_pos hr)
  obtain ⟨C₀, hC₀_pos, hG_lift⟩ :=
    centered_exists_w22_neumann_of_w1p hr hR hΩ₀_conv hball hsub hΩ₀
  have happrox : ∀ n : ℕ, ∃ g : W1p0 volume Ω₀ 2,
      dist f₀ (W1p0.valueL (mu := volume) (Omega := Ω₀) (p := 2) g) < 1 / ((n : ℝ) + 1) :=
    fun n ↦ Metric.mem_closure_range_iff.1
      (W1p0.denseRange_valueL_two (mu := volume) (Omega := Ω₀) f₀)
      (1 / ((n : ℝ) + 1)) (by positivity)
  choose g_seq hg_dist using happrox
  let G : ℕ → W1p volume Ω₀ 2 := fun n ↦ (g_seq n : W1p volume Ω₀ 2)
  have hG_lim : Tendsto (fun n ↦ W1p.value (G n)) atTop (𝓝 f₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hmaj : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hmaj
    rw [dist_comm, ← W1p0.valueL_apply (g_seq n)]
    exact (hg_dist n).le
  choose W hW_eq hW_bd using fun n ↦ hG_lift (G n)
  have hval_sub : ∀ u₁ u₂ : W1p volume Ω₀ 2,
      W1p.value (u₁ - u₂) = W1p.value u₁ - W1p.value u₂ := fun u₁ u₂ ↦ by
    simpa only [W1p.valueL_apply] using
      (W1p.valueL (mu := volume) (Omega := Ω₀) (p := 2)).map_sub u₁ u₂
  have hW_cauchy : CauchySeq W := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hG_lim.cauchySeq (ε / C₀) (div_pos hε hC₀_pos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    obtain ⟨Wdiff, hWdiff_eq, hWdiff_bd⟩ := hG_lift (G m - G n)
    have hfo_sub : Wkp.firstOrder 1 (W m - W n) =
        Wkp.firstOrder 1 (W m) - Wkp.firstOrder 1 (W n) := by
      rw [← Wkp.firstOrderL_apply 1 (W m - W n), map_sub,
        Wkp.firstOrderL_apply, Wkp.firstOrderL_apply]
    have hfo_eq : Wkp.firstOrder 1 (W m - W n) = Wkp.firstOrder 1 Wdiff := by
      refine w1p_neumann_unique hΛ_pos (W1p.value (G m - G n)) (fun v ↦ ?_) (fun v ↦ ?_)
      · rw [hfo_sub, W1p.gradient_sub, hval_sub, hval_sub (G m) (G n),
          inner_sub_left, inner_sub_left, inner_sub_left,
          Wkp.firstOrder_one, Wkp.firstOrder_one]
        linarith [hW_eq m v, hW_eq n v]
      · rw [Wkp.firstOrder_one]
        exact hWdiff_eq v
    have hW_sub_eq : W m - W n = Wdiff :=
      Wkp.ext 2 (by
        rw [← Wkp.value_firstOrder 1 (W m - W n), hfo_eq, Wkp.value_firstOrder 1 Wdiff])
    rw [dist_eq_norm, hW_sub_eq]
    calc ‖Wdiff‖ ≤ C₀ * ‖W1p.value (G m - G n)‖ := hWdiff_bd
      _ = C₀ * dist (W1p.value (G m)) (W1p.value (G n)) := by
          rw [dist_eq_norm, hval_sub]
      _ < C₀ * (ε / C₀) := mul_lt_mul_of_pos_left (hN m hm n hn) hC₀_pos
      _ = ε := mul_div_cancel₀ _ hC₀_pos.ne'
  obtain ⟨W₀, hW₀_lim⟩ := cauchySeq_tendsto_of_complete hW_cauchy
  refine ⟨W₀, fun v ↦ ?_⟩
  rw [← Wkp.firstOrder_one W₀]
  have hu_lim : Tendsto (fun n ↦ Wkp.firstOrder 1 (W n)) atTop
      (𝓝 (Wkp.firstOrder 1 W₀)) := by
    have ht := ((Wkp.firstOrderL (mu := volume) (Omega := Ω₀) (p := 2) 1).continuous.tendsto
      W₀).comp hW₀_lim
    rw [Wkp.firstOrderL_apply] at ht
    exact ht.congr fun n ↦ Wkp.firstOrderL_apply 1 (W n)
  have hval_lim : Tendsto (fun n ↦ W1p.value (Wkp.firstOrder 1 (W n))) atTop
      (𝓝 (W1p.value (Wkp.firstOrder 1 W₀))) := by
    have ht := ((W1p.valueL (mu := volume) (Omega := Ω₀) (p := 2)).continuous.tendsto
      (Wkp.firstOrder 1 W₀)).comp hu_lim
    rw [W1p.valueL_apply] at ht
    exact ht.congr fun n ↦ W1p.valueL_apply _
  have hgrad_lim : Tendsto (fun n ↦ W1p.gradient (Wkp.firstOrder 1 (W n))) atTop
      (𝓝 (W1p.gradient (Wkp.firstOrder 1 W₀))) := by
    have ht := ((W1p.gradientL (mu := volume) (Omega := Ω₀) (p := 2)).continuous.tendsto
      (Wkp.firstOrder 1 W₀)).comp hu_lim
    rw [W1p.gradientL_apply] at ht
    exact ht.congr fun n ↦ W1p.gradientL_apply _
  have hL : Tendsto (fun n ↦
      ⟪W1p.gradient (Wkp.firstOrder 1 (W n)), W1p.gradient v⟫_ℝ +
        Λ * ⟪W1p.value (Wkp.firstOrder 1 (W n)), W1p.value v⟫_ℝ)
      atTop
      (𝓝 (⟪W1p.gradient (Wkp.firstOrder 1 W₀), W1p.gradient v⟫_ℝ +
        Λ * ⟪W1p.value (Wkp.firstOrder 1 W₀), W1p.value v⟫_ℝ)) :=
    (hgrad_lim.inner tendsto_const_nhds).add
      ((hval_lim.inner tendsto_const_nhds).const_mul Λ)
  have hR : Tendsto (fun n ↦ ⟪W1p.value (G n), W1p.value v⟫_ℝ) atTop
      (𝓝 ⟪f₀, W1p.value v⟫_ℝ) :=
    hG_lim.inner tendsto_const_nhds
  rw [show (fun n ↦ ⟪W1p.gradient (Wkp.firstOrder 1 (W n)), W1p.gradient v⟫_ℝ +
      Λ * ⟪W1p.value (Wkp.firstOrder 1 (W n)), W1p.value v⟫_ℝ) =
      fun n ↦ ⟪W1p.value (G n), W1p.value v⟫_ℝ from
        funext fun n ↦ by rw [Wkp.firstOrder_one]; exact hW_eq n v] at hL
  exact tendsto_nhds_unique hL hR

end ExhaustionBounds

end CenteredConvexNeumann

/-! ### Section 2: Global `H²` regularity, continuous resolvent, and unique solvability -/

section ConvexGlobalRegularity

/-- Any `U ∈ W^{2,2}(Ω)` whose first-order restriction equals `neumannResolventW1p Ω hlam f`
automatically satisfies `IsNeumannH2 U` and `lam • Wkp.value 2 U - wkpWeakLaplacian U = f`. -/
private lemma isNeumannH2_and_shiftedLaplacian_of_firstOrder_eq_neumannResolventW1p {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {U : Wkp volume Ω 2 2} (hU_fo : Wkp.firstOrder 1 U = neumannResolventW1p Ω hlam f) :
    IsNeumannH2 U ∧ lam • Wkp.value 2 U - wkpWeakLaplacian U = f := by
  let u := neumannResolventW1p Ω hlam f
  have hstrong := (isNeumannH2_and_shiftedLaplacian_eq_iff hlam one_pos f U).2 fun φ ↦ by
    have hform := neumannForm_neumannResolventW1p Ω hlam f φ
    rw [neumannForm_eq_setIntegral, L2.inner_def] at hform
    have hI1 : Integrable (fun x ↦ ⟪W1p.gradient u x, W1p.gradient φ x⟫_ℝ)
        (volume.restrict (Ω : Set _)) := L2.integrable_inner (𝕜 := ℝ) _ _
    have hI2 : Integrable (fun x ↦ lam * (W1p.value u x * W1p.value φ x))
        (volume.restrict (Ω : Set _)) :=
      ((Lp.memLp (W1p.value u)).integrable_mul (Lp.memLp (W1p.value φ))).const_mul lam
    rw [integral_add hI1 hI2, integral_const_mul] at hform
    have hgrad_eq : ∫ x in (Ω : Set _),
        ⟪W1p.gradient (Wkp.firstOrder 1 U) x, W1p.gradient φ x⟫_ℝ =
        ∫ x in (Ω : Set _), ⟪W1p.gradient u x, W1p.gradient φ x⟫_ℝ := by
      rw [hU_fo]
    have hval_eq : ∫ x in (Ω : Set _), Wkp.value 2 U x * W1p.value φ x =
        ∫ x in (Ω : Set _), W1p.value u x * W1p.value φ x := by
      have hv : Wkp.value 2 U = W1p.value u :=
        (Wkp.value_firstOrder 1 U).symm.trans (congrArg W1p.value hU_fo)
      rw [hv]
    have hR : ∫ x in (Ω : Set _), ⟪f x, W1p.value φ x⟫_ℝ =
        ∫ x in (Ω : Set _), f x * W1p.value φ x :=
      integral_congr_ae (.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])
    rw [hgrad_eq, hval_eq, ← hR]
    linarith
  exact ⟨hstrong.1, by simpa only [one_smul] using hstrong.2⟩

/-- **Global `H²` regularity of the weak Neumann resolvent on bounded convex domains.**
For every bounded nonempty open convex domain `Ω ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 0`), every
shift `lam > 0`, and every source `f ∈ L²(Ω)`, the weak variational solution
`u = neumannResolventW1p Ω hlam f` of `(lam I - Δ) u = f` with homogeneous Neumann boundary
condition lifts to a global second-order Sobolev function `U ∈ W^{2,2}(Ω)` satisfying
`Wkp.firstOrder 1 U = u`, `TauCeti.PDE.IsNeumannH2 U`, and
`lam • Wkp.value 2 U - wkpWeakLaplacian U = f` in `L²(Ω)`. -/
theorem exists_w22_neumannResolventW1p_of_convex {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃ U : Wkp volume Ω 2 2,
      Wkp.firstOrder 1 U = neumannResolventW1p Ω hlam f ∧
      IsNeumannH2 U ∧
      lam • Wkp.value 2 U - wkpWeakLaplacian U = f := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact exists_w22_neumannResolventW1p_zero_dim hΩ_ne hlam f
  · let E := EuclideanSpace ℝ (Fin (d - 1))
    let X := WithLp 2 (ℝ × E)
    obtain ⟨x₀, hx₀⟩ := hΩ_ne
    let e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] X :=
      (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (-x₀)).trans
        (TauCeti.PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv
    let Ω₀ : Opens X := ⟨e.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin d))),
      Ω.isOpen.preimage e.symm.continuous⟩
    have hΩ₀_pre : (Ω₀ : Set X) = e.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin d))) := rfl
    have hΩ_pre : (Ω : Set (EuclideanSpace ℝ (Fin d))) = e ⁻¹' (Ω₀ : Set X) := by
      ext x
      change x ∈ (Ω : Set _) ↔ e.symm (e x) ∈ (Ω : Set _)
      rw [e.symm_apply_apply]
    have hΩ₀_img : (Ω₀ : Set X) = e '' (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      ext y
      simp only [hΩ₀_pre, mem_preimage, mem_image]
      exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
        fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, e.symm_apply_apply]; exact hx⟩
    have h0_mem : (0 : X) ∈ (Ω₀ : Set X) := by
      rw [hΩ₀_pre, mem_preimage]
      have hsymm0 : e.symm 0 = x₀ := by
        apply e.injective
        rw [e.apply_symm_apply]
        simp [e]
      rwa [hsymm0]
    obtain ⟨r, hr, hball₀⟩ := Metric.isOpen_iff.1 Ω₀.isOpen 0 h0_mem
    obtain ⟨R₀, hR₀⟩ := (hΩ₀_img ▸ e.lipschitzWith.isBounded_image hΩ_bdd).subset_ball 0
    let R : ℝ := max R₀ r
    have hR : r ≤ R := le_max_right R₀ r
    have hsub₀ : (Ω₀ : Set X) ⊆ Metric.ball (0 : X) R :=
      hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ r))
    have hΩ₀_conv : Convex ℝ (Ω₀ : Set X) := hΩ₀_img ▸ hΩ_conv.affine_image e.toAffineMap
    have hΩ₀_lip := Convex.isLipschitzDomainWith_three_mul_div hΩ₀_conv Ω₀.isOpen hr hball₀ hsub₀
    let u : W1p volume Ω 2 := neumannResolventW1p Ω hlam f
    let u₀ : W1p volume Ω₀ 2 := W1p.compAffineIsometryEquivL e.symm hΩ₀_pre u
    have hmp_symm : MeasurePreserving e.symm
        (volume.restrict (Ω₀ : Set X))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      have hmp_all : MeasurePreserving e.symm volume volume := by
        have heq : (e.symm : X → EuclideanSpace ℝ (Fin d)) =
            fun y ↦ (TauCeti.PDE.euclideanSplitEquiv hd).symm y + x₀ := by
          funext y
          rw [e.symm_apply_eq]
          simp only [e, AffineIsometryEquiv.coe_trans, Function.comp_apply,
            AffineIsometryEquiv.coe_constVAdd, vadd_eq_add,
            LinearIsometryEquiv.coe_toAffineIsometryEquiv]
          rw [add_comm _ x₀, neg_add_cancel_left]
          exact ((TauCeti.PDE.euclideanSplitEquiv hd).apply_symm_apply y).symm
        rw [heq]
        exact (measurePreserving_add_right volume x₀).comp
          (TauCeti.PDE.euclideanSplitEquiv hd).symm.measurePreserving
      rw [hΩ₀_pre]
      exact hmp_all.restrict_preimage Ω.isOpen.measurableSet
    let f₀ : Lp ℝ 2 (volume.restrict (Ω₀ : Set X)) := Lp.compMeasurePreserving e.symm hmp_symm f
    have hu₀_weak : ∀ w : W1p volume Ω₀ 2,
        ⟪W1p.gradient u₀, W1p.gradient w⟫_ℝ + lam * ⟪W1p.value u₀, W1p.value w⟫_ℝ =
          ⟪f₀, W1p.value w⟫_ℝ := by
      intro w
      let w' : W1p volume Ω 2 := W1p.compAffineIsometryEquivL e hΩ_pre w
      have hw_back : W1p.compAffineIsometryEquivL e.symm hΩ₀_pre w' = w :=
        W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL e hΩ_pre hΩ₀_pre w
      have hgrad_w : (W1p.gradient w : X → X) =ᵐ[volume.restrict (Ω₀ : Set X)]
          fun y ↦ e.symm.linearIsometryEquiv.symm (W1p.gradient w' (e.symm y)) := by
        rw [← hw_back]
        exact W1p.gradient_compAffineIsometryEquivL_ae e.symm hΩ₀_pre w'
      have hval_w : (W1p.value w : X → ℝ) =ᵐ[volume.restrict (Ω₀ : Set X)]
          fun y ↦ W1p.value w' (e.symm y) := by
        rw [← hw_back]
        exact W1p.value_compAffineIsometryEquivL_ae e.symm hΩ₀_pre w'
      have hG : ⟪W1p.gradient u₀, W1p.gradient w⟫_ℝ = ⟪W1p.gradient u, W1p.gradient w'⟫_ℝ := by
        rw [L2.inner_def, L2.inner_def]
        refine (integral_congr_ae ?_).trans
          (hmp_symm.integral_comp e.symm.toHomeomorph.measurableEmbedding
            (fun x ↦ ⟪W1p.gradient u x, W1p.gradient w' x⟫_ℝ))
        filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae e.symm hΩ₀_pre u,
          hgrad_w] with y h1 h2
        rw [h1, h2, e.symm.linearIsometryEquiv.symm.inner_map_map]
      have hV : ⟪W1p.value u₀, W1p.value w⟫_ℝ = ⟪W1p.value u, W1p.value w'⟫_ℝ := by
        rw [L2.inner_def, L2.inner_def]
        refine (integral_congr_ae ?_).trans
          (hmp_symm.integral_comp e.symm.toHomeomorph.measurableEmbedding
            (fun x ↦ ⟪W1p.value u x, W1p.value w' x⟫_ℝ))
        filter_upwards [W1p.value_compAffineIsometryEquivL_ae e.symm hΩ₀_pre u,
          hval_w] with y h1 h2
        rw [h1, h2]
      have hF : ⟪f₀, W1p.value w⟫_ℝ = ⟪f, W1p.value w'⟫_ℝ := by
        rw [L2.inner_def, L2.inner_def]
        refine (integral_congr_ae ?_).trans
          (hmp_symm.integral_comp e.symm.toHomeomorph.measurableEmbedding
            (fun x ↦ ⟪f x, W1p.value w' x⟫_ℝ))
        filter_upwards [Lp.coeFn_compMeasurePreserving f hmp_symm, hval_w] with y h1 h2
        rw [h1, h2, Function.comp_apply]
      rw [hG, hV, hF]
      have hform := neumannForm_neumannResolventW1p Ω hlam f w'
      rw [neumannForm_apply] at hform
      exact hform
    let Λ : ℝ := robinShift E (r / 2) R 0
    have hΛ_pos : 0 < Λ := robinShift_pos (half_pos hr)
    let f₁ : Lp ℝ 2 (volume.restrict (Ω₀ : Set X)) := f₀ + (Λ - lam) • W1p.value u₀
    obtain ⟨W₀, hW₀_eq⟩ :=
      centered_exists_w22_neumann_of_l2 hr hR hΩ₀_conv hball₀ hsub₀ hΩ₀_lip f₁
    have hfo0_eq : Wkp.firstOrder 1 W₀ = u₀ := by
      refine w1p_neumann_unique hΛ_pos f₁ (fun w ↦ by rw [Wkp.firstOrder_one]; exact hW₀_eq w)
        fun w ↦ ?_
      change ⟪W1p.gradient u₀, W1p.gradient w⟫_ℝ + Λ * ⟪W1p.value u₀, W1p.value w⟫_ℝ =
        ⟪f₀ + (Λ - lam) • W1p.value u₀, W1p.value w⟫_ℝ
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
      linarith [hu₀_weak w]
    let U : Wkp volume Ω 2 2 := wkpCompAffineIsometryEquivL e hΩ_pre 2 W₀
    have hU_fo : Wkp.firstOrder 1 U = u := by
      have h1 := wkpCompAffineIsometryEquivL_firstOrder e hΩ_pre 1 W₀
      rw [hfo0_eq] at h1
      exact h1.trans
        (W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL e.symm hΩ₀_pre hΩ_pre u)
    exact ⟨U, hU_fo,
      isNeumannH2_and_shiftedLaplacian_of_firstOrder_eq_neumannResolventW1p hlam f hU_fo⟩

/-- **Continuous linear `H²` Neumann resolvent on bounded convex domains**:
`L²(Ω) →L[ℝ] W^{2,2}(Ω)` sending `f` to the unique `U ∈ W^{2,2}(Ω)` satisfying
`IsNeumannH2 U` and `lam • U - Δ_w U = f`, constructed via the Closed Graph Theorem. -/
def neumannResolventW22OfConvex {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {lam : ℝ} (hlam : 0 < lam) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] Wkp volume Ω 2 2 := by
  let toFun : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) → Wkp volume Ω 2 2 :=
    fun f ↦ Classical.choose
      (exists_w22_neumannResolventW1p_of_convex hΩ_conv hΩ_bdd hΩ_ne hlam f)
  have hfo : ∀ f, Wkp.firstOrder 1 (toFun f) = neumannResolventW1p Ω hlam f :=
    fun f ↦ (Classical.choose_spec
      (exists_w22_neumannResolventW1p_of_convex hΩ_conv hΩ_bdd hΩ_ne hlam f)).1
  have hinj : Function.Injective (Wkp.firstOrder (mu := volume) (Omega := Ω) (p := 2) 1) :=
    fun u v h ↦ Wkp.ext 2 (by rw [← Wkp.value_firstOrder 1 u, ← Wkp.value_firstOrder 1 v, h])
  let Tlin : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →ₗ[ℝ]
      Wkp volume Ω 2 2 :=
    { toFun := toFun
      map_add' := fun f g ↦ hinj <| by
        rw [← Wkp.firstOrderL_apply 1 (toFun f + toFun g), map_add, Wkp.firstOrderL_apply,
          Wkp.firstOrderL_apply, hfo, hfo, hfo, map_add]
      map_smul' := fun c f ↦ hinj <| by
        rw [RingHom.id_apply, ← Wkp.firstOrderL_apply 1 (c • toFun f), map_smul,
          Wkp.firstOrderL_apply, hfo, hfo, map_smul] }
  exact ContinuousLinearMap.ofSeqClosedGraph (g := Tlin) fun u x y hx hy ↦ by
    have h1 : Tendsto (fun n ↦ Wkp.firstOrder 1 (Tlin (u n))) atTop
        (𝓝 (Wkp.firstOrder 1 y)) := by
      have ht :=
        ((Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) 1).continuous.tendsto y).comp hy
      rw [Wkp.firstOrderL_apply] at ht
      exact ht.congr fun n ↦ Wkp.firstOrderL_apply 1 (Tlin (u n))
    have h2 : Tendsto (fun n ↦ neumannResolventW1p Ω hlam (u n)) atTop
        (𝓝 (neumannResolventW1p Ω hlam x)) :=
      ((neumannResolventW1p Ω hlam).continuous.tendsto x).comp hx
    have h1' : (fun n ↦ Wkp.firstOrder 1 (Tlin (u n))) =
        fun n ↦ neumannResolventW1p Ω hlam (u n) := funext fun n ↦ hfo (u n)
    rw [h1'] at h1
    exact hinj ((tendsto_nhds_unique h1 h2).trans (hfo x).symm)

/-- The first-order part of `neumannResolventW22OfConvex` equals `neumannResolventW1p`. -/
theorem firstOrder_neumannResolventW22OfConvex {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Wkp.firstOrder 1 (neumannResolventW22OfConvex hΩ_conv hΩ_bdd hΩ_ne hlam f) =
      neumannResolventW1p Ω hlam f :=
  (Classical.choose_spec (exists_w22_neumannResolventW1p_of_convex hΩ_conv hΩ_bdd hΩ_ne hlam f)).1

/-- Every image of `neumannResolventW22OfConvex` satisfies `IsNeumannH2`. -/
theorem isNeumannH2_neumannResolventW22OfConvex {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsNeumannH2 (neumannResolventW22OfConvex hΩ_conv hΩ_bdd hΩ_ne hlam f) :=
  (Classical.choose_spec
    (exists_w22_neumannResolventW1p_of_convex hΩ_conv hΩ_bdd hΩ_ne hlam f)).2.1

/-- `neumannResolventW22OfConvex` solves `(lam I - Δ_w) u = f` strongly in `L²(Ω)`. -/
theorem smul_value_sub_wkpWeakLaplacian_neumannResolventW22OfConvex {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    lam • Wkp.value 2 (neumannResolventW22OfConvex hΩ_conv hΩ_bdd hΩ_ne hlam f) -
      wkpWeakLaplacian (neumannResolventW22OfConvex hΩ_conv hΩ_bdd hΩ_ne hlam f) = f :=
  (Classical.choose_spec
    (exists_w22_neumannResolventW1p_of_convex hΩ_conv hΩ_bdd hΩ_ne hlam f)).2.2

/-- Uniqueness on bounded convex domains: any `u ∈ W^{2,2}(Ω)` with `IsNeumannH2 u` equals
`neumannResolventW22OfConvex ... hlam (lam • u - Δ_w u)`. -/
theorem eq_neumannResolventW22OfConvex {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {lam : ℝ} (hlam : 0 < lam) {u : Wkp volume Ω 2 2} (hu : IsNeumannH2 u) :
    u = neumannResolventW22OfConvex hΩ_conv hΩ_bdd hΩ_ne hlam
      (lam • Wkp.value 2 u - wkpWeakLaplacian u) := by
  have h1 := (isNeumannH2_iff_firstOrder_eq_neumannResolventW1p_of_pos hlam u).1 hu
  have h2 := firstOrder_neumannResolventW22OfConvex hΩ_conv hΩ_bdd hΩ_ne hlam
    (lam • Wkp.value 2 u - wkpWeakLaplacian u)
  have hfo : Wkp.firstOrder 1 u =
      Wkp.firstOrder 1 (neumannResolventW22OfConvex hΩ_conv hΩ_bdd hΩ_ne hlam
        (lam • Wkp.value 2 u - wkpWeakLaplacian u)) :=
    h1.trans h2.symm
  refine Wkp.ext 2 ?_
  calc Wkp.value 2 u = W1p.value (Wkp.firstOrder 1 u) := (Wkp.value_firstOrder 1 u).symm
    _ = W1p.value (Wkp.firstOrder 1
          (neumannResolventW22OfConvex hΩ_conv hΩ_bdd hΩ_ne hlam
            (lam • Wkp.value 2 u - wkpWeakLaplacian u))) :=
        congrArg W1p.value hfo
    _ = Wkp.value 2 (neumannResolventW22OfConvex hΩ_conv hΩ_bdd hΩ_ne hlam
          (lam • Wkp.value 2 u - wkpWeakLaplacian u)) :=
        Wkp.value_firstOrder 1 _

/-- **Global a priori `H²` elliptic estimate for homogeneous Neumann functions on bounded
convex domains.** There exists a constant `C > 0` depending only on `Ω` such that
`‖u‖_{W^{2,2}(Ω)} ≤ C (‖Δ_w u‖_{L²(Ω)} + ‖u‖_{L²(Ω)})` for every `u ∈ W^{2,2}(Ω)` satisfying
`IsNeumannH2 u`. -/
theorem exists_w22_norm_le_laplacian_add_value_of_convex {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ C > 0, ∀ u : Wkp volume Ω 2 2, IsNeumannH2 u →
      ‖u‖ ≤ C * (‖wkpWeakLaplacian u‖ + ‖Wkp.value 2 u‖) := by
  let T := neumannResolventW22OfConvex hΩ_conv hΩ_bdd hΩ_ne one_pos
  refine ⟨‖T‖ + 1, by positivity, fun u hu ↦ ?_⟩
  have hu_eq : u = T (Wkp.value 2 u - wkpWeakLaplacian u) := by
    simpa only [one_smul] using eq_neumannResolventW22OfConvex hΩ_conv hΩ_bdd hΩ_ne one_pos hu
  calc ‖u‖ = ‖T (Wkp.value 2 u - wkpWeakLaplacian u)‖ := congrArg norm hu_eq
    _ ≤ ‖T‖ * ‖Wkp.value 2 u - wkpWeakLaplacian u‖ := T.le_opNorm _
    _ ≤ (‖T‖ + 1) * (‖Wkp.value 2 u‖ + ‖wkpWeakLaplacian u‖) :=
        mul_le_mul (le_add_of_nonneg_right zero_le_one) (norm_sub_le _ _) (norm_nonneg _)
          (by positivity)
    _ = (‖T‖ + 1) * (‖wkpWeakLaplacian u‖ + ‖Wkp.value 2 u‖) := by ring

/-- **Unique `H²` solvability of the shifted homogeneous Neumann problem `(α I - β Δ) u = f` on
bounded convex domains.** For every bounded nonempty open convex domain `Ω ⊆ ℝᵈ`, `α > 0`,
`β > 0`, and `f ∈ L²(Ω)`, there exists a unique `u ∈ W^{2,2}(Ω)` satisfying `IsNeumannH2 u` and
`α • u - β • Δ_w u = f`. -/
theorem existsUnique_neumann_shiftedLaplacian_of_convex {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! u : Wkp volume Ω 2 2,
      IsNeumannH2 u ∧ α • Wkp.value 2 u - β • wkpWeakLaplacian u = f := by
  let u := neumannResolventW22OfConvex hΩ_conv hΩ_bdd hΩ_ne (div_pos hα hβ) (β⁻¹ • f)
  have hu_eq : α • Wkp.value 2 u - β • wkpWeakLaplacian u = f := by
    have h1 := smul_value_sub_wkpWeakLaplacian_neumannResolventW22OfConvex
      hΩ_conv hΩ_bdd hΩ_ne (div_pos hα hβ) (β⁻¹ • f)
    have h2 := congrArg (β • ·) h1
    rw [smul_sub, smul_smul, smul_smul, mul_div_cancel₀ _ hβ.ne', mul_inv_cancel₀ hβ.ne',
      one_smul] at h2
    exact h2
  refine ⟨u, ⟨isNeumannH2_neumannResolventW22OfConvex
    hΩ_conv hΩ_bdd hΩ_ne (div_pos hα hβ) (β⁻¹ • f), hu_eq⟩, ?_⟩
  rintro v ⟨hvN, hvEq⟩
  have hv_res := eq_neumannResolventW22OfConvex hΩ_conv hΩ_bdd hΩ_ne (div_pos hα hβ) hvN
  have hf_eq : (α / β) • Wkp.value 2 v - wkpWeakLaplacian v = β⁻¹ • f := by
    rw [← hvEq, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul, div_eq_inv_mul]
  rw [hv_res, hf_eq]

end ConvexGlobalRegularity

/-! ### Section 3: Non-smooth convex hypercube and zero-shift sharpness witnesses -/

section SharpnessWitnesses

/-- **Positive witness on a non-smooth convex domain**: on the open unit hypercube
`(-1, 1)^d ⊆ ℝᵈ` (`FiniteElement.openBox`), which has corners for `d ≥ 2` and therefore fails
`IsC11Domain`, the shifted homogeneous Neumann problem `(α I - β Δ) u = f` (`α > 0`, `β > 0`)
admits a unique global `W^{2,2}` solution for every `f ∈ L²((-1, 1)^d)`. -/
theorem existsUnique_neumann_shiftedLaplacian_openBox (d : ℕ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict
      (FiniteElement.openBox (fun _ : Fin d ↦ (-1 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)) :
        Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! u : Wkp volume
      (FiniteElement.openBox (fun _ : Fin d ↦ (-1 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ))) 2 2,
      IsNeumannH2 u ∧ α • Wkp.value 2 u - β • wkpWeakLaplacian u = f :=
  existsUnique_neumann_shiftedLaplacian_of_convex
    (FiniteElement.convex_openBox _ _)
    (FiniteElement.isBounded_openBox _ _)
    (FiniteElement.nonempty_openBox fun _ ↦ by norm_num)
    hα hβ f

/-- **Negative sharpness witness for the positive shift hypothesis `0 < α`**: when `α = 0`,
uniqueness for the homogeneous Neumann problem `(0 · I - β Δ) u = 0` fails on the open hypercube
`(-1, 1)^d` for every `d : ℕ` and `β : ℝ`, because both `0` and the constant function `1` lie in
`W^{2,2}((-1, 1)^d)`, satisfy `IsNeumannH2`, and have vanishing weak Laplacian. -/
theorem not_unique_neumann_laplacian_zero_shift_openBox (d : ℕ) (β : ℝ) :
    ∃ u₁ u₂ : Wkp volume
      (FiniteElement.openBox (fun _ : Fin d ↦ (-1 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ))) 2 2,
      u₁ ≠ u₂ ∧
      IsNeumannH2 u₁ ∧
      (0 : ℝ) • Wkp.value 2 u₁ - β • wkpWeakLaplacian u₁ = 0 ∧
      IsNeumannH2 u₂ ∧
      (0 : ℝ) • Wkp.value 2 u₂ - β • wkpWeakLaplacian u₂ = 0 := by
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) :=
    FiniteElement.openBox (fun _ : Fin d ↦ (-1 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ))
  obtain ⟨u₂, hu₂⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := Ω) (p := 2) 2 (f := fun _ ↦ (1 : ℝ)) (U := univ)
    (K := closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) isOpen_univ
    contDiffOn_const (FiniteElement.isBounded_openBox _ _).isCompact_closure
    subset_closure (subset_univ _)
  have hgrad : (W1p.gradient (Wkp.firstOrder 1 u₂) : _ → _) =ᵐ[volume.restrict (Ω : Set _)]
      (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
    rw [Wkp.gradient_firstOrder_one]
    filter_upwards [Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (Wkp.lowerOrder 1 u₂)
        (contDiffOn_const (c := (1 : ℝ)) (s := (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (by simpa only [Wkp.value_succ] using hu₂)] with x hx
    rw [hx, iteratedGradientChain_zero, gradient_fun_const]; rfl
  have hlap_ae : (wkpWeakLaplacian u₂ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set _)] (0 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [wkpWeakLaplacian_ae_eq_of_contDiffOn u₂ contDiffOn_const hu₂] with x hx
    rw [hx, TauCeti.laplacian_eq_trace_iteratedGradientChain_one, iteratedGradientChain_succ,
      iteratedGradientChain_zero,
      show ∇ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) =
          Function.const (EuclideanSpace ℝ (Fin d)) (0 : EuclideanSpace ℝ (Fin d)) from
        funext fun y ↦ gradient_fun_const y 1,
      fderiv_const, Pi.zero_apply, ContinuousLinearMap.toLinearMap_zero, map_zero]
    rfl
  have hlap_zero : wkpWeakLaplacian u₂ = 0 := by
    refine Lp.ext ?_
    filter_upwards [hlap_ae,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x h1 h2
    rw [h1, h2]
  have hu₂_N : IsNeumannH2 u₂ := by
    rw [isNeumannH2_iff]
    intro φ
    have hL : ∫ x in (Ω : Set _), (-wkpWeakLaplacian u₂ x) * W1p.value φ x = 0 := by
      rw [← integral_zero (EuclideanSpace ℝ (Fin d)) ℝ]
      refine integral_congr_ae (hlap_ae.mono fun x hx ↦ ?_)
      dsimp only; rw [hx, Pi.zero_apply, neg_zero, zero_mul]
    have hR : ∫ x in (Ω : Set _),
        ⟪W1p.gradient (Wkp.firstOrder 1 u₂) x, W1p.gradient φ x⟫_ℝ = 0 := by
      rw [← integral_zero (EuclideanSpace ℝ (Fin d)) ℝ]
      refine integral_congr_ae (hgrad.mono fun x hx ↦ ?_)
      dsimp only; rw [hx, Pi.zero_apply, inner_zero_left]
    rw [hL, hR]
  have hne : (0 : Wkp volume Ω 2 2) ≠ u₂ := by
    intro h0
    have hval0 : Wkp.value 2 u₂ = 0 := by
      rw [← h0, ← Wkp.valueL_apply 2 0, map_zero]
    have hfalse : ∀ᵐ _ : EuclideanSpace ℝ (Fin d) ∂(volume.restrict (Ω : Set _)), False := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        hval0 ▸ hu₂] with x h1 h2
      rw [h1, Pi.zero_apply] at h2
      exact zero_ne_one h2
    have hvol0 : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
      have h1 := ae_iff.1 hfalse
      simpa only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] using h1
    exact (FiniteElement.volume_openBox_pos (a := fun _ : Fin d ↦ (-1 : ℝ))
      (b := fun _ : Fin d ↦ (1 : ℝ)) (fun _ ↦ by norm_num)).ne' hvol0
  refine ⟨0, u₂, hne, isNeumannH2_zero, ?_, hu₂_N, ?_⟩
  · rw [zero_smul, wkpWeakLaplacian_zero Ω 2, smul_zero, sub_zero]
  · rw [zero_smul, hlap_zero, smul_zero, sub_zero]

end SharpnessWitnesses

end EllipticPDE
