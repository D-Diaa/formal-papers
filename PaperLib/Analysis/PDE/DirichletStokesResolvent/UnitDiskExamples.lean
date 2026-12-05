/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.DirichletStokesResolvent.Resolvent

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Unit-Disk Non-Vacuity and Sharpness Examples for the Dirichlet Stokes Resolvent

This companion module to `PaperLib.Analysis.PDE.DirichletStokesResolvent.Resolvent` establishes
(under standard Lean axioms) the two unit-disk Proposition 1 examples on `Ω = B₁(0) ⊆ ℝ²`:

1. `PaperLib.Analysis.PDE.exists_dirichlet_stokes_resolvent_unitDisk_positive`:
   for every `s ∈ ℂ` with `0 ≤ Re s` and `s ≠ 0`, `u(x) = (1 - ‖x‖²) e₀` and `p(x) = x₁` lie in
   `(H²(Ω; ℂ²) ∩ H¹₀(Ω; ℂ²)) × H¹(Ω; ℂ)` and solve `s u - Δ u - ∇(div u) + ∇ p = f` and
   `-div u = g` with all six resolvent norms (`‖u‖_{H²}`, `|s| ‖u‖_{L²}`, `‖∇ p‖_{L²}`,
   `‖f‖_{L²}`, `‖g‖_{H¹}`, `|s| ‖g‖_{(H¹)*}`) strictly positive.
2. `PaperLib.Analysis.PDE.dirichlet_stokes_resolvent_unitDisk_sharpness_family` and
   `PaperLib.Analysis.PDE.not_dirichlet_stokes_resolvent_without_dual_norm_unitDisk`:
   using `φ(x) = (1 - ‖x‖²)²`, `u(x) = ∇ φ(x) = -4(1 - ‖x‖²) x`, `g(x) = -Δ φ(x) = 8 - 16 ‖x‖²`,
   and `p_s(x) = -s φ(x) + 2 Δ φ(x)`, we prove `s u - Δ u - ∇(div u) + ∇ p_s = 0`, `-div u = g`,
   `‖u‖_{L²(B₁(0))} = 2√(π / 3) > 0`, and that no `s`-uniform bound can omit
   `|s| ‖g‖_{(H¹(Ω))^*}`.

## Main results

* `PaperLib.Analysis.PDE.exists_dirichlet_stokes_resolvent_unitDisk_positive`
* `PaperLib.Analysis.PDE.dirichlet_stokes_resolvent_unitDisk_sharpness_family`
* `PaperLib.Analysis.PDE.not_dirichlet_stokes_resolvent_without_dual_norm_unitDisk`

## References

* V. A. Solonnikov, *Estimates for solutions of the nonstationary Stokes problem in anisotropic
  Sobolev spaces and estimates for the resolvent of the Stokes operator*, Uspekhi Mat. Nauk
  **58** (2003), no. 2 (350), 123--156.
* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier-Stokes Equations*, 2nd ed.,
  Springer Monographs in Mathematics, Springer, 2011. DOI: `10.1007/978-0-387-09620-9`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace LineDeriv NNReal Real

namespace PaperLib.Analysis.PDE

section UnitDiskExamples

private lemma wkp_firstOrder_hasZeroDirichletTrace_ball_of_zero_sphere
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 1)
    {w : Wkp volume Ω 2 2}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hw : (Wkp.value 2 w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f)
    (hsph : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f x = 0) :
    HasZeroDirichletTrace w := by
  have hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hΩ]
    exact (isBoundedCkHolderDomain_ball (le_refl 2) (show 1 ≤ 2 by omega) zero_le_one le_rfl
      one_pos 0).isBoundedLipschitzDomain
  rw [hasZeroDirichletTrace_iff]
  change Wkp.firstOrder 1 w ∈ w1p0Submodule volume Ω 2
  rw [mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero (by norm_num) hLip]
  refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
  have htr := frontierTraceEuclidL_ae_eq_of_continuousOn (by norm_num) hLip
    hf.continuous.continuousOn (by rw [Wkp.value_firstOrder]; exact hw)
  have hmem : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set _),
      x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  filter_upwards [htr, hmem] with x hx1 hxfr
  rw [hx1]
  have hsp : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simpa [hΩ, frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero] using hxfr
  exact hsph x hsp

private lemma value_wkpLineDerivL_zero_one_ae_ball
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (v₁ v₂ : EuclideanSpace ℝ (Fin 2))
    (u : Wkp volume Ω 2 2) :
    (Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 v₁ (wkpLineDerivL (Ω := Ω) 1 v₂ u)) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ ⟪Wkp.iteratedGradient 1 u x v₁, v₂⟫_ℝ := by
  obtain ⟨d₂, hd₂, hgrad₂⟩ := Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq u v₂
  have hveq : Wkp.value 1 (d₂ : Wkp volume Ω 2 1) = W1p.value d₂ := Wkp.value_one _
  have hd₂' : HasWeakLineDerivOn volume Ω (Wkp.value 2 u)
      (Wkp.value 1 (d₂ : Wkp volume Ω 2 1)) v₂ := hveq.symm ▸ hd₂
  have heq : (d₂ : Wkp volume Ω 2 1) = wkpLineDerivL (Ω := Ω) 1 v₂ u :=
    eq_wkpLineDerivL_of_hasWeakLineDerivOn (k := 1) hd₂'
  rw [← heq, Wkp.value_zero]
  exact (wkpLineDerivL_zero_ae v₁ (d₂ : Wkp volume Ω 2 1)).trans (hgrad₂ v₁)

private lemma w1p_gradient_ae_of_contDiff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (q : W1p volume Ω 2) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hq : (W1p.value q : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f) :
    (W1p.gradient q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (Ω : Set _)] _root_.gradient f := by
  let q1 : Wkp volume Ω 2 1 := q
  rw [← Wkp.iteratedGradient_zero q1]
  have h0 := Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 q1 ((hf.of_le (by simp)).contDiffOn)
    (by change (Wkp.value 1 q1 : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[_] f; rwa [Wkp.value_one])
  filter_upwards [h0] with x hx
  rwa [iteratedGradientChain_zero] at hx

private lemma wkpWeakLaplacian_ae_of_contDiff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (w : Wkp volume Ω 2 2) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hw : (Wkp.value 2 w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f) :
    (wkpWeakLaplacian w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ ∑ j : Fin 2,
        ⟪fderiv ℝ (_root_.gradient f) x (EuclideanSpace.single j (1 : ℝ)),
          EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  have hlap_val : wkpWeakLaplacian w = Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 w) :=
    (value_wkpLaplacianL_eq_wkpWeakLaplacian w).symm
  have hsum_val : Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 w) =
      ∑ j : Fin 2, Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (e j)
        (wkpLineDerivL (Ω := Ω) 1 (e j) w)) := by
    rw [wkpLaplacianL_apply, ← Wkp.valueL_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Wkp.valueL_apply 0 _
  have h1 := Lp.coeFn_finsetSum Finset.univ fun j : Fin 2 ↦
    Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (e j) (wkpLineDerivL (Ω := Ω) 1 (e j) w))
  have h2 := ae_all_iff.2 fun j : Fin 2 ↦ value_wkpLineDerivL_zero_one_ae_ball (e j) (e j) w
  have h3 := Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 w ((hf.of_le (by simp)).contDiffOn) hw
  rw [hlap_val, hsum_val]
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hx2 j, hx3, iteratedGradientChain_succ, iteratedGradientChain_zero]

private lemma sobolevH1VecValueL_cast_ae_of_contDiff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : SobolevHkVec Ω 2) {F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ∀ i : Fin 2, (Wkp.value 2 (u i) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] F i) :
    (piLpLpEquiv (volume.restrict (Ω : Set _))
        (sobolevH1VecValueL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)) :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ F i x := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Ω : Set _)
  let u₁ : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u
  have hae1 := piLpLpEquiv_apply_ae (sobolevH1VecValueL u₁)
  have hu_val : ∀ i : Fin 2, (W1p.value (u₁ i) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] F i := by
    intro i
    have hcomp : u₁ i = Wkp.firstOrder 1 (u i) := by
      change (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u) i = _
      rw [sobolevHkVecCastLEL_apply, wkpCastLEL_one_eq_firstOrderL, Wkp.firstOrderL_apply]
    rw [hcomp, Wkp.value_firstOrder]
    exact hu i
  have hae2 := ae_all_iff.2 hu_val
  filter_upwards [hae1, hae2] with x hx1 hx2
  rw [hx1]
  ext i
  simp only [sobolevH1VecValueL_apply, hx2 i]

private lemma vecRealLaplacianL_ae_of_contDiff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : SobolevHkVec Ω 2) {F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : ∀ i : Fin 2, ContDiff ℝ ∞ (F i))
    (hu : ∀ i : Fin 2, (Wkp.value 2 (u i) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] F i) :
    (vecRealLaplacianL u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦
        ∑ j : Fin 2, ⟪fderiv ℝ (_root_.gradient (F i)) x (EuclideanSpace.single j (1 : ℝ)),
          EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Ω : Set _)
  have heq : vecRealLaplacianL u =
      piLpLpEquiv μ (WithLp.toLp 2 fun i : Fin 2 ↦ wkpWeakLaplacian (u i)) := by
    refine (piLpLpEquiv μ).symm.injective ?_
    rw [LinearIsometryEquiv.symm_apply_apply]
    refine PiLp.ext fun i ↦ ?_
    rw [symm_piLpLpEquiv_vecRealLaplacianL_eq]
    simpa using value_wkpLaplacianL_eq_wkpWeakLaplacian (u i)
  rw [heq]
  have hae1 := piLpLpEquiv_apply_ae (WithLp.toLp 2 fun i : Fin 2 ↦ wkpWeakLaplacian (u i))
  have hae2 := ae_all_iff.2 fun i : Fin 2 ↦ wkpWeakLaplacian_ae_of_contDiff (u i) (hF i) (hu i)
  filter_upwards [hae1, hae2] with x hx1 hx2
  rw [hx1]
  ext i
  simp only [hx2 i]

private lemma div_value_ae_of_contDiff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : SobolevHkVec Ω 2) {F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : ∀ i : Fin 2, ContDiff ℝ ∞ (F i))
    (hu : ∀ i : Fin 2, (Wkp.value 2 (u i) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] F i) :
    (W1p.value (wkpCastLEL (le_refl 1) (sobolevDivHkL (Ω := Ω) 1 u)) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ ∑ i : Fin 2,
        ⟪_root_.gradient (F i) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
  let u₁ : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u
  have hdiv_val : W1p.value (wkpCastLEL (le_refl 1) (sobolevDivHkL (Ω := Ω) 1 u)) =
      sobolevDivL u₁ := by
    have h1 := value_wkpCastLEL (le_refl 1) (sobolevDivHkL (Ω := Ω) 1 u)
    have h2 := value_wkpCastLEL (Nat.zero_le 1) (sobolevDivHkL (Ω := Ω) 1 u)
    rw [Wkp.value_one] at h1
    rw [Wkp.value_zero] at h2
    rw [h1, ← h2]
    exact value_sobolevDivHkL_eq_sobolevDivL 1 u
  rw [hdiv_val, sobolevDivL_apply]
  have h1 := Lp.coeFn_finsetSum Finset.univ fun i : Fin 2 ↦ w1pPartialDerivL i (u₁ i)
  have h2 := ae_all_iff.2 fun i : Fin 2 ↦ w1pPartialDerivL_apply_ae i (u₁ i)
  have h3 := ae_all_iff.2 fun i : Fin 2 ↦ by
    have hcomp : u₁ i = Wkp.firstOrder 1 (u i) := by
      change (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u) i = _
      rw [sobolevHkVecCastLEL_apply, wkpCastLEL_one_eq_firstOrderL, Wkp.firstOrderL_apply]
    refine w1p_gradient_ae_of_contDiff (u₁ i) (hF i) ?_
    rw [hcomp, Wkp.value_firstOrder]
    exact hu i
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hx2 i, hx3 i, real_inner_comm]

private lemma lp_ne_zero_of_ae_continuous {E : Type*} [NormedAddCommGroup E]
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 1)
    (f : Lp E 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    {g : EuclideanSpace ℝ (Fin 2) → E} (hg : Continuous g)
    (hfg : (f : EuclideanSpace ℝ (Fin 2) → E)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] g)
    (hne : ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, g x ≠ 0) :
    f ≠ 0 := fun h0 ↦ by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Ω : Set _)
  have hae0 : g =ᵐ[μ] 0 := hfg.symm.trans (h0 ▸ Lp.coeFn_zero E 2 μ)
  obtain ⟨x₀, hx₀, hgx₀⟩ := hne
  have hx₀' : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by rw [hΩ]; exact hx₀
  have hopen : IsOpen ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ {x | g x ≠ 0}) :=
    Ω.isOpen.inter (isOpen_ne_fun hg continuous_const)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen x₀ ⟨hx₀', hgx₀⟩
  have hsub_dom : Metric.ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    hsub.trans Set.inter_subset_left
  have hae_r : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ r),
      x ∈ Metric.ball x₀ r ∧ g x = 0 :=
    (ae_restrict_mem measurableSet_ball).and (ae_restrict_of_ae_restrict_of_subset hsub_dom hae0)
  have : NeZero (volume.restrict (Metric.ball x₀ r)) :=
    ⟨fun h ↦ by
      have hpos : 0 < volume (Metric.ball x₀ r) := Metric.measure_ball_pos volume x₀ hr
      have hzer : volume (Metric.ball x₀ r) = 0 := by
        simpa [Measure.restrict_apply' measurableSet_ball] using
          congrArg (fun ν : Measure _ ↦ ν (Metric.ball x₀ r)) h
      exact hpos.ne' hzer⟩
  obtain ⟨x, hx_mem, hxg0⟩ := hae_r.exists
  exact (hsub hx_mem).2 hxg0

private lemma w1p_value_zero_ae (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    (W1p.value (0 : W1p volume Ω 2) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
  rw [← W1p.valueL_apply, map_zero]
  exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))

private lemma complexVecH2ValueL_im_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : ComplexSobolevHkVec Ω 2} (hu_im : u.ofLp.im = 0) :
    (complexVecH2ValueL Ω u).ofLp.im = 0 := by
  rw [complexVecH2ValueL_im, hu_im]
  exact ((piLpLpEquiv _).toLinearEquiv.toLinearMap.comp
    ((sobolevH1VecValueL (Ω := Ω)).toLinearMap.comp
      (sobolevHkVecCastLEL (Ω := Ω) (show 1 ≤ 2 by omega)).toLinearMap)).map_zero

private lemma complexDivL_im_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : ComplexSobolevHkVec Ω 2} (hu_im : u.ofLp.im = 0) :
    (complexDivL Ω u).im = 0 := by
  rw [complexDivL_im, hu_im]
  have h1 : sobolevDivHkL (Ω := Ω) 1 (0 : SobolevHkVec Ω 2) = 0 := map_zero _
  rw [h1, map_zero]
  rfl

private lemma grad_proj_coord (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    _root_.gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) x =
      EuclideanSpace.single i (1 : ℝ) := by
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single i (1 : ℝ))) x := by
    refine h1.congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

private lemma hasFDerivAt_one_sub_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖y‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((-2 : ℝ) • x)) x := by
  have h1 := (hasFDerivAt_const (1 : ℝ) x).sub ((hasFDerivAt_id x).norm_sq)
  refine h1.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

private lemma phi1_contDiff :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖x‖ ^ 2) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖x‖ ^ 2) =
      fun x ↦ 1 - ((x 0) ^ 2 + (x 1) ^ 2) := by
    ext x
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp_rw [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact contDiff_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))

private lemma phi1_grad (x : EuclideanSpace ℝ (Fin 2)) :
    _root_.gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖y‖ ^ 2) x = (-2 : ℝ) • x :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_one_sub_norm_sq x)).gradient

private lemma phi1_hess (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (_root_.gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖y‖ ^ 2)) x =
      (-2 : ℝ) • ContinuousLinearMap.id ℝ _ := by
  rw [show _root_.gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖y‖ ^ 2) =
    fun y ↦ (-2 : ℝ) • y from funext phi1_grad]
  exact (((-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))).hasFDerivAt.fderiv

private lemma ball_two_integral_x0_sq_pos :
    0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, 2 * (x 0) ^ 2 := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball x₀ (1 / 4)
  have hB_sub : B ⊆ Metric.ball 0 1 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hx0 : ‖x - x₀‖ < 1 / 4 := Metric.mem_ball.mp hx
    have hnorm0 : ‖x₀‖ = 1 / 2 := by
      dsimp only [x₀]
      simp [norm_smul]
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ < 1 / 4 + 1 / 2 := by linarith only [hx0, hnorm0]
      _ < 1 := by norm_num
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * (x 0) ^ 2) :=
    continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2)
  have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * (x 0) ^ 2)
      (Metric.ball 0 1) volume :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      Metric.ball_subset_closedBall
  have hpos_meas : 0 < volume B := Metric.measure_ball_pos volume x₀ (by norm_num)
  have hfin_meas : volume B < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hlow : ∀ x ∈ B, (1 / 8 : ℝ) ≤ 2 * (x 0) ^ 2 := fun x hx ↦ by
    have hx_dist : ‖x - x₀‖ < 1 / 4 := Metric.mem_ball.mp hx
    have hcoord : |x 0 - x₀ 0| ≤ ‖x - x₀‖ := by
      simpa using PiLp.norm_apply_le (x - x₀) 0
    have hx00 : x₀ 0 = 1 / 2 := by simp [x₀]
    rw [hx00] at hcoord
    have hx_lt : |x 0 - 1 / 2| < 1 / 4 := hcoord.trans_lt hx_dist
    have hx_lb : 1 / 4 < x 0 := by linarith only [(abs_lt.mp hx_lt).1]
    nlinarith only [hx_lb]
  have hle1 : ∫ x in B, (1 / 8 : ℝ) ≤ ∫ x in B, 2 * (x 0) ^ 2 :=
    setIntegral_mono_on (integrableOn_const (hs := hfin_meas.ne))
      (hint.mono_set hB_sub) measurableSet_ball hlow
  have hle2 : ∫ x in B, 2 * (x 0) ^ 2 ≤
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, 2 * (x 0) ^ 2 :=
    setIntegral_mono_set hint
      (Eventually.of_forall fun (x : EuclideanSpace ℝ (Fin 2)) ↦ show (0 : ℝ) ≤ 2 * (x 0) ^ 2 by
        positivity)
      (Eventually.of_forall hB_sub)
  have hconst : ∫ x in B, (1 / 8 : ℝ) = (1 / 8 : ℝ) * (volume B).toReal := by
    rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
  have hpos_const : 0 < (1 / 8 : ℝ) * (volume B).toReal :=
    mul_pos (by norm_num) (ENNReal.toReal_pos hpos_meas.ne' hfin_meas.ne)
  linarith only [hle1, hle2, hconst, hpos_const]

private lemma unitDisk_positive_norms {s : ℂ} (hs0 : s ≠ 0)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 1)
    (u : ComplexSobolevHkVec Ω 2)
    (p : W12Complex volume Ω)
    (f : ComplexVecL2 Ω)
    (g : W12Complex volume Ω)
    (hu_val_re_ae : ((complexVecH2ValueL Ω u).ofLp.re :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ (1 - ‖x‖ ^ 2) • EuclideanSpace.single 0 (1 : ℝ))
    (hgp_re_ae : ((complexGradL Ω p).ofLp.re :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (Ω : Set _)] fun _ ↦ EuclideanSpace.single 1 (1 : ℝ))
    (hg_val_ae : (W12Complex.value g : EuclideanSpace ℝ (Fin 2) → ℂ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ ((2 * x 0 : ℝ) : ℂ))
    (hf_re_ae : (f.ofLp.re : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ (s.re * (1 - ‖x‖ ^ 2) + 6) • EuclideanSpace.single 0 (1 : ℝ) +
        EuclideanSpace.single 1 (1 : ℝ)) :
    0 < ‖u‖ ∧
    0 < ‖s‖ * ‖complexVecH2ValueL Ω u‖ ∧
    0 < ‖complexGradL Ω p‖ ∧
    0 < ‖f‖ ∧
    0 < ‖g‖ ∧
    0 < ‖s‖ * ‖complexH1DualFunctional Ω (W12Complex.value g)‖ := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Ω : Set _)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hu_val_ne : complexVecH2ValueL Ω u ≠ 0 := fun h0 ↦ by
    have hre0 : (complexVecH2ValueL Ω u).ofLp.re = 0 := by
      simpa using congrArg (fun x : ComplexVecL2 Ω ↦ x.ofLp.re) h0
    exact lp_ne_zero_of_ae_continuous hΩ (complexVecH2ValueL Ω u).ofLp.re
      (phi1_contDiff.continuous.smul continuous_const) hu_val_re_ae
      ⟨0, Metric.mem_ball_self one_pos, fun h ↦ by
        have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
        simp at h0'⟩ hre0
  have hu_val_pos : 0 < ‖complexVecH2ValueL Ω u‖ := norm_pos_iff.mpr hu_val_ne
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun h0 ↦ hu_val_ne (by rw [h0, map_zero])
  have hgp_pos : 0 < ‖complexGradL Ω p‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hre0 : (complexGradL Ω p).ofLp.re = 0 := by
      simpa using congrArg (fun x : ComplexVecL2 Ω ↦ x.ofLp.re) h0
    exact lp_ne_zero_of_ae_continuous hΩ (complexGradL Ω p).ofLp.re continuous_const hgp_re_ae
      ⟨0, Metric.mem_ball_self one_pos, fun h ↦ by
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
        simp at h1⟩ hre0
  have hg_pos : 0 < ‖g‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hvg : W12Complex.value g = 0 := by rw [h0, ← W12Complex.valueL_apply, map_zero]
    exact lp_ne_zero_of_ae_continuous hΩ (W12Complex.value g)
      (Complex.continuous_ofReal.comp (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous))) hg_val_ae
      ⟨(1 / 2 : ℝ) • e₀, by
        rw [Metric.mem_ball, dist_zero_right]
        simp [e₀, norm_smul]
        norm_num, fun h ↦ by
        have hre := congrArg Complex.re h
        simp [e₀] at hre⟩ hvg
  have hf_pos : 0 < ‖f‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hre0 : f.ofLp.re = 0 := by
      simpa using congrArg (fun x : ComplexVecL2 Ω ↦ x.ofLp.re) h0
    exact lp_ne_zero_of_ae_continuous hΩ f.ofLp.re
      (((continuous_const.mul phi1_contDiff.continuous).add continuous_const).smul continuous_const
        |>.add continuous_const) hf_re_ae
      ⟨0, Metric.mem_ball_self one_pos, fun h ↦ by
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
        simp at h1⟩ hre0
  let φ_fn_test : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
  have hφt_cd : ContDiff ℝ ∞ φ_fn_test := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hsub_cl : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall 0 1 := by
    rw [hΩ]
    exact Metric.ball_subset_closedBall
  obtain ⟨φt_wkp, hφt_wkp⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := Ω) (p := 2) 1 isOpen_univ (hφt_cd.of_le (by simp)).contDiffOn
    (isCompact_closedBall 0 1) hsub_cl (subset_univ _)
  let φt_re : W1p volume Ω 2 := Wkp.firstOrder 0 φt_wkp
  have hφt_re_ae : (W1p.value φt_re : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] φ_fn_test := by
    rw [show φt_re = Wkp.firstOrder 0 φt_wkp from rfl, Wkp.value_firstOrder]
    exact hφt_wkp
  let φt : W12Complex volume Ω := W12Complex.mk φt_re 0
  have hφt_ae : (W12Complex.value φt : EuclideanSpace ℝ (Fin 2) → ℂ)
      =ᵐ[μ] fun x ↦ ((x 0 : ℝ) : ℂ) := by
    filter_upwards [W12Complex.value_apply_ae φt, hφt_re_ae, w1p_value_zero_ae Ω] with x hx hr hi
    rw [hx, W12Complex.re_mk, W12Complex.im_mk, hr, hi]
    simp [φ_fn_test]
  have hdual_val : complexH1DualFunctional Ω (W12Complex.value g) φt =
      ((∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, 2 * (x 0) ^ 2 : ℝ) : ℂ) := by
    rw [complexH1DualFunctional_apply]
    have hcongr : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        W12Complex.value g x * W12Complex.value φt x =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ((2 * (x 0) ^ 2 : ℝ) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [hg_val_ae, hφt_ae] with x hxg hxφ
      rw [hxg, hxφ]
      push_cast; ring
    rw [hcongr, hΩ]
    exact integral_ofReal
  have hdual_pos : 0 < ‖complexH1DualFunctional Ω (W12Complex.value g)‖ := by
    by_contra hle
    have hzero : ‖complexH1DualFunctional Ω (W12Complex.value g)‖ = 0 :=
      le_antisymm (not_lt.mp hle) (norm_nonneg _)
    have hnorm := (complexH1DualFunctional Ω (W12Complex.value g)).le_opNorm φt
    rw [hzero, zero_mul, hdual_val, Complex.norm_real, Real.norm_of_nonneg
      ball_two_integral_x0_sq_pos.le] at hnorm
    linarith only [hnorm, ball_two_integral_x0_sq_pos]
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  exact ⟨hu_pos, mul_pos hs_pos hu_val_pos, hgp_pos, hf_pos, hg_pos, mul_pos hs_pos hdual_pos⟩

private lemma unitDisk_pos_val_re_ae
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : ComplexSobolevHkVec Ω 2) (u_re : SobolevHkVec Ω 2)
    (hu_re : u.ofLp.re = u_re)
    (hu_re_ae : ∀ i : Fin 2, (Wkp.value 2 (u_re i) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ if i = 0 then 1 - ‖x‖ ^ 2 else 0) :
    ((complexVecH2ValueL Ω u).ofLp.re : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ (1 - ‖x‖ ^ 2) • EuclideanSpace.single 0 (1 : ℝ) := by
  rw [complexVecH2ValueL_re, hu_re]
  filter_upwards [sobolevH1VecValueL_cast_ae_of_contDiff u_re hu_re_ae] with x hx
  rw [hx]
  ext i
  fin_cases i <;> simp

private lemma unitDisk_pos_gp_re_ae
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (p : W12Complex volume Ω) (p_re : W1p volume Ω 2) (hp_re : p.re = p_re)
    (hp_re_ae : (W1p.value p_re : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ x 1) :
    ((complexGradL Ω p).ofLp.re : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (Ω : Set _)] fun _ ↦ EuclideanSpace.single 1 (1 : ℝ) := by
  have hp_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  rw [complexGradL_re, hp_re, W1p.gradientL_apply]
  filter_upwards [w1p_gradient_ae_of_contDiff p_re hp_cd hp_re_ae] with x hx
  rw [hx, grad_proj_coord 1 x]

private lemma unitDisk_pos_div_re_ae
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : ComplexSobolevHkVec Ω 2) (u_re : SobolevHkVec Ω 2) (hu_re : u.ofLp.re = u_re)
    (hu_re_ae : ∀ i : Fin 2, (Wkp.value 2 (u_re i) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ if i = 0 then 1 - ‖x‖ ^ 2 else 0) :
    (W1p.value (complexDivL Ω u).re : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ -2 * x 0 := by
  let F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ if i = 0 then 1 - ‖x‖ ^ 2 else 0
  have hF_cd : ∀ i : Fin 2, ContDiff ℝ ∞ (F i) := fun i ↦ by
    fin_cases i
    · simpa [F] using phi1_contDiff
    · simpa [F] using contDiff_const
  rw [complexDivL_re, hu_re]
  filter_upwards [div_value_ae_of_contDiff u_re hF_cd hu_re_ae] with x hx
  rw [hx, Fin.sum_univ_two]
  have hF1 : _root_.gradient (F 1) x = 0 := by
    have h1 : F 1 = fun _ ↦ (0 : ℝ) := by ext y; simp [F]
    rw [h1]
    exact (hasGradientAt_const x (0 : ℝ)).gradient
  have hF0 : _root_.gradient (F 0) x = (-2 : ℝ) • x := by
    have h0 : F 0 = fun y ↦ 1 - ‖y‖ ^ 2 := by ext y; simp [F]
    rw [h0, phi1_grad]
  rw [hF0, hF1, inner_zero_left, add_zero, real_inner_smul_left,
    EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]

private lemma unitDisk_pos_lap_re_ae
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : ComplexSobolevHkVec Ω 2) (u_re : SobolevHkVec Ω 2) (hu_re : u.ofLp.re = u_re)
    (hu_re_ae : ∀ i : Fin 2, (Wkp.value 2 (u_re i) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ if i = 0 then 1 - ‖x‖ ^ 2 else 0) :
    ((complexVecLaplacianL Ω u).ofLp.re : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (Ω : Set _)]
      fun _ ↦ (-4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) := by
  let F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ if i = 0 then 1 - ‖x‖ ^ 2 else 0
  have hF_cd : ∀ i : Fin 2, ContDiff ℝ ∞ (F i) := fun i ↦ by
    fin_cases i
    · simpa [F] using phi1_contDiff
    · simpa [F] using contDiff_const
  rw [complexVecLaplacianL_re, hu_re]
  filter_upwards [vecRealLaplacianL_ae_of_contDiff u_re hF_cd hu_re_ae] with x hx
  rw [hx]
  ext i
  fin_cases i
  · have hf0 : F 0 = fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖y‖ ^ 2 := by ext y; simp [F]
    change ∑ j : Fin 2, ⟪fderiv ℝ (_root_.gradient (F 0)) x (EuclideanSpace.single j (1 : ℝ)),
        EuclideanSpace.single j (1 : ℝ)⟫_ℝ = ((-4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) 0
    rw [hf0, phi1_hess]
    simp [EuclideanSpace.inner_single_right]
    norm_num
  · have hf1 : F 1 = fun _ ↦ (0 : ℝ) := by ext y; simp [F]
    change ∑ j : Fin 2, ⟪fderiv ℝ (_root_.gradient (F 1)) x (EuclideanSpace.single j (1 : ℝ)),
        EuclideanSpace.single j (1 : ℝ)⟫_ℝ = ((-4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) 1
    rw [hf1, show _root_.gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) = fun _ ↦ 0 from
      funext fun y ↦ (hasGradientAt_const y (0 : ℝ)).gradient]
    simp

private lemma unitDisk_pos_graddiv_re_ae
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (u : ComplexSobolevHkVec Ω 2)
    (hdiv_re_ae : (W1p.value (complexDivL Ω u).re : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ -2 * x 0) :
    ((complexGradL Ω (complexDivL Ω u)).ofLp.re :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (Ω : Set _)]
      fun _ ↦ (-2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let div_fn : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -2 * x 0
  have hdiv_cd : ContDiff ℝ ∞ div_fn :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hdiv_grad : ∀ x : EuclideanSpace ℝ (Fin 2), _root_.gradient div_fn x = (-2 : ℝ) • e₀ := by
    intro x
    have hfd : HasFDerivAt div_fn (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        ((-2 : ℝ) • e₀)) x := by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)).const_mul
        (-2 : ℝ)
      refine h1.congr_fderiv ?_
      ext v
      simp [e₀, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  rw [complexGradL_re, W1p.gradientL_apply]
  filter_upwards [w1p_gradient_ae_of_contDiff (complexDivL Ω u).re hdiv_cd hdiv_re_ae] with x hx
  rw [hx, hdiv_grad]

private lemma lp_linear_comb_re_ae
    {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    (v₁ v₂ v₃ v₄ : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) (c : ℝ)
    (g₁ g₂ g₃ g₄ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h₁ : (v₁ : _ → _) =ᵐ[μ] g₁) (h₂ : (v₂ : _ → _) =ᵐ[μ] g₂)
    (h₃ : (v₃ : _ → _) =ᵐ[μ] g₃) (h₄ : (v₄ : _ → _) =ᵐ[μ] g₄) :
    ((c • v₁ - v₂ - v₃ + v₄ : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) : _ → _) =ᵐ[μ]
      fun x ↦ c • g₁ x - g₂ x - g₃ x + g₄ x := by
  filter_upwards [Lp.coeFn_add (c • v₁ - v₂ - v₃) v₄,
    Lp.coeFn_sub (c • v₁ - v₂) v₃, Lp.coeFn_sub (c • v₁) v₂, Lp.coeFn_smul c v₁,
    h₁, h₂, h₃, h₄] with x hadd hs1 hs2 hsm h1 h2 h3 h4
  simp only [hadd, Pi.add_apply, hs1, hs2, Pi.sub_apply, hsm, Pi.smul_apply, h1, h2, h3, h4]

private lemma unitDisk_pos_f_re_ae
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (s : ℂ)
    (u : ComplexSobolevHkVec Ω 2) (p : W12Complex volume Ω) (f : ComplexVecL2 Ω)
    (hf_def : f = s • complexVecH2ValueL Ω u - complexVecLaplacianL Ω u -
      complexGradL Ω (complexDivL Ω u) + complexGradL Ω p)
    (hu_val_im0 : (complexVecH2ValueL Ω u).ofLp.im = 0)
    (hu_val_re_ae : ((complexVecH2ValueL Ω u).ofLp.re :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ (1 - ‖x‖ ^ 2) • EuclideanSpace.single 0 (1 : ℝ))
    (hlap_re_ae : ((complexVecLaplacianL Ω u).ofLp.re :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (Ω : Set _)]
      fun _ ↦ (-4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ))
    (hgraddiv_re_ae : ((complexGradL Ω (complexDivL Ω u)).ofLp.re :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (Ω : Set _)]
      fun _ ↦ (-2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ))
    (hgp_re_ae : ((complexGradL Ω p).ofLp.re :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (Ω : Set _)] fun _ ↦ EuclideanSpace.single 1 (1 : ℝ)) :
    (f.ofLp.re : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ (s.re * (1 - ‖x‖ ^ 2) + 6) • EuclideanSpace.single 0 (1 : ℝ) +
        EuclideanSpace.single 1 (1 : ℝ) := by
  have hf_eq_re : f.ofLp.re =
      s.re • (complexVecH2ValueL Ω u).ofLp.re - (complexVecLaplacianL Ω u).ofLp.re -
        (complexGradL Ω (complexDivL Ω u)).ofLp.re + (complexGradL Ω p).ofLp.re := by
    have hsmul_re :
        (s • complexVecH2ValueL Ω u).ofLp.re = s.re • (complexVecH2ValueL Ω u).ofLp.re := by
      rw [WithLp.ofLp_smul, Complexification.smul_re, hu_val_im0, smul_zero, sub_zero]
    rw [hf_def]
    change (s • complexVecH2ValueL Ω u).ofLp.re - (complexVecLaplacianL Ω u).ofLp.re -
        (complexGradL Ω (complexDivL Ω u)).ofLp.re + (complexGradL Ω p).ofLp.re = _
    rw [hsmul_re]
  rw [hf_eq_re]
  refine (lp_linear_comb_re_ae _ _ _ _ s.re _ _ _ _
    hu_val_re_ae hlap_re_ae hgraddiv_re_ae hgp_re_ae).trans (ae_of_all _ fun x ↦ ?_)
  ext i
  fin_cases i
  · simp
    ring
  · simp

private lemma w12Complex_value_neg {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (f : W12Complex volume Ω) :
    W12Complex.value (-f) = -W12Complex.value f := by
  rw [← W12Complex.valueL_apply (-f), map_neg, W12Complex.valueL_apply]

private lemma exists_dirichlet_stokes_resolvent_unitDisk_positive_core
    {s : ℂ} (hs0 : s ≠ 0)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 1)
    (w₀ : Wkp volume Ω 2 2)
    (hw₀ : (Wkp.value 2 w₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ 1 - ‖x‖ ^ 2)
    (u_re : SobolevHkVec Ω 2)
    (hu_re_0 : u_re 0 = w₀) (hu_re_1 : u_re 1 = 0)
    (u : ComplexSobolevHkVec Ω 2)
    (hu_re : u.ofLp.re = u_re) (hu_im : u.ofLp.im = 0)
    (p_wkp : Wkp volume Ω 2 1)
    (hp_wkp : (Wkp.value 1 p_wkp : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ x 1)
    (p_re : W1p volume Ω 2)
    (hp_re_def : p_re = Wkp.firstOrder 0 p_wkp)
    (p : W12Complex volume Ω)
    (hp_re : p.re = p_re)
    (g : W12Complex volume Ω)
    (hg_def : g = -complexDivL Ω u)
    (f : ComplexVecL2 Ω)
    (hf_def : f = s • complexVecH2ValueL Ω u - complexVecLaplacianL Ω u -
      complexGradL Ω (complexDivL Ω u) + complexGradL Ω p) :
    ∃ (u : ComplexSobolevHkVec Ω 2) (p : W12Complex volume Ω)
      (f : ComplexVecL2 Ω) (g : W12Complex volume Ω),
      ComplexHasZeroDirichletTrace u ∧
      s • complexVecH2ValueL Ω u - complexVecLaplacianL Ω u -
        complexGradL Ω (complexDivL Ω u) + complexGradL Ω p = f ∧
      -(W12Complex.value (complexDivL Ω u)) = W12Complex.value g ∧
      0 < ‖u‖ ∧
      0 < ‖s‖ * ‖complexVecH2ValueL Ω u‖ ∧
      0 < ‖complexGradL Ω p‖ ∧
      0 < ‖f‖ ∧
      0 < ‖g‖ ∧
      0 < ‖s‖ * ‖complexH1DualFunctional Ω (W12Complex.value g)‖ := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Ω : Set _)
  have hu_tr : ComplexHasZeroDirichletTrace u := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hu_re]
      fin_cases i
      · change HasZeroDirichletTrace (u_re 0)
        rw [hu_re_0]
        exact wkp_firstOrder_hasZeroDirichletTrace_ball_of_zero_sphere hΩ phi1_contDiff hw₀
          fun x hx ↦ by rw [mem_sphere_zero_iff_norm] at hx; simp [hx]
      · change HasZeroDirichletTrace (u_re 1)
        rw [hu_re_1]
        change HasZeroDirichletTrace (0 : Wkp volume Ω 2 2)
        rw [hasZeroDirichletTrace_iff, ← Wkp.firstOrderL_apply, map_zero]
        exact Submodule.zero_mem _
    · rw [hu_im]
      change HasZeroDirichletTrace (0 : Wkp volume Ω 2 2)
      rw [hasZeroDirichletTrace_iff, ← Wkp.firstOrderL_apply, map_zero]
      exact Submodule.zero_mem _
  have hp_re_ae : (W1p.value p_re : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] fun x ↦ x 1 := by
    rw [hp_re_def, Wkp.value_firstOrder]
    exact hp_wkp
  have hu_re_ae : ∀ i : Fin 2, (Wkp.value 2 (u_re i) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[μ] fun x ↦ if i = 0 then 1 - ‖x‖ ^ 2 else 0 := fun i ↦ by
    fin_cases i
    · change (Wkp.value 2 (u_re 0) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] fun x ↦ 1 - ‖x‖ ^ 2
      rw [hu_re_0]
      exact hw₀
    · change (Wkp.value 2 (u_re 1) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] 0
      rw [hu_re_1, ← Wkp.valueL_apply 2 (0 : Wkp volume Ω 2 2), map_zero]
      exact Lp.coeFn_zero ℝ 2 μ
  have hu_val_im0 : (complexVecH2ValueL Ω u).ofLp.im = 0 := complexVecH2ValueL_im_zero hu_im
  have hdiv_im0 : (complexDivL Ω u).im = 0 := complexDivL_im_zero hu_im
  have hu_val_re_ae := unitDisk_pos_val_re_ae u u_re hu_re hu_re_ae
  have hgp_re_ae := unitDisk_pos_gp_re_ae p p_re hp_re hp_re_ae
  have hdiv_re_ae := unitDisk_pos_div_re_ae u u_re hu_re hu_re_ae
  have hlap_re_ae := unitDisk_pos_lap_re_ae u u_re hu_re hu_re_ae
  have hgraddiv_re_ae := unitDisk_pos_graddiv_re_ae u hdiv_re_ae
  have hg_val_ae : (W12Complex.value g : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[μ]
      fun x ↦ ((2 * x 0 : ℝ) : ℂ) := by
    have hgv : W12Complex.value g = -W12Complex.value (complexDivL Ω u) := by
      rw [hg_def, w12Complex_value_neg]
    have hxim_ae : (W1p.value (complexDivL Ω u).im : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] 0 := by
      rw [hdiv_im0]
      exact w1p_value_zero_ae Ω
    have hneg_ae := Lp.coeFn_neg (W12Complex.value (complexDivL Ω u))
    rw [hgv]
    filter_upwards [hneg_ae, W12Complex.value_apply_ae (complexDivL Ω u),
      hdiv_re_ae, hxim_ae] with x hxneg hxval hxre hxim
    rw [hxneg, Pi.neg_apply, hxval, hxre, hxim]
    simp only [Pi.zero_apply, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
      Complex.ofReal_zero, mul_zero, add_zero]
    ring
  have hf_re_ae := unitDisk_pos_f_re_ae s u p f hf_def hu_val_im0 hu_val_re_ae hlap_re_ae
    hgraddiv_re_ae hgp_re_ae
  have hnorms := unitDisk_positive_norms hs0 hΩ u p f g hu_val_re_ae hgp_re_ae hg_val_ae hf_re_ae
  refine ⟨u, p, f, g, hu_tr, hf_def.symm, ?_, hnorms⟩
  rw [hg_def, w12Complex_value_neg]

/-- **Explicit nontrivial solution on the planar unit disk (Proposition 1(a))**:
on `Ω = B₁(0) ⊆ ℝ²`, for every `s ∈ ℂ` with `0 ≤ Re s` and `s ≠ 0`, `u(x) = (1 - ‖x‖²) e₀`
and `p(x) = x₁` belong to `(H²(Ω; ℂ²) ∩ H¹₀(Ω; ℂ²)) × H¹(Ω; ℂ)` and solve
`s u - Δ u - ∇(div u) + ∇ p = f` and `-div u = g` with all six resolvent norms strictly
positive. -/
theorem exists_dirichlet_stokes_resolvent_unitDisk_positive {s : ℂ} (_hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ (u : ComplexSobolevHkVec Ω 2) (p : W12Complex volume Ω)
      (f : ComplexVecL2 Ω) (g : W12Complex volume Ω),
      ComplexHasZeroDirichletTrace u ∧
      s • complexVecH2ValueL Ω u - complexVecLaplacianL Ω u -
        complexGradL Ω (complexDivL Ω u) + complexGradL Ω p = f ∧
      -(W12Complex.value (complexDivL Ω u)) = W12Complex.value g ∧
      0 < ‖u‖ ∧
      0 < ‖s‖ * ‖complexVecH2ValueL Ω u‖ ∧
      0 < ‖complexGradL Ω p‖ ∧
      0 < ‖f‖ ∧
      0 < ‖g‖ ∧
      0 < ‖s‖ * ‖complexH1DualFunctional Ω (W12Complex.value g)‖ :=
  let Ω₀ : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let hp_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  Exists.elim (Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω₀)
      (p := 2) 2 isOpen_univ (phi1_contDiff.of_le (by simp)).contDiffOn
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      Metric.ball_subset_closedBall (subset_univ _)) fun w₀ hw₀ ↦
    Exists.elim (Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω₀)
      (p := 2) 1 isOpen_univ (hp_cd.of_le (by simp)).contDiffOn
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      Metric.ball_subset_closedBall (subset_univ _)) fun p_wkp hp_wkp ↦
      let u_re : SobolevHkVec Ω₀ 2 := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then w₀ else 0
      let u : ComplexSobolevHkVec Ω₀ 2 := WithLp.toLp 2 ⟨u_re, 0⟩
      let p_re : W1p volume Ω₀ 2 := Wkp.firstOrder 0 p_wkp
      let p : W12Complex volume Ω₀ := W12Complex.mk p_re 0
      exists_dirichlet_stokes_resolvent_unitDisk_positive_core hs0 rfl w₀ hw₀ u_re rfl rfl
        u rfl rfl p_wkp hp_wkp p_re rfl p rfl (-complexDivL Ω₀ u) rfl
        (s • complexVecH2ValueL Ω₀ u - complexVecLaplacianL Ω₀ u -
          complexGradL Ω₀ (complexDivL Ω₀ u) + complexGradL Ω₀ p) rfl

private lemma ball_two_sharpness_l2_norm :
    let u_fn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ (-4 * (1 - ‖x‖ ^ 2)) • x
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖u_fn x‖ ^ 2 = 4 * Real.pi / 3 := by
  intro u_fn
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖u_fn x‖ ^ 2 = 16 * (1 - ‖x‖ ^ 2) ^ 2 * ‖x‖ ^ 2 := fun x ↦ by
    dsimp only [u_fn]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp_rw [hnorm_sq]
  let f_rad : ℝ → ℝ := fun r ↦ 16 * (1 - r ^ 2) ^ 2 * r ^ 2
  have hf_rad_cont : Continuous fun r : ℝ ↦ r ^ 1 • f_rad r := by
    dsimp only [f_rad]
    fun_prop
  have hrad_int : IntegrableOn (fun r : ℝ ↦ r ^ 1 • f_rad r) (Ioo 0 1) volume :=
    hf_rad_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hball_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ f_rad ‖x‖)
      (Metric.ball 0 1) volume := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ f_rad ‖x‖) =
        fun x : EuclideanSpace ℝ (Fin 2) ↦ f_rad ‖x - 0‖ := by simp only [sub_zero]
    rw [hfun, TauCeti.integrableOn_fun_norm_sub_addHaar]
    simpa [finrank_euclideanSpace_fin] using hrad_int
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, EuclideanSpace.single 0 1, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp at h0⟩
  have heq_pol : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, f_rad ‖x‖ =
      (2 * Real.pi) • ∫ r in (0 : ℝ)..1, r ^ 1 • f_rad r := by
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hball_int, finrank_euclideanSpace_fin]
    have hsphere : ∀ r ∈ Ioo (0 : ℝ) 1,
        r ^ (2 - 1) • ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          f_rad ‖r • (θ : EuclideanSpace ℝ (Fin 2))‖
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere =
        (2 * Real.pi) • (r ^ 1 • f_rad r) := by
      intro r hr
      have hnorm : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ‖r • (θ : EuclideanSpace ℝ (Fin 2))‖ = r := fun θ ↦ by
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr.1.le]
      rw [integral_congr_ae (ae_of_all _ fun θ ↦ congrArg f_rad (hnorm θ)),
        MeasureTheory.integral_const, measureReal_def, TauCeti.toSphere_volume_apply_univ,
        finrank_euclideanSpace_fin]
      have h2eq : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
      rw [h2eq, Real.rpow_one, Real.Gamma_one, div_one, ENNReal.toReal_ofReal (by positivity),
        smul_comm]
    rw [setIntegral_congr_fun measurableSet_Ioo hsphere, integral_smul,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  let G : ℝ → ℝ := fun r ↦ 4 * r ^ 4 - (16 / 3) * r ^ 6 + 2 * r ^ 8
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt G (r ^ 1 • f_rad r) r := fun r _ ↦ by
    have h1 := ((hasDerivAt_pow 4 r).const_mul (4 : ℝ)).sub
      ((hasDerivAt_pow 6 r).const_mul (16 / 3 : ℝ))
    have h2 := h1.add ((hasDerivAt_pow 8 r).const_mul (2 : ℝ))
    convert h2 using 1
    dsimp only [f_rad]
    rw [smul_eq_mul]
    ring
  have hftc : ∫ r in (0 : ℝ)..1, r ^ 1 • f_rad r = G 1 - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_rad_cont.intervalIntegrable 0 1)
  rw [heq_pol, hftc, smul_eq_mul]
  dsimp only [G]
  ring

private lemma phi2_contDiff :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖x‖ ^ 2) ^ 2) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖x‖ ^ 2) ^ 2) =
      fun x ↦ (1 - ((x 0) ^ 2 + (x 1) ^ 2)) ^ 2 := by
    ext x
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp_rw [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact (contDiff_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))).pow 2

private lemma phi2_grad (x : EuclideanSpace ℝ (Fin 2)) :
    _root_.gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖y‖ ^ 2) ^ 2) x =
      (-4 * (1 - ‖x‖ ^ 2)) • x := by
  have hpow : HasFDerivAt (fun y : ℝ ↦ y ^ 2)
      ((2 • (1 - ‖x‖ ^ 2) ^ (2 - 1)) • ContinuousLinearMap.id ℝ ℝ) (1 - ‖x‖ ^ 2) :=
    hasFDerivAt_pow 2
  have hcomp := hpow.comp x (hasFDerivAt_one_sub_norm_sq x)
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖y‖ ^ 2) ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((-4 * (1 - ‖x‖ ^ 2)) • x)) x := by
    refine hcomp.congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
    ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

private lemma sharpness_U_contDiff (i : Fin 2) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ -4 * (1 - ‖x‖ ^ 2) * x i) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ -4 * (1 - ‖x‖ ^ 2) * x i) =
      fun x ↦ -4 * (1 - ((x 0) ^ 2 + (x 1) ^ 2)) * x i := by
    ext x
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp_rw [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact (contDiff_const.mul (contDiff_const.sub
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)))).mul
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma sharpness_U_grad (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    _root_.gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ -4 * (1 - ‖y‖ ^ 2) * y i) x =
      (8 * x i) • x + (-4 * (1 - ‖x‖ ^ 2)) • EuclideanSpace.single i (1 : ℝ) := by
  have h1x : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -4 * (1 - ‖y‖ ^ 2))
      ((-4 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((-2 : ℝ) • x)) x :=
    (hasFDerivAt_one_sub_norm_sq x).const_mul (-4 : ℝ)
  have hmul := h1x.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x))
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -4 * (1 - ‖y‖ ^ 2) * y i)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        ((8 * x i) • x + (-4 * (1 - ‖x‖ ^ 2)) • EuclideanSpace.single i (1 : ℝ))) x := by
    refine hmul.congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

private lemma sharpness_U_lap (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ j : Fin 2, ⟪fderiv ℝ (_root_.gradient
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ -4 * (1 - ‖y‖ ^ 2) * y i)) x
          (EuclideanSpace.single j (1 : ℝ)), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 32 * x i := by
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (8 * y i) • y)
      ((8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) i :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight x) +
        (8 * x i) • ContinuousLinearMap.id ℝ _) x := by
    have hsc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 8 * y i)
        ((8 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul (8 : ℝ)
    refine (hsc.smul (hasFDerivAt_id x)).congr_fderiv ?_
    ext v j
    simp [mul_assoc, add_comm]
  have hf2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (-4 * (1 - ‖y‖ ^ 2)) • EuclideanSpace.single i (1 : ℝ))
      (((-4 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((-2 : ℝ) • x)).smulRight
        (EuclideanSpace.single i (1 : ℝ))) x :=
    ((hasFDerivAt_one_sub_norm_sq x).const_mul (-4 : ℝ)).smul_const
      (EuclideanSpace.single i (1 : ℝ))
  have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (8 * y i) • y + (-4 * (1 - ‖y‖ ^ 2)) • EuclideanSpace.single i (1 : ℝ))
      (((8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) i :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight x) +
          (8 * x i) • ContinuousLinearMap.id ℝ _) +
        ((-4 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
          ((-2 : ℝ) • x)).smulRight (EuclideanSpace.single i (1 : ℝ))) x :=
    hf1.add hf2
  have hfun : _root_.gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ -4 * (1 - ‖y‖ ^ 2) * y i) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦
        (8 * y i) • y + (-4 * (1 - ‖y‖ ^ 2)) • EuclideanSpace.single i (1 : ℝ) :=
    funext (sharpness_U_grad i)
  rw [hfun, hsum.fderiv, Fin.sum_univ_two]
  fin_cases i <;>
    simp [EuclideanSpace.inner_single_right, InnerProductSpace.toDual_apply_apply,
      inner_add_left, inner_smul_left] <;> ring

private lemma sharpness_div_grad (x : EuclideanSpace ℝ (Fin 2)) :
    _root_.gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ 16 * ‖y‖ ^ 2 - 8) x = (32 : ℝ) • x := by
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 16 * ‖y‖ ^ 2 - 8)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((32 : ℝ) • x)) x := by
    have h1 := (((hasFDerivAt_id x).norm_sq).const_mul (16 : ℝ)).sub
      (hasFDerivAt_const (8 : ℝ) x)
    refine h1.congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
    ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

private lemma unitDisk_sharp_u_eq_grad_phi
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : ComplexSobolevHkVec Ω 2) (hu_im : u.ofLp.im = 0)
    (φ_c : W12Complex volume Ω) (φ_re : W1p volume Ω 2)
    (hφ_re : φ_c.re = φ_re) (hφ_im : φ_c.im = 0)
    (hu_val_re_ae : ((complexVecH2ValueL Ω u).ofLp.re :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ (-4 * (1 - ‖x‖ ^ 2)) • x)
    (hφ_re_ae : (W1p.value φ_re : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ (1 - ‖x‖ ^ 2) ^ 2) :
    complexVecH2ValueL Ω u = complexGradL Ω φ_c := by
  apply WithLp.ofLp_injective 2
  apply Complexification.ext
  · apply Lp.ext
    rw [complexGradL_re, hφ_re, W1p.gradientL_apply]
    filter_upwards [hu_val_re_ae, w1p_gradient_ae_of_contDiff φ_re phi2_contDiff hφ_re_ae] with
      x h1 h2
    rw [h1, h2, phi2_grad]
  · rw [complexVecH2ValueL_im_zero hu_im, complexGradL_im, hφ_im, map_zero]

private lemma unitDisk_sharp_div_re_ae
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : ComplexSobolevHkVec Ω 2) (u_re : SobolevHkVec Ω 2) (hu_re : u.ofLp.re = u_re)
    (hu_re_ae : ∀ i : Fin 2, (Wkp.value 2 (u_re i) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ -4 * (1 - ‖x‖ ^ 2) * x i) :
    (W1p.value (complexDivL Ω u).re : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ 16 * ‖x‖ ^ 2 - 8 := by
  rw [complexDivL_re, hu_re]
  filter_upwards [div_value_ae_of_contDiff u_re sharpness_U_contDiff hu_re_ae] with x hx
  rw [hx, Fin.sum_univ_two, sharpness_U_grad 0 x, sharpness_U_grad 1 x,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [inner_add_left, inner_smul_left, EuclideanSpace.inner_single_right,
    PiLp.single_apply, Fin.isValue, ↓reduceIte, one_mul, mul_one,
    starRingEnd_apply, star_trivial, Real.norm_eq_abs, sq_abs]
  ring

private lemma unitDisk_sharp_lap_eq_grad_div
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : ComplexSobolevHkVec Ω 2) (u_re : SobolevHkVec Ω 2)
    (hu_re : u.ofLp.re = u_re) (hu_im : u.ofLp.im = 0)
    (hu_re_ae : ∀ i : Fin 2, (Wkp.value 2 (u_re i) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ -4 * (1 - ‖x‖ ^ 2) * x i)
    (hdiv_re_ae : (W1p.value (complexDivL Ω u).re : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ 16 * ‖x‖ ^ 2 - 8) :
    complexVecLaplacianL Ω u = complexGradL Ω (complexDivL Ω u) := by
  let div_fn : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 16 * ‖x‖ ^ 2 - 8
  have hdiv_eq : div_fn = fun x ↦ 16 * ((x 0) ^ 2 + (x 1) ^ 2) - 8 := by
    ext x; dsimp only [div_fn]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp_rw [Real.norm_eq_abs, sq_abs]
  have hdiv_cd : ContDiff ℝ ∞ div_fn := by
    rw [hdiv_eq]
    exact (contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))).sub contDiff_const
  apply WithLp.ofLp_injective 2
  apply Complexification.ext
  · apply Lp.ext
    rw [complexVecLaplacianL_re, complexGradL_re, hu_re, W1p.gradientL_apply]
    filter_upwards [vecRealLaplacianL_ae_of_contDiff u_re sharpness_U_contDiff hu_re_ae,
      w1p_gradient_ae_of_contDiff (complexDivL Ω u).re hdiv_cd hdiv_re_ae] with x h1 h2
    rw [h1, h2, sharpness_div_grad]
    ext i
    rw [PiLp.toLp_apply, sharpness_U_lap i x, PiLp.smul_apply, smul_eq_mul]
  · have hL : vecRealLaplacianL (0 : SobolevHkVec Ω 2) = 0 := map_zero _
    have hR : W1p.gradientL (mu := volume) (Omega := Ω) (p := 2) (0 : W1p volume Ω 2) = 0 :=
      map_zero _
    rw [complexVecLaplacianL_im, complexGradL_im, hu_im, complexDivL_im_zero hu_im, hL, hR]

private lemma unitDisk_sharp_norm
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 1)
    (u : ComplexSobolevHkVec Ω 2)
    (hu_im : u.ofLp.im = 0)
    (hu_val_re_ae :
      ((complexVecH2ValueL Ω u).ofLp.re : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ (-4 * (1 - ‖x‖ ^ 2)) • x) :
    ‖complexVecH2ValueL Ω u‖ = 2 * Real.sqrt (Real.pi / 3) := by
  have hu_val_im0 : (complexVecH2ValueL Ω u).ofLp.im = 0 := complexVecH2ValueL_im_zero hu_im
  have hu_norm_sq : ‖complexVecH2ValueL Ω u‖ ^ 2 = 4 * Real.pi / 3 := by
    rw [WithLp.complexification_norm_sq_eq, hu_val_im0, norm_zero, zero_pow two_ne_zero, add_zero,
      ← Lp.integral_norm_sq_eq_norm_sq (complexVecH2ValueL Ω u).ofLp.re]
    have hcongr : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ‖((complexVecH2ValueL Ω u).ofLp.re : _ → _) x‖ ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ‖(-4 * (1 - ‖x‖ ^ 2)) • x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hu_val_re_ae] with x hx
      rw [hx]
    rw [hcongr, hΩ]
    exact ball_two_sharpness_l2_norm
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), hu_norm_sq, mul_pow,
    Real.sq_sqrt (by positivity)]
  ring

private lemma complex_linear_stokes_cancel {V : Type*} [AddCommGroup V] [Module ℂ V]
    (s : ℂ) {a b c d e : V} (ha : a = c) (hb : b = d) (he : e = (-s) • c + (2 : ℂ) • d) :
    s • a - b - d + e = 0 := by
  subst ha
  subst hb
  subst he
  module

private lemma dirichlet_stokes_resolvent_unitDisk_sharpness_family_core
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 1)
    (u0_wkp : Wkp volume Ω 2 2)
    (hu0_wkp : (Wkp.value 2 u0_wkp : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ -4 * (1 - ‖x‖ ^ 2) * x 0)
    (u1_wkp : Wkp volume Ω 2 2)
    (hu1_wkp : (Wkp.value 2 u1_wkp : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ -4 * (1 - ‖x‖ ^ 2) * x 1)
    (u_re : SobolevHkVec Ω 2)
    (hu_re_0 : u_re 0 = u0_wkp) (hu_re_1 : u_re 1 = u1_wkp)
    (u : ComplexSobolevHkVec Ω 2)
    (hu_re : u.ofLp.re = u_re) (hu_im : u.ofLp.im = 0)
    (φ_wkp : Wkp volume Ω 2 1)
    (hφ_wkp : (Wkp.value 1 φ_wkp : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ (1 - ‖x‖ ^ 2) ^ 2)
    (φ_re : W1p volume Ω 2)
    (hφ_re_def : φ_re = Wkp.firstOrder 0 φ_wkp)
    (φ_c : W12Complex volume Ω)
    (hφ_re : φ_c.re = φ_re) (hφ_im : φ_c.im = 0)
    (g : W12Complex volume Ω)
    (hg_def : g = -complexDivL Ω u) :
    ∃ (u : ComplexSobolevHkVec Ω 2) (g : W12Complex volume Ω)
      (p : ℂ → W12Complex volume Ω),
      ComplexHasZeroDirichletTrace u ∧
      ‖complexVecH2ValueL Ω u‖ = 2 * Real.sqrt (Real.pi / 3) ∧
      0 < ‖complexVecH2ValueL Ω u‖ ∧
      ∀ s : ℂ, 0 ≤ s.re → s ≠ 0 →
        s • complexVecH2ValueL Ω u - complexVecLaplacianL Ω u -
          complexGradL Ω (complexDivL Ω u) + complexGradL Ω (p s) = 0 ∧
        -(W12Complex.value (complexDivL Ω u)) = W12Complex.value g := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Ω : Set _)
  let U : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ -4 * (1 - ‖x‖ ^ 2) * x i
  have hu_re_ae : ∀ i : Fin 2, (Wkp.value 2 (u_re i) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] U i :=
    fun i ↦ by
      fin_cases i
      · change (Wkp.value 2 (u_re 0) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ]
          fun x ↦ -4 * (1 - ‖x‖ ^ 2) * x 0
        rw [hu_re_0]
        exact hu0_wkp
      · change (Wkp.value 2 (u_re 1) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ]
          fun x ↦ -4 * (1 - ‖x‖ ^ 2) * x 1
        rw [hu_re_1]
        exact hu1_wkp
  have hu_tr : ComplexHasZeroDirichletTrace u := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hu_re]
      exact wkp_firstOrder_hasZeroDirichletTrace_ball_of_zero_sphere hΩ (sharpness_U_contDiff i)
        (hu_re_ae i) fun x hx ↦ by rw [mem_sphere_zero_iff_norm] at hx; simp [hx]
    · rw [hu_im]
      change HasZeroDirichletTrace (0 : Wkp volume Ω 2 2)
      rw [hasZeroDirichletTrace_iff, ← Wkp.firstOrderL_apply, map_zero]
      exact Submodule.zero_mem _
  have hφ_re_ae : (W1p.value φ_re : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[μ] fun x ↦ (1 - ‖x‖ ^ 2) ^ 2 := by
    rw [hφ_re_def, Wkp.value_firstOrder]
    exact hφ_wkp
  have hu_val_re_ae : ((complexVecH2ValueL Ω u).ofLp.re :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[μ]
      fun x ↦ (-4 * (1 - ‖x‖ ^ 2)) • x := by
    rw [complexVecH2ValueL_re, hu_re]
    filter_upwards [sobolevH1VecValueL_cast_ae_of_contDiff u_re hu_re_ae] with x hx
    rw [hx]
    ext i
    simp [U]
  have hu_eq_gradφ :=
    unitDisk_sharp_u_eq_grad_phi u hu_im φ_c φ_re hφ_re hφ_im hu_val_re_ae hφ_re_ae
  have hdiv_re_ae := unitDisk_sharp_div_re_ae u u_re hu_re hu_re_ae
  have hlap_eq_graddiv :=
    unitDisk_sharp_lap_eq_grad_div u u_re hu_re hu_im hu_re_ae hdiv_re_ae
  have hu_norm := unitDisk_sharp_norm hΩ u hu_im hu_val_re_ae
  have hu_pos : 0 < ‖complexVecH2ValueL Ω u‖ := by
    rw [hu_norm]
    have : 0 < Real.sqrt (Real.pi / 3) := Real.sqrt_pos.mpr (by positivity)
    linarith only [this]
  let p : ℂ → W12Complex volume Ω := fun s ↦ (-s) • φ_c + (2 : ℂ) • complexDivL Ω u
  refine ⟨u, g, p, hu_tr, hu_norm, hu_pos, fun s _ _ ↦ ⟨?_, ?_⟩⟩
  · exact complex_linear_stokes_cancel s hu_eq_gradφ hlap_eq_graddiv
      (((complexGradL Ω).map_add' _ _).trans
        (congrArg₂ (· + ·)
          (by simp)
          (by simp)))
  · rw [hg_def, w12Complex_value_neg]

/-- **Sharpness family on the planar unit disk (Proposition 1(b), equation and norm)**:
on `Ω = B₁(0) ⊆ ℝ²`, defining `φ(x) = (1 - ‖x‖²)²`, `u(x) = ∇ φ(x) = -4(1 - ‖x‖²) x`,
`g(x) = -Δ φ(x) = 8 - 16‖x‖²`, and `p_s(x) = -s φ(x) + 2 Δ φ(x)`, we obtain a family
`(u, p_s) ∈ (H²(Ω; ℂ²) ∩ H¹₀(Ω; ℂ²)) × H¹(Ω; ℂ)` with `u, g` independent of `s` solving
`s u - Δ u - ∇(div u) + ∇ p_s = 0` and `-div u = g`, with
`‖u‖_{L²(Ω)} = 2 √(π / 3) > 0`. -/
theorem dirichlet_stokes_resolvent_unitDisk_sharpness_family :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ (u : ComplexSobolevHkVec Ω 2) (g : W12Complex volume Ω)
      (p : ℂ → W12Complex volume Ω),
      ComplexHasZeroDirichletTrace u ∧
      ‖complexVecH2ValueL Ω u‖ = 2 * Real.sqrt (Real.pi / 3) ∧
      0 < ‖complexVecH2ValueL Ω u‖ ∧
      ∀ s : ℂ, 0 ≤ s.re → s ≠ 0 →
        s • complexVecH2ValueL Ω u - complexVecLaplacianL Ω u -
          complexGradL Ω (complexDivL Ω u) + complexGradL Ω (p s) = 0 ∧
        -(W12Complex.value (complexDivL Ω u)) = W12Complex.value g :=
  let Ω₀ : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  Exists.elim (Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω₀)
      (p := 2) 2 isOpen_univ ((sharpness_U_contDiff 0).of_le (by simp)).contDiffOn
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      Metric.ball_subset_closedBall (subset_univ _)) fun u0_wkp hu0_wkp ↦
    Exists.elim (Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω₀)
      (p := 2) 2 isOpen_univ ((sharpness_U_contDiff 1).of_le (by simp)).contDiffOn
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      Metric.ball_subset_closedBall (subset_univ _)) fun u1_wkp hu1_wkp ↦
      Exists.elim (Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω₀)
        (p := 2) 1 isOpen_univ (phi2_contDiff.of_le (by simp)).contDiffOn
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        Metric.ball_subset_closedBall (subset_univ _)) fun φ_wkp hφ_wkp ↦
        let u_re : SobolevHkVec Ω₀ 2 :=
          WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then u0_wkp else u1_wkp
        let u : ComplexSobolevHkVec Ω₀ 2 := WithLp.toLp 2 ⟨u_re, 0⟩
        let φ_re : W1p volume Ω₀ 2 := Wkp.firstOrder 0 φ_wkp
        let φ_c : W12Complex volume Ω₀ := W12Complex.mk φ_re 0
        dirichlet_stokes_resolvent_unitDisk_sharpness_family_core rfl
          u0_wkp hu0_wkp u1_wkp hu1_wkp u_re rfl rfl u rfl rfl
          φ_wkp hφ_wkp φ_re rfl φ_c rfl rfl (-complexDivL Ω₀ u) rfl

private lemma not_dirichlet_stokes_resolvent_without_dual_norm_of_family
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : ComplexSobolevHkVec Ω 2) (g : W12Complex volume Ω) (p : ℂ → W12Complex volume Ω)
    (hu_tr : ComplexHasZeroDirichletTrace u) (hu_pos : 0 < ‖complexVecH2ValueL Ω u‖)
    (hsol : ∀ s : ℂ, 0 ≤ s.re → s ≠ 0 →
      s • complexVecH2ValueL Ω u - complexVecLaplacianL Ω u -
        complexGradL Ω (complexDivL Ω u) + complexGradL Ω (p s) = 0 ∧
      -(W12Complex.value (complexDivL Ω u)) = W12Complex.value g)
    {C : ℝ} (hbound : ∀ (s : ℂ), 0 ≤ s.re → s ≠ 0 →
      ∀ (u' : ComplexSobolevHkVec Ω 2), ComplexHasZeroDirichletTrace u' →
        ∀ (p' : W12Complex volume Ω) (f' : ComplexVecL2 Ω) (g' : W12Complex volume Ω),
          s • complexVecH2ValueL Ω u' - complexVecLaplacianL Ω u' -
            complexGradL Ω (complexDivL Ω u') + complexGradL Ω p' = f' →
          -(W12Complex.value (complexDivL Ω u')) = W12Complex.value g' →
          ‖u'‖ + ‖s‖ * ‖complexVecH2ValueL Ω u'‖ + ‖complexGradL Ω p'‖ ≤
            C * (‖f'‖ + ‖g'‖)) :
    False := by
  let σ : ℝ := C * ‖g‖ / ‖complexVecH2ValueL Ω u‖ + 1
  have hσ_pos : 0 < σ := by
    have hbd1 := hbound 1 (by norm_num) one_ne_zero u hu_tr (p 1) 0 g
      (hsol 1 (by norm_num) one_ne_zero).1 (hsol 1 (by norm_num) one_ne_zero).2
    rw [norm_zero, zero_add, norm_one, one_mul] at hbd1
    have hCg : 0 ≤ C * ‖g‖ := by
      linarith only [hbd1, norm_nonneg u, norm_nonneg (complexGradL Ω (p 1)), hu_pos]
    positivity
  let s : ℂ := (σ : ℂ)
  have hs_re : 0 ≤ s.re := by simp [s, hσ_pos.le]
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
  obtain ⟨hmom, hdiv⟩ := hsol s hs_re hs_ne
  have hbd := hbound s hs_re hs_ne u hu_tr (p s) 0 g hmom hdiv
  rw [norm_zero, zero_add] at hbd
  have hnorm_s : ‖s‖ = σ := by simp [s, Real.norm_of_nonneg hσ_pos.le]
  have h1 : σ * ‖complexVecH2ValueL Ω u‖ ≤ C * ‖g‖ := by
    rw [← hnorm_s]
    linarith only [hbd, norm_nonneg u, norm_nonneg (complexGradL Ω (p s))]
  have h2 : σ * ‖complexVecH2ValueL Ω u‖ = C * ‖g‖ + ‖complexVecH2ValueL Ω u‖ := by
    dsimp only [σ]
    field_simp [hu_pos.ne']
  linarith only [h1, h2, hu_pos]

/-- **Necessity of `|s| ‖g‖_{(H¹(Ω))^*}` (Proposition 1(b), refutation)**:
there exists no constant `C > 0` independent of `s` such that
`‖u‖_{H²(Ω)} + |s| ‖u‖_{L²(Ω)} + ‖∇ p‖_{L²(Ω)} ≤ C (‖f‖_{L²(Ω)} + ‖g‖_{H¹(Ω)})`
holds for all `s ∈ ℂ` with `0 ≤ Re s` and `s ≠ 0` and all solutions on `Ω = B₁(0) ⊆ ℝ²`. -/
theorem not_dirichlet_stokes_resolvent_without_dual_norm_unitDisk :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (s : ℂ), 0 ≤ s.re → s ≠ 0 →
        ∀ (u : ComplexSobolevHkVec Ω 2), ComplexHasZeroDirichletTrace u →
          ∀ (p : W12Complex volume Ω) (f : ComplexVecL2 Ω) (g : W12Complex volume Ω),
            s • complexVecH2ValueL Ω u - complexVecLaplacianL Ω u -
              complexGradL Ω (complexDivL Ω u) + complexGradL Ω p = f →
            -(W12Complex.value (complexDivL Ω u)) = W12Complex.value g →
            ‖u‖ + ‖s‖ * ‖complexVecH2ValueL Ω u‖ + ‖complexGradL Ω p‖ ≤ C * (‖f‖ + ‖g‖) :=
  fun hC ↦ Exists.elim hC fun _ hC' ↦
    Exists.elim dirichlet_stokes_resolvent_unitDisk_sharpness_family fun u hg ↦
      Exists.elim hg fun g hp ↦
        Exists.elim hp fun p hrest ↦
          not_dirichlet_stokes_resolvent_without_dual_norm_of_family u g p hrest.1 hrest.2.2.1
            hrest.2.2.2 hC'.2

end UnitDiskExamples

end PaperLib.Analysis.PDE

end
