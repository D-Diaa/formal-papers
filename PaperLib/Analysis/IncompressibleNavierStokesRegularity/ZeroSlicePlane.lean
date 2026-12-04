/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Complex.CauchyKernel
import TauCeti.Analysis.Complex.Pompeiu.Basic

/-!
# Planar Cauchy–Pompeiu Slice Bound and Vertical FTC Estimate

Provides the measure-preserving equivalence `planeEquiv : ℂ × ℝ ≃ᵐ Vec3` with its Euclidean
distance identity `norm_planeEquiv_sub_sq`, a general 2D Cauchy–Pompeiu cutoff estimate
(`norm_le_cauchyPompeiu_cutoff` and `dbar_plane_slice_bound`) for $C^1$ planar-divergence-free
vector fields with bounded vertical vorticity, and a 1D vertical Fundamental Theorem of Calculus
estimate (`integral_closedBall_plane_sq_le_single` and `integral_closedBall_plane_sq_le`)
controlling planar disk $L^2$ norms by 3D $L^2$ velocity and vertical derivative integrals over an
arbitrary bounded measurable domain. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.IncompressibleNavierStokesRegularity.planeFun`,
  `PaperLib.Analysis.IncompressibleNavierStokesRegularity.planeInv`,
  `PaperLib.Analysis.IncompressibleNavierStokesRegularity.planeEquiv`:
  measure-preserving identification $\mathbb{C} \times \mathbb{R} \simeq^m \mathbb{R}^3$.
* `PaperLib.Analysis.IncompressibleNavierStokesRegularity.bumpC`:
  smooth radial bump function on $\mathbb{C}$ with radii $0 < r_{\mathrm{in}} < r_{\mathrm{out}}$.

## Main results

* `PaperLib.Analysis.IncompressibleNavierStokesRegularity.measurePreserving_planeEquiv`:
  measure preservation of `planeEquiv`.
* `PaperLib.Analysis.IncompressibleNavierStokesRegularity.norm_planeEquiv_sub_sq`:
  exact Euclidean distance identity
  $\|\mathrm{planeEquiv}(z, s) - \mathrm{planeEquiv}(c, t)\|^2 = \|z - c\|^2 + (s - t)^2$.
* `PaperLib.Analysis.IncompressibleNavierStokesRegularity.contDiffBump_bound_dbar`,
  `PaperLib.Analysis.IncompressibleNavierStokesRegularity.bumpC_bound_dbar`:
  uniform pointwise $\bar{\partial}$ bounds for smooth compactly supported bump functions on
  $\mathbb{C}$.
* `PaperLib.Analysis.IncompressibleNavierStokesRegularity.norm_le_cauchyPompeiu_cutoff`,
  `PaperLib.Analysis.IncompressibleNavierStokesRegularity.dbar_plane_slice_bound`:
  pointwise 2D Cauchy–Pompeiu cutoff estimates on arbitrary closed disks $\overline{B}(c_0, r)$.
* `PaperLib.Analysis.IncompressibleNavierStokesRegularity.integral_closedBall_plane_sq_le_single`,
  `PaperLib.Analysis.IncompressibleNavierStokesRegularity.integral_closedBall_plane_sq_le`:
  1D vertical FTC bounds controlling planar disk $L^2$ integrals on $\overline{B}(c_0, r)$ by 3D
  $L^2$ integrals over an arbitrary bounded measurable domain $B \subseteq \mathbb{R}^3$.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2011, doi:10.1007/978-0-387-70914-7.
* J.-Y. Chemin and P. Zhang, *On the critical one component regularity for 3-D Navier-Stokes
  system*, Ann. Sci. Éc. Norm. Supér. **49** (2016), 131–167, doi:10.24033/asens.2278.
* J.-Y. Chemin, P. Zhang, and Z. Zhang, *On the Critical One Component Regularity for 3-D
  Navier-Stokes System: General Case*, Arch. Ration. Mech. Anal. **224** (2017), 871–905,
  doi:10.1007/s00205-017-1089-0.
-/

public section

noncomputable section

namespace PaperLib.Analysis.IncompressibleNavierStokesRegularity

open IncompressibleNavierStokes
open EuclideanSpace MeasureTheory Metric Set Filter Topology Complex Function TauCeti
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### 1. Complex-horizontal × vertical equivalence on `Vec3` -/

/-- Map from $\mathbb{C} \times \mathbb{R}$ to $\mathbb{R}^3$ identifying the horizontal plane
with $\mathbb{C}$. -/
@[expose] def planeFun (p : ℂ × ℝ) : Vec3 :=
  WithLp.toLp 2 ![p.1.re, p.1.im, p.2]

/-- Inverse map from $\mathbb{R}^3$ to $\mathbb{C} \times \mathbb{R}$. -/
@[expose] def planeInv (x : Vec3) : ℂ × ℝ :=
  ((x 0 : ℂ) + Complex.I * (x 1 : ℂ), x 2)

/-- Right inverse identity `planeFun (planeInv x) = x`. -/
lemma planeFun_planeInv (x : Vec3) : planeFun (planeInv x) = x := by
  ext i
  fin_cases i <;> simp [planeFun, planeInv]

/-- Left inverse identity `planeInv (planeFun p) = p`. -/
@[simp]
lemma planeInv_planeFun (p : ℂ × ℝ) : planeInv (planeFun p) = p := by
  rcases p with ⟨z, s⟩
  refine Prod.ext ?_ rfl
  simp only [planeFun, planeInv, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_comm, Complex.re_add_im]

/-- Continuity of `planeFun`. -/
lemma planeFun_continuous : Continuous planeFun := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Complex.continuous_re.comp continuous_fst
  · exact Complex.continuous_im.comp continuous_fst
  · exact continuous_snd

/-- Continuity of `planeInv`. -/
lemma planeInv_continuous : Continuous planeInv := by
  refine Continuous.prodMk ?_ (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)
  exact (Complex.continuous_ofReal.comp
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)).add
    (continuous_const.mul
      (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1)))

/-- Measurable equivalence $\mathbb{C} \times \mathbb{R} \simeq^m \mathbb{R}^3$. -/
@[expose] def planeEquiv : ℂ × ℝ ≃ᵐ Vec3 where
  toFun := planeFun
  invFun := planeInv
  left_inv := planeInv_planeFun
  right_inv := planeFun_planeInv
  measurable_toFun := planeFun_continuous.measurable
  measurable_invFun := planeInv_continuous.measurable

/-- Pointwise evaluation formula for `planeEquiv`. -/
lemma planeEquiv_apply (p : ℂ × ℝ) :
    planeEquiv p = WithLp.toLp 2 ![p.1.re, p.1.im, p.2] := rfl

/-- Pointwise evaluation formula for `planeEquiv.symm`. -/
lemma planeEquiv_symm_apply (x : Vec3) :
    planeEquiv.symm x = ((x 0 : ℂ) + Complex.I * (x 1 : ℂ), x 2) := rfl

/-- `planeEquiv` preserves Lebesgue volume between $\mathbb{C} \times \mathbb{R}$ and
$\mathbb{R}^3$. -/
lemma measurePreserving_planeEquiv :
    MeasurePreserving planeEquiv (volume : Measure (ℂ × ℝ)) (volume : Measure Vec3) := by
  have h1 : MeasurePreserving
      (fun p : ℂ × ℝ ↦ ((p.1.re, p.1.im), p.2)) volume volume :=
    Complex.volume_preserving_equiv_real_prod.prod (MeasurePreserving.id volume)
  have h2 : MeasurePreserving
      (fun q : (ℝ × ℝ) × ℝ ↦ (q.2, (MeasurableEquiv.finTwoArrow (α := ℝ)).symm q.1))
      volume (volume : Measure (ℝ × (Fin 2 → ℝ))) := by
    have hs : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
        (volume : Measure (ℝ × ℝ)) (volume : Measure (Fin 2 → ℝ)) :=
      (volume_preserving_finTwoArrow ℝ).symm
    exact ((MeasurePreserving.id volume).prod hs).comp Measure.measurePreserving_swap
  have h3 : MeasurePreserving
      (fun r : ℝ × (Fin 2 → ℝ) ↦
        WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm r))
      (volume : Measure (ℝ × (Fin 2 → ℝ))) (volume : Measure Vec3) := by
    have hcons : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm
        (volume : Measure (ℝ × (Fin 2 → ℝ))) (volume : Measure (Fin 3 → ℝ)) := by
      convert (measurePreserving_piFinSuccAbove
        (fun _ : Fin 3 ↦ (volume : Measure ℝ)) 2).symm
    exact (PiLp.volume_preserving_toLp (Fin 3)).comp hcons
  have hcomp := h3.comp (h2.comp h1)
  have heq :
      ((fun r : ℝ × (Fin 2 → ℝ) ↦
          WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm r)) ∘
        (fun q : (ℝ × ℝ) × ℝ ↦
          (q.2, (MeasurableEquiv.finTwoArrow (α := ℝ)).symm q.1)) ∘
        (fun p : ℂ × ℝ ↦ ((p.1.re, p.1.im), p.2))) = planeEquiv := by
    funext ⟨z, s⟩
    ext i
    fin_cases i <;> simp [planeEquiv_apply, Fin.insertNth, Fin.succAboveCases]
  rwa [heq] at hcomp

/-- Exact squared Euclidean distance identity for `planeEquiv`. -/
lemma norm_planeEquiv_sub_sq (z c : ℂ) (s t : ℝ) :
    ‖planeEquiv (z, s) - planeEquiv (c, t)‖ ^ 2 = ‖z - c‖ ^ 2 + (s - t) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, planeEquiv_apply, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-- Triangle-style Euclidean norm bound
`‖planeEquiv (z, s) - planeEquiv (c, t)‖ ≤ ‖z - c‖ + |s - t|`. -/
lemma norm_planeEquiv_sub_le_add (z c : ℂ) (s t : ℝ) :
    ‖planeEquiv (z, s) - planeEquiv (c, t)‖ ≤ ‖z - c‖ + |s - t| := by
  have hsq : ‖planeEquiv (z, s) - planeEquiv (c, t)‖ ^ 2 ≤ (‖z - c‖ + |s - t|) ^ 2 := by
    rw [norm_planeEquiv_sub_sq, ← sq_abs (s - t)]
    have hz : 0 ≤ ‖z - c‖ := norm_nonneg _
    have hs : 0 ≤ |s - t| := abs_nonneg _
    nlinarith
  nlinarith [norm_nonneg (planeEquiv (z, s) - planeEquiv (c, t)), norm_nonneg (z - c),
    abs_nonneg (s - t)]

/-- Containment of a closed horizontal-disk × vertical-interval cylinder centered at `x₀` in a
Euclidean ball `ball y₀ R` under `dist x₀ y₀ + r + h < R`. -/
lemma planeEquiv_mem_ball_of_dist_add {y₀ x₀ : Vec3} {z : ℂ} {s r h R : ℝ}
    (hz : z ∈ closedBall ((x₀ 0 : ℂ) + Complex.I * (x₀ 1 : ℂ)) r)
    (hs : s ∈ Icc (x₀ 2 - h) (x₀ 2 + h))
    (hR : dist x₀ y₀ + r + h < R) :
    planeEquiv (z, s) ∈ ball y₀ R := by
  let c₀ : ℂ := (x₀ 0 : ℂ) + Complex.I * (x₀ 1 : ℂ)
  have hx_eq : planeEquiv (c₀, x₀ 2) = x₀ := by
    ext i; fin_cases i <;> simp [planeEquiv_apply, c₀]
  have hsub : ‖planeEquiv (z, s) - x₀‖ ≤ r + h := by
    rw [← hx_eq]
    have h1 := norm_planeEquiv_sub_le_add z c₀ s (x₀ 2)
    have h2 : ‖z - c₀‖ ≤ r := by simpa [c₀, Complex.dist_eq] using hz
    have h3 : |s - x₀ 2| ≤ h := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    linarith
  rw [mem_ball, dist_eq_norm]
  calc ‖planeEquiv (z, s) - y₀‖
      = ‖(planeEquiv (z, s) - x₀) + (x₀ - y₀)‖ := by congr 1; abel
    _ ≤ ‖planeEquiv (z, s) - x₀‖ + ‖x₀ - y₀‖ := norm_add_le _ _
    _ = ‖planeEquiv (z, s) - x₀‖ + dist x₀ y₀ := by rw [dist_eq_norm]
    _ ≤ r + h + dist x₀ y₀ := by gcongr
    _ < R := by linarith

/-! ### 2. Complex cutoff bump and Cauchy–Pompeiu slice bound -/

/-- Smooth radial bump on $\mathbb{C}$ centered at $0$, equal to $1$ on
$\overline{B}(0, r_{\mathrm{in}})$ and supported in $B(0, r_{\mathrm{out}})$ for
$0 < r_{\mathrm{in}} < r_{\mathrm{out}}$. -/
@[expose] def bumpC (rIn rOut : ℝ) (hrIn : 0 < rIn) (hrOut : rIn < rOut) :
    ContDiffBump (0 : ℂ) :=
  ⟨rIn, rOut, hrIn, hrOut⟩

/-- Inner radius projection of `bumpC`. -/
@[simp]
lemma bumpC_rIn (rIn rOut : ℝ) (hrIn : 0 < rIn) (hrOut : rIn < rOut) :
    (bumpC rIn rOut hrIn hrOut).rIn = rIn := rfl

/-- Outer radius projection of `bumpC`. -/
@[simp]
lemma bumpC_rOut (rIn rOut : ℝ) (hrIn : 0 < rIn) (hrOut : rIn < rOut) :
    (bumpC rIn rOut hrIn hrOut).rOut = rOut := rfl

/-- Uniform global bound on the conjugate Wirtinger derivative `conjWirtingerDeriv` of any
`ContDiffBump c` on $\mathbb{C}$. -/
lemma contDiffBump_bound_dbar {c : ℂ} (χ : ContDiffBump c) :
    ∃ Mχ : ℝ, 0 ≤ Mχ ∧
      ∀ z : ℂ, ‖conjWirtingerDeriv (fun w : ℂ ↦ (χ w : ℂ)) z 1‖ ≤ Mχ := by
  let g : ℂ → ℂ := fun z ↦ conjWirtingerDeriv (fun w : ℂ ↦ (χ w : ℂ)) z 1
  have hg_cont : Continuous g := by
    have hcd : ContDiff ℝ ∞ (fun w : ℂ ↦ (χ w : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp χ.contDiff
    have hfd : Continuous (fderiv ℝ (fun w : ℂ ↦ (χ w : ℂ))) :=
      hcd.continuous_fderiv (by simp)
    dsimp only [g]
    simp_rw [conjWirtingerDeriv_apply, smul_eq_mul, mul_one]
    exact continuous_const.mul ((hfd.clm_apply (continuous_const (y := (1 : ℂ)))).add
      (continuous_const.mul (hfd.clm_apply (continuous_const (y := Complex.I)))))
  have hg_cs : HasCompactSupport g := by
    refine χ.hasCompactSupport.mono' fun z hz ↦ ?_
    by_contra hnot
    have hev : (fun w : ℂ ↦ (χ w : ℂ)) =ᶠ[𝓝 z] 0 := by
      have h0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      exact h0.mono fun w hw ↦ by simp [hw]
    have hf0 : fderiv ℝ (fun w : ℂ ↦ (χ w : ℂ)) z = 0 := hev.fderiv_eq.trans (by simp)
    exact hz (by simp [g, conjWirtingerDeriv_apply, hf0])
  obtain ⟨Mχ, hMχ⟩ := hg_cs.exists_bound_of_continuous hg_cont
  exact ⟨max Mχ 0, le_max_right _ _, fun z ↦ (hMχ z).trans (le_max_left _ _)⟩

/-- Uniform global bound on `conjWirtingerDeriv` for `bumpC rIn rOut hrIn hrOut`. -/
lemma bumpC_bound_dbar (rIn rOut : ℝ) (hrIn : 0 < rIn) (hrOut : rIn < rOut) :
    ∃ Mχ : ℝ, 0 ≤ Mχ ∧
      ∀ z : ℂ,
        ‖conjWirtingerDeriv (fun w : ℂ ↦ (bumpC rIn rOut hrIn hrOut w : ℂ)) z 1‖ ≤ Mχ :=
  contDiffBump_bound_dbar (bumpC rIn rOut hrIn hrOut)

private lemma contDiffBump_dbar_eq_zero_of_lt (χ : ContDiffBump (0 : ℂ)) {z : ℂ}
    (hz : ‖z‖ < χ.rIn) :
    conjWirtingerDeriv (fun w : ℂ ↦ (χ w : ℂ)) z 1 = 0 := by
  have hev : (fun w : ℂ ↦ (χ w : ℂ)) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds (by simpa [mem_ball_zero_iff] using hz :
      z ∈ ball (0 : ℂ) χ.rIn)] with w hw
    have hw_cb : w ∈ closedBall (0 : ℂ) χ.rIn := by
      rw [mem_closedBall_zero_iff]
      exact (mem_ball_zero_iff.mp hw).le
    simp [χ.one_of_mem_closedBall hw_cb]
  have hf0 : fderiv ℝ (fun w : ℂ ↦ (χ w : ℂ)) z = 0 := hev.fderiv_eq.trans (by simp)
  simp [conjWirtingerDeriv_apply, hf0]

private lemma contDiffBump_eq_zero_of_le (χ : ContDiffBump (0 : ℂ)) {z : ℂ}
    (hz : χ.rOut ≤ ‖z‖) : χ z = 0 := by
  by_contra hne
  have hmem : z ∈ ball (0 : ℂ) χ.rOut :=
    χ.support_eq ▸ Function.mem_support.mpr hne
  rw [mem_ball_zero_iff] at hmem
  linarith

/-- Pointwise Cauchy–Pompeiu cutoff bound on $\mathbb{C}$ for any $C^1$ function
$W : \mathbb{C} \to \mathbb{C}$ with `‖conjWirtingerDeriv W z 1‖ ≤ K` on
`closedBall c₀ χ.rOut`. -/
lemma norm_le_cauchyPompeiu_cutoff (χ : ContDiffBump (0 : ℂ)) {W : ℂ → ℂ}
    (hW_cd : ContDiff ℝ 1 W) {c₀ : ℂ} {K : ℝ}
    (hdbar_W : ∀ z ∈ closedBall c₀ χ.rOut, ‖conjWirtingerDeriv W z 1‖ ≤ K)
    {Mχ : ℝ}
    (hMχ : ∀ z : ℂ, ‖conjWirtingerDeriv (fun w : ℂ ↦ (χ w : ℂ)) z 1‖ ≤ Mχ) :
    ‖W c₀‖ ≤
      2 * χ.rOut * K + Mχ / (Real.pi * χ.rIn) * ∫ z in closedBall c₀ χ.rOut, ‖W z‖ := by
  have hMχ_nn : 0 ≤ Mχ := (norm_nonneg _).trans (hMχ 0)
  let ψ : ℂ → ℝ := fun z ↦ χ (z - c₀)
  let U : ℂ → ℂ := fun z ↦ (ψ z : ℂ) * W z
  have hψ_cd : ContDiff ℝ ∞ ψ := χ.contDiff.comp (contDiff_id.sub contDiff_const)
  have hU_cd : ContDiff ℝ 1 U :=
    ((Complex.ofRealCLM.contDiff.comp hψ_cd).of_le (by simp)).mul hW_cd
  have hψ_supp : support ψ ⊆ closedBall c₀ χ.rOut := by
    intro z hz
    rw [mem_closedBall, Complex.dist_eq]
    by_contra hlt
    rw [not_le] at hlt
    exact hz (contDiffBump_eq_zero_of_le χ hlt.le)
  have hU_supp : support U ⊆ closedBall c₀ χ.rOut := fun z hz ↦
    hψ_supp (fun h0 ↦ hz (by simp [U, h0]))
  have hU_cs : HasCompactSupport U :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c₀ χ.rOut) hU_supp
  have hc0_eq : U c₀ = W c₀ := by
    have h1 : χ (0 : ℂ) = 1 :=
      χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)
    simp [U, ψ, h1]
  have hpom := hU_cs.cauchyTransform_conjWirtingerDeriv hU_cd c₀
  rw [hc0_eq] at hpom
  have hdbar_U : ∀ z : ℂ,
      conjWirtingerDeriv U z 1 =
        (ψ z : ℂ) * conjWirtingerDeriv W z 1 +
          conjWirtingerDeriv (fun w : ℂ ↦ (ψ w : ℂ)) z 1 * W z := by
    intro z
    have h1 : DifferentiableAt ℝ (fun w : ℂ ↦ (ψ w : ℂ)) z :=
      (Complex.ofRealCLM.contDiff.comp hψ_cd).differentiable (by simp) z
    have h2 : DifferentiableAt ℝ W z := hW_cd.differentiable one_ne_zero z
    have hfU : fderiv ℝ U z =
        (ψ z : ℂ) • fderiv ℝ W z + W z • fderiv ℝ (fun w : ℂ ↦ (ψ w : ℂ)) z := by
      have hm := (h1.hasFDerivAt.mul h2.hasFDerivAt).fderiv
      convert hm using 1
    simp only [conjWirtingerDeriv_apply, hfU, add_apply, smul_apply, smul_eq_mul, mul_one]
    ring
  have hbc : ContDiff ℝ ∞ (fun w : ℂ ↦ (χ w : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hcg_eq (z : ℂ) : conjWirtingerDeriv (fun w : ℂ ↦ (ψ w : ℂ)) z 1 =
      conjWirtingerDeriv (fun w : ℂ ↦ (χ w : ℂ)) (z - c₀) 1 := by
    have h1 := (hbc.differentiable (by simp) (z - c₀)).hasFDerivAt
    have h2 : HasFDerivAt (fun w : ℂ ↦ w - c₀) (ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).sub_const c₀
    have hfd := (h1.comp z h2).fderiv
    change fderiv ℝ (fun w : ℂ ↦ (χ (w - c₀) : ℂ)) z = _ at hfd
    simp only [ψ, conjWirtingerDeriv_apply, hfd]
    rfl
  have hdbar_ψ_of_notMem {z : ℂ} (hz : z ∉ closedBall c₀ χ.rOut) :
      conjWirtingerDeriv (fun w : ℂ ↦ (ψ w : ℂ)) z 1 = 0 := by
    have hmem : ∀ᶠ w in 𝓝 z, w ∉ closedBall c₀ χ.rOut :=
      isClosed_closedBall.isOpen_compl.mem_nhds hz
    have hψ0 : (fun w : ℂ ↦ (ψ w : ℂ)) =ᶠ[𝓝 z] 0 := hmem.mono fun w hw ↦ by
      have hw' : w ∉ support ψ := fun h ↦ hw (hψ_supp h)
      rw [notMem_support] at hw'
      simp [hw']
    have hf0 : fderiv ℝ (fun w : ℂ ↦ (ψ w : ℂ)) z = 0 := hψ0.fderiv_eq.trans (by simp)
    simp [conjWirtingerDeriv_apply, hf0]
  have hdbar_ψ :
      ∀ z : ℂ, ‖conjWirtingerDeriv (fun w : ℂ ↦ (ψ w : ℂ)) z 1‖ ≤ Mχ := fun z ↦ by
    rw [hcg_eq z]; exact hMχ (z - c₀)
  have hdbar_ψ_zero : ∀ z, ‖z - c₀‖ < χ.rIn →
      conjWirtingerDeriv (fun w : ℂ ↦ (ψ w : ℂ)) z 1 = 0 := fun z hz ↦ by
    rw [hcg_eq z]; exact contDiffBump_dbar_eq_zero_of_lt χ hz
  have hT2_supp : support (fun z ↦ (c₀ - z)⁻¹ *
      (conjWirtingerDeriv (fun w : ℂ ↦ (ψ w : ℂ)) z 1 * W z)) ⊆
      closedBall c₀ χ.rOut := fun z hz ↦ by
    by_contra hnot
    exact hz (by simp [hdbar_ψ_of_notMem hnot])
  have hcont_1 : Continuous (fun z ↦ (ψ z : ℂ) * conjWirtingerDeriv W z 1) := by
    have hfW : Continuous (fderiv ℝ W) := hW_cd.continuous_fderiv one_ne_zero
    have hd : Continuous (fun z ↦ conjWirtingerDeriv W z 1) := by
      simp_rw [conjWirtingerDeriv_apply, smul_eq_mul, mul_one]
      exact continuous_const.mul ((hfW.clm_apply (continuous_const (y := (1 : ℂ)))).add
        (continuous_const.mul (hfW.clm_apply (continuous_const (y := Complex.I)))))
    exact (Complex.continuous_ofReal.comp hψ_cd.continuous).mul hd
  have hcs_1 : HasCompactSupport (fun z ↦ (ψ z : ℂ) * conjWirtingerDeriv W z 1) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c₀ χ.rOut)
      (fun z hz ↦ hψ_supp (fun h0 ↦ hz (by simp [h0])))
  have hcont_2 :
      Continuous (fun z ↦ conjWirtingerDeriv (fun w : ℂ ↦ (ψ w : ℂ)) z 1 * W z) := by
    have hfψ : Continuous (fderiv ℝ (fun w : ℂ ↦ (ψ w : ℂ))) :=
      (Complex.ofRealCLM.contDiff.comp hψ_cd).continuous_fderiv (by simp)
    have hd : Continuous (fun z ↦ conjWirtingerDeriv (fun w : ℂ ↦ (ψ w : ℂ)) z 1) := by
      simp_rw [conjWirtingerDeriv_apply, smul_eq_mul, mul_one]
      exact continuous_const.mul ((hfψ.clm_apply (continuous_const (y := (1 : ℂ)))).add
        (continuous_const.mul (hfψ.clm_apply (continuous_const (y := Complex.I)))))
    exact hd.mul hW_cd.continuous
  have hcs_2 : HasCompactSupport
      (fun z ↦ conjWirtingerDeriv (fun w : ℂ ↦ (ψ w : ℂ)) z 1 * W z) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c₀ χ.rOut)
      (fun z hz ↦ ?_)
    by_contra hnot
    exact hz (by simp [hdbar_ψ_of_notMem hnot])
  have hint_1 :
      Integrable (fun z ↦ (c₀ - z)⁻¹ * ((ψ z : ℂ) * conjWirtingerDeriv W z 1)) := by
    simpa only [smul_eq_mul] using
      (Complex.locallyIntegrable_sub_inv c₀).integrable_smul_right_of_hasCompactSupport
        hcont_1 hcs_1
  have hint_2 : Integrable
      (fun z ↦ (c₀ - z)⁻¹ *
        (conjWirtingerDeriv (fun w : ℂ ↦ (ψ w : ℂ)) z 1 * W z)) := by
    simpa only [smul_eq_mul] using
      (Complex.locallyIntegrable_sub_inv c₀).integrable_smul_right_of_hasCompactSupport
        hcont_2 hcs_2
  have hsplit : W c₀ = (Real.pi : ℂ)⁻¹ *
      ((∫ z, (c₀ - z)⁻¹ * ((ψ z : ℂ) * conjWirtingerDeriv W z 1)) +
       ∫ z, (c₀ - z)⁻¹ * (conjWirtingerDeriv (fun w : ℂ ↦ (ψ w : ℂ)) z 1 * W z)) := by
    rw [← hpom, TauCeti.cauchyTransform_apply, smul_eq_mul]
    congr 1
    rw [← integral_add hint_1 hint_2]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [smul_eq_mul, hdbar_U]
    ring
  have hK_nn : 0 ≤ K :=
    (norm_nonneg _).trans (hdbar_W c₀ (mem_closedBall_self χ.rOut_pos.le))
  have hI1_le : ‖∫ z, (c₀ - z)⁻¹ * ((ψ z : ℂ) * conjWirtingerDeriv W z 1)‖ ≤
      2 * Real.pi * χ.rOut * K := by
    have hpt : ∀ z, ‖(c₀ - z)⁻¹ * ((ψ z : ℂ) * conjWirtingerDeriv W z 1)‖ ≤
        (closedBall c₀ χ.rOut).indicator (fun z ↦ K * ‖z - c₀‖⁻¹) z := by
      intro z
      by_cases hz : z ∈ closedBall c₀ χ.rOut
      · rw [indicator_of_mem hz, norm_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg χ.nonneg, norm_sub_rev]
        have hψ1 : ψ z ≤ 1 := χ.le_one
        have hd := hdbar_W z hz
        calc ‖z - c₀‖⁻¹ * (ψ z * ‖conjWirtingerDeriv W z 1‖)
            ≤ ‖z - c₀‖⁻¹ * (1 * K) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hψ1 hd (norm_nonneg _) zero_le_one)
                (inv_nonneg.mpr (norm_nonneg _))
          _ = K * ‖z - c₀‖⁻¹ := by ring
      · have h0 : ψ z = 0 := by
          by_contra hne
          exact hz (hψ_supp hne)
        rw [indicator_of_notMem hz, h0]
        simp
    have hdom :
        IntegrableOn (fun z ↦ K * ‖z - c₀‖⁻¹) (closedBall c₀ χ.rOut) := by
      have hi : IntegrableOn (fun z ↦ ‖(c₀ - z)⁻¹‖) (closedBall c₀ χ.rOut) volume :=
        ((Complex.locallyIntegrable_sub_inv c₀).integrableOn_isCompact
          (isCompact_closedBall c₀ χ.rOut)).norm
      have hi' : IntegrableOn (fun z ↦ K * ‖(c₀ - z)⁻¹‖)
          (closedBall c₀ χ.rOut) volume :=
        hi.const_mul K
      exact IntegrableOn.congr_fun hi'
        (fun z _ ↦ by simp only [norm_inv, norm_sub_rev]) measurableSet_closedBall
    have h1 := norm_integral_le_of_norm_le (hdom.integrable_indicator measurableSet_closedBall)
      (Eventually.of_forall hpt)
    rw [integral_indicator measurableSet_closedBall, integral_const_mul] at h1
    have hker := TauCeti.integral_norm_sub_inv_closedBall_le_add (c := c₀) (w := c₀)
      (r := χ.rOut) (R := 0) χ.rOut_pos.le (mem_closedBall_self le_rfl)
    calc ‖∫ z, (c₀ - z)⁻¹ * ((ψ z : ℂ) * conjWirtingerDeriv W z 1)‖
        ≤ K * ∫ z in closedBall c₀ χ.rOut, ‖z - c₀‖⁻¹ := h1
      _ ≤ K * (2 * Real.pi * (χ.rOut + 0)) := by gcongr
      _ = 2 * Real.pi * χ.rOut * K := by ring
  have hI2_le : ‖∫ z, (c₀ - z)⁻¹ *
      (conjWirtingerDeriv (fun w : ℂ ↦ (ψ w : ℂ)) z 1 * W z)‖ ≤
      χ.rIn⁻¹ * Mχ * ∫ z in closedBall c₀ χ.rOut, ‖W z‖ := by
    have hpt : ∀ z, ‖(c₀ - z)⁻¹ *
        (conjWirtingerDeriv (fun w : ℂ ↦ (ψ w : ℂ)) z 1 * W z)‖ ≤
        (closedBall c₀ χ.rOut).indicator (fun z ↦ χ.rIn⁻¹ * Mχ * ‖W z‖) z := by
      intro z
      by_cases hz : z ∈ closedBall c₀ χ.rOut
      · rw [indicator_of_mem hz]
        by_cases hlt : ‖z - c₀‖ < χ.rIn
        · rw [hdbar_ψ_zero z hlt]
          simp only [zero_mul, mul_zero, norm_zero]
          have hrIn_pos := χ.rIn_pos
          positivity
        · rw [not_lt] at hlt
          rw [norm_mul, norm_mul, norm_inv, norm_sub_rev]
          have hinv : ‖z - c₀‖⁻¹ ≤ χ.rIn⁻¹ := inv_anti₀ χ.rIn_pos hlt
          have hrIn_pos := χ.rIn_pos
          calc ‖z - c₀‖⁻¹ *
                (‖conjWirtingerDeriv (fun w : ℂ ↦ (ψ w : ℂ)) z 1‖ * ‖W z‖)
              ≤ χ.rIn⁻¹ * (Mχ * ‖W z‖) :=
                mul_le_mul hinv (mul_le_mul_of_nonneg_right (hdbar_ψ z) (norm_nonneg _))
                  (by positivity) (by positivity)
            _ = χ.rIn⁻¹ * Mχ * ‖W z‖ := by ring
      · have hnot_supp : z ∉ support (fun z ↦ (c₀ - z)⁻¹ *
            (conjWirtingerDeriv (fun w : ℂ ↦ (ψ w : ℂ)) z 1 * W z)) :=
          fun hm ↦ hz (hT2_supp hm)
        rw [notMem_support] at hnot_supp
        rw [indicator_of_notMem hz, hnot_supp, norm_zero]
    have hdom : IntegrableOn (fun z ↦ χ.rIn⁻¹ * Mχ * ‖W z‖) (closedBall c₀ χ.rOut) :=
      (hW_cd.continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall c₀ χ.rOut)).norm.const_mul _
    have h2 := norm_integral_le_of_norm_le (hdom.integrable_indicator measurableSet_closedBall)
      (Eventually.of_forall hpt)
    rwa [integral_indicator measurableSet_closedBall, integral_const_mul] at h2
  have hpi : 0 < Real.pi := Real.pi_pos
  calc ‖W c₀‖
      = Real.pi⁻¹ * ‖(∫ z, (c₀ - z)⁻¹ * ((ψ z : ℂ) * conjWirtingerDeriv W z 1)) +
          ∫ z, (c₀ - z)⁻¹ *
            (conjWirtingerDeriv (fun w : ℂ ↦ (ψ w : ℂ)) z 1 * W z)‖ := by
        rw [hsplit, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpi.le]
    _ ≤ Real.pi⁻¹ * (‖∫ z, (c₀ - z)⁻¹ * ((ψ z : ℂ) * conjWirtingerDeriv W z 1)‖ +
          ‖∫ z, (c₀ - z)⁻¹ *
            (conjWirtingerDeriv (fun w : ℂ ↦ (ψ w : ℂ)) z 1 * W z)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hpi.le)
    _ ≤ Real.pi⁻¹ *
          (2 * Real.pi * χ.rOut * K +
            χ.rIn⁻¹ * Mχ * ∫ z in closedBall c₀ χ.rOut, ‖W z‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hI1_le hI2_le) (inv_nonneg.mpr hpi.le)
    _ = 2 * χ.rOut * K + Mχ / (Real.pi * χ.rIn) * ∫ z in closedBall c₀ χ.rOut, ‖W z‖ := by
        have hrIn_ne : χ.rIn ≠ 0 := χ.rIn_pos.ne'
        field_simp [hpi.ne', hrIn_ne]

/-- Planar 2D Cauchy–Pompeiu cutoff estimate on an arbitrary slice `s : ℝ` and arbitrary radial
bump `χ : ContDiffBump (0 : ℂ)` for $C^1$ horizontal components `(v0, v1)` satisfying planar
divergence-freeness and `|∂₀ v1 - ∂₁ v0| ≤ Λ` on `closedBall c₀ χ.rOut`. -/
lemma dbar_plane_slice_bound (χ : ContDiffBump (0 : ℂ)) {v0 v1 : Vec3 → ℝ}
    (hv0 : ContDiff ℝ 1 v0) (hv1 : ContDiff ℝ 1 v1) {c₀ : ℂ} {s Λ : ℝ}
    (hdiv : ∀ z ∈ closedBall c₀ χ.rOut,
      fderiv ℝ v0 (planeEquiv (z, s)) (single 0 1) +
        fderiv ℝ v1 (planeEquiv (z, s)) (single 1 1) = 0)
    (hvort : ∀ z ∈ closedBall c₀ χ.rOut,
      |fderiv ℝ v1 (planeEquiv (z, s)) (single 0 1) -
        fderiv ℝ v0 (planeEquiv (z, s)) (single 1 1)| ≤ Λ)
    {Mχ : ℝ}
    (hMχ : ∀ z : ℂ, ‖conjWirtingerDeriv (fun w : ℂ ↦ (χ w : ℂ)) z 1‖ ≤ Mχ) :
    ‖(v0 (planeEquiv (c₀, s)) : ℂ) - Complex.I * (v1 (planeEquiv (c₀, s)) : ℂ)‖ ≤
      χ.rOut * Λ + Mχ / (Real.pi * χ.rIn) *
        ∫ z in closedBall c₀ χ.rOut,
          ‖(v0 (planeEquiv (z, s)) : ℂ) - Complex.I * (v1 (planeEquiv (z, s)) : ℂ)‖ := by
  let W : ℂ → ℂ := fun z ↦
    (v0 (planeEquiv (z, s)) : ℂ) - Complex.I * (v1 (planeEquiv (z, s)) : ℂ)
  have hpl : ContDiff ℝ ∞ (fun z : ℂ ↦ planeEquiv (z, s)) := by
    let L : ℂ →L[ℝ] Vec3 :=
      (Complex.reCLM.smulRight (single 0 (1 : ℝ))) +
        (Complex.imCLM.smulRight (single 1 (1 : ℝ)))
    have heq : (fun z : ℂ ↦ planeEquiv (z, s)) = fun z ↦ L z + s • single 2 (1 : ℝ) := by
      funext z; ext i
      fin_cases i <;> simp [planeEquiv_apply, L]
    rw [heq]
    exact L.contDiff.add contDiff_const
  have hpl1 : ContDiff ℝ 1 (fun z : ℂ ↦ planeEquiv (z, s)) := hpl.of_le (by simp)
  have hW_cd : ContDiff ℝ 1 W := by
    have h0 : ContDiff ℝ 1 (fun z ↦ (v0 (planeEquiv (z, s)) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hv0.comp hpl1)
    have h1 : ContDiff ℝ 1 (fun z ↦ (v1 (planeEquiv (z, s)) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hv1.comp hpl1)
    exact h0.sub (contDiff_const.mul h1)
  have hdbar_W : ∀ z ∈ closedBall c₀ χ.rOut, ‖conjWirtingerDeriv W z 1‖ ≤ Λ / 2 := by
    intro z hz
    have hpl_fd : ∀ u : ℂ,
        fderiv ℝ (fun w : ℂ ↦ planeEquiv (w, s)) z u =
          u.re • single 0 (1 : ℝ) + u.im • single 1 (1 : ℝ) := by
      intro u
      let L : ℂ →L[ℝ] Vec3 :=
        (Complex.reCLM.smulRight (single 0 (1 : ℝ))) +
          (Complex.imCLM.smulRight (single 1 (1 : ℝ)))
      have heq :
          (fun w : ℂ ↦ planeEquiv (w, s)) = fun w ↦ L w + s • single 2 (1 : ℝ) := by
        funext w; ext i
        fin_cases i <;> simp [planeEquiv_apply, L]
      rw [heq]
      have hfd := ((L.hasFDerivAt (x := z)).add_const (s • single 2 (1 : ℝ))).fderiv
      rw [hfd]
      simp [L]
    have hd0 : ∀ u : ℂ, fderiv ℝ (fun w ↦ (v0 (planeEquiv (w, s)) : ℂ)) z u =
        (fderiv ℝ v0 (planeEquiv (z, s))
          (u.re • single 0 (1 : ℝ) + u.im • single 1 (1 : ℝ)) : ℂ) := by
      intro u
      have hc : fderiv ℝ (fun w : ℂ ↦ (v0 (planeEquiv (w, s)) : ℂ)) z =
          Complex.ofRealCLM ∘L fderiv ℝ v0 (planeEquiv (z, s)) ∘L
            fderiv ℝ (fun w ↦ planeEquiv (w, s)) z :=
        (Complex.ofRealCLM.hasFDerivAt.comp z
          ((hv0.differentiable one_ne_zero _).hasFDerivAt.comp z
            (hpl1.differentiable one_ne_zero z).hasFDerivAt)).fderiv
      rw [hc]
      simp [hpl_fd u]
    have hd1 : ∀ u : ℂ, fderiv ℝ (fun w ↦ (v1 (planeEquiv (w, s)) : ℂ)) z u =
        (fderiv ℝ v1 (planeEquiv (z, s))
          (u.re • single 0 (1 : ℝ) + u.im • single 1 (1 : ℝ)) : ℂ) := by
      intro u
      have hc : fderiv ℝ (fun w : ℂ ↦ (v1 (planeEquiv (w, s)) : ℂ)) z =
          Complex.ofRealCLM ∘L fderiv ℝ v1 (planeEquiv (z, s)) ∘L
            fderiv ℝ (fun w ↦ planeEquiv (w, s)) z :=
        (Complex.ofRealCLM.hasFDerivAt.comp z
          ((hv1.differentiable one_ne_zero _).hasFDerivAt.comp z
            (hpl1.differentiable one_ne_zero z).hasFDerivAt)).fderiv
      rw [hc]
      simp [hpl_fd u]
    have hfW : ∀ u : ℂ, fderiv ℝ W z u =
        (fderiv ℝ v0 (planeEquiv (z, s))
          (u.re • single 0 (1 : ℝ) + u.im • single 1 (1 : ℝ)) : ℂ) -
          Complex.I * (fderiv ℝ v1 (planeEquiv (z, s))
            (u.re • single 0 (1 : ℝ) + u.im • single 1 (1 : ℝ)) : ℂ) := by
      intro u
      have h1 :=
        ((Complex.ofRealCLM.contDiff.comp (hv0.comp hpl1)).differentiable
          one_ne_zero z).hasFDerivAt
      have h2 :=
        ((Complex.ofRealCLM.contDiff.comp (hv1.comp hpl1)).differentiable
          one_ne_zero z).hasFDerivAt.const_mul Complex.I
      have hsub : fderiv ℝ W z =
          fderiv ℝ (fun w ↦ (v0 (planeEquiv (w, s)) : ℂ)) z -
            Complex.I • fderiv ℝ (fun w ↦ (v1 (planeEquiv (w, s)) : ℂ)) z :=
        (h1.sub h2).fderiv
      rw [hsub]
      simp only [sub_apply, smul_apply, smul_eq_mul]
      rw [← hd0 u, ← hd1 u]
    have heq_dbar : conjWirtingerDeriv W z 1 =
        (2 : ℂ)⁻¹ * (-Complex.I *
          ((fderiv ℝ v1 (planeEquiv (z, s)) (single 0 1) -
            fderiv ℝ v0 (planeEquiv (z, s)) (single 1 1) : ℝ) : ℂ)) := by
      rw [conjWirtingerDeriv_apply]
      simp only [smul_eq_mul, mul_one, hfW 1, hfW Complex.I,
        Complex.one_re, Complex.one_im, one_smul, zero_smul, add_zero,
        Complex.I_re, Complex.I_im, zero_add]
      have hdiv_z := hdiv z hz
      have hdiv_c : ((fderiv ℝ v0 (planeEquiv (z, s)) (single 0 1) : ℂ)) +
          ((fderiv ℝ v1 (planeEquiv (z, s)) (single 1 1) : ℂ)) = 0 := by
        exact_mod_cast hdiv_z
      push_cast
      linear_combination (2 : ℂ)⁻¹ * hdiv_c - (2 : ℂ)⁻¹ * Complex.I_sq *
        ((fderiv ℝ v1 (planeEquiv (z, s)) (single 1 1) : ℂ))
    rw [heq_dbar, norm_mul, norm_inv, Complex.norm_ofNat, norm_mul, norm_neg,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hv := hvort z hz
    linarith
  have hmain := norm_le_cauchyPompeiu_cutoff χ hW_cd hdbar_W hMχ
  calc ‖W c₀‖
      ≤ 2 * χ.rOut * (Λ / 2) + Mχ / (Real.pi * χ.rIn) * ∫ z in closedBall c₀ χ.rOut, ‖W z‖ :=
        hmain
    _ = χ.rOut * Λ + Mχ / (Real.pi * χ.rIn) * ∫ z in closedBall c₀ χ.rOut, ‖W z‖ := by ring

/-! ### 3. 1D vertical FTC bound on planar disk `L²` integrals -/

/-- Scalar 1D vertical Fundamental Theorem of Calculus estimate controlling the planar disk
$L^2(\overline{B}(c_0, r))$ integral of `f^2` at height `x₀ 2` by the 3D $L^2(B)$ norms of `f`
and `∂₂ f` on any bounded measurable domain `B ⊆ ℝ³` containing the closed cylinder of radius `r`
and half-height `h > 0` around `x₀`. -/
lemma integral_closedBall_plane_sq_le_single {f : Vec3 → ℝ} (hf : ContDiff ℝ 1 f)
    {B : Set Vec3} (hB_meas : MeasurableSet B) (hB_bdd : Bornology.IsBounded B)
    {x₀ : Vec3} {r h : ℝ} (hh : 0 < h)
    (hB_sub : ∀ z ∈ closedBall ((x₀ 0 : ℂ) + Complex.I * (x₀ 1 : ℂ)) r,
      ∀ s ∈ Icc (x₀ 2 - h) (x₀ 2 + h), planeEquiv (z, s) ∈ B)
    {E G : ℝ}
    (hL2 : ∫ y in B, f y ^ 2 ≤ E)
    (hd2 : ∫ y in B, (fderiv ℝ f y (single 2 1)) ^ 2 ≤ G) :
    let c₀ : ℂ := (x₀ 0 : ℂ) + Complex.I * (x₀ 1 : ℂ)
    ∫ z in closedBall c₀ r, (f (planeEquiv (z, x₀ 2))) ^ 2 ≤
      E / (2 * h) + 2 * Real.sqrt E * Real.sqrt G := by
  intro c₀
  let D : Set ℂ := closedBall c₀ r
  let J : Set ℝ := Ioo (x₀ 2 - h) (x₀ 2 + h)
  let Fsq : ℂ × ℝ → ℝ := fun p ↦ f (planeEquiv p) ^ 2
  let dFsq : ℂ × ℝ → ℝ := fun p ↦ 2 * f (planeEquiv p) * fderiv ℝ f (planeEquiv p) (single 2 1)
  have hpl_cd : ContDiff ℝ ∞ (planeEquiv : ℂ × ℝ → Vec3) := by
    let L : ℂ × ℝ →L[ℝ] Vec3 :=
      ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).smulRight (single 0 (1 : ℝ))) +
        ((Complex.imCLM.comp
          (ContinuousLinearMap.fst ℝ ℂ ℝ)).smulRight (single 1 (1 : ℝ))) +
        ((ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight (single 2 (1 : ℝ)))
    have heq : (planeEquiv : ℂ × ℝ → Vec3) = L := by
      funext p; ext i
      fin_cases i <;> simp [planeEquiv_apply, L]
    rw [heq]
    exact L.contDiff
  have hFsq_cd : ContDiff ℝ 1 Fsq := (hf.comp (hpl_cd.of_le (by simp))).pow 2
  have hdFsq_cont : Continuous dFsq := by
    have hfp : Continuous (fun p ↦ f (planeEquiv p)) := hf.continuous.comp hpl_cd.continuous
    have hdp : Continuous (fun p ↦ fderiv ℝ f (planeEquiv p) (single 2 1)) :=
      ((hf.continuous_fderiv one_ne_zero).comp hpl_cd.continuous).clm_apply continuous_const
    exact (continuous_const.mul hfp).mul hdp
  let g : ℝ → ℝ := fun s ↦ ∫ z in D, Fsq (z, s)
  let gp : ℝ → ℝ := fun s ↦ ∫ z in D, dFsq (z, s)
  have hD_comp : IsCompact D := isCompact_closedBall c₀ r
  have hderiv_pt : ∀ (s : ℝ) (z : ℂ),
      HasDerivAt (fun t ↦ Fsq (z, t)) (dFsq (z, s)) s := by
    intro s z
    have hpt : HasDerivAt (fun t : ℝ ↦ planeEquiv (z, t)) (single 2 (1 : ℝ)) s := by
      let f0 : ℝ → Vec3 := fun t ↦ planeEquiv (z, 0) + t • single 2 (1 : ℝ)
      have heq : (fun t : ℝ ↦ planeEquiv (z, t)) = f0 := by
        funext t; ext i; fin_cases i <;> simp [f0, planeEquiv_apply]
      rw [heq]
      have hd : HasDerivAt f0 ((1 : ℝ) • single 2 (1 : ℝ)) s :=
        ((hasDerivAt_id s).smul_const (single 2 (1 : ℝ))).const_add (planeEquiv (z, 0))
      simpa only [one_smul] using hd
    have h0 := (((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hpt).pow 2)
    convert h0 using 1
    · rfl
    · simp only [dFsq, Function.comp_apply, Nat.cast_ofNat]; ring
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (gp s) s := by
    intro s
    have hK_comp : IsCompact (D ×ˢ Icc (s - 1) (s + 1)) := hD_comp.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hdFsq_cont.continuousOn
    have hF_meas : ∀ᶠ t in 𝓝 s,
        AEStronglyMeasurable (fun z ↦ Fsq (z, t)) (volume.restrict D) :=
      Eventually.of_forall fun t ↦
        (hFsq_cd.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    have hF_int : Integrable (fun z ↦ Fsq (z, s)) (volume.restrict D) :=
      (hFsq_cd.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact hD_comp
    have hFp_meas : AEStronglyMeasurable (fun z ↦ dFsq (z, s)) (volume.restrict D) :=
      (hdFsq_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    have h_bound : ∀ᵐ z ∂volume.restrict D, ∀ t ∈ ball s 1, ‖dFsq (z, t)‖ ≤ M := by
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz t ht
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht
      exact hM (z, t) ⟨hz, by linarith, by linarith⟩
    have hM_int : Integrable (fun _ : ℂ ↦ M) (volume.restrict D) :=
      integrableOn_const (hs := hD_comp.measure_lt_top.ne)
    have hd_ae : ∀ᵐ z ∂volume.restrict D, ∀ t ∈ ball s 1,
        HasDerivAt (fun τ ↦ Fsq (z, τ)) (dFsq (z, t)) t :=
      ae_of_all _ fun z t _ ↦ hderiv_pt t z
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s zero_lt_one)
      hF_meas hF_int hFp_meas h_bound hM_int hd_ae).2
  let a : ℝ := x₀ 2 - h
  let b : ℝ := x₀ 2 + h
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hDJ_comp : IsCompact (D ×ˢ Icc a b) := hD_comp.prod isCompact_Icc
  have heq_m_Icc : (volume : Measure (ℂ × ℝ)).restrict (D ×ˢ Icc a b) =
      (volume.restrict D).prod (volume.restrict (Icc a b)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hprod_dF :
      Integrable dFsq ((volume.restrict D).prod (volume.restrict (Icc a b))) := by
    have hm : IntegrableOn dFsq (D ×ˢ Icc a b) volume :=
      hdFsq_cont.continuousOn.integrableOn_compact hDJ_comp
    rwa [IntegrableOn, heq_m_Icc] at hm
  have hgp_int : IntegrableOn gp (Icc a b) volume := hprod_dF.integral_prod_right
  have hgp_ii : IntervalIntegrable gp volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hgp_int
  let I_der : ℝ := ∫ p in D ×ˢ Icc a b, |dFsq p|
  have hI_der_eq : ∫ t in Icc a b, ∫ z in D, |dFsq (z, t)| = I_der := by
    have hint_abs :
        Integrable (fun p ↦ |dFsq p|) ((volume.restrict D).prod (volume.restrict (Icc a b))) :=
      hprod_dF.abs
    dsimp only [I_der]
    rw [heq_m_Icc, integral_prod_symm _ hint_abs]
  have hx₀_Icc : x₀ 2 ∈ Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hpt_J : ∀ s ∈ J, g (x₀ 2) ≤ g s + I_der := by
    intro s hs
    have hs_Icc : s ∈ Icc a b := Ioo_subset_Icc_self hs
    have hu_sub : uIcc s (x₀ 2) ⊆ Icc a b := uIcc_subset_Icc hs_Icc hx₀_Icc
    have hii := hgp_ii.mono_set (uIcc_of_le hab ▸ hu_sub)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hg_deriv t) hii
    have habs_gp : |∫ t in s..x₀ 2, gp t| ≤ I_der := by
      have hgp_abs : IntegrableOn (fun t ↦ |gp t|) (Icc a b) volume := hgp_int.abs
      have h1 : |∫ t in s..x₀ 2, gp t| ≤ ∫ t in uIcc s (x₀ 2), |gp t| := by
        rcases le_or_gt s (x₀ 2) with hle | hlt
        · rw [uIcc_of_le hle, intervalIntegral.integral_of_le hle]
          exact abs_integral_le_integral_abs.trans
            (setIntegral_mono_set (hgp_abs.mono_set (uIcc_of_le hle ▸ hu_sub))
              (Eventually.of_forall fun _ ↦ abs_nonneg _) Ioc_subset_Icc_self.eventuallySubset)
        · rw [intervalIntegral.integral_symm, uIcc_of_ge hlt.le,
            abs_neg, intervalIntegral.integral_of_le hlt.le]
          exact abs_integral_le_integral_abs.trans
            (setIntegral_mono_set (hgp_abs.mono_set (uIcc_of_ge hlt.le ▸ hu_sub))
              (Eventually.of_forall fun _ ↦ abs_nonneg _) Ioc_subset_Icc_self.eventuallySubset)
      have hint_abs_int : IntegrableOn (fun t ↦ ∫ z in D, |dFsq (z, t)|) (Icc a b) volume :=
        hprod_dF.abs.integral_prod_right
      have h2 : ∫ t in uIcc s (x₀ 2), |gp t| ≤
          ∫ t in uIcc s (x₀ 2), ∫ z in D, |dFsq (z, t)| :=
        setIntegral_mono_on (hgp_abs.mono_set hu_sub)
          (hint_abs_int.mono_set hu_sub) measurableSet_Icc
          fun t _ ↦ abs_integral_le_integral_abs
      have h3 : ∫ t in uIcc s (x₀ 2), ∫ z in D, |dFsq (z, t)| ≤
          ∫ t in Icc a b, ∫ z in D, |dFsq (z, t)| :=
        setIntegral_mono_set hint_abs_int
          (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_closedBall
            fun _ _ ↦ abs_nonneg _) hu_sub.eventuallySubset
      exact (h1.trans h2).trans (h3.trans_eq hI_der_eq)
    have hsub := abs_le.mp habs_gp
    linarith [hftc, hsub.1, hsub.2]
  have hJ_vol : volume.real J = 2 * h := by
    have hlen : x₀ 2 + h - (x₀ 2 - h) = 2 * h := by ring
    dsimp only [J]
    rw [Real.volume_real_Ioo, hlen, max_eq_left (by linarith)]
  have hJ_lt_top : volume J < ⊤ := measure_Ioo_lt_top
  have hg_meas : IntegrableOn g J volume := by
    have hprod_F :
        Integrable Fsq ((volume.restrict D).prod (volume.restrict (Icc a b))) := by
      have hm : IntegrableOn Fsq (D ×ˢ Icc a b) volume :=
        hFsq_cd.continuous.continuousOn.integrableOn_compact hDJ_comp
      rwa [IntegrableOn, heq_m_Icc] at hm
    have hg_icc : IntegrableOn g (Icc a b) volume := hprod_F.integral_prod_right
    exact hg_icc.mono_set Ioo_subset_Icc_self
  have hJ_int : (2 * h) * g (x₀ 2) ≤ (∫ s in J, g s) + (2 * h) * I_der := by
    have hconst : ∫ _ in J, g (x₀ 2) = (2 * h) * g (x₀ 2) := by
      rw [setIntegral_const, smul_eq_mul, hJ_vol]
    have hrhs : ∫ s in J, (g s + I_der) = (∫ s in J, g s) + (2 * h) * I_der := by
      rw [integral_add hg_meas (integrableOn_const (hs := hJ_lt_top.ne)),
        setIntegral_const, smul_eq_mul, hJ_vol]
    rw [← hconst, ← hrhs]
    exact setIntegral_mono_on (integrableOn_const (hs := hJ_lt_top.ne))
      (hg_meas.add (integrableOn_const (hs := hJ_lt_top.ne))) measurableSet_Ioo hpt_J
  have hDJ_sub : D ×ˢ Icc a b ⊆ planeEquiv ⁻¹' B := by
    rintro ⟨z, s⟩ ⟨hz, hs⟩
    exact hB_sub z hz s hs
  have hDJ_sub_J : D ×ˢ J ⊆ planeEquiv ⁻¹' B :=
    (Set.prod_mono Subset.rfl Ioo_subset_Icc_self).trans hDJ_sub
  have hB_comp : IsCompact (closure B) := hB_bdd.isCompact_closure
  have hf_sq_int : IntegrableOn (fun y ↦ f y ^ 2) B volume :=
    ((hf.continuous.pow 2).continuousOn.integrableOn_compact hB_comp).mono_set subset_closure
  have hd_c : Continuous (fun y ↦ fderiv ℝ f y (single 2 1)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd_sq_int : IntegrableOn (fun y ↦ (fderiv ℝ f y (single 2 1)) ^ 2) B volume :=
    ((hd_c.pow 2).continuousOn.integrableOn_compact hB_comp).mono_set subset_closure
  have hint_gJ : ∫ s in J, g s ≤ E := by
    have heq_J : ∫ s in J, g s = ∫ p in D ×ˢ J, Fsq p := by
      have heq_m : (volume : Measure (ℂ × ℝ)).restrict (D ×ˢ J) =
          (volume.restrict D).prod (volume.restrict J) := by
        rw [Measure.volume_eq_prod, Measure.prod_restrict]
      have hint_F_J :
          Integrable Fsq ((volume.restrict D).prod (volume.restrict J)) := by
        have hm : IntegrableOn Fsq (D ×ˢ Icc a b) volume :=
          hFsq_cd.continuous.continuousOn.integrableOn_compact hDJ_comp
        rw [IntegrableOn, heq_m_Icc] at hm
        exact hm.mono_measure
          (Measure.prod_mono le_rfl (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
      rw [heq_m, integral_prod_symm _ hint_F_J]
    have hpre_int : IntegrableOn (fun p ↦ f (planeEquiv p) ^ 2) (planeEquiv ⁻¹' B) volume := by
      change IntegrableOn ((fun y ↦ f y ^ 2) ∘ planeEquiv) (planeEquiv ⁻¹' B) volume
      exact (measurePreserving_planeEquiv.integrableOn_comp_preimage
        planeEquiv.measurableEmbedding).mpr hf_sq_int
    have hpre_eq : ∫ p in planeEquiv ⁻¹' B, f (planeEquiv p) ^ 2 = ∫ y in B, f y ^ 2 :=
      measurePreserving_planeEquiv.setIntegral_preimage_emb planeEquiv.measurableEmbedding
        (fun y ↦ f y ^ 2) B
    have hmono := setIntegral_mono_set hpre_int
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hDJ_sub_J.eventuallySubset
    rw [heq_J]
    exact (hmono.trans_eq hpre_eq).trans hL2
  have hE : 0 ≤ E := (setIntegral_nonneg hB_meas fun _ _ ↦ sq_nonneg _).trans hL2
  let dMaj : Vec3 → ℝ := fun y ↦ 2 * (|f y| * |fderiv ℝ f y (single 2 1)|)
  have hdMaj_int : IntegrableOn dMaj B volume := by
    have hc : Continuous dMaj := continuous_const.mul (hf.continuous.abs.mul hd_c.abs)
    exact (hc.continuousOn.integrableOn_compact hB_comp).mono_set subset_closure
  have hCS : ∫ y in B, |f y| * |fderiv ℝ f y (single 2 1)| ≤ Real.sqrt E * Real.sqrt G := by
    have hm1 : MemLp (fun y ↦ |f y|) (ENNReal.ofReal 2) (volume.restrict B) := by
      simpa only [Real.norm_eq_abs, ENNReal.ofReal_ofNat] using
        ((memLp_two_iff_integrable_sq hf.continuous.aestronglyMeasurable).mpr hf_sq_int).norm
    have hm2 : MemLp (fun y ↦ |fderiv ℝ f y (single 2 1)|)
        (ENNReal.ofReal 2) (volume.restrict B) := by
      simpa only [Real.norm_eq_abs, ENNReal.ofReal_ofNat] using
        ((memLp_two_iff_integrable_sq hd_c.aestronglyMeasurable).mpr hd_sq_int).norm
    have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg
      (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩ :
        Real.HolderConjugate (2 : ℝ) (2 : ℝ))
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hm1 hm2
    simp only [Real.rpow_two, sq_abs, one_div, Real.sqrt_eq_rpow] at hhold ⊢
    exact hhold.trans (mul_le_mul
      (Real.rpow_le_rpow
        (setIntegral_nonneg hB_meas fun _ _ ↦ sq_nonneg _) hL2 (by norm_num))
      (Real.rpow_le_rpow
        (setIntegral_nonneg hB_meas fun _ _ ↦ sq_nonneg _) hd2 (by norm_num))
      (Real.rpow_nonneg (setIntegral_nonneg hB_meas fun _ _ ↦ sq_nonneg _) _)
      (Real.rpow_nonneg hE _))
  have hI_der_le : I_der ≤ 2 * Real.sqrt E * Real.sqrt G := by
    have hpre_int : IntegrableOn (fun p ↦ dMaj (planeEquiv p)) (planeEquiv ⁻¹' B) volume :=
      (measurePreserving_planeEquiv.integrableOn_comp_preimage planeEquiv.measurableEmbedding).mpr
        hdMaj_int
    have hpt_le : ∀ p ∈ D ×ˢ Icc a b, |dFsq p| ≤ dMaj (planeEquiv p) := fun p _ ↦ by
      dsimp only [dFsq, dMaj]
      simp only [abs_mul, abs_two]; ring_nf; rfl
    have h1 : I_der ≤ ∫ p in D ×ˢ Icc a b, dMaj (planeEquiv p) :=
      setIntegral_mono_on (hdFsq_cont.abs.continuousOn.integrableOn_compact hDJ_comp)
        (hpre_int.mono_set hDJ_sub) (measurableSet_closedBall.prod measurableSet_Icc) hpt_le
    have h2 : ∫ p in D ×ˢ Icc a b, dMaj (planeEquiv p) ≤
        ∫ p in planeEquiv ⁻¹' B, dMaj (planeEquiv p) :=
      setIntegral_mono_set hpre_int
        (Eventually.of_forall fun _ ↦ by positivity) hDJ_sub.eventuallySubset
    have h3 : ∫ p in planeEquiv ⁻¹' B, dMaj (planeEquiv p) = ∫ y in B, dMaj y :=
      measurePreserving_planeEquiv.setIntegral_preimage_emb planeEquiv.measurableEmbedding _ _
    have h4 : ∫ y in B, dMaj y = 2 * ∫ y in B, |f y| * |fderiv ℝ f y (single 2 1)| := by
      dsimp only [dMaj]; rw [integral_const_mul]
    calc I_der ≤ ∫ y in B, dMaj y := (h1.trans h2).trans h3.le
      _ = 2 * ∫ y in B, |f y| * |fderiv ℝ f y (single 2 1)| := h4
      _ ≤ 2 * (Real.sqrt E * Real.sqrt G) := mul_le_mul_of_nonneg_left hCS zero_le_two
      _ = 2 * Real.sqrt E * Real.sqrt G := by ring
  have hcomb : (2 * h) * g (x₀ 2) ≤ E + (2 * h) * (2 * Real.sqrt E * Real.sqrt G) := by
    have hI := mul_le_mul_of_nonneg_left hI_der_le (by linarith : 0 ≤ 2 * h)
    linarith [hJ_int, hint_gJ]
  have hdiv : g (x₀ 2) ≤ (E + (2 * h) * (2 * Real.sqrt E * Real.sqrt G)) / (2 * h) :=
    (le_div_iff₀ (by linarith)).mpr (by linarith [hcomb])
  have hrhs : (E + (2 * h) * (2 * Real.sqrt E * Real.sqrt G)) / (2 * h) =
      E / (2 * h) + 2 * Real.sqrt E * Real.sqrt G := by
    field_simp [hh.ne']
  dsimp only [g, Fsq] at hdiv
  exact hdiv.trans_eq hrhs

/-- Two-component 1D vertical Fundamental Theorem of Calculus estimate controlling the planar
disk $L^2(\overline{B}(c_0, r))$ integral of `v0^2 + v1^2` at height `x₀ 2` by the 3D $L^2(B)$
norms of `v0, v1` and `∂₂ v0, ∂₂ v1` on any bounded measurable domain `B ⊆ ℝ³` containing the
closed cylinder of horizontal radius `r` and vertical half-height `h > 0` around `x₀`. -/
lemma integral_closedBall_plane_sq_le {v0 v1 : Vec3 → ℝ}
    (hv0 : ContDiff ℝ 1 v0) (hv1 : ContDiff ℝ 1 v1)
    {B : Set Vec3} (hB_meas : MeasurableSet B) (hB_bdd : Bornology.IsBounded B)
    {x₀ : Vec3} {r h : ℝ} (hh : 0 < h)
    (hB_sub : ∀ z ∈ closedBall ((x₀ 0 : ℂ) + Complex.I * (x₀ 1 : ℂ)) r,
      ∀ s ∈ Icc (x₀ 2 - h) (x₀ 2 + h), planeEquiv (z, s) ∈ B)
    {E₀ gH : ℝ}
    (hL2_0 : ∫ y in B, v0 y ^ 2 ≤ E₀)
    (hL2_1 : ∫ y in B, v1 y ^ 2 ≤ E₀)
    (hd2_0 : ∫ y in B, (fderiv ℝ v0 y (single 2 1)) ^ 2 ≤ gH)
    (hd2_1 : ∫ y in B, (fderiv ℝ v1 y (single 2 1)) ^ 2 ≤ gH) :
    let c₀ : ℂ := (x₀ 0 : ℂ) + Complex.I * (x₀ 1 : ℂ)
    ∫ z in closedBall c₀ r,
        (v0 (planeEquiv (z, x₀ 2)) ^ 2 + v1 (planeEquiv (z, x₀ 2)) ^ 2) ≤
      E₀ / h + 4 * Real.sqrt E₀ * Real.sqrt gH := by
  intro c₀
  have h0 := integral_closedBall_plane_sq_le_single hv0 hB_meas hB_bdd hh hB_sub hL2_0 hd2_0
  have h1 := integral_closedBall_plane_sq_le_single hv1 hB_meas hB_bdd hh hB_sub hL2_1 hd2_1
  have hD_comp : IsCompact (closedBall c₀ r) := isCompact_closedBall c₀ r
  have hpl_cont : Continuous (fun z : ℂ ↦ planeEquiv (z, x₀ 2)) :=
    planeFun_continuous.comp (continuous_id.prodMk continuous_const)
  have hint0 : IntegrableOn (fun z ↦ v0 (planeEquiv (z, x₀ 2)) ^ 2) (closedBall c₀ r) volume :=
    ((hv0.continuous.comp hpl_cont).pow 2).continuousOn.integrableOn_compact hD_comp
  have hint1 : IntegrableOn (fun z ↦ v1 (planeEquiv (z, x₀ 2)) ^ 2) (closedBall c₀ r) volume :=
    ((hv1.continuous.comp hpl_cont).pow 2).continuousOn.integrableOn_compact hD_comp
  rw [integral_add hint0 hint1]
  have heq : E₀ / (2 * h) + 2 * Real.sqrt E₀ * Real.sqrt gH +
      (E₀ / (2 * h) + 2 * Real.sqrt E₀ * Real.sqrt gH) =
      E₀ / h + 4 * Real.sqrt E₀ * Real.sqrt gH := by
    field_simp [hh.ne']; ring
  linarith [h0, h1]

end PaperLib.Analysis.IncompressibleNavierStokesRegularity

end
