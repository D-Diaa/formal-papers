/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
public import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.Dirac
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Clifford Stokes, Higher-Order Borel--Pompeiu, and Teodorescu Left-Inverse Formulas

Integral representation theorems of Euclidean Clifford analysis in dimension $n \ge 1$ over
$\mathbb{R}_{0,n} = \mathrm{Cl}(\mathbb{R}^n, -|\cdot|^2)$: Clifford Stokes theorems, first-order
Cauchy--Pompeiu and higher-order interior/exterior Borel--Pompeiu formulas (direct and
alternating-kernel forms), higher-order Cauchy integral formulas for left $k$-monogenic functions,
and the $k$-th order Euclidean Teodorescu transform with its two-sided inverse identities for $D^k$.

## Main declarations

* `PaperLib.CliffordAlgebra.clifford_stokes`,
  `PaperLib.CliffordAlgebra.clifford_stokes_sdiff_ball`: Clifford Stokes theorems on Gauss--Green
  and excised-ball domains.
* `PaperLib.CliffordAlgebra.integrableOn_polyCauchyKernel_sub_mul`: integrability of poly-Cauchy
  kernel products on bounded measurable sets.
* `PaperLib.CliffordAlgebra.cauchyPompeiu_one`,
  `PaperLib.CliffordAlgebra.borelPompeiu_interior`,
  `PaperLib.CliffordAlgebra.altPolyCauchyKernel`,
  `PaperLib.CliffordAlgebra.borelPompeiu_interior_alt`,
  `PaperLib.CliffordAlgebra.borelPompeiu_exterior`,
  `PaperLib.CliffordAlgebra.borelPompeiu_exterior_alt`: Cauchy--Pompeiu and higher-order
  interior/exterior Borel--Pompeiu formulas.
* `PaperLib.CliffordAlgebra.cauchyIntegral_interior`,
  `PaperLib.CliffordAlgebra.cauchyIntegral_exterior`,
  `PaperLib.CliffordAlgebra.cauchyIntegral_interior_alt`,
  `PaperLib.CliffordAlgebra.cauchyIntegral_exterior_alt`: higher-order Cauchy integral formulas
  for left $k$-monogenic functions.
* `PaperLib.CliffordAlgebra.euclidTeodorescu`,
  `PaperLib.CliffordAlgebra.differentiableAt_euclidTeodorescu`,
  `PaperLib.CliffordAlgebra.contDiff_euclidTeodorescu`,
  `PaperLib.CliffordAlgebra.tsupport_iterated_leftDirac_subset`,
  `PaperLib.CliffordAlgebra.iterated_leftDirac_congr_of_eventuallyEq`,
  `PaperLib.CliffordAlgebra.euclidTeodorescu_iterated_leftDirac_eq`,
  `PaperLib.CliffordAlgebra.leftDirac_euclidTeodorescu_one`,
  `PaperLib.CliffordAlgebra.leftDirac_euclidTeodorescu_succ`,
  `PaperLib.CliffordAlgebra.iterated_leftDirac_euclidTeodorescu_eq`: $k$-th order Euclidean
  Teodorescu transform, smoothness, and two-sided inverse identities for $D^k$.
-/

public section

noncomputable section

open Filter _root_.MeasureTheory Metric Set TauCeti
open PaperLib.MeasureTheory _root_.CliffordAlgebra
open scoped ContDiff ENNReal Topology

namespace PaperLib.CliffordAlgebra

local notation "Eucl" => fun (m : ℕ) ↦ EuclideanSpace ℝ (Fin m)
local notation "Cl" => fun (m : ℕ) ↦ CliffordAlgebra (realCliffordForm 0 m)

/-! ### Clifford Stokes Theorems -/

section CliffordStokes

private lemma hasFDerivAt_mul_cl {n : ℕ} {f g : Eucl n → Cl n} {f' g' : Eucl n →L[ℝ] Cl n}
    {y : Eucl n} (hf : HasFDerivAt f f' y) (hg : HasFDerivAt g g' y) :
    HasFDerivAt (fun z ↦ f z * g z)
      (((ContinuousLinearMap.mul ℝ (Cl n)).comp f').flip (g y) +
        (ContinuousLinearMap.mul ℝ (Cl n) (f y)).comp g') y :=
  (((ContinuousLinearMap.mul ℝ (Cl n)).hasFDerivAt.comp y hf).clm_apply hg).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [add_comm])

private lemma sum_fderiv_single_mul_euclidVec_mul {n : ℕ} {f g : Eucl n → Cl n} {y : Eucl n}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    (∑ j : Fin n, fderiv ℝ (fun z ↦ f z * euclidVec n (EuclideanSpace.single j 1) * g z) y
        (EuclideanSpace.single j 1)) =
      rightDirac n f y * g y + f y * leftDirac n g y := by
  simp_rw [show ∀ j : Fin n,
      fderiv ℝ (fun z ↦ f z * euclidVec n (EuclideanSpace.single j 1) * g z) y
          (EuclideanSpace.single j 1) =
        fderiv ℝ f y (EuclideanSpace.single j 1) * euclidVec n (EuclideanSpace.single j 1) * g y +
          f y * (euclidVec n (EuclideanSpace.single j 1) *
            fderiv ℝ g y (EuclideanSpace.single j 1)) from fun j ↦ by
    let ej : Cl n := euclidVec n (EuclideanSpace.single j 1)
    let Rmul : Cl n →L[ℝ] Cl n := (ContinuousLinearMap.mul ℝ (Cl n)).flip ej
    have h1 : HasFDerivAt (fun z ↦ f z * ej) (Rmul.comp (fderiv ℝ f y)) y :=
      Rmul.hasFDerivAt.comp y hf.hasFDerivAt
    rw [(hasFDerivAt_mul_cl h1 hg.hasFDerivAt).fderiv]; simp [Rmul, ej, mul_assoc]]
  rw [Finset.sum_add_distrib, rightDirac_def, leftDirac_def, Finset.sum_mul, Finset.mul_sum]

private lemma sum_smul_mul_euclidVec_single_mul {n : ℕ} (v : Eucl n) (a b : Cl n) :
    (∑ j : Fin n, v j • (a * euclidVec n (EuclideanSpace.single j 1) * b)) =
      a * euclidVec n v * b := by
  rw [euclidVec_eq_sum n v, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul_comm, smul_mul_assoc]

/-- Clifford Stokes theorem on a bounded measurable $C^1$ Gauss--Green boundary domain
$\Omega \subset \mathbb{R}^n$: for $f, g \in C^1(W, \mathbb{R}_{0,n})$ on an open neighborhood
$W \supseteq \overline{\Omega}$, $\int_{\partial\Omega} f\,\nu\,g\,d\sigma =
\int_\Omega ((f D)\,g + f\,(D g))$. -/
theorem clifford_stokes {n : ℕ} {Ω W : Set (Eucl n)} (hΩm : MeasurableSet Ω)
    (hΩb : Bornology.IsBounded Ω) (hW : IsOpen W) (hΩW : closure Ω ⊆ W) {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D) {f g : Eucl n → Cl n}
    (hf : ContDiffOn ℝ 1 f W) (hg : ContDiffOn ℝ 1 g W) :
    IntegrableOn (fun y ↦ rightDirac n f y * g y + f y * leftDirac n g y) Ω volume ∧
    IntegrableOn (fun y ↦ f y * euclidVec n (D.outwardNormal y) * g y)
      (frontier Ω) D.boundaryMeasure ∧
    (∫ y in frontier Ω, f y * euclidVec n (D.outwardNormal y) * g y ∂D.boundaryMeasure) =
      ∫ y in Ω, (rightDirac n f y * g y + f y * leftDirac n g y) := by
  let G : Fin n → Eucl n → Cl n := fun j y ↦ f y * euclidVec n (EuclideanSpace.single j 1) * g y
  obtain ⟨hi_div, hi_bd, heq⟩ := integral_sum_fderiv_single_eq_boundary_integral_of_contDiffOn
    hΩm hΩb hW hΩW hD (G := G) fun _ ↦ (hf.mul contDiffOn_const).mul hg
  have hdiv : EqOn (fun y ↦ ∑ j : Fin n, fderiv ℝ (G j) y (EuclideanSpace.single j 1))
      (fun y ↦ rightDirac n f y * g y + f y * leftDirac n g y) Ω := fun y hy ↦ by
    have hyW : y ∈ W := hΩW (subset_closure hy)
    exact sum_fderiv_single_mul_euclidVec_mul
      ((hf.contDiffAt (hW.mem_nhds hyW)).differentiableAt one_ne_zero)
      ((hg.contDiffAt (hW.mem_nhds hyW)).differentiableAt one_ne_zero)
  have hbd : (fun y ↦ ∑ j : Fin n, D.outwardNormal y j • G j y) =
      fun y ↦ f y * euclidVec n (D.outwardNormal y) * g y :=
    funext fun y ↦ sum_smul_mul_euclidVec_single_mul (D.outwardNormal y) (f y) (g y)
  rw [hbd] at hi_bd heq
  exact ⟨hi_div.congr_fun hdiv hΩm, hi_bd,
    by rw [← setIntegral_congr_fun hΩm hdiv, heq]⟩

/-- Excised-ball Clifford Stokes theorem on $\Omega \setminus B(x, \varepsilon)$ for $f, g$
that are $C^1$ on $W \setminus \{x\}$ for an open neighborhood $W \supseteq \overline{\Omega}$ of a
bounded open Gauss--Green domain $\Omega \supseteq \overline{B(x, \varepsilon)}$. -/
theorem clifford_stokes_sdiff_ball {n : ℕ} (hn : 1 ≤ n) {Ω W : Set (Eucl n)} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hW : IsOpen W) (hΩW : closure Ω ⊆ W)
    {D : GaussGreenBundle n} (hD : IsGaussGreenBoundaryDomain Ω D) {x : Eucl n} {ε : ℝ}
    (hε : 0 < ε) (hsub : closedBall x ε ⊆ Ω) {f g : Eucl n → Cl n}
    (hf : ∀ y ∈ W, y ≠ x → ContDiffAt ℝ 1 f y) (hg : ∀ y ∈ W, y ≠ x → ContDiffAt ℝ 1 g y) :
    IntegrableOn (fun y ↦ rightDirac n f y * g y + f y * leftDirac n g y)
      (Ω \ ball x ε) volume ∧
    IntegrableOn (fun y ↦ f y * euclidVec n (D.outwardNormal y) * g y)
      (frontier Ω) D.boundaryMeasure ∧
    IntegrableOn (fun y ↦ f y * euclidVec n (‖y - x‖⁻¹ • (y - x)) * g y)
      (sphere x ε) μHE[n - 1] ∧
    (∫ y in Ω \ ball x ε, (rightDirac n f y * g y + f y * leftDirac n g y)) =
      (∫ y in frontier Ω, f y * euclidVec n (D.outwardNormal y) * g y ∂D.boundaryMeasure) -
        (∫ y in sphere x ε, f y * euclidVec n (‖y - x‖⁻¹ • (y - x)) * g y ∂μHE[n - 1]) := by
  let G : Fin n → Eucl n → Cl n := fun j y ↦ f y * euclidVec n (EuclideanSpace.single j 1) * g y
  obtain ⟨hi_div, hi_bd, hi_sph, heq⟩ := integral_sum_fderiv_single_sdiff_ball hn hΩ hΩb hW hΩW hD
    hε hsub (G := G) (fun _ y hyW hy ↦ ((hf y hyW hy).mul contDiffAt_const).mul (hg y hyW hy))
  have hdiv : EqOn (fun y ↦ ∑ j : Fin n, fderiv ℝ (G j) y (EuclideanSpace.single j 1))
      (fun y ↦ rightDirac n f y * g y + f y * leftDirac n g y) (Ω \ ball x ε) := fun y hy ↦ by
    have hyW : y ∈ W := hΩW (subset_closure hy.1)
    exact sum_fderiv_single_mul_euclidVec_mul
      ((hf y hyW fun hxy ↦ hy.2 (hxy ▸ mem_ball_self hε)).differentiableAt one_ne_zero)
      ((hg y hyW fun hxy ↦ hy.2 (hxy ▸ mem_ball_self hε)).differentiableAt one_ne_zero)
  have hbd : (fun y ↦ ∑ j : Fin n, D.outwardNormal y j • G j y) =
      fun y ↦ f y * euclidVec n (D.outwardNormal y) * g y :=
    funext fun y ↦ sum_smul_mul_euclidVec_single_mul (D.outwardNormal y) (f y) (g y)
  have hsph : (fun y ↦ ∑ j : Fin n, (‖y - x‖⁻¹ * (y j - x j)) • G j y) =
      fun y ↦ f y * euclidVec n (‖y - x‖⁻¹ • (y - x)) * g y := funext fun y ↦ by
    simp_rw [show ∀ j : Fin n, ‖y - x‖⁻¹ * (y j - x j) = (‖y - x‖⁻¹ • (y - x)) j from
      fun j ↦ by simp [PiLp.smul_apply, smul_eq_mul]]
    exact sum_smul_mul_euclidVec_single_mul (‖y - x‖⁻¹ • (y - x)) (f y) (g y)
  have hm : MeasurableSet (Ω \ ball x ε) := hΩ.measurableSet.diff measurableSet_ball
  rw [hbd] at hi_bd heq; rw [hsph] at hi_sph heq
  exact ⟨hi_div.congr_fun hdiv hm, hi_bd, hi_sph, by rw [← setIntegral_congr_fun hm hdiv, heq]⟩

end CliffordStokes

/-! ### Kernel Regularity, Integrability, and Spherical Limits -/

section KernelIntegrability

/-- Smoothness reduction for the left Euclidean Dirac operator: if $f \in C^{m+1}$, then
$D f \in C^m$. -/
theorem contDiff_leftDirac {n m : ℕ} {f : Eucl n → Cl n} (hf : ContDiff ℝ (m + 1) f) :
    ContDiff ℝ m (leftDirac n f) := by
  have hfd : ContDiff ℝ m (fderiv ℝ f) := hf.fderiv_right (by norm_cast)
  rw [show leftDirac n f = fun x ↦ ∑ i : Fin n, euclidVec n (EuclideanSpace.single i 1) *
      fderiv ℝ f x (EuclideanSpace.single i 1) from funext (leftDirac_def n f)]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (hfd.clm_apply contDiff_const)

/-- Iterated smoothness reduction for $D^j$: if $f \in C^k$ and $j \le k$, then
$D^j f \in C^{k - j}$. -/
theorem contDiff_iterated_leftDirac {n k j : ℕ} (hjk : j ≤ k) {f : Eucl n → Cl n}
    (hf : ContDiff ℝ k f) : ContDiff ℝ ((k - j : ℕ) : WithTop ℕ∞) ((leftDirac n)^[j] f) := by
  induction j with
  | zero => simpa using hf
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_leftDirac (by
      rw [show (((k - (m + 1) : ℕ) : WithTop ℕ∞) + 1) = ((k - m : ℕ) : WithTop ℕ∞) by
        norm_cast; omega]; exact ih (by omega))

private lemma contDiffAt_polyCauchyKernel_sub {n k : ℕ} {x y : Eucl n} (hxy : y ≠ x) :
    ContDiffAt ℝ 1 (fun y' : Eucl n ↦ polyCauchyKernel n k (y' - x)) y :=
  ((contDiffAt_polyCauchyKernel n k (sub_ne_zero.mpr hxy)).of_le (by simp)).comp y
    (contDiffAt_id.sub contDiffAt_const)

private lemma aestronglyMeasurable_of_continuousOn_compl_singleton {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] (hn : 1 ≤ n) (x : Eucl n) {h : Eucl n → F}
    (hc : ContinuousOn h ({x}ᶜ)) : AEStronglyMeasurable h volume := by
  have : Nontrivial (Eucl n) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  rw [← Measure.restrict_eq_self_of_ae_mem (μ := (volume : Measure (Eucl n))) (s := {x}ᶜ)
    (by rw [ae_iff]; simp)]
  exact hc.aestronglyMeasurable isClosed_singleton.isOpen_compl.measurableSet

private lemma aestronglyMeasurable_polyCauchyKernel_sub {n k : ℕ} (hn : 1 ≤ n) (x : Eucl n) :
    AEStronglyMeasurable (fun y : Eucl n ↦ polyCauchyKernel n k (y - x)) volume :=
  aestronglyMeasurable_of_continuousOn_compl_singleton hn x fun _ hy ↦
    (contDiffAt_polyCauchyKernel_sub (k := k) hy).continuousAt.continuousWithinAt

/-- Integrability of $y \mapsto E_{k,n}(y - x)\,g(y)$ on any bounded measurable set
$\Omega \subset \mathbb{R}^n$ ($n \ge 1$, $k \ge 1$) for measurable bounded $g$. -/
theorem integrableOn_polyCauchyKernel_sub_mul {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {Ω : Set (Eucl n)} (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) (x : Eucl n)
    {g : Eucl n → Cl n} (hg_meas : AEStronglyMeasurable g (volume.restrict Ω))
    (hg_bdd : ∃ M : ℝ, ∀ y ∈ Ω, ‖g y‖ ≤ M) :
    IntegrableOn (fun y ↦ polyCauchyKernel n k (y - x) * g y) Ω volume := by
  have : Nontrivial (Eucl n) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨M, hM⟩ := hg_bdd; obtain ⟨C, _, hC⟩ := exists_norm_polyCauchyKernel_le n k
  obtain ⟨R, hΩR⟩ := hΩb.subset_ball x
  have hs : -(Module.finrank ℝ (Eucl n) : ℝ) < (k : ℝ) - (n : ℝ) := by
    rw [finrank_euclideanSpace_fin]; linarith [Nat.cast_pos (α := ℝ).mpr (show 0 < k by omega)]
  have hdom : IntegrableOn (fun y : Eucl n ↦ (C * max M 0) * ‖x - y‖ ^ ((k : ℝ) - (n : ℝ)))
      Ω volume :=
    IntegrableOn.mono_set ((integrableOn_norm_sub_rpow_ball hs x (R := R)).const_mul _) hΩR
  refine hdom.mono' ((aestronglyMeasurable_polyCauchyKernel_sub hn x).restrict.mul hg_meas) ?_
  filter_upwards [ae_restrict_of_ae (show ∀ᵐ y ∂volume, y ≠ x by rw [ae_iff]; simp),
    ae_restrict_mem hΩm] with y hy hyΩ
  calc ‖polyCauchyKernel n k (y - x) * g y‖
    _ ≤ ‖polyCauchyKernel n k (y - x)‖ * ‖g y‖ := norm_mul_le _ _
    _ ≤ (C * ‖y - x‖ ^ ((k : ℝ) - (n : ℝ))) * max M 0 := by
        gcongr; exacts [hC (y - x) (sub_ne_zero.mpr hy), (hM y hyΩ).trans (le_max_left _ _)]
    _ = (C * max M 0) * ‖x - y‖ ^ ((k : ℝ) - (n : ℝ)) := by rw [norm_sub_rev]; ring

private lemma integrableOn_polyCauchyKernel_sub_mul_of_continuous {n k : ℕ} (hn : 1 ≤ n)
    (hk : 1 ≤ k) {Ω : Set (Eucl n)} (hΩb : Bornology.IsBounded Ω) (x : Eucl n)
    {g : Eucl n → Cl n} (hg : Continuous g) :
    IntegrableOn (fun y ↦ polyCauchyKernel n k (y - x) * g y) Ω volume := by
  obtain ⟨M, hM⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  exact (integrableOn_polyCauchyKernel_sub_mul hn hk isClosed_closure.measurableSet hΩb.closure x
    hg.aestronglyMeasurable ⟨M, hM⟩).mono_set subset_closure

private lemma tendsto_setIntegral_sdiff_ball_nhdsGT {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (Eucl n)} (x : Eucl n) {h : Eucl n → Cl n} (hh : IntegrableOn h Ω volume) :
    Tendsto (fun ε : ℝ ↦ ∫ y in Ω \ ball x ε, h y) (𝓝[>] (0 : ℝ)) (𝓝 (∫ y in Ω, h y)) := by
  have : Nontrivial (Eucl n) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  simp_rw [show ∀ ε : ℝ, (∫ y in Ω \ ball x ε, h y) = ∫ y in Ω, (ball x ε)ᶜ.indicator h y from
    fun ε ↦ by rw [setIntegral_indicator measurableSet_ball.compl, sdiff_eq]]
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖h y‖)
    (Eventually.of_forall fun ε ↦ hh.aestronglyMeasurable.indicator measurableSet_ball.compl)
    (Eventually.of_forall fun ε ↦ ae_of_all _ fun y ↦ by
      by_cases hy : y ∈ (ball x ε)ᶜ <;> simp [hy]) hh.norm ?_
  filter_upwards [ae_restrict_of_ae (show ∀ᵐ y ∂volume, y ≠ x by rw [ae_iff]; simp)] with y hy
  exact tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsGT (dist_pos.mpr hy)) fun ε hε ↦
    (Set.indicator_of_mem (by rw [mem_compl_iff, mem_ball]; linarith [hε.2]) h).symm)

private lemma tendsto_sphere_integral_homog {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (c : Eucl n)
    {Φ g : Eucl n → Cl n} (hΦ_cont : ContinuousOn Φ (sphere 0 1)) (hg : Continuous g)
    (hΦ_hom : ∀ {ε : ℝ}, 0 < ε → ∀ u ∈ sphere (0 : Eucl n) 1,
      Φ (ε • u) = (ε ^ ((k : ℝ) - (n : ℝ))) • Φ u) :
    Tendsto (fun ε : ℝ ↦ ∫ y in sphere c ε, Φ (y - c) * g y ∂μHE[n - 1]) (𝓝[>] (0 : ℝ))
      (𝓝 (((0 : ℝ) ^ (k - 1)) • ∫ u in sphere (0 : Eucl n) 1, Φ u * g c ∂μHE[n - 1])) := by
  have : IsFiniteMeasure ((μHE[n - 1] : Measure (Eucl n)).restrict (sphere (0 : Eucl n) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ,
          euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
            (by rw [finrank_euclideanSpace_fin]; omega)]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨CK, hCK⟩ := (isCompact_sphere (0 : Eucl n) 1).exists_bound_of_continuousOn hΦ_cont
  obtain ⟨Cg, hCg⟩ := (isCompact_closedBall c 1).exists_bound_of_continuousOn hg.continuousOn
  have h01 : Tendsto (fun ε : ℝ ↦ ∫ u in sphere (0 : Eucl n) 1, Φ u * g (c + ε • u) ∂μHE[n - 1])
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ u in sphere (0 : Eucl n) 1, Φ u * g c ∂μHE[n - 1])) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max CK 0 * max Cg 0)
      (Eventually.of_forall fun ε ↦ (hΦ_cont.mul (hg.comp
        (continuous_const.add (continuous_const_smul ε))).continuousOn).aestronglyMeasurable
        isClosed_sphere.measurableSet) ?_ (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
      filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with u hu
      have hmem : c + ε • u ∈ closedBall c 1 := by
        rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hε.1.le,
          mem_sphere_zero_iff_norm.mp hu, mul_one]; exact hε.2.le
      exact (norm_mul_le _ _).trans (mul_le_mul ((hCK u hu).trans (le_max_left _ _))
        ((hCg _ hmem).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
    · refine ae_of_all _ fun u ↦ tendsto_const_nhds.mul (hg.continuousAt.tendsto.comp ?_)
      simpa only [zero_smul, add_zero, id_eq] using (tendsto_const_nhds (x := c)).add
        ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
          (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).smul (tendsto_const_nhds (x := u)))
  refine (((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
    (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).pow (k - 1)).smul h01).congr'
    (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ ?_)
  dsimp only [id_eq]; symm
  rw [setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (n - 1) c (mem_Ioi.mp hε),
    setIntegral_congr_fun isClosed_sphere.measurableSet
      (g := fun u ↦ (ε ^ ((k : ℝ) - (n : ℝ))) • (Φ u * g (c + ε • u))) fun u hu ↦ by
        dsimp only; rw [add_sub_cancel_left, hΦ_hom (mem_Ioi.mp hε) u hu, smul_mul_assoc],
    integral_smul, smul_smul, ← Real.rpow_natCast ε (n - 1), ← Real.rpow_natCast ε (k - 1),
    Nat.cast_sub hn, Nat.cast_sub hk, Nat.cast_one, ← Real.rpow_add (mem_Ioi.mp hε)]
  congr 2; ring

private lemma tendsto_sphere_integral_homog_one {n : ℕ} (hn : 1 ≤ n) (c : Eucl n)
    {Φ g : Eucl n → Cl n} (hg : Continuous g)
    (hΦ_hom : ∀ {ε : ℝ}, 0 < ε → ∀ u ∈ sphere (0 : Eucl n) 1,
      Φ (ε • u) = (ε ^ ((1 : ℝ) - (n : ℝ))) • Φ u)
    (hΦ_unit : ∀ u ∈ sphere (0 : Eucl n) 1, Φ u = -(roundSphereVolume (n - 1))⁻¹ • (1 : Cl n)) :
    Tendsto (fun ε : ℝ ↦ ∫ y in sphere c ε, Φ (y - c) * g y ∂μHE[n - 1])
      (𝓝[>] (0 : ℝ)) (𝓝 (-g c)) := by
  have hlim := tendsto_sphere_integral_homog hn le_rfl c
    (continuousOn_const.congr fun u hu ↦ hΦ_unit u hu) hg
    (fun hε u hu ↦ by simpa only [Nat.cast_one] using hΦ_hom hε u hu)
  rw [Nat.sub_self, pow_zero, one_smul,
    setIntegral_congr_fun isClosed_sphere.measurableSet
      (g := fun _ ↦ (-(roundSphereVolume (n - 1))⁻¹ • (1 : Cl n)) * g c)
      fun u hu ↦ by dsimp only; rw [hΦ_unit u hu],
    setIntegral_const, smul_mul_assoc, one_mul, Measure.real,
    euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
      (by rw [finrank_euclideanSpace_fin]; omega),
    ENNReal.toReal_ofReal (roundSphereVolume_pos (n - 1)).le, smul_smul, mul_neg,
    mul_inv_cancel₀ (roundSphereVolume_pos (n - 1)).ne', neg_one_smul] at hlim
  exact hlim

private lemma polyCauchyKernel_mul_unit_homog {n k : ℕ} {ε : ℝ} (hε : 0 < ε) {u : Eucl n}
    (hu : u ∈ sphere (0 : Eucl n) 1) :
    polyCauchyKernel n k (ε • u) * euclidVec n (‖ε • u‖⁻¹ • (ε • u)) =
      (ε ^ ((k : ℝ) - (n : ℝ))) • (polyCauchyKernel n k u * euclidVec n (‖u‖⁻¹ • u)) ∧
    euclidVec n (‖ε • u‖⁻¹ • (ε • u)) * polyCauchyKernel n k (ε • u) =
      (ε ^ ((k : ℝ) - (n : ℝ))) • (euclidVec n (‖u‖⁻¹ • u) * polyCauchyKernel n k u) := by
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hnorm : ‖ε • u‖ = ε := by rw [norm_smul, Real.norm_of_nonneg hε.le, hu1, mul_one]
  rw [hnorm, inv_smul_smul₀ hε.ne', hu1, inv_one, one_smul, polyCauchyKernel_smul_pos n k hε u,
    smul_mul_assoc, mul_smul_comm]
  exact ⟨rfl, rfl⟩

private lemma polyCauchyKernel_one_mul_unit_eq {n : ℕ} {u : Eucl n}
    (hu : u ∈ sphere (0 : Eucl n) 1) :
    polyCauchyKernel n 1 u * euclidVec n (‖u‖⁻¹ • u) =
      -(roundSphereVolume (n - 1))⁻¹ • (1 : Cl n) ∧
    euclidVec n (‖u‖⁻¹ • u) * polyCauchyKernel n 1 u =
      -(roundSphereVolume (n - 1))⁻¹ • (1 : Cl n) := by
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  rw [polyCauchyKernel_one, hu1, Real.one_rpow, mul_one, inv_one, one_smul]
  exact ⟨by simp only [smul_mul_assoc, euclidVec_mul_self, hu1, one_pow, map_neg, map_one, one_div,
      smul_neg, neg_smul],
    by simp only [mul_smul_comm, euclidVec_mul_self, hu1, one_pow, map_neg, map_one, one_div,
      smul_neg, neg_smul]⟩

private lemma continuousOn_polyCauchyKernel_mul_unit (n k : ℕ) :
    ContinuousOn (fun z : Eucl n ↦ polyCauchyKernel n k z * euclidVec n (‖z‖⁻¹ • z)) (sphere 0 1) ∧
    ContinuousOn (fun z : Eucl n ↦ euclidVec n (‖z‖⁻¹ • z) * polyCauchyKernel n k z)
      (sphere 0 1) := by
  have hunit : ∀ u ∈ sphere (0 : Eucl n) 1,
      ContinuousAt (fun z : Eucl n ↦ euclidVec n (‖z‖⁻¹ • z)) u := fun u hu ↦
    (euclidVec_continuous n).continuousAt.comp ((continuous_norm.continuousAt.inv₀
      (norm_ne_zero_iff.mpr fun h0 ↦ by simp [h0] at hu)).smul continuousAt_id)
  exact ⟨fun u hu ↦ ((contDiffAt_polyCauchyKernel n k
      (fun h0 ↦ by simp [h0] at hu)).continuousAt.mul (hunit u hu)).continuousWithinAt,
    fun u hu ↦ ((hunit u hu).mul (contDiffAt_polyCauchyKernel n k
      (fun h0 ↦ by simp [h0] at hu)).continuousAt).continuousWithinAt⟩

end KernelIntegrability

/-! ### Cauchy--Pompeiu and Higher-Order Borel--Pompeiu Formulas -/

section BorelPompeiu

/-- Iterated left Dirac congruence under eventual equality in a neighborhood of $x$. -/
theorem iterated_leftDirac_congr_of_eventuallyEq {n k : ℕ} {f g : Eucl n → Cl n} {x : Eucl n}
    (hfg : f =ᶠ[𝓝 x] g) : (leftDirac n)^[k] f x = (leftDirac n)^[k] g x := by
  induction k generalizing x with
  | zero => exact hfg.self_of_nhds
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact leftDirac_congr_of_eventuallyEq (hfg.eventually_nhds.mono fun _ hy ↦ ih hy)

private lemma cauchyPompeiu_one_global {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (Eucl n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {D : GaussGreenBundle n} (hD : IsGaussGreenBoundaryDomain Ω D)
    {f : Eucl n → Cl n} (hf : ContDiff ℝ 1 f) {x : Eucl n} (hx : x ∈ Ω) :
    f x = (∫ y in Ω, polyCauchyKernel n 1 (y - x) * leftDirac n f y) -
      (∫ y in frontier Ω, polyCauchyKernel n 1 (y - x) * euclidVec n (D.outwardNormal y) * f y
        ∂D.boundaryMeasure) := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ x hx
  have hlim_lhs := tendsto_setIntegral_sdiff_ball_nhdsGT hn x
    (integrableOn_polyCauchyKernel_sub_mul_of_continuous hn le_rfl hΩb x
      (contDiff_leftDirac hf).continuous)
  have hlim_rhs := (tendsto_const_nhds (x := ∫ y in frontier Ω,
    polyCauchyKernel n 1 (y - x) * euclidVec n (D.outwardNormal y) * f y ∂D.boundaryMeasure)).sub
    (tendsto_sphere_integral_homog_one hn x hf.continuous
      (Φ := fun z ↦ polyCauchyKernel n 1 z * euclidVec n (‖z‖⁻¹ • z))
      (fun hε u hu ↦ by
        simpa only [Nat.cast_one] using (polyCauchyKernel_mul_unit_homog (k := 1) hε hu).1)
      (fun u hu ↦ (polyCauchyKernel_one_mul_unit_eq hu).1))
  have huniq := tendsto_nhds_unique (hlim_lhs.congr' (by
    filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε hε
    rw [← (clifford_stokes_sdiff_ball hn hΩ hΩb isOpen_univ (subset_univ _) hD hε.1
      ((closedBall_subset_ball hε.2).trans hr_sub)
      (fun _ _ hy ↦ contDiffAt_polyCauchyKernel_sub hy) (fun _ _ _ ↦ hf.contDiffAt)).2.2.2]
    refine setIntegral_congr_fun (hΩ.measurableSet.diff measurableSet_ball) fun y hy ↦ ?_
    have hne : y ≠ x := fun hxy ↦ hy.2 (hxy ▸ mem_ball_self hε.1)
    simp only [rightDirac_polyCauchyKernel_one_sub hne, zero_mul, zero_add])) hlim_rhs
  rw [sub_neg_eq_add] at huniq; exact eq_sub_of_add_eq' huniq.symm

/-- First-order Euclidean Cauchy--Pompeiu formula on a bounded open $C^1$ Gauss--Green domain
$\Omega \subset \mathbb{R}^n$ ($n \ge 1$) for $f \in C^1(W, \mathbb{R}_{0,n})$ on an open
neighborhood $W \supseteq \overline{\Omega}$ and $x \in \Omega$. -/
theorem cauchyPompeiu_one {n : ℕ} (hn : 1 ≤ n)
    {Ω W : Set (Eucl n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hW : IsOpen W) (hΩW : closure Ω ⊆ W)
    {D : GaussGreenBundle n} (hD : IsGaussGreenBoundaryDomain Ω D)
    {f : Eucl n → Cl n} (hf : ContDiffOn ℝ 1 f W) {x : Eucl n} (hx : x ∈ Ω) :
    f x = (∫ y in Ω, polyCauchyKernel n 1 (y - x) * leftDirac n f y) -
      (∫ y in frontier Ω, polyCauchyKernel n 1 (y - x) * euclidVec n (D.outwardNormal y) * f y
        ∂D.boundaryMeasure) := by
  obtain ⟨g, hg_cd, -, -, V, hV_open, hclV, -, hg_eq⟩ :=
    exists_contDiff_eqOn_nhds_of_isCompact (k := 1) hΩb.isCompact_closure hW hΩW hf
  have hcp := cauchyPompeiu_one_global hn hΩ hΩb hD hg_cd hx
  rw [hg_eq (hclV (subset_closure hx))] at hcp
  refine hcp.trans (congrArg₂ (· - ·) ?_ ?_)
  · refine setIntegral_congr_fun hΩ.measurableSet fun y hy ↦ ?_
    have hev : g =ᶠ[𝓝 y] f := eventually_of_mem (hV_open.mem_nhds (hclV (subset_closure hy))) hg_eq
    dsimp only; rw [leftDirac_congr_of_eventuallyEq hev]
  · refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy ↦ ?_
    dsimp only; rw [hg_eq (hclV (frontier_subset_closure hy))]

private lemma borelPompeiu_telescope {n k : ℕ} (hk : 1 ≤ k) {Ω : Set (Eucl n)}
    {D : GaussGreenBundle n} {f : Eucl n → Cl n} {x : Eucl n} {v : Cl n}
    (hbase : v = (∫ y in Ω, polyCauchyKernel n 1 (y - x) * leftDirac n f y) -
      ∫ y in frontier Ω, polyCauchyKernel n 1 (y - x) * euclidVec n (D.outwardNormal y) * f y
        ∂D.boundaryMeasure)
    (hstep : ∀ r : ℕ, r + 1 + 1 ≤ k →
      (∫ y in Ω, polyCauchyKernel n (r + 1) (y - x) * ((leftDirac n)^[r + 1] f y)) =
        (∫ y in Ω, polyCauchyKernel n (r + 1 + 1) (y - x) *
            leftDirac n ((leftDirac n)^[r + 1] f) y) -
          ∫ y in frontier Ω, polyCauchyKernel n (r + 1 + 1) (y - x) *
            euclidVec n (D.outwardNormal y) * ((leftDirac n)^[r + 1] f y) ∂D.boundaryMeasure) :
    v = (∫ y in Ω, polyCauchyKernel n k (y - x) * ((leftDirac n)^[k] f y)) -
      ∑ j ∈ Finset.range k, ∫ y in frontier Ω, polyCauchyKernel n (j + 1) (y - x) *
        euclidVec n (D.outwardNormal y) * ((leftDirac n)^[j] f y) ∂D.boundaryMeasure := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using hbase
    | succ r =>
      have hih := ih (by omega) fun r' hr' ↦ hstep r' (by omega)
      rw [Finset.sum_range_succ (n := r + 1), Function.iterate_succ_apply' (n := r + 1),
        hih, hstep r le_rfl]; abel

private lemma borelPompeiu_step_interior {n j : ℕ} (hn : 1 ≤ n) (hj : 2 ≤ j)
    (hnj : Odd n ∨ j < n) {Ω : Set (Eucl n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {D : GaussGreenBundle n} (hD : IsGaussGreenBoundaryDomain Ω D)
    {g : Eucl n → Cl n} (hg : ContDiff ℝ 1 g) {x : Eucl n} (hx : x ∈ Ω) :
    (∫ y in Ω, polyCauchyKernel n (j - 1) (y - x) * g y) =
      (∫ y in Ω, polyCauchyKernel n j (y - x) * leftDirac n g y) -
        (∫ y in frontier Ω, polyCauchyKernel n j (y - x) * euclidVec n (D.outwardNormal y) * g y
          ∂D.boundaryMeasure) := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ x hx
  have hi1n : IntegrableOn (fun y ↦ -(polyCauchyKernel n (j - 1) (y - x) * g y)) Ω volume :=
    (integrableOn_polyCauchyKernel_sub_mul_of_continuous hn (by omega) hΩb x hg.continuous).neg
  have hi2 : IntegrableOn (fun y ↦ polyCauchyKernel n j (y - x) * leftDirac n g y) Ω volume :=
    integrableOn_polyCauchyKernel_sub_mul_of_continuous hn (by omega) hΩb x
      (contDiff_leftDirac hg).continuous
  have hlim_lhs := tendsto_setIntegral_sdiff_ball_nhdsGT hn x (hi1n.add hi2)
  have hlim_rhs := (tendsto_const_nhds (x := ∫ y in frontier Ω,
    polyCauchyKernel n j (y - x) * euclidVec n (D.outwardNormal y) * g y ∂D.boundaryMeasure)).sub
    (tendsto_sphere_integral_homog hn (by omega) x
      (continuousOn_polyCauchyKernel_mul_unit n j).1 hg.continuous
      (fun hε u hu ↦ (polyCauchyKernel_mul_unit_homog hε hu).1))
  have huniq := tendsto_nhds_unique (hlim_lhs.congr' (by
    filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε hε
    rw [← (clifford_stokes_sdiff_ball hn hΩ hΩb isOpen_univ (subset_univ _) hD hε.1
      ((closedBall_subset_ball hε.2).trans hr_sub)
      (fun _ _ hy ↦ contDiffAt_polyCauchyKernel_sub hy) (fun _ _ _ ↦ hg.contDiffAt)).2.2.2]
    refine setIntegral_congr_fun (hΩ.measurableSet.diff measurableSet_ball) fun y hy ↦ ?_
    have hne : y ≠ x := fun hxy ↦ hy.2 (hxy ▸ mem_ball_self hε.1)
    dsimp only [Pi.add_apply]; rw [rightDirac_polyCauchyKernel_sub hj hnj hne, neg_mul])) hlim_rhs
  dsimp only [Pi.add_apply] at huniq
  rw [zero_pow (show j - 1 ≠ 0 by omega), zero_smul, sub_zero,
    integral_add hi1n hi2, integral_neg] at huniq
  exact eq_sub_of_add_eq' (by rw [← huniq]; abel)

/-- Alternating-sign poly-Cauchy kernel $(-1)^k E_{k,n}(z) = E_{k,n}(-z)$. -/
def altPolyCauchyKernel (n k : ℕ) (z : Eucl n) : Cl n := ((-1 : ℝ) ^ k) • polyCauchyKernel n k z

theorem altPolyCauchyKernel_def (n k : ℕ) (z : Eucl n) :
    altPolyCauchyKernel n k z = ((-1 : ℝ) ^ k) • polyCauchyKernel n k z := by rfl

@[simp, grind =] theorem altPolyCauchyKernel_zero (n : ℕ) (z : Eucl n) :
    altPolyCauchyKernel n 0 z = 0 := by simp [altPolyCauchyKernel_def]

theorem altPolyCauchyKernel_one (n : ℕ) (z : Eucl n) :
    altPolyCauchyKernel n 1 z = -polyCauchyKernel n 1 z := by simp [altPolyCauchyKernel_def]

theorem altPolyCauchyKernel_eq_neg_arg (n k : ℕ) (z : Eucl n) :
    altPolyCauchyKernel n k z = polyCauchyKernel n k (-z) := by
  rw [altPolyCauchyKernel_def, polyCauchyKernel_neg]

/-- Right Dirac recurrence $(E_k^{\mathrm{alt}}(\cdot - x)\,D_y)(y) = E_{k-1}^{\mathrm{alt}}(y - x)$
for $k \ge 2$ ($n$ odd or $k < n$) and $y \ne x$. -/
theorem rightDirac_altPolyCauchyKernel_sub {n k : ℕ} (hk : 2 ≤ k) (hnk : Odd n ∨ k < n)
    {x y : Eucl n} (hxy : y ≠ x) :
    rightDirac n (fun y' ↦ altPolyCauchyKernel n k (y' - x)) y =
      altPolyCauchyKernel n (k - 1) (y - x) := by
  rw [show (fun y' : Eucl n ↦ altPolyCauchyKernel n k (y' - x)) =
      fun y' ↦ ((-1 : ℝ) ^ k) • polyCauchyKernel n k (y' - x) from
        funext fun y' ↦ altPolyCauchyKernel_def n k (y' - x),
    rightDirac_smul _ ((contDiffAt_polyCauchyKernel_sub hxy).differentiableAt one_ne_zero),
    rightDirac_polyCauchyKernel_sub hk hnk hxy, altPolyCauchyKernel_def, smul_neg, ← neg_smul]
  congr 1; obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; simp [pow_succ]

private lemma borelPompeiu_alt_eq_direct {n k : ℕ} {Ω : Set (Eucl n)} (hΩ : IsOpen Ω)
    {D : GaussGreenBundle n} (f : Eucl n → Cl n) (x : Eucl n) :
    (((-1 : ℝ) ^ k) • (∫ y in Ω, altPolyCauchyKernel n k (y - x) * ((leftDirac n)^[k] f y)) -
      ∑ j ∈ Finset.range k, ((-1 : ℝ) ^ (j + 1)) •
        (∫ y in frontier Ω, altPolyCauchyKernel n (j + 1) (y - x) *
          euclidVec n (D.outwardNormal y) * ((leftDirac n)^[j] f y) ∂D.boundaryMeasure)) =
      (∫ y in Ω, polyCauchyKernel n k (y - x) * ((leftDirac n)^[k] f y)) -
        ∑ j ∈ Finset.range k, ∫ y in frontier Ω, polyCauchyKernel n (j + 1) (y - x) *
          euclidVec n (D.outwardNormal y) * ((leftDirac n)^[j] f y) ∂D.boundaryMeasure := by
  have hsmul : ∀ (j : ℕ) (z : Eucl n), ((-1 : ℝ) ^ j) • altPolyCauchyKernel n j z =
      polyCauchyKernel n j z := fun j z ↦ by
    rw [altPolyCauchyKernel_def, smul_smul, ← mul_pow]; norm_num
  rw [← integral_smul]
  refine congrArg₂ (· - ·)
    (setIntegral_congr_fun hΩ.measurableSet fun y _ ↦ by
      dsimp only; rw [← smul_mul_assoc, hsmul])
    (Finset.sum_congr rfl fun j _ ↦ by
      rw [← integral_smul]
      exact setIntegral_congr_fun isClosed_frontier.measurableSet fun y _ ↦ by
        dsimp only; rw [← smul_mul_assoc, ← smul_mul_assoc, hsmul])

private lemma exterior_stokes_polyCauchyKernel {n j : ℕ}
    {Ω : Set (Eucl n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D) {g : Eucl n → Cl n} (hg : ContDiff ℝ 1 g)
    {x : Eucl n} (hx : x ∉ closure Ω) :
    (∫ y in frontier Ω,
        polyCauchyKernel n j (y - x) * euclidVec n (D.outwardNormal y) * g y ∂D.boundaryMeasure) =
      ∫ y in Ω, (rightDirac n (fun y' ↦ polyCauchyKernel n j (y' - x)) y * g y +
        polyCauchyKernel n j (y - x) * leftDirac n g y) := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hx
  let b : ContDiffBump x := ⟨r / 3, 2 * r / 3, by linarith, by linarith⟩
  let Etilde : Eucl n → Cl n := fun y ↦ (1 - b y) • polyCauchyKernel n j (y - x)
  have hEtilde_cd : ContDiff ℝ 1 Etilde := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : y = x
    · subst hy
      exact (contDiffAt_const (c := (0 : Cl n))).congr_of_eventuallyEq
        (b.eventuallyEq_one.mono fun z hz ↦ by simp [Etilde, show b z = 1 from hz])
    · exact (contDiffAt_const.sub b.contDiffAt).smul (contDiffAt_polyCauchyKernel_sub hy)
  have hdist_cl : ∀ y ∈ closure Ω, r ≤ dist y x := fun y hy ↦ by
    by_contra! hlt; exact hr_sub hlt hy
  have hEtilde_eq : ∀ {y : Eucl n}, 2 * r / 3 ≤ dist y x →
      Etilde y = polyCauchyKernel n j (y - x) := fun hy ↦ by simp [Etilde, b.zero_of_le_dist hy]
  have hEtilde_ev : ∀ {y : Eucl n}, 2 * r / 3 < dist y x →
      Etilde =ᶠ[𝓝 y] fun y' ↦ polyCauchyKernel n j (y' - x) := fun {y} hy ↦
    eventually_of_mem
      ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hy)
      fun _ hz ↦ hEtilde_eq hz.le
  rw [← setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy ↦
        show Etilde y * euclidVec n (D.outwardNormal y) * g y = _ by
          rw [hEtilde_eq (by linarith [hdist_cl y hy.1])],
    (clifford_stokes hΩ.measurableSet hΩb isOpen_univ (subset_univ _) hD
      hEtilde_cd.contDiffOn hg.contDiffOn).2.2]
  refine setIntegral_congr_fun hΩ.measurableSet fun y hy ↦ ?_
  have hlt : 2 * r / 3 < dist y x := by linarith [hdist_cl y (subset_closure hy)]
  dsimp only; rw [hEtilde_eq hlt.le, rightDirac_congr_of_eventuallyEq (hEtilde_ev hlt)]

private lemma setIntegral_kernel_mul_eq_zero {n : ℕ} {Ω : Set (Eucl n)} (hΩ : IsOpen Ω)
    {K g : Eucl n → Cl n} (hg : ∀ y ∈ Ω, g y = 0) : (∫ y in Ω, K y * g y) = 0 := by
  rw [setIntegral_congr_fun hΩ.measurableSet (g := fun _ ↦ (0 : Cl n))
    fun y hy ↦ by dsimp only; rw [hg y hy, mul_zero], integral_zero]

private lemma borelPompeiu_congr_of_eqOn_nhds {n k : ℕ} {Ω V : Set (Eucl n)} (hΩ : IsOpen Ω)
    (hV : IsOpen V) (hclV : closure Ω ⊆ V) {D : GaussGreenBundle n}
    {g f : Eucl n → Cl n} (hgf : EqOn g f V) (x : Eucl n) :
    ((∫ y in Ω, polyCauchyKernel n k (y - x) * ((leftDirac n)^[k] g y)) -
      ∑ j ∈ Finset.range k, ∫ y in frontier Ω, polyCauchyKernel n (j + 1) (y - x) *
        euclidVec n (D.outwardNormal y) * ((leftDirac n)^[j] g y) ∂D.boundaryMeasure) =
    ((∫ y in Ω, polyCauchyKernel n k (y - x) * ((leftDirac n)^[k] f y)) -
      ∑ j ∈ Finset.range k, ∫ y in frontier Ω, polyCauchyKernel n (j + 1) (y - x) *
        euclidVec n (D.outwardNormal y) * ((leftDirac n)^[j] f y) ∂D.boundaryMeasure) := by
  refine congrArg₂ (· - ·) ?_ ?_
  · refine setIntegral_congr_fun hΩ.measurableSet fun y hy ↦ ?_
    have hev : g =ᶠ[𝓝 y] f := eventually_of_mem (hV.mem_nhds (hclV (subset_closure hy))) hgf
    dsimp only; rw [iterated_leftDirac_congr_of_eventuallyEq hev]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy ↦ ?_
    have hev : g =ᶠ[𝓝 y] f :=
      eventually_of_mem (hV.mem_nhds (hclV (frontier_subset_closure hy))) hgf
    dsimp only; rw [iterated_leftDirac_congr_of_eventuallyEq hev]

section InteriorFormulas

variable {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hnk : Odd n ∨ k < n)
  {Ω W : Set (Eucl n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
  (hW : IsOpen W) (hΩW : closure Ω ⊆ W)
  {D : GaussGreenBundle n} (hD : IsGaussGreenBoundaryDomain Ω D)
  {f : Eucl n → Cl n} (hf : ContDiffOn ℝ k f W) {x : Eucl n} (hx : x ∈ Ω)
include hn hk hnk hΩ hΩb hW hΩW hD hf hx

/-- Higher-order interior Euclidean Borel--Pompeiu formula for $n \ge 1$, $k \ge 1$
($n$ odd or $k < n$), a bounded open $C^1$ Gauss--Green domain $\Omega \subset \mathbb{R}^n$,
$f \in C^k(W, \mathbb{R}_{0,n})$ on an open neighborhood $W \supseteq \overline{\Omega}$, and
$x \in \Omega$. -/
theorem borelPompeiu_interior :
    f x = (∫ y in Ω, polyCauchyKernel n k (y - x) * ((leftDirac n)^[k] f y)) -
      ∑ j ∈ Finset.range k, ∫ y in frontier Ω, polyCauchyKernel n (j + 1) (y - x) *
        euclidVec n (D.outwardNormal y) * ((leftDirac n)^[j] f y) ∂D.boundaryMeasure := by
  obtain ⟨g, hg_cd, -, -, V, hV_open, hclV, -, hgf⟩ :=
    exists_contDiff_eqOn_nhds_of_isCompact (k := (k : ℕ∞)) hΩb.isCompact_closure hW hΩW hf
  have hg_bp : g x = (∫ y in Ω, polyCauchyKernel n k (y - x) * ((leftDirac n)^[k] g y)) -
      ∑ j ∈ Finset.range k, ∫ y in frontier Ω, polyCauchyKernel n (j + 1) (y - x) *
        euclidVec n (D.outwardNormal y) * ((leftDirac n)^[j] g y) ∂D.boundaryMeasure := by
    refine borelPompeiu_telescope hk
      (cauchyPompeiu_one_global hn hΩ hΩb hD (hg_cd.of_le (by norm_cast)) hx) fun r hr ↦ ?_
    have hg_r : ContDiff ℝ 1 ((leftDirac n)^[r + 1] g) :=
      (contDiff_iterated_leftDirac (k := k) (j := r + 1) (by omega)
        (hg_cd.of_le le_rfl)).of_le (by norm_cast; omega)
    simpa only [Nat.add_sub_cancel] using borelPompeiu_step_interior hn (j := r + 1 + 1) (by omega)
      (hnk.imp id fun hlt ↦ by omega) hΩ hΩb hD hg_r hx
  rw [hgf (hclV (subset_closure hx))] at hg_bp
  exact hg_bp.trans (borelPompeiu_congr_of_eqOn_nhds hΩ hV_open hclV hgf x)

/-- Alternating-kernel interior Borel--Pompeiu formula. -/
theorem borelPompeiu_interior_alt :
    f x = ((-1 : ℝ) ^ k) • (∫ y in Ω, altPolyCauchyKernel n k (y - x) * ((leftDirac n)^[k] f y)) -
      ∑ j ∈ Finset.range k, ((-1 : ℝ) ^ (j + 1)) •
        (∫ y in frontier Ω, altPolyCauchyKernel n (j + 1) (y - x) *
          euclidVec n (D.outwardNormal y) * ((leftDirac n)^[j] f y) ∂D.boundaryMeasure) := by
  rw [borelPompeiu_alt_eq_direct hΩ, borelPompeiu_interior hn hk hnk hΩ hΩb hW hΩW hD hf hx]

/-- Higher-order interior Cauchy integral formula for left $k$-monogenic functions ($D^k f = 0$). -/
theorem cauchyIntegral_interior (hf_mono : ∀ y ∈ Ω, (leftDirac n)^[k] f y = 0) :
    f x = -∑ j ∈ Finset.range k, ∫ y in frontier Ω, polyCauchyKernel n (j + 1) (y - x) *
      euclidVec n (D.outwardNormal y) * ((leftDirac n)^[j] f y) ∂D.boundaryMeasure := by
  rw [borelPompeiu_interior hn hk hnk hΩ hΩb hW hΩW hD hf hx,
    setIntegral_kernel_mul_eq_zero hΩ hf_mono, zero_sub]

/-- Alternating-kernel higher-order interior Cauchy integral formula for left $k$-monogenic
functions. -/
theorem cauchyIntegral_interior_alt (hf_mono : ∀ y ∈ Ω, (leftDirac n)^[k] f y = 0) :
    f x = -∑ j ∈ Finset.range k, ((-1 : ℝ) ^ (j + 1)) •
      (∫ y in frontier Ω, altPolyCauchyKernel n (j + 1) (y - x) *
        euclidVec n (D.outwardNormal y) * ((leftDirac n)^[j] f y) ∂D.boundaryMeasure) := by
  rw [borelPompeiu_interior_alt hn hk hnk hΩ hΩb hW hΩW hD hf hx,
    setIntegral_kernel_mul_eq_zero hΩ hf_mono, smul_zero, zero_sub]

end InteriorFormulas

section ExteriorFormulas

variable {n k : ℕ} (hk : 1 ≤ k) (hnk : Odd n ∨ k < n)
  {Ω W : Set (Eucl n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
  (hW : IsOpen W) (hΩW : closure Ω ⊆ W)
  {D : GaussGreenBundle n} (hD : IsGaussGreenBoundaryDomain Ω D)
  {f : Eucl n → Cl n} (hf : ContDiffOn ℝ k f W) {x : Eucl n} (hx : x ∉ closure Ω)
include hk hnk hΩ hΩb hW hΩW hD hf hx

/-- Higher-order exterior Euclidean Borel--Pompeiu vanishing formula for $k \ge 1$
($n$ odd or $k < n$), a bounded open $C^1$ Gauss--Green domain $\Omega \subset \mathbb{R}^n$,
$f \in C^k(W, \mathbb{R}_{0,n})$ on an open neighborhood $W \supseteq \overline{\Omega}$, and
$x \notin \overline{\Omega}$. -/
theorem borelPompeiu_exterior :
    0 = (∫ y in Ω, polyCauchyKernel n k (y - x) * ((leftDirac n)^[k] f y)) -
      ∑ j ∈ Finset.range k, ∫ y in frontier Ω, polyCauchyKernel n (j + 1) (y - x) *
        euclidVec n (D.outwardNormal y) * ((leftDirac n)^[j] f y) ∂D.boundaryMeasure := by
  obtain ⟨g, hg_cd, -, -, V, hV_open, hclV, -, hgf⟩ :=
    exists_contDiff_eqOn_nhds_of_isCompact (k := (k : ℕ∞)) hΩb.isCompact_closure hW hΩW hf
  have hg_bp : 0 = (∫ y in Ω, polyCauchyKernel n k (y - x) * ((leftDirac n)^[k] g y)) -
      ∑ j ∈ Finset.range k, ∫ y in frontier Ω, polyCauchyKernel n (j + 1) (y - x) *
        euclidVec n (D.outwardNormal y) * ((leftDirac n)^[j] g y) ∂D.boundaryMeasure := by
    have hint_cl : ∀ (j : ℕ) (h : Eucl n → Cl n), Continuous h →
        IntegrableOn (fun y ↦ polyCauchyKernel n j (y - x) * h y) Ω volume := fun j h hh ↦ by
      have hc : ContinuousOn (fun y ↦ polyCauchyKernel n j (y - x) * h y) (closure Ω) := fun y hy ↦
        ((contDiffAt_polyCauchyKernel_sub (x := x) (y := y)
          (fun hxy ↦ hx (hxy ▸ hy))).continuousAt.mul hh.continuousAt).continuousWithinAt
      exact (hc.integrableOn_compact hΩb.isCompact_closure).mono_set subset_closure
    refine borelPompeiu_telescope hk ?_ fun r hr ↦ ?_
    · have hst := exterior_stokes_polyCauchyKernel (j := 1) hΩ hΩb hD
        (hg_cd.of_le (by norm_cast)) hx
      rw [setIntegral_congr_fun hΩ.measurableSet (g := fun y ↦ polyCauchyKernel n 1 (y - x) *
        leftDirac n g y) fun y hy ↦ by
          have hne : y ≠ x := fun hxy ↦ hx (hxy ▸ subset_closure hy)
          simp only [rightDirac_polyCauchyKernel_one_sub hne, zero_mul, zero_add]] at hst
      simp [hst]
    · have hg_r : ContDiff ℝ 1 ((leftDirac n)^[r + 1] g) :=
        (contDiff_iterated_leftDirac (k := k) (j := r + 1) (by omega)
          (hg_cd.of_le le_rfl)).of_le (by norm_cast; omega)
      have hst := exterior_stokes_polyCauchyKernel (j := r + 1 + 1) hΩ hΩb hD hg_r hx
      have hi1n : IntegrableOn
          (fun y ↦ -(polyCauchyKernel n (r + 1) (y - x) * ((leftDirac n)^[r + 1] g y))) Ω volume :=
        (hint_cl (r + 1) _ hg_r.continuous).neg
      have hi2 : IntegrableOn (fun y ↦ polyCauchyKernel n (r + 1 + 1) (y - x) *
          leftDirac n ((leftDirac n)^[r + 1] g) y) Ω volume :=
        hint_cl (r + 1 + 1) _ (contDiff_leftDirac hg_r).continuous
      rw [setIntegral_congr_fun hΩ.measurableSet (g := fun y ↦
            -(polyCauchyKernel n (r + 1) (y - x) * ((leftDirac n)^[r + 1] g y)) +
              polyCauchyKernel n (r + 1 + 1) (y - x) * leftDirac n ((leftDirac n)^[r + 1] g) y)
          fun y hy ↦ by
            have hne : y ≠ x := fun hxy ↦ hx (hxy ▸ subset_closure hy)
            dsimp only
            rw [rightDirac_polyCauchyKernel_sub (by omega) (hnk.imp id fun hlt ↦ by omega) hne,
              Nat.add_sub_cancel, neg_mul],
        integral_add hi1n hi2, integral_neg] at hst
      exact eq_sub_of_add_eq' (by rw [hst]; abel)
  exact hg_bp.trans (borelPompeiu_congr_of_eqOn_nhds hΩ hV_open hclV hgf x)

/-- Alternating-kernel exterior Borel--Pompeiu vanishing formula. -/
theorem borelPompeiu_exterior_alt :
    0 = ((-1 : ℝ) ^ k) • (∫ y in Ω, altPolyCauchyKernel n k (y - x) * ((leftDirac n)^[k] f y)) -
      ∑ j ∈ Finset.range k, ((-1 : ℝ) ^ (j + 1)) •
        (∫ y in frontier Ω, altPolyCauchyKernel n (j + 1) (y - x) *
          euclidVec n (D.outwardNormal y) * ((leftDirac n)^[j] f y) ∂D.boundaryMeasure) := by
  rw [borelPompeiu_alt_eq_direct hΩ, borelPompeiu_exterior hk hnk hΩ hΩb hW hΩW hD hf hx]

/-- Higher-order exterior Cauchy integral vanishing formula for left $k$-monogenic functions. -/
theorem cauchyIntegral_exterior (hf_mono : ∀ y ∈ Ω, (leftDirac n)^[k] f y = 0) :
    (∑ j ∈ Finset.range k, ∫ y in frontier Ω, polyCauchyKernel n (j + 1) (y - x) *
      euclidVec n (D.outwardNormal y) * ((leftDirac n)^[j] f y) ∂D.boundaryMeasure) = 0 := by
  have hbp := borelPompeiu_exterior hk hnk hΩ hΩb hW hΩW hD hf hx
  rw [setIntegral_kernel_mul_eq_zero hΩ hf_mono, zero_sub] at hbp; exact neg_eq_zero.mp hbp.symm

/-- Alternating-kernel higher-order exterior Cauchy integral vanishing formula for left
$k$-monogenic functions. -/
theorem cauchyIntegral_exterior_alt (hf_mono : ∀ y ∈ Ω, (leftDirac n)^[k] f y = 0) :
    (∑ j ∈ Finset.range k, ((-1 : ℝ) ^ (j + 1)) •
      (∫ y in frontier Ω, altPolyCauchyKernel n (j + 1) (y - x) *
        euclidVec n (D.outwardNormal y) * ((leftDirac n)^[j] f y) ∂D.boundaryMeasure)) = 0 := by
  have hbp := borelPompeiu_exterior_alt hk hnk hΩ hΩb hW hΩW hD hf hx
  rw [setIntegral_kernel_mul_eq_zero hΩ hf_mono, smul_zero, zero_sub] at hbp
  exact neg_eq_zero.mp hbp.symm

end ExteriorFormulas

end BorelPompeiu

/-! ### Higher-Order Euclidean Teodorescu Transform and Inverse Identities -/

section Teodorescu

/-- The $k$-th order Euclidean Teodorescu transform on $\Omega \subseteq \mathbb{R}^n$:
$(T_{k,\Omega} f)(x) = \int_\Omega E_{k,n}(y - x)\,f(y)\,dy$. -/
def euclidTeodorescu (n k : ℕ) (Ω : Set (Eucl n)) (f : Eucl n → Cl n) (x : Eucl n) : Cl n :=
  ∫ y in Ω, polyCauchyKernel n k (y - x) * f y

theorem euclidTeodorescu_def (n k : ℕ) (Ω : Set (Eucl n)) (f : Eucl n → Cl n) (x : Eucl n) :
    euclidTeodorescu n k Ω f x = ∫ y in Ω, polyCauchyKernel n k (y - x) * f y := by rfl

@[simp, grind =] theorem euclidTeodorescu_zero (n : ℕ) (Ω : Set (Eucl n)) (f : Eucl n → Cl n)
    (x : Eucl n) : euclidTeodorescu n 0 Ω f x = 0 := by simp [euclidTeodorescu_def]

@[simp, grind =] theorem euclidTeodorescu_empty (n k : ℕ) (f : Eucl n → Cl n) (x : Eucl n) :
    euclidTeodorescu n k ∅ f x = 0 := by simp [euclidTeodorescu_def]

@[simp, grind =] theorem euclidTeodorescu_zero_fun (n k : ℕ) (Ω : Set (Eucl n)) (x : Eucl n) :
    euclidTeodorescu n k Ω (fun _ ↦ 0) x = 0 := by simp [euclidTeodorescu_def]

/-- Iterated left Dirac operators shrink topological support:
$\mathrm{tsupport}(D^j f) \subseteq \mathrm{tsupport}\,f$. -/
theorem tsupport_iterated_leftDirac_subset {n j : ℕ} (f : Eucl n → Cl n) :
    tsupport ((leftDirac n)^[j] f) ⊆ tsupport f := by
  have h1 : ∀ g : Eucl n → Cl n, tsupport (leftDirac n g) ⊆ tsupport g := fun g ↦
    closure_minimal (fun y hy ↦ by
      by_contra hnot
      have hev : g =ᶠ[𝓝 y] fun _ ↦ (0 : Cl n) :=
        eventually_of_mem ((isClosed_tsupport g).isOpen_compl.mem_nhds hnot) fun _ hz ↦
          image_eq_zero_of_notMem_tsupport hz
      exact hy (by rw [leftDirac_congr_of_eventuallyEq hev, leftDirac_const])) (isClosed_tsupport g)
  induction j with
  | zero => exact subset_rfl
  | succ m ih => rw [Function.iterate_succ_apply']; exact (h1 _).trans ih

/-- Compactly supported Borel--Pompeiu identity ($T_{k,\Omega}(D^k f) = f$): for $n \ge 1$,
$k \ge 1$ ($n$ odd or $k < n$), and $f \in C_c^k(\mathbb{R}^n, \mathbb{R}_{0,n})$ with
$\mathrm{tsupport}\,f \subseteq \Omega$, every $x \in \mathbb{R}^n$ satisfies
$(T_{k,\Omega}(D^k f))(x) = f(x)$. -/
theorem euclidTeodorescu_iterated_leftDirac_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hnk : Odd n ∨ k < n) {Ω : Set (Eucl n)} {f : Eucl n → Cl n}
    (hf : ContDiff ℝ k f) (hfc : HasCompactSupport f) (hsupp : tsupport f ⊆ Ω) (x : Eucl n) :
    euclidTeodorescu n k Ω ((leftDirac n)^[k] f) x = f x := by
  obtain ⟨R₀, hR₀⟩ := hfc.isBounded.subset_ball (0 : Eucl n)
  let R : ℝ := max R₀ (‖x‖ + 1) + 1
  have hR_pos : 0 < R := by linarith [norm_nonneg x, le_max_right R₀ (‖x‖ + 1)]
  have htsupp_R : tsupport f ⊆ ball (0 : Eucl n) R :=
    hR₀.trans (ball_subset_ball (by linarith [le_max_left R₀ (‖x‖ + 1)]))
  have hbp := borelPompeiu_interior hn hk hnk isOpen_ball isBounded_ball isOpen_univ (subset_univ _)
    (isGaussGreenBoundaryDomain_ball hn 0 hR_pos) hf.contDiffOn
    (by rw [mem_ball_zero_iff]; linarith [le_max_right R₀ (‖x‖ + 1)])
  have hbd_zero : (∑ j ∈ Finset.range k, ∫ y in frontier (ball (0 : Eucl n) R),
      polyCauchyKernel n (j + 1) (y - x) *
        euclidVec n ((ballGaussGreenBundle n 0 R).outwardNormal y) *
        ((leftDirac n)^[j] f y) ∂(ballGaussGreenBundle n 0 R).boundaryMeasure) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [setIntegral_congr_fun isClosed_frontier.measurableSet (g := fun _ ↦ (0 : Cl n))
        fun y hy ↦ by
          rw [frontier_ball (0 : Eucl n) hR_pos.ne', mem_sphere_zero_iff_norm] at hy
          dsimp only; rw [image_eq_zero_of_notMem_tsupport (f := (leftDirac n)^[j] f) fun hm ↦ by
            linarith [mem_ball_zero_iff.mp (htsupp_R (tsupport_iterated_leftDirac_subset f hm))],
            mul_zero], integral_zero]
  rw [hbd_zero, sub_zero] at hbp
  rw [euclidTeodorescu_def,
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport
        (fun hm ↦ hy (hsupp (tsupport_iterated_leftDirac_subset f hm))), mul_zero],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : Eucl n) R) fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport
        (fun hm ↦ hy (htsupp_R (tsupport_iterated_leftDirac_subset f hm))), mul_zero]]
  exact hbp.symm

private lemma euclidTeodorescu_eq_setIntegral_ball_shift {n k : ℕ}
    {Ω : Set (Eucl n)} {f : Eucl n → Cl n} (hsupp : tsupport f ⊆ Ω)
    {R : ℝ} {x : Eucl n} (hball : ∀ z : Eucl n, z ∉ ball (0 : Eucl n) R → x + z ∉ tsupport f) :
    euclidTeodorescu n k Ω f x =
      ∫ z in ball (0 : Eucl n) R, polyCauchyKernel n k z * f (x + z) := by
  have hshift : (∫ y, polyCauchyKernel n k (y - x) * f y) =
      ∫ z, polyCauchyKernel n k z * f (x + z) := by
    rw [← integral_add_left_eq_self (fun y ↦ polyCauchyKernel n k (y - x) * f y) x]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [add_sub_cancel_left])
  rw [euclidTeodorescu_def,
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hy (hsupp hm)), mul_zero], hshift,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : Eucl n) R) fun z hz ↦ by
      rw [image_eq_zero_of_notMem_tsupport (hball z hz), mul_zero]]

private lemma hasFDerivAt_euclidTeodorescu_aux {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {Ω : Set (Eucl n)} {f : Eucl n → Cl n} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hsupp : tsupport f ⊆ Ω) (x₀ : Eucl n) :
    ∃ R > 0, (∀ z : Eucl n, R ≤ ‖z‖ → x₀ + z ∉ tsupport f) ∧
      IntegrableOn (fun z : Eucl n ↦
        (ContinuousLinearMap.mul ℝ (Cl n) (polyCauchyKernel n k z)).comp (fderiv ℝ f (x₀ + z)))
        (ball (0 : Eucl n) R) volume ∧
      HasFDerivAt (euclidTeodorescu n k Ω f)
        (∫ z in ball (0 : Eucl n) R,
          (ContinuousLinearMap.mul ℝ (Cl n) (polyCauchyKernel n k z)).comp (fderiv ℝ f (x₀ + z)))
        x₀ := by
  obtain ⟨R₀, hR₀⟩ := hfc.isBounded.subset_ball (0 : Eucl n)
  let R : ℝ := max R₀ 0 + ‖x₀‖ + 2
  have houtside : ∀ x ∈ ball x₀ 1, ∀ z : Eucl n, z ∉ ball (0 : Eucl n) R →
      x + z ∉ tsupport f := fun x hx z hz hm ↦ by
    have hz_ge : R ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hz)
    have hdx : ‖x - x₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx
    have h1 := norm_add_le (x - x₀) x₀; rw [sub_add_cancel] at h1
    have h2 := norm_add_le (x + z) (-x); rw [add_neg_cancel_comm, norm_neg] at h2
    linarith [le_max_left R₀ 0, show ‖x + z‖ < R₀ by simpa [mem_ball_zero_iff] using hR₀ hm]
  have hev_eq : euclidTeodorescu n k Ω f =ᶠ[𝓝 x₀]
      fun x ↦ ∫ z in ball (0 : Eucl n) R, polyCauchyKernel n k z * f (x + z) :=
    eventually_of_mem (ball_mem_nhds x₀ zero_lt_one) fun x hx ↦
      euclidTeodorescu_eq_setIntegral_ball_shift hsupp (houtside x hx)
  let μR : Measure (Eucl n) := volume.restrict (ball (0 : Eucl n) R)
  let F : Eucl n → Eucl n → Cl n := fun x z ↦ polyCauchyKernel n k z * f (x + z)
  let F' : Eucl n → Eucl n → (Eucl n →L[ℝ] Cl n) := fun x z ↦
    (ContinuousLinearMap.mul ℝ (Cl n) (polyCauchyKernel n k z)).comp (fderiv ℝ f (x + z))
  have hf'_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Eucl n) (‖x₀‖ + 1 + R)).exists_bound_of_continuousOn
    hf'_cont.continuousOn
  have hker_meas : AEStronglyMeasurable (polyCauchyKernel n k) μR :=
    ((aestronglyMeasurable_polyCauchyKernel_sub (k := k) hn 0).restrict (s := ball 0 R)).congr
      (ae_of_all _ fun z ↦ by simp)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μR := Eventually.of_forall fun x ↦
    hker_meas.mul (hf.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have hF_int : Integrable (F x₀) μR :=
    (integrableOn_polyCauchyKernel_sub_mul_of_continuous hn hk (Ω := ball (0 : Eucl n) R)
      isBounded_ball 0 (hf.continuous.comp (continuous_const.add continuous_id) :
        Continuous fun z : Eucl n ↦ f (x₀ + z))).congr (ae_of_all _ fun z ↦ by simp [F])
  have hF'_meas : AEStronglyMeasurable (F' x₀) μR :=
    (aestronglyMeasurable_of_continuousOn_compl_singleton hn 0 fun z hz ↦
      (((ContinuousLinearMap.compL ℝ (Eucl n) (Cl n) (Cl n)).continuous.continuousAt.comp
        ((ContinuousLinearMap.mul ℝ (Cl n)).continuous.continuousAt.comp
          (contDiffAt_polyCauchyKernel n k hz).continuousAt)).clm_apply
        (hf'_cont.continuousAt.comp (continuousAt_const.add continuousAt_id))).continuousWithinAt
      ).restrict
  have : Nontrivial (Eucl n) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_polyCauchyKernel_le n k
  have hs : -(Module.finrank ℝ (Eucl n) : ℝ) < (k : ℝ) - (n : ℝ) := by
    rw [finrank_euclideanSpace_fin]; linarith [Nat.cast_pos (α := ℝ).mpr (show 0 < k by omega)]
  have hbound_int : Integrable (fun z : Eucl n ↦ (C * max M 0) * ‖z‖ ^ ((k : ℝ) - (n : ℝ))) μR :=
    (integrableOn_norm_rpow_ball hs (R := R)).const_mul (C * max M 0)
  have hbound : ∀ᵐ z ∂μR, ∀ x ∈ ball x₀ 1,
      ‖F' x z‖ ≤ (C * max M 0) * ‖z‖ ^ ((k : ℝ) - (n : ℝ)) := by
    filter_upwards [ae_restrict_of_ae (show ∀ᵐ z ∂volume, z ≠ 0 by rw [ae_iff]; simp),
      ae_restrict_mem measurableSet_ball] with z hz0 hzR x hx
    have hmul_norm : ‖ContinuousLinearMap.mul ℝ (Cl n) (polyCauchyKernel n k z)‖ ≤
        ‖polyCauchyKernel n k z‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun b ↦ norm_mul_le _ b
    have hxz_mem : x + z ∈ closedBall (0 : Eucl n) (‖x₀‖ + 1 + R) := by
      rw [mem_closedBall_zero_iff]
      have hdx : ‖x - x₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx
      have h1 := norm_add_le (x - x₀) x₀; rw [sub_add_cancel] at h1
      linarith [norm_add_le x z, mem_ball_zero_iff.mp hzR]
    calc ‖F' x z‖
      _ ≤ ‖ContinuousLinearMap.mul ℝ (Cl n) (polyCauchyKernel n k z)‖ * ‖fderiv ℝ f (x + z)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (C * ‖z‖ ^ ((k : ℝ) - (n : ℝ))) * max M 0 := mul_le_mul (hmul_norm.trans (hC z hz0))
          ((hM _ hxz_mem).trans (le_max_left _ _)) (norm_nonneg _)
          (mul_nonneg hC_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
      _ = (C * max M 0) * ‖z‖ ^ ((k : ℝ) - (n : ℝ)) := by ring
  have hdiff : ∀ᵐ z ∂μR, ∀ x ∈ ball x₀ 1, HasFDerivAt (F · z) (F' x z) x :=
    ae_of_all _ fun z x _ ↦ (ContinuousLinearMap.mul ℝ (Cl n)
      (polyCauchyKernel n k z)).hasFDerivAt.comp x
        (((hf.differentiable one_ne_zero (x + z)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).add_const z)).congr_fderiv (ContinuousLinearMap.comp_id _))
  have hfd_int := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ zero_lt_one)
    hF_meas hF_int hF'_meas hbound hbound_int hdiff
  have hF'_int : Integrable (F' x₀) μR :=
    hbound_int.mono' hF'_meas (hbound.mono fun z hz ↦ hz x₀ (mem_ball_self zero_lt_one))
  exact ⟨R, by linarith [le_max_right R₀ 0, norm_nonneg x₀],
    fun z hz ↦ houtside x₀ (mem_ball_self zero_lt_one) z
      (by simpa [mem_ball_zero_iff] using not_lt.mpr hz),
    hF'_int, hfd_int.congr_of_eventuallyEq hev_eq⟩

/-- Differentiability of the $k$-th order Euclidean Teodorescu transform on $C_c^1$ data: for
$n \ge 1$, $k \ge 1$, and $f \in C_c^1(\mathbb{R}^n, \mathbb{R}_{0,n})$ with
$\mathrm{tsupport}\,f \subseteq \Omega$, $T_{k,\Omega} f$ is Fréchet differentiable at every
$x \in \mathbb{R}^n$. -/
theorem differentiableAt_euclidTeodorescu {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {Ω : Set (Eucl n)} {f : Eucl n → Cl n} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hsupp : tsupport f ⊆ Ω) (x : Eucl n) :
    DifferentiableAt ℝ (euclidTeodorescu n k Ω f) x :=
  let ⟨_, _, _, _, hfd⟩ := hasFDerivAt_euclidTeodorescu_aux hn hk hf hfc hsupp x
  hfd.differentiableAt

/-- Directional derivative of the $k$-th order Euclidean Teodorescu transform: for $n \ge 1$,
$k \ge 1$, $f \in C_c^1(\mathbb{R}^n, \mathbb{R}_{0,n})$ with $\mathrm{tsupport}\,f \subseteq
\Omega$, and $v \in \mathbb{R}^n$,
$D_v(T_{k,\Omega} f)(x) = (T_{k,\Omega}(D_v f))(x)$. -/
theorem fderiv_euclidTeodorescu_apply {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {Ω : Set (Eucl n)} {f : Eucl n → Cl n} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hsupp : tsupport f ⊆ Ω) (x v : Eucl n) :
    fderiv ℝ (euclidTeodorescu n k Ω f) x v =
      euclidTeodorescu n k Ω (fun y ↦ fderiv ℝ f y v) x := by
  obtain ⟨R, _, hR_x, hF'_int, hfd⟩ := hasFDerivAt_euclidTeodorescu_aux hn hk hf hfc hsupp x
  have htsupp_df : tsupport (fun y ↦ fderiv ℝ f y v) ⊆ tsupport f :=
    closure_minimal (fun y hy ↦ by
      by_contra hnot
      have hev : f =ᶠ[𝓝 y] fun _ ↦ (0 : Cl n) :=
        eventually_of_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds hnot) fun _ hz ↦
          image_eq_zero_of_notMem_tsupport hz
      exact hy (by dsimp only; rw [hev.fderiv_eq]; simp)) (isClosed_tsupport f)
  rw [hfd.fderiv, ContinuousLinearMap.integral_apply hF'_int,
    euclidTeodorescu_eq_setIntegral_ball_shift (htsupp_df.trans hsupp) fun z hz ↦
      fun hm ↦ hR_x z (not_lt.mp (by simpa [mem_ball_zero_iff] using hz)) (htsupp_df hm)]
  rfl

/-- Higher-order smoothness of the Euclidean Teodorescu transform: if $f \in C_c^m(\mathbb{R}^n,
\mathbb{R}_{0,n})$ ($n \ge 1$, $k \ge 1$, $m \in \mathbb{N}$) has $\mathrm{tsupport}\,f \subseteq
\Omega$, then $T_{k,\Omega} f \in C^m(\mathbb{R}^n, \mathbb{R}_{0,n})$. -/
theorem contDiff_euclidTeodorescu {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {Ω : Set (Eucl n)} {f : Eucl n → Cl n} (hf : ContDiff ℝ m f) (hfc : HasCompactSupport f)
    (hsupp : tsupport f ⊆ Ω) :
    ContDiff ℝ m (euclidTeodorescu n k Ω f) := by
  induction m generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero] at hf ⊢
    obtain ⟨R₀, hR₀⟩ := hfc.isBounded.subset_ball (0 : Eucl n)
    refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
    let R : ℝ := max R₀ 0 + ‖x₀‖ + 2
    have houtside : ∀ x ∈ ball x₀ 1, ∀ z : Eucl n, z ∉ ball (0 : Eucl n) R →
        x + z ∉ tsupport f := fun x hx z hz hm ↦ by
      have hz_ge : R ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hz)
      have hdx : ‖x - x₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx
      have h1 := norm_add_le (x - x₀) x₀; rw [sub_add_cancel] at h1
      have h2 := norm_add_le (x + z) (-x); rw [add_neg_cancel_comm, norm_neg] at h2
      linarith [le_max_left R₀ 0, show ‖x + z‖ < R₀ by simpa [mem_ball_zero_iff] using hR₀ hm]
    have hev : euclidTeodorescu n k Ω f =ᶠ[𝓝 x₀]
        fun x ↦ ∫ z in ball (0 : Eucl n) R, polyCauchyKernel n k z * f (x + z) :=
      eventually_of_mem (ball_mem_nhds x₀ zero_lt_one) fun x hx ↦
        euclidTeodorescu_eq_setIntegral_ball_shift hsupp (houtside x hx)
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : Eucl n) (‖x₀‖ + 1 + R)).exists_bound_of_continuousOn
        hf.continuousOn
    have : Nontrivial (Eucl n) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
    obtain ⟨C, hC_pos, hC⟩ := exists_norm_polyCauchyKernel_le n k
    have hs : -(Module.finrank ℝ (Eucl n) : ℝ) < (k : ℝ) - (n : ℝ) := by
      rw [finrank_euclideanSpace_fin]; linarith [Nat.cast_pos (α := ℝ).mpr (show 0 < k by omega)]
    let μR : Measure (Eucl n) := volume.restrict (ball (0 : Eucl n) R)
    have hker_meas : AEStronglyMeasurable (polyCauchyKernel n k) μR :=
      ((aestronglyMeasurable_polyCauchyKernel_sub (k := k) hn 0).restrict (s := ball 0 R)).congr
        (ae_of_all _ fun z ↦ by simp)
    refine ContinuousAt.congr ?_ hev.symm
    refine continuousAt_of_dominated (bound := fun z ↦ (C * max M 0) * ‖z‖ ^ ((k : ℝ) - (n : ℝ)))
      (Eventually.of_forall fun x ↦
        hker_meas.mul (hf.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
      ?_ ((integrableOn_norm_rpow_ball hs (R := R)).const_mul (C * max M 0)) ?_
    · filter_upwards [ball_mem_nhds x₀ zero_lt_one] with x hx
      filter_upwards [ae_restrict_of_ae (show ∀ᵐ z ∂volume, z ≠ 0 by rw [ae_iff]; simp),
        ae_restrict_mem measurableSet_ball] with z hz0 hzR
      have hxz : x + z ∈ closedBall (0 : Eucl n) (‖x₀‖ + 1 + R) := by
        rw [mem_closedBall_zero_iff]
        have hdx : ‖x - x₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx
        have h1 := norm_add_le (x - x₀) x₀; rw [sub_add_cancel] at h1
        linarith [norm_add_le x z, mem_ball_zero_iff.mp hzR]
      calc ‖polyCauchyKernel n k z * f (x + z)‖
        _ ≤ ‖polyCauchyKernel n k z‖ * ‖f (x + z)‖ := norm_mul_le _ _
        _ ≤ (C * ‖z‖ ^ ((k : ℝ) - (n : ℝ))) * max M 0 := mul_le_mul (hC z hz0)
            ((hM _ hxz).trans (le_max_left _ _)) (norm_nonneg _)
            (mul_nonneg hC_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
        _ = (C * max M 0) * ‖z‖ ^ ((k : ℝ) - (n : ℝ)) := by ring
    · exact ae_of_all _ fun z ↦ continuousAt_const.mul
        (hf.continuousAt.comp (continuousAt_id.add continuousAt_const))
  | succ r ih =>
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.le_add_left 1 r)
    rw [Nat.cast_add, Nat.cast_one] at hf
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨differentiableAt_euclidTeodorescu hn hk hf1 hfc hsupp, by simp, ?_⟩
    have hdir : ∀ v : Eucl n, ContDiff ℝ r (fun x ↦ fderiv ℝ (euclidTeodorescu n k Ω f) x v) :=
        fun v ↦ by
      have heq : (fun x ↦ fderiv ℝ (euclidTeodorescu n k Ω f) x v) =
          euclidTeodorescu n k Ω (fun y ↦ fderiv ℝ f y v) :=
        funext fun x ↦ fderiv_euclidTeodorescu_apply hn hk hf1 hfc hsupp x v
      rw [heq]
      have hdf_cd : ContDiff ℝ r (fun y ↦ fderiv ℝ f y v) :=
        (ContinuousLinearMap.apply ℝ (Cl n) v).contDiff.comp (hf.fderiv_right le_rfl)
      have htsupp_df : tsupport (fun y ↦ fderiv ℝ f y v) ⊆ tsupport f :=
        closure_minimal (fun y hy ↦ by
          by_contra hnot
          have hev : f =ᶠ[𝓝 y] fun _ ↦ (0 : Cl n) :=
            eventually_of_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds hnot) fun _ hz ↦
              image_eq_zero_of_notMem_tsupport hz
          exact hy (by dsimp only; rw [hev.fderiv_eq]; simp)) (isClosed_tsupport f)
      exact ih hdf_cd (IsCompact.of_isClosed_subset hfc (isClosed_tsupport _) htsupp_df)
        (htsupp_df.trans hsupp)
    have hclm_eq : fderiv ℝ (euclidTeodorescu n k Ω f) = fun x ↦ ∑ i : Fin n,
        (EuclideanSpace.proj i).smulRight
          (fderiv ℝ (euclidTeodorescu n k Ω f) x (EuclideanSpace.single i 1)) := by
      ext x w
      have hw : w = ∑ i : Fin n, w i • EuclideanSpace.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      simp [map_sum, map_smul]
    rw [hclm_eq]
    exact ContDiff.sum fun i _ ↦
      (ContinuousLinearMap.smulRightL ℝ (Eucl n) (Cl n) (EuclideanSpace.proj i)).contDiff.comp
        (hdir (EuclideanSpace.single i 1))

private lemma leftDirac_euclidTeodorescu_eq_integral {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {Ω : Set (Eucl n)} {f : Eucl n → Cl n} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hsupp : tsupport f ⊆ Ω) (x₀ : Eucl n) :
    ∃ R > 0, (∀ z : Eucl n, R ≤ ‖z‖ → x₀ + z ∉ tsupport f) ∧
      IntegrableOn (fun z ↦ ∑ i : Fin n, euclidVec n (EuclideanSpace.single i 1) *
        (polyCauchyKernel n k z * fderiv ℝ f (x₀ + z) (EuclideanSpace.single i 1)))
        (ball (0 : Eucl n) R) volume ∧
      leftDirac n (euclidTeodorescu n k Ω f) x₀ =
        ∫ z in ball (0 : Eucl n) R, ∑ i : Fin n, euclidVec n (EuclideanSpace.single i 1) *
          (polyCauchyKernel n k z * fderiv ℝ f (x₀ + z) (EuclideanSpace.single i 1)) := by
  obtain ⟨R, hR_pos, hR_x₀, hF'_int, hfd_int⟩ :=
    hasFDerivAt_euclidTeodorescu_aux hn hk hf hfc hsupp x₀
  let μR : Measure (Eucl n) := volume.restrict (ball (0 : Eucl n) R)
  have hi : ∀ i : Fin n,
      (euclidVec n (EuclideanSpace.single i 1) *
          ((∫ z in ball (0 : Eucl n) R,
              (ContinuousLinearMap.mul ℝ (Cl n) (polyCauchyKernel n k z)).comp
                (fderiv ℝ f (x₀ + z))) (EuclideanSpace.single i 1)) =
        ∫ z in ball (0 : Eucl n) R, euclidVec n (EuclideanSpace.single i 1) *
          (polyCauchyKernel n k z * fderiv ℝ f (x₀ + z) (EuclideanSpace.single i 1))) ∧
      Integrable (fun z ↦ euclidVec n (EuclideanSpace.single i 1) *
        (polyCauchyKernel n k z * fderiv ℝ f (x₀ + z) (EuclideanSpace.single i 1))) μR := fun i ↦ by
    let Lmul := ContinuousLinearMap.mul ℝ (Cl n) (euclidVec n (EuclideanSpace.single i 1))
    have ha := (ContinuousLinearMap.apply ℝ (Cl n) (EuclideanSpace.single i 1)).integrable_comp
      hF'_int
    exact ⟨by rw [ContinuousLinearMap.integral_apply hF'_int]
              simpa [Lmul, μR] using (Lmul.integral_comp_comm ha).symm,
      by simpa [Lmul] using Lmul.integrable_comp ha⟩
  refine ⟨R, hR_pos, hR_x₀, integrable_finsetSum _ fun i _ ↦ (hi i).2, ?_⟩
  rw [leftDirac_def, hfd_int.fderiv]
  simp_rw [fun i ↦ (hi i).1]; exact (integral_finsetSum _ fun i _ ↦ (hi i).2).symm

private lemma teodorescu_excised_identity {n k : ℕ} (hn : 1 ≤ n)
    {f : Eucl n → Cl n} (hf : ContDiff ℝ 1 f) (x₀ : Eucl n) {R ε : ℝ}
    (hε : 0 < ε) (hεR : ε < R) (hR_x₀ : ∀ z : Eucl n, R ≤ ‖z‖ → x₀ + z ∉ tsupport f) :
    (∫ z in ball (0 : Eucl n) R \ ball 0 ε,
        (leftDirac n (polyCauchyKernel n k) z * f (x₀ + z) +
          ∑ i : Fin n, euclidVec n (EuclideanSpace.single i 1) *
            (polyCauchyKernel n k z * fderiv ℝ f (x₀ + z) (EuclideanSpace.single i 1)))) =
      -(∫ z in sphere (0 : Eucl n) ε,
        euclidVec n (‖z‖⁻¹ • z) * polyCauchyKernel n k z * f (x₀ + z) ∂μHE[n - 1]) := by
  let G : Fin n → Eucl n → Cl n :=
    fun i z ↦ euclidVec n (EuclideanSpace.single i 1) * polyCauchyKernel n k z * f (x₀ + z)
  have hR_pos : 0 < R := hε.trans hεR
  have hdiv := (integral_sum_fderiv_single_sdiff_ball hn isOpen_ball isBounded_ball
    isOpen_univ (subset_univ _) (isGaussGreenBoundaryDomain_ball hn 0 hR_pos) hε
    (closedBall_subset_ball hεR) (G := G)
    (fun _ z _ hz ↦
      (contDiffAt_const.mul ((contDiffAt_polyCauchyKernel n k hz).of_le (by simp))).mul
        (hf.contDiffAt.comp z (contDiffAt_const.add contDiffAt_id)))).2.2.2
  have hvol_eq : EqOn (fun z ↦ ∑ i : Fin n, fderiv ℝ (G i) z (EuclideanSpace.single i 1))
      (fun z ↦ leftDirac n (polyCauchyKernel n k) z * f (x₀ + z) +
        ∑ i : Fin n, euclidVec n (EuclideanSpace.single i 1) *
          (polyCauchyKernel n k z * fderiv ℝ f (x₀ + z) (EuclideanSpace.single i 1)))
      (ball (0 : Eucl n) R \ ball 0 ε) := fun z hz ↦ by
    have hE := (contDiffAt_polyCauchyKernel n k
      (fun h0 ↦ hz.2 (h0 ▸ mem_ball_self hε))).differentiableAt (by simp)
    have hf_d : HasFDerivAt (fun w : Eucl n ↦ f (x₀ + w)) (fderiv ℝ f (x₀ + z)) z :=
      ((hf.differentiable one_ne_zero (x₀ + z)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).const_add x₀)).congr_fderiv (ContinuousLinearMap.comp_id _)
    dsimp only
    simp_rw [show ∀ i : Fin n, fderiv ℝ (G i) z (EuclideanSpace.single i 1) =
        euclidVec n (EuclideanSpace.single i 1) *
            fderiv ℝ (polyCauchyKernel n k) z (EuclideanSpace.single i 1) * f (x₀ + z) +
          euclidVec n (EuclideanSpace.single i 1) *
            (polyCauchyKernel n k z * fderiv ℝ f (x₀ + z) (EuclideanSpace.single i 1)) from
        fun i ↦ by
          let ei : Cl n := euclidVec n (EuclideanSpace.single i 1)
          let Lm := ContinuousLinearMap.mul ℝ (Cl n) ei
          have h1 : HasFDerivAt (fun w ↦ ei * polyCauchyKernel n k w)
              (Lm.comp (fderiv ℝ (polyCauchyKernel n k) z)) z :=
            Lm.hasFDerivAt.comp z hE.hasFDerivAt
          rw [(hasFDerivAt_mul_cl h1 hf_d).fderiv]; simp [Lm, ei, mul_assoc]]
    rw [Finset.sum_add_distrib, leftDirac_def, Finset.sum_mul]
  rw [← setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) hvol_eq, hdiv,
    setIntegral_congr_fun isClosed_frontier.measurableSet (g := fun _ ↦ (0 : Cl n)) fun z hz ↦ by
      rw [frontier_ball (0 : Eucl n) hR_pos.ne', mem_sphere_zero_iff_norm] at hz
      simp [G, image_eq_zero_of_notMem_tsupport (hR_x₀ z hz.ge)],
    integral_zero, zero_sub]
  congr 1; refine setIntegral_congr_fun isClosed_sphere.measurableSet fun z _ ↦ ?_
  have h := sum_smul_mul_euclidVec_single_mul (‖z‖⁻¹ • z) 1 (polyCauchyKernel n k z * f (x₀ + z))
  simp only [one_mul] at h; simpa [G, PiLp.smul_apply, smul_eq_mul, mul_assoc] using h

section TeodorescuLeftInverse

variable {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Eucl n)} {f : Eucl n → Cl n}
  (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hsupp : tsupport f ⊆ Ω)
include hn hf hfc hsupp

/-- First-order Teodorescu left-inverse identity: $D(T_{1,\Omega} f)(x) = f(x)$ for
$f \in C_c^1(\mathbb{R}^n, \mathbb{R}_{0,n})$ with $\mathrm{tsupport}\,f \subseteq \Omega$. -/
theorem leftDirac_euclidTeodorescu_one (x : Eucl n) :
    leftDirac n (euclidTeodorescu n 1 Ω f) x = f x := by
  obtain ⟨R, hR_pos, hR_x, hint, hdir⟩ :=
    leftDirac_euclidTeodorescu_eq_integral (k := 1) hn le_rfl hf hfc hsupp x
  have hlim_rhs := (tendsto_sphere_integral_homog_one hn 0
    (hf.continuous.comp (continuous_const.add continuous_id) : Continuous fun z ↦ f (x + z))
    (Φ := fun z ↦ euclidVec n (‖z‖⁻¹ • z) * polyCauchyKernel n 1 z)
    (fun hε u hu ↦ by
      simpa only [Nat.cast_one] using (polyCauchyKernel_mul_unit_homog (k := 1) hε hu).2)
    (fun u hu ↦ (polyCauchyKernel_one_mul_unit_eq hu).2)).neg
  simp only [sub_zero, Function.comp_apply] at hlim_rhs
  have huniq := tendsto_nhds_unique ((tendsto_setIntegral_sdiff_ball_nhdsGT hn 0 hint).congr' (by
    filter_upwards [Ioo_mem_nhdsGT hR_pos] with ε hε
    rw [← teodorescu_excised_identity (k := 1) hn hf x hε.1 hε.2 hR_x]
    refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun z hz ↦ ?_
    have h := leftDirac_polyCauchyKernel_one_sub (n := n) (x := -z) (y := 0)
      (by simpa using show z ≠ 0 from fun h0 ↦ hz.2 (h0 ▸ mem_ball_self hε.1))
    rw [leftDirac_comp_sub_left, sub_neg_eq_add, show (0 : Eucl n) + z = z from zero_add z] at h
    simp only [neg_eq_zero.mp h, zero_mul, zero_add])) hlim_rhs
  rw [neg_neg, add_zero] at huniq; exact hdir.trans huniq

/-- Higher-order Teodorescu step-down identity: $D(T_{k,\Omega} f)(x) = (T_{k-1,\Omega} f)(x)$ for
$k \ge 2$ ($n$ odd or $k < n$) and $f \in C_c^1$ with $\mathrm{tsupport}\,f \subseteq \Omega$. -/
theorem leftDirac_euclidTeodorescu_succ {k : ℕ} (hk : 2 ≤ k) (hnk : Odd n ∨ k < n) (x : Eucl n) :
    leftDirac n (euclidTeodorescu n k Ω f) x = euclidTeodorescu n (k - 1) Ω f x := by
  obtain ⟨R, hR_pos, hR_x, hint_sum, hdir⟩ :=
    leftDirac_euclidTeodorescu_eq_integral (k := k) hn (by omega) hf hfc hsupp x
  have hfx_cont : Continuous (fun z : Eucl n ↦ f (x + z)) :=
    hf.continuous.comp (continuous_const.add continuous_id)
  have hint_prev : IntegrableOn (fun z ↦ -(polyCauchyKernel n (k - 1) z * f (x + z)))
      (ball (0 : Eucl n) R) volume :=
    ((integrableOn_polyCauchyKernel_sub_mul_of_continuous hn (k := k - 1) (by omega)
      (Ω := ball (0 : Eucl n) R) isBounded_ball 0 hfx_cont).congr (ae_of_all _ fun z ↦ by simp)).neg
  have hlim_rhs := (tendsto_sphere_integral_homog hn (by omega) 0
    (continuousOn_polyCauchyKernel_mul_unit n k).2 hfx_cont
    (fun hε u hu ↦ (polyCauchyKernel_mul_unit_homog hε hu).2)).neg
  simp only [sub_zero, zero_pow (show k - 1 ≠ 0 by omega), zero_smul] at hlim_rhs
  have huniq := tendsto_nhds_unique ((tendsto_setIntegral_sdiff_ball_nhdsGT hn 0
      (hint_prev.add hint_sum)).congr' (by
    filter_upwards [Ioo_mem_nhdsGT hR_pos] with ε hε
    rw [← teodorescu_excised_identity (k := k) hn hf x hε.1 hε.2 hR_x]
    refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun z hz ↦ ?_
    have h := leftDirac_polyCauchyKernel_sub (n := n) hk hnk (x := -z) (y := 0)
      (by simpa using show z ≠ 0 from fun h0 ↦ hz.2 (h0 ▸ mem_ball_self hε.1))
    rw [leftDirac_comp_sub_left, sub_neg_eq_add, show (0 : Eucl n) + z = z from zero_add z] at h
    dsimp only [Pi.add_apply]; rw [neg_eq_iff_eq_neg.mp h, neg_mul])) hlim_rhs
  dsimp only [Pi.add_apply] at huniq
  rw [neg_zero, integral_add hint_prev hint_sum, integral_neg, ← hdir] at huniq
  rw [euclidTeodorescu_eq_setIntegral_ball_shift hsupp fun z hz ↦
    hR_x z (not_lt.mp (by simpa [mem_ball_zero_iff] using hz))]
  exact eq_of_sub_eq_zero (by rw [← huniq]; abel)

/-- Higher-order Teodorescu left-inverse identity: $(D^k(T_{k,\Omega} f))(x) = f(x)$ for $k \ge 1$
($n$ odd or $k < n$) and $f \in C_c^1$ with $\mathrm{tsupport}\,f \subseteq \Omega$. -/
theorem iterated_leftDirac_euclidTeodorescu_eq {k : ℕ} (hk : 1 ≤ k) (hnk : Odd n ∨ k < n)
    (x : Eucl n) : (leftDirac n)^[k] (euclidTeodorescu n k Ω f) x = f x := by
  induction k generalizing x with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using leftDirac_euclidTeodorescu_one hn hf hfc hsupp x
    | succ r =>
      rw [Function.iterate_succ_apply, show leftDirac n (euclidTeodorescu n (r + 1 + 1) Ω f) =
          euclidTeodorescu n (r + 1) Ω f from funext fun y ↦ by
        simpa [Nat.add_sub_cancel] using
          leftDirac_euclidTeodorescu_succ (k := r + 1 + 1) hn hf hfc hsupp (by omega) hnk y]
      exact ih (by omega) (hnk.imp id fun hlt ↦ by omega) x

end TeodorescuLeftInverse

end Teodorescu

end PaperLib.CliffordAlgebra

end
