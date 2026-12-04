/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.Vector.Basic
public import PaperLib.MeasureTheory.Covering.ApproximateDiff.FedererArea
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Analysis.Sobolev.W1p.InteriorMorrey
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Supercritical Sobolev Fréchet Differentiability, Lusin `(N)`, and Area Formula

Under standard Lean axioms, this module establishes the fine geometric-measure-theoretic
properties of supercritical vector-valued Sobolev deformations
$y \in W^{1,p}(\Omega; \mathbb{R}^n)$ ($n < p < \infty$) on an arbitrary open set
$\Omega \subseteq \mathbb{R}^n$:

1. **Weak Jacobian matrix, linear differential, and precise representative**:
   `PaperLib.NonlinearElasticity.jacobianMatrix`,
   `PaperLib.NonlinearElasticity.jacobianLin`, and
   `PaperLib.NonlinearElasticity.preciseRep`, with Frobenius norm and determinant bridges,
   almost-everywhere agreement with `W1pVec.value`, and interior continuity / local Morrey
   estimates on $\Omega$.
2. **Calderón–Cesari almost-everywhere classical Fréchet differentiability**:
   for $n < p < \infty$, $y^*$ is classically Fréchet differentiable (`HasFDerivAt`) at
   Lebesgue-almost every $x \in \Omega$ with derivative `jacobianLin y x`, hence
   approximately differentiable on $\Omega$ with `approxDeriv (preciseRep y) Ω =ᵐ
   jacobianLin y`.
3. **Marcus–Mizel Lusin condition `(N)`**:
   for $n < p < \infty$, `SatisfiesLusinN (preciseRep y) Ω` holds unconditionally on any
   open set $\Omega \subseteq \mathbb{R}^n$ via dyadic grid covering, interior Morrey oscillation
   control, bounded ball overlap, and discrete Hölder–Young summation.
4. **Supercritical Sobolev area formula and quasi-measure-preserving property**:
   both the nonnegative `lintegral` area formula and the Bochner `integral` change-of-variables
   formula for $y^*$ in terms of $|\det \nabla y(x)|$ and the Banach indicatrix
   `(preciseRep y ⁻¹' {v} ∩ Ω).encard`, together with null-preimage preservation and
   `Measure.QuasiMeasurePreserving` when $\det \nabla y \ne 0$ almost everywhere on $\Omega$.

## Main declarations

* `PaperLib.NonlinearElasticity.jacobianMatrix`, `PaperLib.NonlinearElasticity.jacobianLin`,
  `PaperLib.NonlinearElasticity.det_jacobianLin`,
  `PaperLib.NonlinearElasticity.frobenius_norm_jacobianMatrix`.
* `PaperLib.NonlinearElasticity.preciseRep`,
  `PaperLib.NonlinearElasticity.value_ae_eq_preciseRep`,
  `PaperLib.NonlinearElasticity.continuousOn_preciseRep`,
  `PaperLib.NonlinearElasticity.exists_dist_preciseRep_le`.
* `PaperLib.NonlinearElasticity.ae_hasFDerivAt_preciseRepresentative`,
  `PaperLib.NonlinearElasticity.ae_hasFDerivAt_preciseRep`,
  `PaperLib.NonlinearElasticity.ae_hasApproxDiffAtOn_preciseRep`,
  `PaperLib.NonlinearElasticity.approxDeriv_preciseRep_ae_eq`,
  `PaperLib.NonlinearElasticity.det_approxDeriv_preciseRep_ae_eq`.
* `PaperLib.NonlinearElasticity.satisfiesLusinN_preciseRep`.
* `PaperLib.NonlinearElasticity.lintegral_comp_preciseRep_mul_abs_det_jacobianMatrix`,
  `PaperLib.NonlinearElasticity.integrableOn_abs_det_jacobianMatrix_smul_iff`,
  `PaperLib.NonlinearElasticity.integral_comp_preciseRep_abs_det_jacobianMatrix_smul`,
  `PaperLib.NonlinearElasticity.volume_preimage_preciseRep_inter_eq_zero`,
  `PaperLib.NonlinearElasticity.quasiMeasurePreserving_indicator_preciseRep`.
-/

public section

noncomputable section

open Bornology Filter Function _root_.MeasureTheory Metric Module Set TopologicalSpace
open PaperLib _root_.TauCeti _root_.TauCeti.MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology

namespace PaperLib.NonlinearElasticity

/-! ### 1. Weak Jacobian Matrix, Linear Differential, and Vector Precise Representative -/

section JacobianAndPreciseRep

variable {n N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The weak Jacobian matrix $\nabla y(x) \in \mathbb{R}^{N \times n}$ of
$y \in W^{1,p}(\Omega; \mathbb{R}^N)$ at $x \in \mathbb{R}^n$, with $(i, j)$-entry equal to the
$j$-th component of the $i$-th row of `W1pVec.gradient y x`. -/
@[expose] def jacobianMatrix
    (y : W1pVec (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p N)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin N) (Fin n) ℝ :=
  Matrix.of fun i j ↦ W1pVec.gradient y x i j

/-- Definitional unfolding of `PaperLib.NonlinearElasticity.jacobianMatrix`. -/
theorem jacobianMatrix_def
    (y : W1pVec (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p N)
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix y x = Matrix.of fun i j ↦ W1pVec.gradient y x i j := rfl

/-- Entrywise evaluation of `PaperLib.NonlinearElasticity.jacobianMatrix`. -/
@[simp, grind =]
theorem jacobianMatrix_apply
    (y : W1pVec (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p N)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin N) (j : Fin n) :
    jacobianMatrix y x i j = W1pVec.gradient y x i j := rfl

/-- Almost everywhere on $\Omega$, the $(i, j)$-entry of `jacobianMatrix y x` agrees with
the $j$-th coordinate of the scalar weak gradient `W1p.gradient (y i) x`. -/
theorem jacobianMatrix_apply_ae
    (y : W1pVec (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p N) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∀ (i : Fin N) (j : Fin n), jacobianMatrix y x i j = W1p.gradient (y i) x j := by
  filter_upwards [W1pVec.gradient_apply_ae y] with x hx i j
  rw [jacobianMatrix_apply, hx i]

open scoped Matrix.Norms.Frobenius in
/-- The Frobenius norm of `jacobianMatrix y x` equals the $\ell^2$ norm of
`W1pVec.gradient y x`. -/
theorem frobenius_norm_jacobianMatrix
    (y : W1pVec (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p N)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖jacobianMatrix y x‖ = ‖W1pVec.gradient y x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  have hsq : ‖jacobianMatrix y x‖ ^ 2 =
      ∑ i : Fin N, ∑ j : Fin n, ‖jacobianMatrix y x i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp
  rw [hsq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

/-- The weak Jacobian continuous linear map
$D_{\mathrm{lin}} y(x) : \mathbb{R}^n \toL[\mathbb{R}] \mathbb{R}^N$ induced by
`jacobianMatrix y x` via `Matrix.toEuclideanLin`. -/
@[expose] def jacobianLin
    (y : W1pVec (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p N)
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (jacobianMatrix y x).toEuclideanLin.toContinuousLinearMap

/-- Definitional unfolding of `PaperLib.NonlinearElasticity.jacobianLin`. -/
theorem jacobianLin_def
    (y : W1pVec (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p N)
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianLin y x =
      (jacobianMatrix y x).toEuclideanLin.toContinuousLinearMap := rfl

/-- Coordinatewise action of `PaperLib.NonlinearElasticity.jacobianLin`: its $i$-th component
is the Euclidean inner product $\langle (Dy(x))_i, h \rangle_{\mathbb{R}}$. -/
@[simp, grind =]
theorem jacobianLin_apply_coord
    (y : W1pVec (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p N)
    (x h : EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    jacobianLin y x h i = ⟪W1pVec.gradient y x i, h⟫_ℝ := by
  simp only [jacobianLin, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, jacobianMatrix_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- On square Jacobians ($N = n$), the linear-map determinant of `jacobianLin y x` equals
the matrix determinant `(jacobianMatrix y x).det`. -/
@[simp, grind =]
theorem det_jacobianLin
    (y : W1pVec (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (jacobianLin y x).det = (jacobianMatrix y x).det := by
  change LinearMap.det (jacobianMatrix y x).toEuclideanLin = _
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

end JacobianAndPreciseRep

section VectorPreciseRep

/-- The componentwise precise representative $y^* : \mathbb{R}^n \to \mathbb{R}^N$ of a
vector-valued Sobolev map $y \in W^{1,p}(\Omega; \mathbb{R}^N)$, defined at each coordinate
$i \in \mathrm{Fin}\,N$ as `preciseRepresentative volume (W1p.value (y i)) x`. -/
@[expose] def preciseRep {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [OpensMeasurableSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ}
    (y : W1pVec mu Omega p N) (x : E) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦ preciseRepresentative mu (W1p.value (y i)) x

/-- Definitional unfolding of `PaperLib.NonlinearElasticity.preciseRep`. -/
theorem preciseRep_def {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [OpensMeasurableSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ}
    (y : W1pVec mu Omega p N) (x : E) :
    preciseRep y x =
      WithLp.toLp 2 fun i : Fin N ↦ preciseRepresentative mu (W1p.value (y i)) x := rfl

/-- Coordinatewise evaluation of `PaperLib.NonlinearElasticity.preciseRep`. -/
@[simp, grind =]
theorem preciseRep_apply {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [OpensMeasurableSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ}
    (y : W1pVec mu Omega p N) (x : E) (i : Fin N) :
    preciseRep y x i = preciseRepresentative mu (W1p.value (y i)) x := rfl

/-- Almost everywhere on $\Omega$, `W1pVec.value y` agrees with `preciseRep y`. -/
theorem value_ae_eq_preciseRep {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ}
    (y : W1pVec mu Omega p N) :
    W1pVec.value y =ᵐ[mu.restrict Omega] preciseRep y := by
  have hcoord : ∀ i : Fin N,
      W1p.value (y i) =ᵐ[mu.restrict Omega] preciseRepresentative mu (W1p.value (y i)) :=
    fun i ↦ W1p.ae_eq_preciseRepresentative (y i)
  filter_upwards [W1pVec.value_apply_ae y, ae_all_iff.2 hcoord] with x hx hpr
  ext i
  rw [hx i, hpr i, preciseRep_apply]

/-- If `y : W1pVec mu Omega p N` agrees almost everywhere on $\Omega$ with a continuous map
`g : E → EuclideanSpace ℝ (Fin N)`, then `preciseRep y` agrees with `g` at every point of
$\Omega$. -/
theorem eqOn_preciseRep_of_continuousOn {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ}
    (y : W1pVec mu Omega p N) {g : E → EuclideanSpace ℝ (Fin N)}
    (h : W1pVec.value y =ᵐ[mu.restrict Omega] g) (hg : ContinuousOn g Omega) :
    EqOn (preciseRep y) g Omega := by
  intro x hx
  ext i
  have hgi : ContinuousOn (fun z ↦ g z i) Omega :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hg
  have haei : W1p.value (y i) =ᵐ[mu.restrict Omega] fun z ↦ g z i := by
    filter_upwards [W1pVec.value_apply_ae y, h] with z hz1 hz2
    rw [← hz1 i, hz2]
  exact eqOn_preciseRepresentative_of_continuousOn Omega.isOpen
    (W1p.hasWeakFDerivOn (y i)).locallyIntegrableOn haei hgi hx

/-- For $\dim E < p \le \infty$, the vector precise representative `preciseRep y` is
continuous on $\Omega$. -/
theorem continuousOn_preciseRep {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ}
    (hp : (finrank ℝ E : ℝ≥0∞) < p) (y : W1pVec mu Omega p N) :
    ContinuousOn (preciseRep y) Omega := by
  change ContinuousOn
    (WithLp.toLp 2 ∘ fun x (i : Fin N) ↦ preciseRepresentative mu (W1p.value (y i)) x) Omega
  exact (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).comp_continuousOn
    (continuousOn_pi.2 fun i ↦ W1p.continuousOn_preciseRepresentative hp (y i))

/-- **Vector-valued local Morrey inequality**: for $\dim E < p \le \infty$, there exists $C > 0$
depending only on $E$, $\mu$, $p$, and $N$ such that whenever
$\overline{B(x, 2\,\mathrm{dist}(x, z))} \subseteq \Omega$,
$\mathrm{dist}(y^*(x), y^*(z)) \le C\,\|Dy\|_{L^p(B(x, 2\,\mathrm{dist}(x, z)))}\,
\mathrm{dist}(x, z)^{1 - \dim E / p}$. -/
theorem exists_dist_preciseRep_le {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)] (N : ℕ)
    (hp : (finrank ℝ E : ℝ≥0∞) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Omega : Opens E} (y : W1pVec mu Omega p N) {x z : E},
      closedBall x (2 * dist x z) ⊆ (Omega : Set E) →
        dist (preciseRep y x) (preciseRep y z) ≤
          C * (eLpNorm (W1pVec.gradient y) p (mu.restrict (ball x (2 * dist x z)))).toReal *
            dist x z ^ (((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal : ℝ) := by
  obtain ⟨C₀, hC₀, hdist₀⟩ := W1p.exists_dist_preciseRepresentative_le (mu := mu) hp
  refine ⟨C₀ * (N + 1 : ℝ), by positivity, fun {Omega} y x z hxz ↦ ?_⟩
  set B := ball x (2 * dist x z)
  set α : ℝ := (((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal : ℝ)
  have hBΩ : B ⊆ (Omega : Set E) := ball_subset_closedBall.trans hxz
  have hcoord_le : ∀ i : Fin N,
      (eLpNorm (W1p.gradient (y i)) p (mu.restrict B)).toReal ≤
        (eLpNorm (W1pVec.gradient y) p (mu.restrict B)).toReal := fun i ↦ by
    have hgrad_fin : eLpNorm (W1pVec.gradient y) p (mu.restrict B) ≠ ⊤ :=
      ((eLpNorm_mono_measure _ (Measure.restrict_mono hBΩ le_rfl)).trans_lt
        (Lp.eLpNorm_lt_top _)).ne
    have hmeas_i : AEStronglyMeasurable (W1p.gradient (y i)) (mu.restrict B) :=
      (Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_mono hBΩ le_rfl)
    have hae : ∀ᵐ w ∂mu.restrict B, ‖W1p.gradient (y i) w‖ ≤ 1 * ‖W1pVec.gradient y w‖ := by
      filter_upwards [ae_mono (Measure.restrict_mono hBΩ le_rfl) (W1pVec.gradient_apply_ae y)]
        with w hw
      rw [one_mul, ← hw i]
      exact PiLp.norm_apply_le (W1pVec.gradient y w) i
    have hle := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas_i hae p
    rw [ENNReal.ofReal_one, one_mul] at hle
    exact ENNReal.toReal_mono hgrad_fin hle
  have hnorm_sum : ∀ v : EuclideanSpace ℝ (Fin N), ‖v‖ ≤ ∑ i : Fin N, ‖v i‖ := fun v ↦ by
    refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun i _ ↦ norm_nonneg (v i))
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg (v i)
  calc dist (preciseRep y x) (preciseRep y z)
      = ‖preciseRep y x - preciseRep y z‖ := dist_eq_norm _ _
    _ ≤ ∑ i : Fin N, ‖(preciseRep y x - preciseRep y z) i‖ := hnorm_sum _
    _ = ∑ i : Fin N, dist (preciseRepresentative mu (W1p.value (y i)) x)
          (preciseRepresentative mu (W1p.value (y i)) z) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [PiLp.sub_apply, ← dist_eq_norm, preciseRep_apply, preciseRep_apply]
    _ ≤ ∑ _i : Fin N, C₀ * (eLpNorm (W1pVec.gradient y) p (mu.restrict B)).toReal *
          dist x z ^ α := by
        refine Finset.sum_le_sum fun i _ ↦ (hdist₀ (y i) hxz).trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hcoord_le i) hC₀.le) (by positivity)
    _ = (N : ℝ) * (C₀ * (eLpNorm (W1pVec.gradient y) p (mu.restrict B)).toReal *
          dist x z ^ α) := by simp
    _ ≤ C₀ * (N + 1 : ℝ) * (eLpNorm (W1pVec.gradient y) p (mu.restrict B)).toReal *
          dist x z ^ α := by
        have hnn : 0 ≤ C₀ * (eLpNorm (W1pVec.gradient y) p (mu.restrict B)).toReal *
            dist x z ^ α := by positivity
        nlinarith

end VectorPreciseRep

end PaperLib.NonlinearElasticity

/-! ### 2. Calderón–Cesari Almost-Everywhere Classical Fréchet Differentiability -/

namespace PaperLib.NonlinearElasticity

section CalderonCesariFrechetScalar

/-- $L^p$-Lebesgue differentiation along concentric open balls: for any finite $1 \le p < \infty$
and $g \in L^p(\mu; E)$ on a finite-dimensional real normed space $E$ with additive Haar measure
$\mu$, at $\mu$-almost every $x \in E$ the $p$-th power mean oscillation
$\fint_{B(x, r)} \|g(w) - g(x)\|_e^p\,d\mu(w) \to 0$ as $r \to 0^+$. -/
private lemma ae_tendsto_setLAverage_ball_enorm_sub_rpow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {g : E → E} (hg : MemLp g p mu) :
    ∀ᵐ x ∂mu,
      Tendsto (fun r : ℝ ↦ ⨍⁻ w in ball x r, ‖g w - g x‖ₑ ^ p.toReal ∂mu) (𝓝[>] 0) (𝓝 0) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hptop
  -- Exhaust by open balls `ball 0 (m + 1)` so `g - const` is integrable in `p`-th power on each.
  suffices hball_loc : ∀ m : ℕ, ∀ᵐ x ∂mu, x ∈ ball (0 : E) (m + 1 : ℝ) →
      Tendsto (fun r : ℝ ↦ ⨍⁻ w in ball x r, ‖g w - g x‖ₑ ^ p.toReal ∂mu) (𝓝[>] 0) (𝓝 0) by
    filter_upwards [ae_all_iff.2 hball_loc] with x hx
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    exact hx m (mem_ball_zero_iff.2 (hm.trans (by linarith)))
  intro m
  set B_m : Set E := ball (0 : E) (m + 1 : ℝ)
  have hBm_open : IsOpen B_m := isOpen_ball
  have hBm_meas : MeasurableSet B_m := isOpen_ball.measurableSet
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq E
  let fq : ℕ → E → ℝ≥0∞ := fun k w ↦ B_m.indicator (fun w ↦ ‖g w - q k‖ₑ ^ p.toReal) w
  have hfq_aem : ∀ k, AEMeasurable (fq k) mu := fun k ↦
    ((hg.aestronglyMeasurable.sub aestronglyMeasurable_const).eNorm.pow_const p.toReal).indicator
      hBm_meas
  have hfq_fin : ∀ k, ∫⁻ w, fq k w ∂mu ≠ ⊤ := fun k ↦ by
    rw [lintegral_indicator hBm_meas]
    let _ : IsFiniteMeasure (mu.restrict B_m) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hconst : MemLp (fun _ : E ↦ q k) p (mu.restrict B_m) := memLp_const (q k)
    have hsub : MemLp (fun w ↦ g w - q k) p (mu.restrict B_m) := hg.restrict B_m |>.sub hconst
    have hlt := hsub.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hp1).ne' hptop
      hsub.aestronglyMeasurable] at hlt
    exact ((ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hp_pos)).1 hlt).ne
  have hae_q : ∀ k : ℕ, ∀ᵐ x ∂mu,
      Tendsto (fun r : ℝ ↦ ⨍⁻ w in ball x r, fq k w ∂mu) (𝓝[>] 0) (𝓝 (fq k x)) :=
    fun k ↦ Measure.ae_tendsto_setLAverage_ball mu (hfq_aem k) (hfq_fin k)
  filter_upwards [ae_all_iff.2 hae_q] with x hx hxB
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set C_p : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ p.toReal)
  have hCp_pos : 0 < C_p := ENNReal.ofReal_pos.2 (by positivity)
  have hCp_ne_top : C_p ≠ ⊤ := ENNReal.ofReal_ne_top
  have h3Cp_ne_zero : (3 : ℝ≥0∞) * C_p ≠ 0 := mul_ne_zero (by norm_num) hCp_pos.ne'
  have h3Cp_ne_top : (3 : ℝ≥0∞) * C_p ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hCp_ne_top
  set ε' : ℝ≥0∞ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_ne_top : ε' ≠ ⊤ := (min_le_right ε 1).trans_lt ENNReal.one_lt_top |>.ne
  have hdiv_pos : 0 < (ε' / (3 * C_p)).toReal :=
    ENNReal.toReal_pos (ENNReal.div_ne_zero.2 ⟨hε'_pos.ne', h3Cp_ne_top⟩)
      (ENNReal.div_lt_top hε'_ne_top h3Cp_ne_zero).ne
  set δ_q : ℝ := ((ε' / (3 * C_p)).toReal) ^ (1 / p.toReal)
  have hδ_q_pos : 0 < δ_q := Real.rpow_pos_of_pos hdiv_pos _
  obtain ⟨_, ⟨k, rfl⟩, hxk⟩ := Metric.mem_closure_iff.1 (hq_dense (g x)) δ_q hδ_q_pos
  have hdist_p : ‖q k - g x‖ₑ ^ p.toReal ≤ ε' / (3 * C_p) := by
    rw [← eDist_eq_eNorm_sub, edist_dist, dist_comm]
    have hle : dist (g x) (q k) ^ p.toReal ≤ δ_q ^ p.toReal :=
      Real.rpow_le_rpow dist_nonneg hxk.le hp_pos.le
    have hδp : δ_q ^ p.toReal = (ε' / (3 * C_p)).toReal := by
      simp only [δ_q]
      rw [← Real.rpow_mul hdiv_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp_pos.le]
    exact (ENNReal.ofReal_le_ofReal (hle.trans_eq hδp)).trans ENNReal.ofReal_toReal_le
  have hfq_x : fq k x = ‖g x - q k‖ₑ ^ p.toReal := by
    simp only [fq, indicator_of_mem hxB]
  have hfq_x_le : fq k x ≤ ε' / (3 * C_p) := by
    rw [hfq_x, ← eDist_eq_eNorm_sub, edist_comm, eDist_eq_eNorm_sub]
    exact hdist_p
  have hlim_k := hx k
  have hev_nhds : ∀ᶠ r : ℝ in 𝓝[>] 0, ball x r ⊆ B_m := by
    obtain ⟨ρ, hρ_pos, hρB⟩ := Metric.isOpen_iff.1 hBm_open x hxB
    filter_upwards [Ioo_mem_nhdsGT hρ_pos] with r hr
    exact (ball_subset_ball hr.2.le).trans hρB
  have hlim_lt : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ⨍⁻ w in ball x r, fq k w ∂mu < fq k x + ε' / (3 * C_p) := by
    refine hlim_k.eventually (gt_mem_nhds ?_)
    exact ENNReal.lt_add_right
      (hfq_x_le.trans_lt (ENNReal.div_lt_top hε'_ne_top h3Cp_ne_zero)).ne
      (ENNReal.div_ne_zero.2 ⟨hε'_pos.ne', h3Cp_ne_top⟩)
  filter_upwards [hev_nhds, hlim_lt, self_mem_nhdsWithin] with r hrB hr_lt hr_pos
  have hpw : ∀ w ∈ ball x r,
      ‖g w - g x‖ₑ ^ p.toReal ≤ C_p * fq k w + C_p * (‖q k - g x‖ₑ ^ p.toReal) := by
    intro w hw
    have hwB : w ∈ B_m := hrB hw
    have htri : ‖g w - g x‖ₑ ≤ ‖g w - q k‖ₑ + ‖q k - g x‖ₑ := by
      simpa [sub_add_sub_cancel] using eNorm_add_le (g w - q k) (q k - g x)
    calc ‖g w - g x‖ₑ ^ p.toReal
        ≤ (‖g w - q k‖ₑ + ‖q k - g x‖ₑ) ^ p.toReal :=
          ENNReal.rpow_le_rpow htri hp_pos.le
      _ ≤ (2 * max ‖g w - q k‖ₑ ‖q k - g x‖ₑ) ^ p.toReal := by
          refine ENNReal.rpow_le_rpow ?_ hp_pos.le
          rw [two_mul]
          exact add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = C_p * (max ‖g w - q k‖ₑ ‖q k - g x‖ₑ) ^ p.toReal := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
          congr 1
          rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos two_pos]
      _ ≤ C_p * (‖g w - q k‖ₑ ^ p.toReal + ‖q k - g x‖ₑ ^ p.toReal) := by
          gcongr
          rcases le_total ‖g w - q k‖ₑ ‖q k - g x‖ₑ with hle | hle
          · rw [max_eq_right hle]; exact le_add_left le_rfl
          · rw [max_eq_left hle]; exact le_add_right le_rfl
      _ = C_p * fq k w + C_p * ‖q k - g x‖ₑ ^ p.toReal := by
          rw [mul_add]; simp only [fq, indicator_of_mem hwB]
  have hball_pos : 0 < mu (ball x r) := measure_ball_pos mu x hr_pos
  have hball_fin : mu (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  have hcancel : C_p * (ε' / (3 * C_p)) = ε' / 3 := by
    rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr hCp_pos.ne'),
      ← mul_assoc, mul_comm C_p ε', mul_assoc ε' C_p _,
      ← mul_assoc C_p _ _, mul_comm C_p _, mul_assoc,
      ENNReal.mul_inv_cancel hCp_pos.ne' hCp_ne_top, mul_one, ← div_eq_mul_inv]
  calc ⨍⁻ w in ball x r, ‖g w - g x‖ₑ ^ p.toReal ∂mu
      = (∫⁻ w in ball x r, ‖g w - g x‖ₑ ^ p.toReal ∂mu) / mu (ball x r) :=
        setLAverage_eq _ _ _
    _ ≤ (∫⁻ w in ball x r, (C_p * fq k w + C_p * ‖q k - g x‖ₑ ^ p.toReal) ∂mu) / mu (ball x r) :=
        ENNReal.div_le_div_right
          (lintegral_mono_ae (ae_restrict_mem isOpen_ball.measurableSet |>.mono hpw)) _
    _ = C_p * (⨍⁻ w in ball x r, fq k w ∂mu) + C_p * ‖q k - g x‖ₑ ^ p.toReal := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul'' _ (hfq_aem k).restrict,
          lintegral_const, Measure.restrict_apply_univ, ENNReal.add_div,
          mul_div_assoc, ← setLAverage_eq,
          ENNReal.mul_div_cancel_right hball_pos.ne' hball_fin]
    _ ≤ C_p * (fq k x + ε' / (3 * C_p)) + C_p * (ε' / (3 * C_p)) :=
        add_le_add (mul_le_mul_of_nonneg_left hr_lt.le zero_le)
          (mul_le_mul_of_nonneg_left hdist_p zero_le)
    _ ≤ C_p * (ε' / (3 * C_p) + ε' / (3 * C_p)) + C_p * (ε' / (3 * C_p)) :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add hfq_x_le le_rfl) zero_le) le_rfl
    _ = ε' := by
        rw [mul_add, hcancel, add_assoc, ← add_assoc, ← ENNReal.add_div, ← ENNReal.add_div]
        have : ε' + ε' + ε' = 3 * ε' := by ring
        rw [this, mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
    _ ≤ ε := min_le_left _ _

/-- **Calderón–Cesari Theorem (Scalar Version)**: for $\dim E < p < \infty$ on a finite-dimensional
real inner product space $E$ with additive Haar measure $\mu$ and open $\Omega \subseteq E$, the
precise representative of every $u \in W^{1,p}(\Omega)$ is classically Fréchet differentiable at
$\mu$-almost every $x \in \Omega$ with derivative `innerSL ℝ (W1p.gradient u x)`. -/
theorem ae_hasFDerivAt_preciseRepresentative {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : (finrank ℝ E : ℝ≥0∞) < p) (hptop : p ≠ ⊤) (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      HasFDerivAt (preciseRepresentative mu (W1p.value u)) (innerSL ℝ (W1p.gradient u x)) x := by
  rcases eq_or_ne (finrank ℝ E) 0 with hn0 | _
  · have hsub : Subsingleton E := finrank_zero_iff.1 hn0
    filter_upwards with x
    have hconst : preciseRepresentative mu (W1p.value u) =
        fun _ ↦ preciseRepresentative mu (W1p.value u) x :=
      funext fun z ↦ congrArg _ (Subsingleton.elim z x)
    have hL0 : innerSL ℝ (W1p.gradient u x) = 0 := by
      ext v; rw [Subsingleton.elim v 0, map_zero, zero_apply]
    rw [hconst, hL0]
    exact hasFDerivAt_const _ x
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (pos_of_gt hp).ne' hptop
  obtain ⟨C_mor, hC_mor, hMor⟩ := W1p.exists_dist_preciseRepresentative_le (mu := mu) hp
  -- Extend `W1p.gradient u` by `0` outside `Ω` to get a global `L^p(μ; E)` vector field `G`.
  let G : E → E := (Omega : Set E).indicator (W1p.gradient u)
  have hG_memLp : MemLp G p mu :=
    (memLp_indicator_iff_restrict Omega.isOpen.measurableSet.nullMeasurableSet).2
      (Lp.memLp (W1p.gradient u))
  have hLeb := ae_tendsto_setLAverage_ball_enorm_sub_rpow mu Fact.out hptop hG_memLp
  rw [ae_restrict_iff' Omega.isOpen.measurableSet]
  filter_upwards [hLeb] with x hx_leb hxΩ
  have hxG : G x = W1p.gradient u x := indicator_of_mem hxΩ _
  obtain ⟨R, hR_pos, hRΩ⟩ := Metric.isOpen_iff.1 Omega.isOpen x hxΩ
  set B_x : Opens E := ⟨ball x R, isOpen_ball⟩
  have hBx_le : B_x ≤ Omega := hRΩ
  have hBx_bdd : IsBounded (B_x : Set E) := isBounded_ball
  let ℓ : StrongDual ℝ E := innerSL ℝ (W1p.gradient u x)
  obtain ⟨L_sob, hL_val, hL_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := mu) (Omega := B_x) (p := p)
      hBx_bdd ℓ
  have hdual_symm : (InnerProductSpace.toDual ℝ E).symm ℓ = W1p.gradient u x := by
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [LinearIsometryEquiv.apply_symm_apply]; rfl
  let w_sob : W1p mu B_x p := W1p.restrictL hBx_le u - L_sob
  have hw_pr : ∀ z ∈ ball x R,
      preciseRepresentative mu (W1p.value w_sob) z =
        preciseRepresentative mu (W1p.value u) z - ℓ z := by
    intro z hz
    have hcont_sub : ContinuousOn (fun y ↦ preciseRepresentative mu (W1p.value u) y - ℓ y)
        (ball x R) :=
      ((W1p.continuousOn_preciseRepresentative hp u).mono hRΩ).sub ℓ.continuous.continuousOn
    have hae_sub : W1p.value w_sob =ᵐ[mu.restrict (ball x R)]
        fun y ↦ preciseRepresentative mu (W1p.value u) y - ℓ y := by
      have hu_ae : W1p.value (W1p.restrictL hBx_le u) =ᵐ[mu.restrict B_x]
          preciseRepresentative mu (W1p.value u) :=
        (W1p.value_restrictL_ae hBx_le u).trans
          (ae_mono (Measure.restrict_mono hRΩ le_rfl) (W1p.ae_eq_preciseRepresentative u))
      filter_upwards [W1p.value_sub_ae (W1p.restrictL hBx_le u) L_sob, hu_ae, hL_val]
        with y hy1 hy2 hy3
      rw [hy1, Pi.sub_apply, hy2, hy3]
    exact eqOn_preciseRepresentative_of_continuousOn isOpen_ball
      (W1p.hasWeakFDerivOn w_sob).locallyIntegrableOn hae_sub hcont_sub hz
  have hw_grad_ae : W1p.gradient w_sob =ᵐ[mu.restrict (ball x R)]
      fun y ↦ G y - G x := by
    have hu_g : W1p.gradient (W1p.restrictL hBx_le u) =ᵐ[mu.restrict B_x] W1p.gradient u :=
      W1p.gradient_restrictL_ae hBx_le u
    filter_upwards [Lp.coeFn_sub (W1p.gradient (W1p.restrictL hBx_le u)) (W1p.gradient L_sob),
      hu_g, hL_grad, ae_restrict_mem isOpen_ball.measurableSet] with y hy1 hy2 hy3 hyB
    rw [W1p.gradient_sub, hy1, Pi.sub_apply, hy2, hy3, hdual_symm, hxG]
    simp only [G, indicator_of_mem (hRΩ hyB)]
  set ω : ℝ := mu.real (ball (0 : E) 1)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos mu 0 one_pos).ne' measure_ball_lt_top.ne
  set α : ℝ := (((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal : ℝ)
  have hα_eq : α = 1 - (finrank ℝ E : ℝ) / p.toReal := by
    dsimp [α]
    have hdiv_le : (finrank ℝ E : ℝ≥0∞) / p ≤ 1 :=
      ENNReal.div_le_of_le_mul (by simpa using hp.le)
    rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_sub_of_le hdiv_le ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_div, ENNReal.toReal_natCast]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc_pos
  set K_const : ℝ := C_mor * ω ^ (1 / p.toReal) * (2 : ℝ) ^ ((finrank ℝ E : ℝ) / p.toReal)
  have hK_pos : 0 < K_const := by positivity
  set δ_avg : ℝ := (c / K_const) ^ p.toReal
  have hδ_avg_pos : 0 < δ_avg := Real.rpow_pos_of_pos (div_pos hc_pos hK_pos) _
  have hev_avg : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ⨍⁻ w in ball x r, ‖G w - G x‖ₑ ^ p.toReal ∂mu < ENNReal.ofReal δ_avg :=
    hx_leb.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ_avg_pos))
  obtain ⟨r₀, hr₀_pos, hr₀_spec⟩ := Metric.mem_nhdsWithin_iff.1 hev_avg
  set δ : ℝ := min (R / 4) (r₀ / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ_pos] with h hh
  rw [mem_ball_zero_iff] at hh
  by_cases hh0 : h = 0
  · subst hh0; simp
  have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.2 hh0
  set r : ℝ := 2 * ‖h‖
  have hr_pos : 0 < r := by positivity
  have hr_lt_R : r < R / 2 := by
    have := hh.trans_le (min_le_left _ _); linarith
  have hr_lt_r₀ : r < r₀ := by
    have := hh.trans_le (min_le_right _ _); linarith
  have hdist_xh : dist x (x + h) = ‖h‖ := by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
  have hxh_mem : x + h ∈ ball x R := by
    rw [mem_ball, dist_comm, hdist_xh]; linarith
  have hx_mem : x ∈ ball x R := mem_ball_self hR_pos
  have hcb_sub : closedBall x (2 * dist x (x + h)) ⊆ (B_x : Set E) := by
    rw [hdist_xh]
    exact closedBall_subset_ball (by linarith)
  have hmor_step := hMor w_sob hcb_sub
  rw [hw_pr x hx_mem, hw_pr (x + h) hxh_mem, hdist_xh] at hmor_step
  have hdiff_eq :
      dist (preciseRepresentative mu (W1p.value u) x - ℓ x)
          (preciseRepresentative mu (W1p.value u) (x + h) - ℓ (x + h)) =
        ‖preciseRepresentative mu (W1p.value u) (x + h) -
          preciseRepresentative mu (W1p.value u) x - ℓ h‖ := by
    rw [dist_comm, dist_eq_norm, map_add]
    congr 1; abel
  rw [hdiff_eq] at hmor_step
  have heLp_eq :
      eLpNorm (W1p.gradient w_sob) p (mu.restrict (ball x r)) =
        (∫⁻ w in ball x r, ‖G w - G x‖ₑ ^ p.toReal ∂mu) ^ (1 / p.toReal) := by
    have hsub_r : ball x r ⊆ ball x R := ball_subset_ball (by linarith)
    have hae_r : W1p.gradient w_sob =ᵐ[mu.restrict (ball x r)] fun w ↦ G w - G x :=
      ae_mono (Measure.restrict_mono hsub_r le_rfl) hw_grad_ae
    have haesm_sub : AEStronglyMeasurable (fun w ↦ G w - G x) (mu.restrict (ball x r)) :=
      (hG_memLp.aestronglyMeasurable.sub aestronglyMeasurable_const).restrict
    rw [eLpNorm_congr_ae hae_r,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (pos_of_gt hp).ne' hptop haesm_sub]
  have havg_lt : ⨍⁻ w in ball x r, ‖G w - G x‖ₑ ^ p.toReal ∂mu < ENNReal.ofReal δ_avg :=
    hr₀_spec ⟨by rw [mem_ball_zero_iff, Real.norm_of_nonneg hr_pos.le]; exact hr_lt_r₀, hr_pos⟩
  have hball_vol_pos : 0 < mu (ball x r) := measure_ball_pos mu x hr_pos
  have hball_vol_fin : mu (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  have hlint_le :
      ∫⁻ w in ball x r, ‖G w - G x‖ₑ ^ p.toReal ∂mu ≤
        ENNReal.ofReal δ_avg * mu (ball x r) := by
    rw [setLAverage_eq] at havg_lt
    exact (ENNReal.div_le_iff_le_mul (Or.inl hball_vol_pos.ne') (Or.inl hball_vol_fin)).1
      havg_lt.le
  have htoReal_le :
      (eLpNorm (W1p.gradient w_sob) p (mu.restrict (ball x r))).toReal ≤
        (c / K_const) * ω ^ (1 / p.toReal) * r ^ ((finrank ℝ E : ℝ) / p.toReal) := by
    rw [heLp_eq, ← ENNReal.toReal_rpow]
    have hprod_ne_top : ENNReal.ofReal δ_avg * mu (ball x r) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hball_vol_fin
    have h1 : (∫⁻ w in ball x r, ‖G w - G x‖ₑ ^ p.toReal ∂mu).toReal ≤
        δ_avg * (r ^ finrank ℝ E * ω) := by
      refine (ENNReal.toReal_mono hprod_ne_top hlint_le).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ_avg_pos.le,
        ← measureReal_def, mu.addHaar_real_ball_of_pos x hr_pos]
    have hpow := Real.rpow_le_rpow ENNReal.toReal_nonneg h1 (one_div_nonneg.2 hp_pos.le)
    refine hpow.trans_eq ?_
    rw [Real.mul_rpow hδ_avg_pos.le (by positivity),
      Real.mul_rpow (pow_nonneg hr_pos.le _) hω_pos.le]
    have hδ_root : δ_avg ^ (1 / p.toReal) = c / K_const := by
      simp only [δ_avg]
      rw [← Real.rpow_mul (div_nonneg hc_pos.le hK_pos.le), mul_one_div_cancel hp_pos.ne',
        Real.rpow_one]
    have hr_root : (r ^ finrank ℝ E) ^ (1 / p.toReal) = r ^ ((finrank ℝ E : ℝ) / p.toReal) := by
      rw [← Real.rpow_natCast r, ← Real.rpow_mul hr_pos.le, mul_one_div]
    rw [hδ_root, hr_root]
    ring
  calc ‖preciseRepresentative mu (W1p.value u) (x + h) -
          preciseRepresentative mu (W1p.value u) x - ℓ h‖
      ≤ C_mor * (eLpNorm (W1p.gradient w_sob) p (mu.restrict (ball x r))).toReal *
          ‖h‖ ^ α := hmor_step
    _ ≤ C_mor * ((c / K_const) * ω ^ (1 / p.toReal) * r ^ ((finrank ℝ E : ℝ) / p.toReal)) *
          ‖h‖ ^ α :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htoReal_le hC_mor.le) (by positivity)
    _ = c * ‖h‖ := by
        have hr_pow : r ^ ((finrank ℝ E : ℝ) / p.toReal) =
            (2 : ℝ) ^ ((finrank ℝ E : ℝ) / p.toReal) * ‖h‖ ^ ((finrank ℝ E : ℝ) / p.toReal) := by
          simp only [r]
          exact Real.mul_rpow two_pos.le (norm_nonneg h)
        rw [hr_pow, hα_eq]
        have hh_comb : ‖h‖ ^ ((finrank ℝ E : ℝ) / p.toReal) *
            ‖h‖ ^ (1 - (finrank ℝ E : ℝ) / p.toReal) = ‖h‖ := by
          rw [← Real.rpow_add hnorm_pos, add_sub_cancel, Real.rpow_one]
        calc C_mor * (c / K_const * ω ^ (1 / p.toReal) *
              ((2 : ℝ) ^ ((finrank ℝ E : ℝ) / p.toReal) *
                ‖h‖ ^ ((finrank ℝ E : ℝ) / p.toReal))) *
              ‖h‖ ^ (1 - (finrank ℝ E : ℝ) / p.toReal)
            = (c / K_const) * K_const *
                (‖h‖ ^ ((finrank ℝ E : ℝ) / p.toReal) *
                  ‖h‖ ^ (1 - (finrank ℝ E : ℝ) / p.toReal)) := by
              simp only [K_const]; ring
          _ = c * ‖h‖ := by rw [div_mul_cancel₀ c hK_pos.ne', hh_comb]

end CalderonCesariFrechetScalar

end PaperLib.NonlinearElasticity

namespace PaperLib.NonlinearElasticity

section CalderonCesariFrechet

/-- **Calderón–Cesari Theorem (Vector Version)**: for $n < p < \infty$ on an open set
$\Omega \subseteq \mathbb{R}^n$, the vector precise representative `preciseRep y` of every
$y \in W^{1,p}(\Omega; \mathbb{R}^N)$ is classically Fréchet differentiable at Lebesgue-almost every
$x \in \Omega$ with derivative `jacobianLin y x`. -/
theorem ae_hasFDerivAt_preciseRep {n N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : (n : ℝ≥0∞) < p) (hptop : p ≠ ⊤)
    (y : W1pVec (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p N) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      HasFDerivAt (preciseRep y) (jacobianLin y x) x := by
  have hp_dim : (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞) < p := by
    simpa [finrank_euclideanSpace] using hp
  have hcoord : ∀ i : Fin N,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        HasFDerivAt (preciseRepresentative volume (W1p.value (y i)))
          (innerSL ℝ (W1p.gradient (y i) x)) x :=
    fun i ↦ ae_hasFDerivAt_preciseRepresentative hp_dim hptop (y i)
  filter_upwards [ae_all_iff.2 hcoord, W1pVec.gradient_apply_ae y] with x hx_fd hx_grad
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)
  have hpi : HasFDerivAt (fun z ↦ fun i : Fin N ↦ preciseRepresentative volume (W1p.value (y i)) z)
      (ContinuousLinearMap.pi fun i : Fin N ↦ innerSL ℝ (W1p.gradient (y i) x)) x :=
    hasFDerivAt_pi.2 hx_fd
  have hcomp := (e.symm.toContinuousLinearMap.hasFDerivAt).comp x hpi
  have hfun : (⇑e.symm.toContinuousLinearMap ∘
      fun z i ↦ preciseRepresentative volume (W1p.value (y i)) z) = preciseRep y := rfl
  have hlin : e.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin N ↦ innerSL ℝ (W1p.gradient (y i) x)) =
      jacobianLin y x := by
    ext h i
    simp [e, hx_grad i]
  rwa [hfun, hlin] at hcomp

/-- For $n < p < \infty$, `preciseRep y` is approximately differentiable on $\Omega$ at
Lebesgue-almost every $x \in \Omega$ with approximate derivative `jacobianLin y x`. -/
theorem ae_hasApproxDiffAtOn_preciseRep {n N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : (n : ℝ≥0∞) < p) (hptop : p ≠ ⊤)
    (y : W1pVec (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p N) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      HasApproxDiffAtOn (preciseRep y) (Ω : Set (EuclideanSpace ℝ (Fin n))) x
        (jacobianLin y x) := by
  filter_upwards [ae_hasFDerivAt_preciseRep hp hptop y,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hfd hxΩ
  refine hfd.hasApproxDiffAtOn (TauCeti.interior_subset_essentialInterior ?_)
  rwa [Ω.isOpen.interior_eq]

/-- For $n < p < \infty$, the approximate derivative `approxDeriv (preciseRep y) Ω` agrees
almost everywhere on $\Omega$ with `jacobianLin y`. -/
theorem approxDeriv_preciseRep_ae_eq {n N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : (n : ℝ≥0∞) < p) (hptop : p ≠ ⊤)
    (y : W1pVec (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p N) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      approxDeriv (preciseRep y) (Ω : Set (EuclideanSpace ℝ (Fin n))) x =
        jacobianLin y x := by
  have hp_dim : (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞) < p := by
    simpa [finrank_euclideanSpace] using hp
  have haesm : AEStronglyMeasurable (preciseRep y)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (continuousOn_preciseRep hp_dim y).aestronglyMeasurable Ω.isOpen.measurableSet
  filter_upwards [ae_hasApproxDiffAtOn_preciseRep hp hptop y] with x hx
  exact hx.approxDeriv_eq Ω.isOpen.measurableSet.nullMeasurableSet haesm

/-- On square supercritical Sobolev maps ($N = n < p < \infty$), the approximate Jacobian
determinant `(approxDeriv (preciseRep y) Ω x).det` agrees almost everywhere on $\Omega$
with `(jacobianMatrix y x).det`. -/
theorem det_approxDeriv_preciseRep_ae_eq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : (n : ℝ≥0∞) < p) (hptop : p ≠ ⊤)
    (y : W1pVec (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p n) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (approxDeriv (preciseRep y) (Ω : Set (EuclideanSpace ℝ (Fin n))) x).det =
        (jacobianMatrix y x).det := by
  filter_upwards [approxDeriv_preciseRep_ae_eq hp hptop y] with x hx
  rw [hx, det_jacobianLin]

end CalderonCesariFrechet

/-! ### 3. Marcus–Mizel Lusin Condition `(N)` for Supercritical `W^{1,p}` Maps -/

section MarcusMizelLusinN

/-- Exact Lebesgue volume `(s ^ n)` of an open axis-parallel grid cube in `ℝⁿ` of side `s ≥ 0`. -/
private lemma volume_openGridCube {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (k : Fin n → ℤ) :
    volume {x : EuclideanSpace ℝ (Fin n) |
        ∀ i : Fin n, x i ∈ Ioo ((k i : ℝ) * s) (((k i : ℝ) + 1) * s)} =
      ENNReal.ofReal (s ^ n) := by
  have hpre : {x : EuclideanSpace ℝ (Fin n) |
        ∀ i : Fin n, x i ∈ Ioo ((k i : ℝ) * s) (((k i : ℝ) + 1) * s)} =
      (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹'
        Set.pi Set.univ (fun i : Fin n ↦ Ioo ((k i : ℝ) * s) (((k i : ℝ) + 1) * s)) := by
    ext x; simp
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
    Real.volume_pi_Ioo]
  have hterm : ∀ i : Fin n,
      ENNReal.ofReal (((k i : ℝ) + 1) * s - (k i : ℝ) * s) = ENNReal.ofReal s := fun i ↦ by
    congr 1; ring
  rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← ENNReal.ofReal_pow hs]

/-- Dyadic grid-covering step for Marcus–Mizel Lusin condition `(N)` in dimension `n ≥ 1`:
given an open set `V ⊆ Ω ∩ ball 0 (R + 1)` of Lebesgue measure `< δ`, bounds the image measure of
the interior `m`-th dyadic layer `Z₀ ∩ {x ∈ V | closedBall x (3 * √n * 2^{-m}) ⊆ V}` by a multiple
of `‖Dy‖_{L^p(Ω)}^n * δ ^ (1 - n / p)`. -/
private lemma volume_image_preciseRep_dyadic_layer_le {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : (n : ℝ≥0∞) < p) (hptop : p ≠ ⊤)
    (y : W1pVec (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p n)
    {C_mor : ℝ} (hC_mor_pos : 0 < C_mor)
    (hMor : ∀ {Omega : Opens (EuclideanSpace ℝ (Fin n))}
        (u : W1pVec (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p n)
        {x z : EuclideanSpace ℝ (Fin n)},
        closedBall x (2 * dist x z) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin n))) →
          dist (preciseRep u x) (preciseRep u z) ≤
            C_mor *
              (eLpNorm (W1pVec.gradient u) p (volume.restrict (ball x (2 * dist x z)))).toReal *
              dist x z ^ (((1 : ℝ≥0∞) - finrank ℝ (EuclideanSpace ℝ (Fin n)) / p).toNNReal : ℝ))
    {R δ : ℝ} (hδ_pos : 0 < δ)
    {Z₀ V : Set (EuclideanSpace ℝ (Fin n))}
    (hV_Ω : V ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hV_ball : V ⊆ ball 0 (R + 1)) (hV_lt : volume V < ENNReal.ofReal δ) (m : ℕ) :
    volume (preciseRep y ''
        (Z₀ ∩ {x ∈ V | closedBall x (3 * Real.sqrt n * ((2 : ℝ)⁻¹ ^ m)) ⊆ V})) ≤
      ENNReal.ofReal
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * C_mor ^ n *
          (Real.sqrt n) ^ ((n : ℝ) * (1 - (n : ℝ) / p.toReal)) *
          (((2 * (⌈2 * Real.sqrt n⌉₊ + 1) + 1 : ℕ) ^ n : ℝ) *
            ‖W1pVec.gradient y‖ ^ p.toReal + 1) ^ ((n : ℝ) / p.toReal) *
          δ ^ (1 - (n : ℝ) / p.toReal)) := by
  classical
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (pos_of_gt hp).ne' hptop
  have hpn_real : (n : ℝ) < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal (ENNReal.natCast_ne_top n) hptop).2 hp
  have hn_real_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  have hθ_pos : 0 < (n : ℝ) / p.toReal := div_pos hn_real_pos hp_pos
  have hθ_lt1 : (n : ℝ) / p.toReal < 1 := (div_lt_one hp_pos).2 hpn_real
  have hα_pos : 0 < 1 - (n : ℝ) / p.toReal := sub_pos.2 hθ_lt1
  have hexp_eq :
      (((1 : ℝ≥0∞) - finrank ℝ (EuclideanSpace ℝ (Fin n)) / p).toNNReal : ℝ) =
        1 - (n : ℝ) / p.toReal := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
    have hdiv_le : (n : ℝ≥0∞) / p ≤ 1 := ENNReal.div_le_of_le_mul (by simpa using hp.le)
    rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_sub_of_le hdiv_le ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_div, ENNReal.toReal_natCast]
  set s : ℝ := (2 : ℝ)⁻¹ ^ m
  have hs_pos : 0 < s := by positivity
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_real_pos
  set Vm : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ V | closedBall x (3 * Real.sqrt n * s) ⊆ V}
  let Q : (Fin n → ℤ) → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    {x | ∀ i : Fin n, x i ∈ Icc ((k i : ℝ) * s) (((k i : ℝ) + 1) * s)}
  let Qo : (Fin n → ℤ) → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    {x | ∀ i : Fin n, x i ∈ Ioo ((k i : ℝ) * s) (((k i : ℝ) + 1) * s)}
  let c : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) := fun k ↦
    WithLp.toLp 2 fun i : Fin n ↦ ((k i : ℝ) + 1 / 2) * s
  have hQ_ball : ∀ k : Fin n → ℤ, Q k ⊆ closedBall (c k) (Real.sqrt n * s / 2) := by
    intro k x hx
    rw [mem_closedBall, dist_eq_norm]
    have hcoord : ∀ i : Fin n, ‖(x - c k) i‖ ^ 2 ≤ (s / 2) ^ 2 := fun i ↦ by
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hck : (c k) i = ((k i : ℝ) + 1 / 2) * s := rfl
      rw [hck]
      nlinarith [(hx i).1, (hx i).2]
    have hsum_sq : ‖x - c k‖ ^ 2 ≤ (Real.sqrt n * s / 2) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin n, ‖(x - c k) i‖ ^ 2
          ≤ ∑ _i : Fin n, (s / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (n : ℝ) * (s / 2) ^ 2 := by simp
        _ = (Real.sqrt n * s / 2) ^ 2 := by
            rw [mul_div_assoc, mul_pow, Real.sq_sqrt hn_real_pos.le]
    exact le_of_sq_le_sq hsum_sq (by positivity)
  set K_grid : ℤ := ⌈(R + 1) / s⌉ + 1
  let grid : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-K_grid) K_grid
  let F : Finset (Fin n → ℤ) := grid.filter fun k ↦ (Q k ∩ Vm).Nonempty
  have hVm_cov : Vm ⊆ ⋃ k ∈ F, Q k := by
    intro x hx
    let k : Fin n → ℤ := fun i ↦ ⌊x i / s⌋
    have hxQ : x ∈ Q k := fun i ↦
      ⟨(le_div_iff₀ hs_pos).1 (Int.floor_le _),
        (div_le_iff₀ hs_pos).1 (Int.lt_floor_add_one _).le⟩
    have hxnorm : ‖x‖ < R + 1 := by simpa [mem_ball, dist_zero_right] using hV_ball hx.1
    have hk_grid : k ∈ grid := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hxi_le : |x i| ≤ R + 1 := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hxnorm.le
      have hdiv_abs : |x i / s| ≤ (R + 1) / s := by
        rw [abs_div, abs_of_pos hs_pos]
        exact div_le_div_of_nonneg_right hxi_le hs_pos.le
      have hceil : (R + 1) / s ≤ (⌈(R + 1) / s⌉ : ℝ) := Int.le_ceil _
      have hlow : (-(K_grid : ℝ)) < (k i : ℝ) := by
        have := Int.lt_floor_add_one (x i / s)
        have := (abs_le.1 hdiv_abs).1
        simp only [K_grid, Int.cast_add, Int.cast_one]
        linarith
      have hhigh : (k i : ℝ) ≤ (K_grid : ℝ) := by
        have := Int.floor_le (x i / s)
        have := (abs_le.1 hdiv_abs).2
        simp only [K_grid, Int.cast_add, Int.cast_one]
        linarith
      exact ⟨by exact_mod_cast hlow.le, by exact_mod_cast hhigh⟩
    exact mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨hk_grid, ⟨x, hxQ, hx⟩⟩, hxQ⟩
  -- Every cube `k ∈ F` has `closedBall (c k) (2 * √n * s) ⊆ V ⊆ Ω`.
  have hF_cb_sub : ∀ k ∈ F, closedBall (c k) (2 * Real.sqrt n * s) ⊆ V := by
    intro k hk
    obtain ⟨x₀, hx₀Q, hx₀Vm⟩ := (Finset.mem_filter.1 hk).2
    have hdist_cx₀ : dist (c k) x₀ ≤ Real.sqrt n * s / 2 := by
      rw [dist_comm]; exact mem_closedBall.1 (hQ_ball k hx₀Q)
    refine Set.Subset.trans (fun w hw ↦ ?_) hx₀Vm.2
    rw [mem_closedBall] at hw ⊢
    have := dist_triangle w (c k) x₀
    linarith [mul_pos hsqrt_pos hs_pos]
  -- Open interiors `Qo k` are pairwise disjoint inside `V`, giving `(F.card : ℝ) * s ^ n ≤ δ`.
  have hF_vol : (F.card : ℝ) * s ^ n ≤ δ := by
    have hdisj : PairwiseDisjoint (F : Set (Fin n → ℤ)) Qo := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro z hz₁ hz₂
      apply hne
      ext i
      by_contra hi
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · have hle : (k₁ i : ℝ) + 1 ≤ (k₂ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
        have : ((k₁ i : ℝ) + 1) * s ≤ (k₂ i : ℝ) * s := mul_le_mul_of_nonneg_right hle hs_pos.le
        linarith [(hz₁ i).2, (hz₂ i).1]
      · have hle : (k₂ i : ℝ) + 1 ≤ (k₁ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hgt
        have : ((k₂ i : ℝ) + 1) * s ≤ (k₁ i : ℝ) * s := mul_le_mul_of_nonneg_right hle hs_pos.le
        linarith [(hz₂ i).2, (hz₁ i).1]
    have hmeas : ∀ k ∈ F, MeasurableSet (Qo k) := fun k _ ↦ by
      have hpre : Qo k = (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹'
          Set.pi Set.univ (fun i : Fin n ↦ Ioo ((k i : ℝ) * s) (((k i : ℝ) + 1) * s)) := by
        ext z; simp [Qo]
      rw [hpre]
      exact (PiLp.volume_preserving_ofLp (Fin n)).measurable
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
    have hsubV : (⋃ k ∈ F, Qo k) ⊆ V := by
      intro z hz
      obtain ⟨k, hk, hzQo⟩ := mem_iUnion₂.1 hz
      have hzQ : z ∈ Q k := fun i ↦ Ioo_subset_Icc_self (hzQo i)
      refine hF_cb_sub k hk ?_
      exact (closedBall_subset_closedBall (by linarith [mul_pos hsqrt_pos hs_pos])) (hQ_ball k hzQ)
    have hsum_eq : ∑ k ∈ F, volume (Qo k) = ENNReal.ofReal ((F.card : ℝ) * s ^ n) := by
      have hterm : ∀ k ∈ F, volume (Qo k) = ENNReal.ofReal (s ^ n) := fun k _ ↦
        volume_openGridCube hs_pos.le k
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hle : ENNReal.ofReal ((F.card : ℝ) * s ^ n) ≤ ENNReal.ofReal δ := by
      rw [← hsum_eq, ← measure_biUnion_finset hdisj hmeas]
      exact (measure_mono hsubV).trans hV_lt.le
    exact (ENNReal.ofReal_le_ofReal_iff hδ_pos.le).1 hle
  -- Bounded overlap of `ball (c k) (2 * √n * s)` at any `w ∈ ℝ^n`.
  set M_rad : ℕ := ⌈2 * Real.sqrt n⌉₊ + 1
  set K_ov : ℕ := (2 * M_rad + 1) ^ n
  have hoverlap : ∀ w : EuclideanSpace ℝ (Fin n),
      (F.filter fun k ↦ w ∈ ball (c k) (2 * Real.sqrt n * s)).card ≤ K_ov := by
    intro w
    let kw : Fin n → ℤ := fun i ↦ ⌊w i / s⌋
    let box : Finset (Fin n → ℤ) :=
      Fintype.piFinset fun i : Fin n ↦ Finset.Icc (kw i - (M_rad : ℤ)) (kw i + (M_rad : ℤ))
    have hsub_box : F.filter (fun k ↦ w ∈ ball (c k) (2 * Real.sqrt n * s)) ⊆ box := by
      intro k hk
      have hwB : dist w (c k) < 2 * Real.sqrt n * s := mem_ball.1 (Finset.mem_filter.1 hk).2
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hcoord_lt : |w i - ((k i : ℝ) + 1 / 2) * s| < 2 * Real.sqrt n * s := by
        have h1 : |w i - (c k) i| ≤ ‖w - c k‖ := by
          simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (w - c k) i
        exact h1.trans_lt (by simpa [dist_eq_norm, c] using hwB)
      have hdiv_lt : |w i / s - ((k i : ℝ) + 1 / 2)| < 2 * Real.sqrt n := by
        have h1 : |w i - ((k i : ℝ) + 1 / 2) * s| / |s| < 2 * Real.sqrt n := by
          rw [abs_of_pos hs_pos]; exact (div_lt_iff₀ hs_pos).2 hcoord_lt
        rwa [← abs_div, sub_div, mul_div_cancel_right₀ _ hs_pos.ne'] at h1
      have hM_ge : 2 * Real.sqrt n + 1 ≤ (M_rad : ℝ) := by
        have : 2 * Real.sqrt n ≤ (⌈2 * Real.sqrt n⌉₊ : ℝ) := Nat.le_ceil _
        simp only [M_rad, Nat.cast_add, Nat.cast_one]; linarith
      have hlow : ((kw i - (M_rad : ℤ) : ℤ) : ℝ) ≤ (k i : ℝ) := by
        have := (abs_lt.1 hdiv_lt).2
        have := Int.floor_le (w i / s)
        push_cast [kw]; linarith
      have hhigh : (k i : ℝ) ≤ ((kw i + (M_rad : ℤ) : ℤ) : ℝ) := by
        have := (abs_lt.1 hdiv_lt).1
        have := Int.lt_floor_add_one (w i / s)
        push_cast [kw]; linarith
      exact ⟨by exact_mod_cast hlow, by exact_mod_cast hhigh⟩
    have hcard_box : box.card = K_ov := by
      simp only [box, Fintype.card_piFinset, Int.card_Icc]
      have h1 : ∀ i : Fin n,
          (kw i + (M_rad : ℤ) + 1 - (kw i - (M_rad : ℤ))).toNat = 2 * M_rad + 1 := fun i ↦ by
        omega
      simp [h1, K_ov]
    exact (Finset.card_le_card hsub_box).trans_eq hcard_box
  -- Gradient p-th power integral on each ball `B_k = ball (c k) (2 * √n * s) ⊆ Ω`.
  let B_k : (Fin n → ℤ) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ ball (c k) (2 * Real.sqrt n * s)
  have hBk_Ω : ∀ k ∈ F, B_k k ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    fun k hk ↦ ball_subset_closedBall.trans ((hF_cb_sub k hk).trans hV_Ω)
  let J : (Fin n → ℤ) → ℝ := fun k ↦
    (∫⁻ w in B_k k, ‖W1pVec.gradient y w‖ₑ ^ p.toReal
      ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal
  have hΩ_lint_fin :
      ∫⁻ w, ‖W1pVec.gradient y w‖ₑ ^ p.toReal
        ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≠ ⊤ := by
    have hlt := (Lp.memLp (W1pVec.gradient y)).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (pos_of_gt hp).ne' hptop
      (Lp.aestronglyMeasurable (W1pVec.gradient y))] at hlt
    exact ((ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hp_pos)).1 hlt).ne
  have hΩ_lint_eq :
      (∫⁻ w, ‖W1pVec.gradient y w‖ₑ ^ p.toReal
        ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal =
        ‖W1pVec.gradient y‖ ^ p.toReal := by
    have h1 : ‖W1pVec.gradient y‖ =
        ((∫⁻ w, ‖W1pVec.gradient y w‖ₑ ^ p.toReal
          ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) ^ (1 / p.toReal)).toReal := by
      rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (pos_of_gt hp).ne' hptop
        (Lp.aestronglyMeasurable (W1pVec.gradient y))]
    rw [h1, ← ENNReal.toReal_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg,
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hJ_fin : ∀ k ∈ F,
      ∫⁻ w in B_k k, ‖W1pVec.gradient y w‖ₑ ^ p.toReal
        ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≠ ⊤ := fun k _ ↦
    ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hΩ_lint_fin.lt_top).ne
  have hJ_sum_le : ∑ k ∈ F, J k ≤ (K_ov : ℝ) * ‖W1pVec.gradient y‖ ^ p.toReal := by
    set μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
    have haemeas_G : AEMeasurable (fun w ↦ ‖W1pVec.gradient y w‖ₑ ^ p.toReal) μΩ :=
      (Lp.aestronglyMeasurable (W1pVec.gradient y)).eNorm.pow_const p.toReal
    have hrew : ∀ k ∈ F,
        ∫⁻ w in B_k k, ‖W1pVec.gradient y w‖ₑ ^ p.toReal ∂μΩ =
          ∫⁻ w, (B_k k).indicator (fun w ↦ ‖W1pVec.gradient y w‖ₑ ^ p.toReal) w ∂μΩ :=
      fun k _ ↦ (lintegral_indicator isOpen_ball.measurableSet _).symm
    have hsum_lint :
        ∑ k ∈ F, ∫⁻ w in B_k k, ‖W1pVec.gradient y w‖ₑ ^ p.toReal ∂μΩ ≤
          (K_ov : ℝ≥0∞) * ∫⁻ w, ‖W1pVec.gradient y w‖ₑ ^ p.toReal ∂μΩ := by
      rw [Finset.sum_congr rfl hrew, ← lintegral_finsetSum' F fun k _ ↦
        haemeas_G.indicator isOpen_ball.measurableSet,
        ← lintegral_const_mul'' _ haemeas_G]
      refine lintegral_mono fun w ↦ ?_
      have hsum_ind : ∑ k ∈ F, (B_k k).indicator (fun w ↦ ‖W1pVec.gradient y w‖ₑ ^ p.toReal) w =
          ((F.filter fun k ↦ w ∈ B_k k).card : ℝ≥0∞) * ‖W1pVec.gradient y w‖ₑ ^ p.toReal := by
        rw [← Finset.sum_filter_add_sum_filter_not F (fun k ↦ w ∈ B_k k)]
        have h0 : ∑ k ∈ F.filter (fun k ↦ ¬ w ∈ B_k k),
            (B_k k).indicator (fun w ↦ ‖W1pVec.gradient y w‖ₑ ^ p.toReal) w = 0 :=
          Finset.sum_eq_zero fun k hk ↦ indicator_of_notMem (Finset.mem_filter.1 hk).2 _
        rw [h0, add_zero]
        have h1 : ∀ k ∈ F.filter (fun k ↦ w ∈ B_k k),
            (B_k k).indicator (fun w ↦ ‖W1pVec.gradient y w‖ₑ ^ p.toReal) w =
              ‖W1pVec.gradient y w‖ₑ ^ p.toReal :=
          fun k hk ↦ indicator_of_mem (Finset.mem_filter.1 hk).2 _
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_ind]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hoverlap w) zero_le
    calc ∑ k ∈ F, J k
        = (∑ k ∈ F, ∫⁻ w in B_k k, ‖W1pVec.gradient y w‖ₑ ^ p.toReal ∂μΩ).toReal :=
          (ENNReal.toReal_sum hJ_fin).symm
      _ ≤ ((K_ov : ℝ≥0∞) * ∫⁻ w, ‖W1pVec.gradient y w‖ₑ ^ p.toReal ∂μΩ).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hΩ_lint_fin) hsum_lint
      _ = (K_ov : ℝ) * ‖W1pVec.gradient y‖ ^ p.toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, hΩ_lint_eq]
  -- On each cube `Q k` (`k ∈ F`), Morrey bounds `y*(Q k)` inside a closed ball of radius `R_k`.
  set ω_n : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hvol_Qk : ∀ k ∈ F,
      volume (preciseRep y '' Q k) ≤
        ENNReal.ofReal (ω_n * C_mor ^ n * (Real.sqrt n) ^ ((n : ℝ) * (1 - (n : ℝ) / p.toReal)) *
          J k ^ ((n : ℝ) / p.toReal) * (s ^ n) ^ (1 - (n : ℝ) / p.toReal)) := by
    intro k hk
    set ρ_k : ℝ :=
      C_mor * J k ^ (1 / p.toReal) * (Real.sqrt n * s) ^ (1 - (n : ℝ) / p.toReal)
    have hρ_nn : 0 ≤ ρ_k := by
      have : 0 ≤ J k := ENNReal.toReal_nonneg
      positivity
    have himg_sub : preciseRep y '' Q k ⊆ closedBall (preciseRep y (c k)) ρ_k := by
      rintro _ ⟨z, hzQ, rfl⟩
      rw [mem_closedBall, dist_comm]
      have hdist_cz : dist (c k) z ≤ Real.sqrt n * s := by
        have h1 : dist (c k) z ≤ Real.sqrt n * s / 2 := by
          rw [dist_comm]; exact mem_closedBall.1 (hQ_ball k hzQ)
        linarith [mul_pos hsqrt_pos hs_pos]
      have hcb_sub : closedBall (c k) (2 * dist (c k) z) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
        (closedBall_subset_closedBall (by linarith)).trans ((hF_cb_sub k hk).trans hV_Ω)
      have hmor_z := hMor y hcb_sub
      rw [hexp_eq] at hmor_z
      have heLp_le :
          (eLpNorm (W1pVec.gradient y) p
            (volume.restrict (ball (c k) (2 * dist (c k) z)))).toReal ≤
          J k ^ (1 / p.toReal) := by
        have hsub_b : ball (c k) (2 * dist (c k) z) ⊆ B_k k :=
          ball_subset_ball (by linarith)
        have hrest_eq : volume.restrict (B_k k) =
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).restrict (B_k k) := by
          rw [Measure.restrict_restrict isOpen_ball.measurableSet, inter_eq_left.2 (hBk_Ω k hk)]
        have hmono : eLpNorm (W1pVec.gradient y) p
            (volume.restrict (ball (c k) (2 * dist (c k) z))) ≤
            eLpNorm (W1pVec.gradient y) p (volume.restrict (B_k k)) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono hsub_b le_rfl)
        have heq_Bk : eLpNorm (W1pVec.gradient y) p (volume.restrict (B_k k)) =
            (∫⁻ w in B_k k, ‖W1pVec.gradient y w‖ₑ ^ p.toReal
              ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) ^ (1 / p.toReal) := by
          rw [hrest_eq, eLpNorm_eq_lintegral_rpow_eNorm_toReal (pos_of_gt hp).ne' hptop
            (Lp.aestronglyMeasurable (W1pVec.gradient y)).restrict]
        have hBk_ne_top : eLpNorm (W1pVec.gradient y) p (volume.restrict (B_k k)) ≠ ⊤ := by
          rw [heq_Bk]
          exact ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hp_pos.le) (hJ_fin k hk)
        exact (ENNReal.toReal_mono hBk_ne_top hmono).trans_eq (by
          rw [heq_Bk, ← ENNReal.toReal_rpow])
      have hpow_le : dist (c k) z ^ (1 - (n : ℝ) / p.toReal) ≤
          (Real.sqrt n * s) ^ (1 - (n : ℝ) / p.toReal) :=
        Real.rpow_le_rpow dist_nonneg hdist_cz hα_pos.le
      exact hmor_z.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left heLp_le hC_mor_pos.le) hpow_le
        (by positivity) (by have : 0 ≤ J k := ENNReal.toReal_nonneg; positivity))
    have hcb_vol : volume (closedBall (preciseRep y (c k)) ρ_k) =
        ENNReal.ofReal (ρ_k ^ n * ω_n) := by
      have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
        Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace] using hn)
      rw [Measure.addHaar_closedBall_eq_addHaar_ball]
      rcases hρ_nn.eq_or_lt with hρ0 | hρ_pos
      · rw [← hρ0, ball_zero, measure_empty, zero_pow hn.ne', zero_mul, ENNReal.ofReal_zero]
      · have hunit_eq : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal ω_n := by
          simp only [ω_n, measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
        rw [volume.addHaar_ball_of_pos _ hρ_pos, finrank_euclideanSpace, Fintype.card_fin,
          hunit_eq, ← ENNReal.ofReal_mul (pow_nonneg hρ_pos.le n)]
    have hρ_pow : ρ_k ^ n * ω_n =
        ω_n * C_mor ^ n * (Real.sqrt n) ^ ((n : ℝ) * (1 - (n : ℝ) / p.toReal)) *
          J k ^ ((n : ℝ) / p.toReal) * (s ^ n) ^ (1 - (n : ℝ) / p.toReal) := by
      have hJ_nn : 0 ≤ J k := ENNReal.toReal_nonneg
      have hJ_pow : (J k ^ (1 / p.toReal)) ^ n = J k ^ ((n : ℝ) / p.toReal) := by
        rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hJ_nn, one_div_mul_eq_div]
      have hns_pow : ((Real.sqrt n * s) ^ (1 - (n : ℝ) / p.toReal)) ^ n =
          (Real.sqrt n) ^ ((n : ℝ) * (1 - (n : ℝ) / p.toReal)) *
            (s ^ n) ^ (1 - (n : ℝ) / p.toReal) := by
        rw [Real.mul_rpow hsqrt_pos.le hs_pos.le, mul_pow,
          ← Real.rpow_natCast (Real.sqrt n ^ _) n, ← Real.rpow_mul hsqrt_pos.le, mul_comm _ (n : ℝ),
          ← Real.rpow_natCast (s ^ _) n, ← Real.rpow_natCast s n,
          ← Real.rpow_mul hs_pos.le, ← Real.rpow_mul hs_pos.le, mul_comm _ (n : ℝ)]
      simp only [ρ_k, mul_pow, hJ_pow, hns_pow]
      ring
    exact (measure_mono himg_sub).trans_eq (by rw [hcb_vol, hρ_pow])
  -- Weighted Young's inequality across `k ∈ F` for conjugate weights `n/p` and `1 - n/p`.
  set A : ℝ := (K_ov : ℝ) * ‖W1pVec.gradient y‖ ^ p.toReal + 1
  have hA_pos : 0 < A := by positivity
  have hYoung_sum :
      ∑ k ∈ F, J k ^ ((n : ℝ) / p.toReal) * (s ^ n) ^ (1 - (n : ℝ) / p.toReal) ≤
        A ^ ((n : ℝ) / p.toReal) * δ ^ (1 - (n : ℝ) / p.toReal) := by
    have hterm : ∀ k ∈ F,
        (J k / A) ^ ((n : ℝ) / p.toReal) * (s ^ n / δ) ^ (1 - (n : ℝ) / p.toReal) ≤
          ((n : ℝ) / p.toReal) * (J k / A) + (1 - (n : ℝ) / p.toReal) * (s ^ n / δ) := fun k _ ↦
      Real.geom_mean_le_arith_mean2_weighted hθ_pos.le hα_pos.le
        (div_nonneg ENNReal.toReal_nonneg hA_pos.le)
        (div_nonneg (pow_nonneg hs_pos.le n) hδ_pos.le) (by ring)
    have hsum1 : ∑ k ∈ F,
        (J k / A) ^ ((n : ℝ) / p.toReal) * (s ^ n / δ) ^ (1 - (n : ℝ) / p.toReal) ≤ 1 := by
      calc ∑ k ∈ F, (J k / A) ^ ((n : ℝ) / p.toReal) * (s ^ n / δ) ^ (1 - (n : ℝ) / p.toReal)
          ≤ ∑ k ∈ F, (((n : ℝ) / p.toReal) * (J k / A) +
              (1 - (n : ℝ) / p.toReal) * (s ^ n / δ)) := Finset.sum_le_sum hterm
        _ = ((n : ℝ) / p.toReal) * ((∑ k ∈ F, J k) / A) +
              (1 - (n : ℝ) / p.toReal) * (((F.card : ℝ) * s ^ n) / δ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
              ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
        _ ≤ ((n : ℝ) / p.toReal) * 1 + (1 - (n : ℝ) / p.toReal) * 1 := by
            have h1 : (∑ k ∈ F, J k) / A ≤ 1 := (div_le_one hA_pos).2 (by linarith [hJ_sum_le])
            have h2 : ((F.card : ℝ) * s ^ n) / δ ≤ 1 := (div_le_one hδ_pos).2 hF_vol
            exact add_le_add (mul_le_mul_of_nonneg_left h1 hθ_pos.le)
              (mul_le_mul_of_nonneg_left h2 hα_pos.le)
        _ = 1 := by ring
    have hfac : ∀ x : ℝ, 0 ≤ x →
        x ^ ((n : ℝ) / p.toReal) * (s ^ n) ^ (1 - (n : ℝ) / p.toReal) =
          (A ^ ((n : ℝ) / p.toReal) * δ ^ (1 - (n : ℝ) / p.toReal)) *
            ((x / A) ^ ((n : ℝ) / p.toReal) * (s ^ n / δ) ^ (1 - (n : ℝ) / p.toReal)) := by
      intro x hx
      rw [Real.div_rpow hx hA_pos.le, Real.div_rpow (pow_nonneg hs_pos.le n) hδ_pos.le]
      have hAp : A ^ ((n : ℝ) / p.toReal) ≠ 0 := (Real.rpow_pos_of_pos hA_pos _).ne'
      have hδp : δ ^ (1 - (n : ℝ) / p.toReal) ≠ 0 := (Real.rpow_pos_of_pos hδ_pos _).ne'
      field_simp [hAp, hδp]
    rw [Finset.sum_congr rfl fun k _ ↦ hfac (J k) ENNReal.toReal_nonneg, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hsum1 (by positivity)).trans_eq (mul_one _)
  set C_pref : ℝ := ω_n * C_mor ^ n * (Real.sqrt n) ^ ((n : ℝ) * (1 - (n : ℝ) / p.toReal))
  have hC_pref_nn : 0 ≤ C_pref := by positivity
  have hcov_img : preciseRep y '' (Z₀ ∩ Vm) ⊆ ⋃ k ∈ F, preciseRep y '' Q k := by
    rw [← Set.image_iUnion₂]
    exact image_mono (inter_subset_right.trans hVm_cov)
  calc volume (preciseRep y '' (Z₀ ∩ Vm))
      ≤ volume (⋃ k ∈ F, preciseRep y '' Q k) := measure_mono hcov_img
    _ ≤ ∑ k ∈ F, volume (preciseRep y '' Q k) := measure_biUnion_finset_le F _
    _ ≤ ∑ k ∈ F, ENNReal.ofReal
          (C_pref * (J k ^ ((n : ℝ) / p.toReal) * (s ^ n) ^ (1 - (n : ℝ) / p.toReal))) := by
        refine Finset.sum_le_sum fun k hk ↦ (hvol_Qk k hk).trans_eq ?_
        congr 1; simp only [C_pref]; ring
    _ = ENNReal.ofReal (C_pref *
          ∑ k ∈ F, J k ^ ((n : ℝ) / p.toReal) * (s ^ n) ^ (1 - (n : ℝ) / p.toReal)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by
          have : 0 ≤ J k := ENNReal.toReal_nonneg; positivity, ← Finset.mul_sum]
    _ ≤ ENNReal.ofReal (C_pref * (A ^ ((n : ℝ) / p.toReal) * δ ^ (1 - (n : ℝ) / p.toReal))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hYoung_sum hC_pref_nn)
    _ = _ := by
        congr 1
        simp only [C_pref, A, K_ov, M_rad, ω_n]
        push_cast
        ring

/-- **Marcus–Mizel Lusin Condition `(N)`**: for $n < p < \infty$ on any open set
$\Omega \subseteq \mathbb{R}^n$, the vector precise representative `preciseRep y` of every
$y \in W^{1,p}(\Omega; \mathbb{R}^n)$ maps Lebesgue-null subsets of $\Omega$ to Lebesgue-null
subsets of $\mathbb{R}^n$. -/
theorem satisfiesLusinN_preciseRep {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : (n : ℝ≥0∞) < p) (hptop : p ≠ ⊤)
    (y : W1pVec (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p n) :
    SatisfiesLusinN (preciseRep y) (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  rcases eq_or_ne n 0 with rfl | hn_ne
  · intro Z _ hZ0
    rw [volume_euclideanSpace_eq_dirac] at hZ0
    have hZ_empty : Z = ∅ := by
      by_contra hne
      obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.2 hne
      have h0mem : (0 : EuclideanSpace ℝ (Fin 0)) ∈ Z := Subsingleton.elim 0 z ▸ hz
      rw [Measure.dirac_apply_of_mem h0mem] at hZ0
      exact one_ne_zero hZ0
    simp [hZ_empty]
  have hn : 0 < n := Nat.pos_of_ne_zero hn_ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (pos_of_gt hp).ne' hptop
  have hpn_real : (n : ℝ) < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal (ENNReal.natCast_ne_top n) hptop).2 hp
  have hα_pos : 0 < 1 - (n : ℝ) / p.toReal := sub_pos.2 ((div_lt_one hp_pos).2 hpn_real)
  have hp_dim : (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞) < p := by
    simpa [finrank_euclideanSpace] using hp
  obtain ⟨C_mor, hC_mor_pos, hMor⟩ :=
    exists_dist_preciseRep_le (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) n hp_dim
  intro Z hZΩ hZ0
  have hZ_union : Z = ⋃ R : ℕ, Z ∩ closedBall 0 (R : ℝ) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_closedBall, dist_zero_right]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
    obtain ⟨R, hR⟩ := exists_nat_ge ‖x‖
    exact ⟨R, hx, hR⟩
  rw [hZ_union, image_iUnion]
  refine measure_iUnion_null fun R ↦ ?_
  set Z₀ : Set (EuclideanSpace ℝ (Fin n)) := Z ∩ closedBall 0 (R : ℝ)
  have hZ₀_null : volume Z₀ = 0 := measure_mono_null inter_subset_left hZ0
  have hZ₀_Ω : Z₀ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) := inter_subset_left.trans hZΩ
  have hZ₀_ball : Z₀ ⊆ ball 0 ((R : ℝ) + 1) := fun x hx ↦ by
    rw [mem_ball, dist_zero_right]
    have h1 : ‖x‖ ≤ (R : ℝ) := by simpa [mem_closedBall, dist_zero_right] using hx.2
    linarith
  set C_tot : ℝ :=
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * C_mor ^ n *
      (Real.sqrt n) ^ ((n : ℝ) * (1 - (n : ℝ) / p.toReal)) *
      (((2 * (⌈2 * Real.sqrt n⌉₊ + 1) + 1 : ℕ) ^ n : ℝ) *
        ‖W1pVec.gradient y‖ ^ p.toReal + 1) ^ ((n : ℝ) / p.toReal)
  have hbound_δ : ∀ δ : ℝ, 0 < δ →
      volume (preciseRep y '' Z₀) ≤
        ENNReal.ofReal (C_tot * δ ^ (1 - (n : ℝ) / p.toReal)) := by
    intro δ hδ_pos
    obtain ⟨U₀, hZ₀U₀, hU₀_open, hU₀_lt⟩ :=
      Z₀.exists_isOpen_lt_of_lt (ENNReal.ofReal δ)
        (by rw [hZ₀_null]; exact ENNReal.ofReal_pos.2 hδ_pos)
    set V : Set (EuclideanSpace ℝ (Fin n)) :=
      U₀ ∩ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ ball 0 ((R : ℝ) + 1)
    have hV_open : IsOpen V := (hU₀_open.inter Ω.isOpen).inter isOpen_ball
    have hZ₀V : Z₀ ⊆ V := fun x hx ↦ ⟨⟨hZ₀U₀ hx, hZ₀_Ω hx⟩, hZ₀_ball hx⟩
    have hV_Ω : V ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      inter_subset_left.trans inter_subset_right
    have hV_ball : V ⊆ ball 0 ((R : ℝ) + 1) := inter_subset_right
    have hV_lt : volume V < ENNReal.ofReal δ :=
      (measure_mono (inter_subset_left.trans inter_subset_left)).trans_lt hU₀_lt
    let Vm : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m ↦
      {x ∈ V | closedBall x (3 * Real.sqrt n * ((2 : ℝ)⁻¹ ^ m)) ⊆ V}
    have hVm_mono : Monotone Vm := fun m₁ m₂ hm x hx ↦
      ⟨hx.1, (closedBall_subset_closedBall (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) (by norm_num) hm) (by positivity))).trans hx.2⟩
    have hZ₀_exhaust : Z₀ = ⋃ m : ℕ, Z₀ ∩ Vm m := by
      ext x
      simp only [mem_iUnion, mem_inter_iff]
      refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
      obtain ⟨r, hr_pos, hrV⟩ := Metric.isOpen_iff.1 hV_open x (hZ₀V hx)
      have hhalf_tend : Tendsto (fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      have hlim0 : Tendsto (fun m : ℕ ↦ 3 * Real.sqrt n * ((2 : ℝ)⁻¹ ^ m)) atTop (𝓝 0) := by
        simpa [mul_zero] using tendsto_const_nhds.mul hhalf_tend
      obtain ⟨m, hm⟩ := (hlim0.eventually (gt_mem_nhds hr_pos)).exists
      exact ⟨m, hx, hZ₀V hx, (closedBall_subset_ball hm).trans hrV⟩
    have hmono_img : Monotone (fun m : ℕ ↦ preciseRep y '' (Z₀ ∩ Vm m)) :=
      fun m₁ m₂ hm ↦ image_mono (inter_subset_inter_right Z₀ (hVm_mono hm))
    rw [hZ₀_exhaust, image_iUnion]
    refine le_of_tendsto (tendsto_measure_iUnion_atTop hmono_img)
      (Eventually.of_forall fun m ↦ ?_)
    exact volume_image_preciseRep_dyadic_layer_le hn hp hptop y hC_mor_pos hMor
      hδ_pos hV_Ω hV_ball hV_lt m
  have hlim_δ :
      Tendsto (fun k : ℕ ↦ ENNReal.ofReal
          (C_tot * ((k + 1 : ℝ)⁻¹) ^ (1 - (n : ℝ) / p.toReal))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hinv0 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hrpow0 :
        Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) ^ (1 - (n : ℝ) / p.toReal)) atTop (𝓝 0) := by
      have hcomp := (Real.continuousAt_rpow_const 0 (1 - (n : ℝ) / p.toReal)
        (Or.inr hα_pos.le)).tendsto.comp hinv0
      rwa [Real.zero_rpow hα_pos.ne'] at hcomp
    simpa [mul_zero] using tendsto_const_nhds.mul hrpow0
  exact le_antisymm
    (ge_of_tendsto hlim_δ (Eventually.of_forall fun k ↦ hbound_δ ((k + 1 : ℝ)⁻¹) (by positivity)))
    zero_le

end MarcusMizelLusinN

/-! ### 4. Supercritical Sobolev Area Formula and Quasi-Measure-Preserving Property -/

section SobolevAreaFormula

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma preciseRep_area_setup (hp : (n : ℝ≥0∞) < p) (hptop : p ≠ ⊤)
    (y : W1pVec (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p n) :
    AEStronglyMeasurable (preciseRep y)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
    (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∃ L, HasApproxDiffAtOn (preciseRep y) (Ω : Set (EuclideanSpace ℝ (Fin n))) x L) := by
  have hp_dim : (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞) < p := by
    simpa [finrank_euclideanSpace] using hp
  refine ⟨(continuousOn_preciseRep hp_dim y).aestronglyMeasurable Ω.isOpen.measurableSet, ?_⟩
  filter_upwards [ae_hasApproxDiffAtOn_preciseRep hp hptop y] with x hx
  exact ⟨jacobianLin y x, hx⟩

/-- **Supercritical Sobolev Area Formula (`ℝ≥0∞` / `lintegral` version)**:
for $n < p < \infty$, $y \in W^{1,p}(\Omega; \mathbb{R}^n)$, and any Borel measurable
$f : \mathbb{R}^n \to [0, \infty]$,
`∫⁻ x in Ω, f (y* x) * ENNReal.ofReal |(∇y x).det| =
  ∫⁻ v in y* '' Ω, f v * ((y* ⁻¹' {v} ∩ Ω).encard : ℝ≥0∞)`. -/
theorem lintegral_comp_preciseRep_mul_abs_det_jacobianMatrix
    (hp : (n : ℝ≥0∞) < p) (hptop : p ≠ ⊤)
    (y : W1pVec (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        f (preciseRep y x) * ENNReal.ofReal |(jacobianMatrix y x).det| =
      ∫⁻ v in preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n))),
        f v * ((preciseRep y ⁻¹' {v} ∩
          (Ω : Set (EuclideanSpace ℝ (Fin n)))).encard : ℝ≥0∞) := by
  obtain ⟨haesm, hdiff⟩ := preciseRep_area_setup hp hptop y
  have hcongr : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      f (preciseRep y x) * ENNReal.ofReal |(jacobianMatrix y x).det| =
        f (preciseRep y x) * ENNReal.ofReal
          |(approxDeriv (preciseRep y) (Ω : Set (EuclideanSpace ℝ (Fin n))) x).det| := by
    filter_upwards [det_approxDeriv_preciseRep_ae_eq hp hptop y] with x hx; rw [hx]
  rw [lintegral_congr_ae hcongr]
  exact lintegral_comp_mul_abs_det_approxDeriv_eq_lintegral_mul_encard Ω.isOpen haesm hdiff
    (satisfiesLusinN_preciseRep hp hptop y) hf

/-- **Integrability criterion in the supercritical Sobolev Area Formula (Bochner version)**:
for $n < p < \infty$, $y \in W^{1,p}(\Omega; \mathbb{R}^n)$, and a Banach-space-valued function
$f : \mathbb{R}^n \to G$, `x ↦ |(∇y x).det| • f (y* x)` is Bochner integrable on $\Omega$ iff
$f(v) = 0$ or the fiber `y* ⁻¹' {v} ∩ Ω` is finite for a.e. $v \in y^*(\Omega)$ and
`v ↦ ((y* ⁻¹' {v} ∩ Ω).encard : ℝ≥0∞).toReal • f v` is Bochner integrable on $y^*(\Omega)$. -/
theorem integrableOn_abs_det_jacobianMatrix_smul_iff {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (hp : (n : ℝ≥0∞) < p) (hptop : p ≠ ⊤)
    (y : W1pVec (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p n)
    (f : EuclideanSpace ℝ (Fin n) → G) :
    IntegrableOn (fun x ↦ |(jacobianMatrix y x).det| • f (preciseRep y x))
        (Ω : Set (EuclideanSpace ℝ (Fin n))) ↔
      (∀ᵐ v ∂volume.restrict (preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n)))),
          f v = 0 ∨ (preciseRep y ⁻¹' {v} ∩ (Ω : Set (EuclideanSpace ℝ (Fin n)))).Finite) ∧
        IntegrableOn (fun v ↦ ((preciseRep y ⁻¹' {v} ∩
          (Ω : Set (EuclideanSpace ℝ (Fin n)))).encard : ℝ≥0∞).toReal • f v)
          (preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨haesm, hdiff⟩ := preciseRep_area_setup hp hptop y
  have hcongr :
      IntegrableOn (fun x ↦ |(jacobianMatrix y x).det| • f (preciseRep y x))
          (Ω : Set (EuclideanSpace ℝ (Fin n))) ↔
        IntegrableOn (fun x ↦ |(approxDeriv (preciseRep y)
          (Ω : Set (EuclideanSpace ℝ (Fin n))) x).det| • f (preciseRep y x))
          (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    integrableOn_congr_fun_ae <| (det_approxDeriv_preciseRep_ae_eq hp hptop y).mono
      fun _ hx ↦ by dsimp only; rw [hx]
  rw [hcongr]
  exact integrableOn_abs_det_approxDeriv_smul_iff Ω.isOpen haesm hdiff
    (satisfiesLusinN_preciseRep hp hptop y) f

/-- **Supercritical Sobolev Change-of-Variables Formula (Bochner `integral` version)**:
for $n < p < \infty$, $y \in W^{1,p}(\Omega; \mathbb{R}^n)$, and any $f : \mathbb{R}^n \to G$
such that `x ↦ |(∇y x).det| • f (y* x)` is integrable on $\Omega$,
`∫ x in Ω, |(∇y x).det| • f (y* x) =
  ∫ v in y* '' Ω, ((y* ⁻¹' {v} ∩ Ω).encard : ℝ≥0∞).toReal • f v`. -/
theorem integral_comp_preciseRep_abs_det_jacobianMatrix_smul {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (hp : (n : ℝ≥0∞) < p) (hptop : p ≠ ⊤)
    (y : W1pVec (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p n)
    {f : EuclideanSpace ℝ (Fin n) → G}
    (hf : IntegrableOn (fun x ↦ |(jacobianMatrix y x).det| • f (preciseRep y x))
      (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |(jacobianMatrix y x).det| • f (preciseRep y x) =
      ∫ v in preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ((preciseRep y ⁻¹' {v} ∩
          (Ω : Set (EuclideanSpace ℝ (Fin n)))).encard : ℝ≥0∞).toReal • f v := by
  obtain ⟨haesm, hdiff⟩ := preciseRep_area_setup hp hptop y
  have hdet_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |(jacobianMatrix y x).det| • f (preciseRep y x) =
        |(approxDeriv (preciseRep y) (Ω : Set (EuclideanSpace ℝ (Fin n))) x).det| •
          f (preciseRep y x) :=
    (det_approxDeriv_preciseRep_ae_eq hp hptop y).mono fun _ hx ↦ by rw [hx]
  rw [integral_congr_ae hdet_ae]
  exact integral_comp_abs_det_approxDeriv_smul_eq_integral_encard_toReal_smul Ω.isOpen haesm hdiff
    (satisfiesLusinN_preciseRep hp hptop y) (hf.congr_fun_ae hdet_ae)

/-- **Pullback of Lebesgue-null sets under non-singular supercritical Sobolev maps**:
if $n < p < \infty$ and `(jacobianMatrix y x).det ≠ 0` for Lebesgue-almost every
$x \in \Omega$, then for every Lebesgue-null set $N \subseteq \mathbb{R}^n$,
`volume (preciseRep y ⁻¹' N ∩ Ω) = 0`. -/
theorem volume_preimage_preciseRep_inter_eq_zero
    (hp : (n : ℝ≥0∞) < p) (hptop : p ≠ ⊤)
    (y : W1pVec (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p n)
    (hdet : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (jacobianMatrix y x).det ≠ 0)
    {N : Set (EuclideanSpace ℝ (Fin n))} (hN : volume N = 0) :
    volume (preciseRep y ⁻¹' N ∩ (Ω : Set (EuclideanSpace ℝ (Fin n)))) = 0 := by
  obtain ⟨_, _⟩ := preciseRep_area_setup hp hptop y
  set B : Set (EuclideanSpace ℝ (Fin n)) := toMeasurable volume N
  have hB_meas : MeasurableSet B := measurableSet_toMeasurable volume N
  have hB_vol : volume B = 0 := by rw [measure_toMeasurable]; exact hN
  let f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := B.indicator 1
  have hf_meas : Measurable f := measurable_const.indicator hB_meas
  have harea := lintegral_comp_preciseRep_mul_abs_det_jacobianMatrix hp hptop y hf_meas
  have hrhs0 : ∫⁻ v in preciseRep y '' (Ω : Set (EuclideanSpace ℝ (Fin n))),
      f v * ((preciseRep y ⁻¹' {v} ∩
        (Ω : Set (EuclideanSpace ℝ (Fin n)))).encard : ℝ≥0∞) = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_mono Measure.restrict_le_self (measure_eq_zero_iff_ae_notMem.1 hB_vol)]
      with v hvB
    simp [f, indicator_of_notMem hvB]
  rw [hrhs0] at harea
  have hcongr_det : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      f (preciseRep y x) * ENNReal.ofReal |(jacobianMatrix y x).det| =
        f (preciseRep y x) * ENNReal.ofReal
          |(approxDeriv (preciseRep y) (Ω : Set (EuclideanSpace ℝ (Fin n))) x).det| :=
    (det_approxDeriv_preciseRep_ae_eq hp hptop y).mono fun _ hx ↦ by rw [hx]
  obtain ⟨haesm, hdiff⟩ := preciseRep_area_setup hp hptop y
  have haemeas_prod : AEMeasurable
      (fun x ↦ f (preciseRep y x) * ENNReal.ofReal
        |(approxDeriv (preciseRep y) (Ω : Set (EuclideanSpace ℝ (Fin n))) x).det|)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (hf_meas.comp_aemeasurable haesm.aemeasurable).mul
      ((ENNReal.continuous_ofReal.comp
        (continuous_abs.comp ContinuousLinearMap.continuous_det)).measurable.comp_aemeasurable
        (aestronglyMeasurable_approxDeriv Ω.isOpen haesm hdiff).aemeasurable)
  rw [lintegral_congr_ae hcongr_det] at harea
  have hae_zero := (lintegral_eq_zero_iff' haemeas_prod).1 harea
  have hae_notMem : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      x ∉ preciseRep y ⁻¹' B := by
    filter_upwards [hae_zero, det_approxDeriv_preciseRep_ae_eq hp hptop y, hdet]
      with x hx0 hx_eq hx_det hxB
    change f (preciseRep y x) * _ = 0 at hx0
    rw [hx_eq] at hx0
    have hf_one : f (preciseRep y x) = 1 := indicator_of_mem (mem_preimage.1 hxB) _
    rw [hf_one, one_mul] at hx0
    exact (ENNReal.ofReal_pos.2 (abs_pos.2 hx_det)).ne' hx0
  have hpreB_zero :
      volume (preciseRep y ⁻¹' B ∩ (Ω : Set (EuclideanSpace ℝ (Fin n)))) = 0 := by
    rw [← Measure.restrict_apply' Ω.isOpen.measurableSet]
    exact measure_eq_zero_iff_ae_notMem.2 hae_notMem
  exact measure_mono_null
    (inter_subset_inter_left _ (preimage_mono (subset_toMeasurable volume N))) hpreB_zero

/-- **Quasi-measure-preserving property of non-singular supercritical Sobolev maps**:
if $n < p < \infty$ and `(jacobianMatrix y x).det ≠ 0` for Lebesgue-almost every
$x \in \Omega$, then `(Ω : Set ℝⁿ).indicator (preciseRep y)` is quasi-measure-preserving
from `(Ω, volume.restrict Ω)` to `(ℝ^n, volume)`. -/
theorem quasiMeasurePreserving_indicator_preciseRep
    (hp : (n : ℝ≥0∞) < p) (hptop : p ≠ ⊤)
    (y : W1pVec (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p n)
    (hdet : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (jacobianMatrix y x).det ≠ 0) :
    QuasiMeasurePreserving
      ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (preciseRep y))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) volume := by
  have hp_dim : (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞) < p := by
    simpa [finrank_euclideanSpace] using hp
  have hmeas_ind : Measurable
      ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (preciseRep y)) := by
    refine measurable_of_isOpen fun U hU ↦ ?_
    obtain ⟨V, hV_open, hpreV⟩ :=
      continuousOn_iff'.1 (continuousOn_preciseRep hp_dim y) U hU
    have hV_iff : ∀ {x}, x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        (preciseRep y x ∈ U ↔ x ∈ V) := fun {x} hx ↦ by
      simpa [hx] using Set.ext_iff.1 hpreV x
    by_cases h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ U
    · have heq : (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (preciseRep y) ⁻¹' U =
          (V ∩ (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∪ (Ω : Set (EuclideanSpace ℝ (Fin n)))ᶜ := by
        ext x; by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
        · simp [hx, hV_iff hx]
        · simp [hx, h0]
      rw [heq]
      exact (hV_open.measurableSet.inter Ω.isOpen.measurableSet).union Ω.isOpen.measurableSet.compl
    · have heq : (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (preciseRep y) ⁻¹' U =
          V ∩ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
        ext x; by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
        · simp [hx, hV_iff hx]
        · simp [hx, h0]
      rw [heq]
      exact hV_open.measurableSet.inter Ω.isOpen.measurableSet
  refine ⟨hmeas_ind.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply hmeas_ind hs, Measure.restrict_apply' Ω.isOpen.measurableSet]
  have hpre_eq : (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (preciseRep y) ⁻¹' s ∩
      (Ω : Set (EuclideanSpace ℝ (Fin n))) =
      preciseRep y ⁻¹' s ∩ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x; by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) <;> simp [hx]
  rw [hpre_eq]
  exact volume_preimage_preciseRep_inter_eq_zero hp hptop y hdet hs0

end SobolevAreaFormula

end PaperLib.NonlinearElasticity
