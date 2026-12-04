module

public import PaperLib.Analysis.PDE.WaveKirchhoff.Kernel
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.RadialPrimitive
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Kirchhoff's Formula and the Laplacian Representation for the 3D Wave Equation

This module develops the homogeneous evolution operator of the three-dimensional linear wave
equation $\partial_t^2 u - \Delta u = 0$ with initial data $(v_0, \tilde{v}_0)$, proved under
standard Lean axioms using Mathlib's Fréchet derivative `fderiv`, `TauCeti`'s canonical Laplacian
`InnerProductSpace.Laplacian.laplacian` (`Δ`), and `TauCeti.Probability.uniformSphereMeasure` on
$S^2 \subset \mathbb{R}^3$:

1. **Kirchhoff operators and time differentiation**
   (`PaperLib.MeasureTheory.kirchhoffPosIntegrand`,
   `PaperLib.MeasureTheory.kirchhoffPosIntegral`,
   `PaperLib.MeasureTheory.kirchhoffLaplacianIntegral`,
   `PaperLib.MeasureTheory.kirchhoffWaveEvolution`,
   `PaperLib.MeasureTheory.kirchhoffWaveOperator`):
   - For $v_0 \in C^1(\mathbb{R}^3)$, Leibniz differentiation under the spherical integral proves
     `PaperLib.MeasureTheory.hasDerivAt_waveSphereConv_time`:
     $\partial_t \mathcal{S}_t(v_0)(x) =
     \int_{S^2} (v_0(x - t u) - t\, Dv_0(x - t u)(u))\, d\sigma_{\mathrm{unif}}(u)$, whence
     `kirchhoffWaveEvolution v₀ v₀Tilde t x =`
     `kirchhoffPosIntegral v₀ t x + waveSphereConv t v₀Tilde x`.
2. **Exact Kirchhoff–Laplacian representation**
   (`PaperLib.MeasureTheory.kirchhoffPosIntegral_eq_add_kirchhoffLaplacianIntegral`,
   `PaperLib.MeasureTheory.kirchhoffWaveEvolution_eq_kirchhoffWaveOperator`):
   - For $v_0 \in C^2(\mathbb{R}^3)$, every $t \in \mathbb{R}$, and every $x \in \mathbb{R}^3$,
     we prove the exact radial Poisson–Kirchhoff identity
     $\partial_t \mathcal{S}_t(v_0)(x) = v_0(x) + \int_0^t \mathcal{S}_s(\Delta v_0)(x)\, ds$,
     so that `kirchhoffWaveEvolution v₀ v₀Tilde t x = kirchhoffWaveOperator v₀ v₀Tilde t x`.
   - The proof combines Green's second identity
     (`ContDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian`), polar coordinates
     (`TauCeti.integral_eq_integral_Ioi_integral_toSphere`), and radial test primitives
     (`TauCeti.exists_contDiff_eq_pow_mul_deriv`) with the du Bois–Reymond lemma and one-dimensional
     integration by parts.
3. **Continuity and quantitative difference estimates**:
   - Continuity of `PaperLib.MeasureTheory.waveSphereConv`, together with quantitative supremum,
     time-increment, and spatial-difference Laplacian bounds via `TauCeti.norm_laplacian_le`.

## Main definitions

* `PaperLib.MeasureTheory.kirchhoffPosIntegrand`, `PaperLib.MeasureTheory.kirchhoffPosIntegral`:
  integrand and spherical average for the position-data term $\partial_t \mathcal{S}_t(v_0)(x)$.
* `PaperLib.MeasureTheory.kirchhoffLaplacianIntegral`: time integral
  $\int_0^t \mathcal{S}_s(\Delta v_0)(x)\, ds$.
* `PaperLib.MeasureTheory.kirchhoffWaveEvolution`: intrinsic Kirchhoff wave evolution
  $\partial_t \mathcal{S}_t(v_0)(x) + \mathcal{S}_t(\tilde{v}_0)(x)$.
* `PaperLib.MeasureTheory.kirchhoffWaveOperator`: Laplacian-integral Kirchhoff operator
  $v_0(x) + \int_0^t \mathcal{S}_s(\Delta v_0)(x)\, ds + \mathcal{S}_t(\tilde{v}_0)(x)$.

## Main results

* `PaperLib.MeasureTheory.continuous_waveSphereConv_time`,
  `PaperLib.MeasureTheory.hasDerivAt_waveSphereConv_time`,
  `PaperLib.MeasureTheory.deriv_waveSphereConv_time`,
  `PaperLib.MeasureTheory.kirchhoffWaveEvolution_eq`:
  continuity and time differentiation of $\mathcal{S}_t(v_0)(x)$ for $C^1$ initial position.
* `PaperLib.MeasureTheory.kirchhoffPosIntegral_eq_add_kirchhoffLaplacianIntegral`,
  `PaperLib.MeasureTheory.kirchhoffWaveEvolution_eq_kirchhoffWaveOperator`: exact equality of the
  derivative and Laplacian-integral forms for $C^2$ initial position.
* `PaperLib.MeasureTheory.abs_kirchhoffLaplacianIntegral_le`,
  `PaperLib.MeasureTheory.abs_kirchhoffLaplacianIntegral_le_of_norm_fderiv_fderiv`,
  `PaperLib.MeasureTheory.abs_kirchhoffLaplacianIntegral_sub_time_le`,
  `PaperLib.MeasureTheory.abs_kirchhoffLaplacianIntegral_sub_space_le`:
  quantitative supremum, Hessian, time-increment, and spatial-difference estimates.

## References

* G. B. Folland, *Introduction to Partial Differential Equations*, Princeton University Press,
  Princeton, NJ, 1976, doi:10.1515/9780691213033.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Grad. Stud. Math. **19**, Amer. Math.
  Soc., Providence, RI, 2010, doi:10.1090/gsm/019.
* F. John, *Partial Differential Equations*, Appl. Math. Sci. **1**, Springer, New York, 1971,
  doi:10.1007/978-1-4615-9966-1.
* R. C. Dalang and M. Sanz-Solé, *Hölder-Sobolev regularity of the solution to the stochastic wave
  equation in dimension three*, Mem. Amer. Math. Soc. **199** (2009), no. 931,
  doi:10.1090/memo/0931.
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory
open scoped ContDiff Distributions InnerProductSpace NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Kirchhoff evolution operators -/

/-- Pointwise integrand `v₀ (x - t • u) - t * fderiv ℝ v₀ (x - t • u) u` in Kirchhoff's
differentiated spherical mean formula. -/
@[expose] def kirchhoffPosIntegrand (v₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  v₀ (x - t • (u : EuclideanSpace ℝ (Fin 3))) -
    t * fderiv ℝ v₀ (x - t • (u : EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3))

/-- Definitional formula for `PaperLib.MeasureTheory.kirchhoffPosIntegrand`. -/
theorem kirchhoffPosIntegrand_def (v₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    kirchhoffPosIntegrand v₀ t x u =
      v₀ (x - t • (u : EuclideanSpace ℝ (Fin 3))) -
        t * fderiv ℝ v₀ (x - t • (u : EuclideanSpace ℝ (Fin 3)))
          (u : EuclideanSpace ℝ (Fin 3)) := rfl

/-- Evaluation lemma for `PaperLib.MeasureTheory.kirchhoffPosIntegrand`. -/
@[grind =]
theorem kirchhoffPosIntegrand_apply (v₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    kirchhoffPosIntegrand v₀ t x u =
      v₀ (x - t • (u : EuclideanSpace ℝ (Fin 3))) -
        t * fderiv ℝ v₀ (x - t • (u : EuclideanSpace ℝ (Fin 3)))
          (u : EuclideanSpace ℝ (Fin 3)) := rfl

/-- At `t = 0`, `kirchhoffPosIntegrand v₀ 0 x u = v₀ x`. -/
theorem kirchhoffPosIntegrand_zero (v₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    kirchhoffPosIntegrand v₀ 0 x u = v₀ x := by
  simp [kirchhoffPosIntegrand_apply]

/-- Spherical average of `kirchhoffPosIntegrand v₀ t x` over the unit sphere `S²` with respect to
`TauCeti.Probability.uniformSphereMeasure`. -/
@[expose] def kirchhoffPosIntegral (v₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, kirchhoffPosIntegrand v₀ t x u
    ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))

/-- Definitional formula for `PaperLib.MeasureTheory.kirchhoffPosIntegral`. -/
theorem kirchhoffPosIntegral_def (v₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    kirchhoffPosIntegral v₀ t x =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, kirchhoffPosIntegrand v₀ t x u
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := rfl

/-- Evaluation lemma for `PaperLib.MeasureTheory.kirchhoffPosIntegral`. -/
@[grind =]
theorem kirchhoffPosIntegral_apply (v₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    kirchhoffPosIntegral v₀ t x =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, kirchhoffPosIntegrand v₀ t x u
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := rfl

/-- At `t = 0`, `kirchhoffPosIntegral v₀ 0 x = v₀ x`. -/
theorem kirchhoffPosIntegral_zero (v₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    kirchhoffPosIntegral v₀ 0 x = v₀ x := by
  simp [kirchhoffPosIntegral_apply, kirchhoffPosIntegrand_zero, integral_const]

/-- Time integral `∫ s in 0..t, waveSphereConv s (Δ v₀) x` appearing in the Laplacian
representation of the 3D Kirchhoff wave evolution. -/
@[expose] def kirchhoffLaplacianIntegral (v₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ s in (0 : ℝ)..t, waveSphereConv s (Δ v₀) x

/-- Definitional formula for `PaperLib.MeasureTheory.kirchhoffLaplacianIntegral`. -/
theorem kirchhoffLaplacianIntegral_def (v₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    kirchhoffLaplacianIntegral v₀ t x = ∫ s in (0 : ℝ)..t, waveSphereConv s (Δ v₀) x := rfl

/-- Evaluation lemma for `PaperLib.MeasureTheory.kirchhoffLaplacianIntegral`. -/
@[grind =]
theorem kirchhoffLaplacianIntegral_apply (v₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    kirchhoffLaplacianIntegral v₀ t x = ∫ s in (0 : ℝ)..t, waveSphereConv s (Δ v₀) x := rfl

/-- At `t = 0`, `kirchhoffLaplacianIntegral v₀ 0 x = 0`. -/
theorem kirchhoffLaplacianIntegral_zero (v₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    kirchhoffLaplacianIntegral v₀ 0 x = 0 := by
  simp [kirchhoffLaplacianIntegral_apply]

/-- Intrinsic 3D homogeneous wave evolution `∂_t (S_t(v₀))(x) + S_t(v₀Tilde)(x)`. -/
@[expose] def kirchhoffWaveEvolution (v₀ v₀Tilde : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  _root_.deriv (fun s ↦ waveSphereConv s v₀ x) t + waveSphereConv t v₀Tilde x

/-- Definitional formula for `PaperLib.MeasureTheory.kirchhoffWaveEvolution`. -/
theorem kirchhoffWaveEvolution_def (v₀ v₀Tilde : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    kirchhoffWaveEvolution v₀ v₀Tilde t x =
      _root_.deriv (fun s ↦ waveSphereConv s v₀ x) t + waveSphereConv t v₀Tilde x := rfl

/-- Evaluation lemma for `PaperLib.MeasureTheory.kirchhoffWaveEvolution`. -/
@[grind =]
theorem kirchhoffWaveEvolution_apply (v₀ v₀Tilde : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    kirchhoffWaveEvolution v₀ v₀Tilde t x =
      _root_.deriv (fun s ↦ waveSphereConv s v₀ x) t + waveSphereConv t v₀Tilde x := rfl

/-- Laplacian-integral form of the 3D Kirchhoff wave operator:
`v₀ x + ∫ s in 0..t, waveSphereConv s (Δ v₀) x + waveSphereConv t v₀Tilde x`. -/
@[expose] def kirchhoffWaveOperator (v₀ v₀Tilde : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  v₀ x + kirchhoffLaplacianIntegral v₀ t x + waveSphereConv t v₀Tilde x

/-- Definitional formula for `PaperLib.MeasureTheory.kirchhoffWaveOperator`. -/
theorem kirchhoffWaveOperator_def (v₀ v₀Tilde : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    kirchhoffWaveOperator v₀ v₀Tilde t x =
      v₀ x + kirchhoffLaplacianIntegral v₀ t x + waveSphereConv t v₀Tilde x := rfl

/-- Evaluation lemma for `PaperLib.MeasureTheory.kirchhoffWaveOperator`. -/
@[grind =]
theorem kirchhoffWaveOperator_apply (v₀ v₀Tilde : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    kirchhoffWaveOperator v₀ v₀Tilde t x =
      v₀ x + kirchhoffLaplacianIntegral v₀ t x + waveSphereConv t v₀Tilde x := rfl

/-- At `t = 0`, `kirchhoffWaveOperator v₀ v₀Tilde 0 x = v₀ x`. -/
theorem kirchhoffWaveOperator_zero (v₀ v₀Tilde : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    kirchhoffWaveOperator v₀ v₀Tilde 0 x = v₀ x := by
  simp [kirchhoffWaveOperator_apply, kirchhoffLaplacianIntegral_zero, waveSphereConv_zero]

/-! ### Time differentiation of spherical means (`C¹` initial position) -/

/-- Continuity of the spherical average `s ↦ ∫ u, φ (x - s • u) ∂σ` for continuous `φ`. -/
theorem continuous_integral_uniformSphere_sub_smul {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ : Continuous φ) (x : EuclideanSpace ℝ (Fin 3)) :
    Continuous fun s : ℝ ↦
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        φ (x - s • (u : EuclideanSpace ℝ (Fin 3)))
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
  refine continuous_iff_continuousAt.mpr fun s₀ ↦ ?_
  obtain ⟨M, hM⟩ := (isCompact_closedBall x (|s₀| + 1)).exists_bound_of_continuousOn hφ.continuousOn
  have hbound : ∀ᶠ s in 𝓝 s₀, ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖φ (x - s • (u : EuclideanSpace ℝ (Fin 3)))‖ ≤ M := by
    filter_upwards [Metric.ball_mem_nhds s₀ one_pos] with s hs u
    refine hM (x - s • (u : EuclideanSpace ℝ (Fin 3))) ?_
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs]
    have hdist : |s - s₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    have htri : |s| ≤ |s - s₀| + |s₀| := by
      simpa [sub_add_cancel] using abs_add_le (s - s₀) s₀
    linarith
  refine continuousAt_of_dominated (bound := fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
  · refine Filter.Eventually.of_forall fun s ↦ ?_
    exact (hφ.comp (continuous_const.sub
      ((continuous_const_smul s).comp continuous_subtype_val))).aestronglyMeasurable
  · exact hbound.mono fun s hs ↦ Filter.Eventually.of_forall hs
  · exact Filter.Eventually.of_forall fun u ↦
      (hφ.comp (continuous_const.sub (continuous_id.smul continuous_const))).continuousAt

/-- Continuity of `s ↦ waveSphereConv s φ x` for continuous `φ`. -/
theorem continuous_waveSphereConv_time {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : Continuous φ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Continuous fun s : ℝ ↦ waveSphereConv s φ x := by
  have h : (fun s : ℝ ↦ waveSphereConv s φ x) = fun s : ℝ ↦
      s * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        φ (x - s • (u : EuclideanSpace ℝ (Fin 3)))
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
    funext s
    exact waveSphereConv_def s φ x
  rw [h]
  exact continuous_id.mul (continuous_integral_uniformSphere_sub_smul hφ x)

/-- **Time differentiation of `waveSphereConv` for `C¹` functions.** If `v₀` is `C¹` on `ℝ³`, then
`s ↦ waveSphereConv s v₀ x` has derivative `kirchhoffPosIntegral v₀ t x` at every `t : ℝ`. -/
theorem hasDerivAt_waveSphereConv_time {v₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hv₀ : ContDiff ℝ 1 v₀) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun s ↦ waveSphereConv s v₀ x) (kirchhoffPosIntegral v₀ t x) t := by
  set σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  have hfun : (fun s : ℝ ↦ waveSphereConv s v₀ x) = fun s : ℝ ↦
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        s * v₀ (x - s • (u : EuclideanSpace ℝ (Fin 3))) ∂σ := by
    funext s
    rw [waveSphereConv_def, integral_const_mul]
  rw [hfun, kirchhoffPosIntegral_def]
  have hcont₀ : Continuous v₀ := hv₀.continuous
  have hcont₁ : Continuous (fderiv ℝ v₀) := hv₀.continuous_fderiv one_ne_zero
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x (|t| + 1)).exists_bound_of_continuousOn
    hcont₀.continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall x (|t| + 1)).exists_bound_of_continuousOn
    hcont₁.continuousOn
  have hball_mem : ∀ s ∈ Metric.ball t 1, ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      x - s • (u : EuclideanSpace ℝ (Fin 3)) ∈ Metric.closedBall x (|t| + 1) := by
    intro s hs u
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs]
    have hst : |s - t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    have htri : |s| ≤ |s - t| + |t| := by
      simpa [sub_add_cancel] using abs_add_le (s - t) t
    linarith
  have hdiff : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ s ∈ Metric.ball t 1,
      HasDerivAt (fun r : ℝ ↦ r * v₀ (x - r • (u : EuclideanSpace ℝ (Fin 3))))
        (kirchhoffPosIntegrand v₀ s x u) s := by
    intro u s _
    have hray : HasDerivAt (fun r : ℝ ↦ x - r • (u : EuclideanSpace ℝ (Fin 3)))
        (-(u : EuclideanSpace ℝ (Fin 3))) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ r • (u : EuclideanSpace ℝ (Fin 3)))
          ((1 : ℝ) • (u : EuclideanSpace ℝ (Fin 3))) s :=
        (hasDerivAt_id s).smul_const (u : EuclideanSpace ℝ (Fin 3))
      convert (hasDerivAt_const s x).fun_sub h1 using 1
      simp
    have hcomp : HasDerivAt (fun r : ℝ ↦ v₀ (x - r • (u : EuclideanSpace ℝ (Fin 3))))
        (fderiv ℝ v₀ (x - s • (u : EuclideanSpace ℝ (Fin 3)))
          (-(u : EuclideanSpace ℝ (Fin 3)))) s :=
      ((hv₀.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt s hray
    have hprod := (hasDerivAt_id' s).mul hcomp
    have hval : 1 * v₀ (x - s • (u : EuclideanSpace ℝ (Fin 3))) +
        s * fderiv ℝ v₀ (x - s • (u : EuclideanSpace ℝ (Fin 3)))
          (-(u : EuclideanSpace ℝ (Fin 3))) = kirchhoffPosIntegrand v₀ s x u := by
      simp only [kirchhoffPosIntegrand_apply, one_mul, map_neg, mul_neg, sub_eq_add_neg]
    rw [hval] at hprod
    exact hprod
  have hmeas_F : ∀ s : ℝ, AEStronglyMeasurable
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        s * v₀ (x - s • (u : EuclideanSpace ℝ (Fin 3)))) σ := fun s ↦
    (continuous_const.mul (hcont₀.comp (continuous_const.sub
      ((continuous_const_smul s).comp continuous_subtype_val)))).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        kirchhoffPosIntegrand v₀ t x u) σ := by
    have hc1 : Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        v₀ (x - t • (u : EuclideanSpace ℝ (Fin 3))) :=
      hcont₀.comp (continuous_const.sub ((continuous_const_smul t).comp continuous_subtype_val))
    have hc2 : Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        t * fderiv ℝ v₀ (x - t • (u : EuclideanSpace ℝ (Fin 3)))
          (u : EuclideanSpace ℝ (Fin 3)) :=
      continuous_const.mul
        ((hcont₁.comp (continuous_const.sub
          ((continuous_const_smul t).comp continuous_subtype_val))).clm_apply
            continuous_subtype_val)
    exact (hc1.sub hc2).aestronglyMeasurable
  have hint_F : Integrable
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        t * v₀ (x - t • (u : EuclideanSpace ℝ (Fin 3)))) σ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact continuous_const.mul (hcont₀.comp (continuous_const.sub
      ((continuous_const_smul t).comp continuous_subtype_val)))
  have hbound : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ s ∈ Metric.ball t 1,
      ‖kirchhoffPosIntegrand v₀ s x u‖ ≤ M₀ + (|t| + 1) * M₁ := by
    intro u s hs
    have hmem := hball_mem s hs u
    have h0 : ‖v₀ (x - s • (u : EuclideanSpace ℝ (Fin 3)))‖ ≤ M₀ := hM₀ _ hmem
    have h1 : ‖fderiv ℝ v₀ (x - s • (u : EuclideanSpace ℝ (Fin 3)))‖ ≤ M₁ := hM₁ _ hmem
    have hs_le : |s| ≤ |t| + 1 := by
      have hst : |s - t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      have htri : |s| ≤ |s - t| + |t| := by simpa [sub_add_cancel] using abs_add_le (s - t) t
      linarith
    have hterm : ‖s * fderiv ℝ v₀ (x - s • (u : EuclideanSpace ℝ (Fin 3)))
        (u : EuclideanSpace ℝ (Fin 3))‖ ≤ (|t| + 1) * M₁ := by
      rw [norm_mul, Real.norm_eq_abs]
      calc
        |s| * ‖fderiv ℝ v₀ (x - s • (u : EuclideanSpace ℝ (Fin 3)))
            (u : EuclideanSpace ℝ (Fin 3))‖
            ≤ |s| * (‖fderiv ℝ v₀ (x - s • (u : EuclideanSpace ℝ (Fin 3)))‖ *
                ‖(u : EuclideanSpace ℝ (Fin 3))‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (abs_nonneg s)
        _ = |s| * ‖fderiv ℝ v₀ (x - s • (u : EuclideanSpace ℝ (Fin 3)))‖ := by
          rw [norm_eq_of_mem_sphere u, mul_one]
        _ ≤ (|t| + 1) * M₁ := mul_le_mul hs_le h1 (norm_nonneg _) (by positivity)
    rw [kirchhoffPosIntegrand_apply]
    exact (norm_sub_le _ _).trans (add_le_add h0 hterm)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t one_pos)
    (Filter.Eventually.of_forall hmeas_F) hint_F hmeas_F'
    (Filter.Eventually.of_forall hbound) (integrable_const _)
    (Filter.Eventually.of_forall hdiff)).2

/-- Derivative identity `deriv (s ↦ waveSphereConv s v₀ x) t = kirchhoffPosIntegral v₀ t x` for
`C¹` functions `v₀`. -/
theorem deriv_waveSphereConv_time {v₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hv₀ : ContDiff ℝ 1 v₀) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    _root_.deriv (fun s ↦ waveSphereConv s v₀ x) t = kirchhoffPosIntegral v₀ t x :=
  (hasDerivAt_waveSphereConv_time hv₀ t x).deriv

/-- Explicit integral formula for `kirchhoffWaveEvolution` when `v₀` is `C¹`:
`kirchhoffWaveEvolution v₀ v₀Tilde t x =
kirchhoffPosIntegral v₀ t x + waveSphereConv t v₀Tilde x`. -/
theorem kirchhoffWaveEvolution_eq {v₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hv₀ : ContDiff ℝ 1 v₀) (v₀Tilde : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    kirchhoffWaveEvolution v₀ v₀Tilde t x =
      kirchhoffPosIntegral v₀ t x + waveSphereConv t v₀Tilde x := by
  rw [kirchhoffWaveEvolution_def, deriv_waveSphereConv_time hv₀ t x]

/-- At `t = 0`, `kirchhoffWaveEvolution v₀ v₀Tilde 0 x = v₀ x` for `C¹` initial position `v₀`. -/
theorem kirchhoffWaveEvolution_zero {v₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hv₀ : ContDiff ℝ 1 v₀) (v₀Tilde : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    kirchhoffWaveEvolution v₀ v₀Tilde 0 x = v₀ x := by
  rw [kirchhoffWaveEvolution_eq hv₀, kirchhoffPosIntegral_zero, waveSphereConv_zero, add_zero]

/-! ### Exact Kirchhoff–Laplacian representation (`C²` initial position) -/

/-- Centered radial spherical average `r ↦ ∫_{S²} f (r • u) ∂σ_unif(u)`. -/
private def sphereAvg (f : EuclideanSpace ℝ (Fin 3) → ℝ) (r : ℝ) : ℝ :=
  ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    f (r • (u : EuclideanSpace ℝ (Fin 3)))
      ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))

/-- Derivative of `sphereAvg f` for `C¹` functions `f`. -/
private lemma hasDerivAt_sphereAvg {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiff ℝ 1 f) (s : ℝ) :
    HasDerivAt (sphereAvg f)
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        fderiv ℝ f (s • (u : EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3))
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) s := by
  set σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  have hcont₀ : Continuous f := hf.continuous
  have hcont₁ : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (|s| + 1))
    |>.exists_bound_of_continuousOn hcont₁.continuousOn
  have hdiff : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ r ∈ Metric.ball s 1,
      HasDerivAt (fun τ : ℝ ↦ f (τ • (u : EuclideanSpace ℝ (Fin 3))))
        (fderiv ℝ f (r • (u : EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3))) r := by
    intro u r _
    have hray : HasDerivAt (fun τ : ℝ ↦ τ • (u : EuclideanSpace ℝ (Fin 3)))
        (u : EuclideanSpace ℝ (Fin 3)) r := by
      simpa using (hasDerivAt_id r).smul_const (u : EuclideanSpace ℝ (Fin 3))
    exact ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt r hray
  have hbound : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ r ∈ Metric.ball s 1,
      ‖fderiv ℝ f (r • (u : EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3))‖ ≤ M₁ := by
    intro u r hr
    have hmem : r • (u : EuclideanSpace ℝ (Fin 3)) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (|s| + 1) := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs]
      have hrs : |r - s| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hr
      have htri : |r| ≤ |r - s| + |s| := by simpa [sub_add_cancel] using abs_add_le (r - s) s
      linarith
    calc
      ‖fderiv ℝ f (r • (u : EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3))‖
          ≤ ‖fderiv ℝ f (r • (u : EuclideanSpace ℝ (Fin 3)))‖ *
              ‖(u : EuclideanSpace ℝ (Fin 3))‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ f (r • (u : EuclideanSpace ℝ (Fin 3)))‖ := by
        rw [norm_eq_of_mem_sphere u, mul_one]
      _ ≤ M₁ := hM₁ _ hmem
  have hmeas_F : ∀ r : ℝ, AEStronglyMeasurable
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        f (r • (u : EuclideanSpace ℝ (Fin 3)))) σ := fun r ↦
    (hcont₀.comp ((continuous_const_smul r).comp continuous_subtype_val)).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        fderiv ℝ f (s • (u : EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3))) σ :=
    ((hcont₁.comp ((continuous_const_smul s).comp continuous_subtype_val)).clm_apply
      continuous_subtype_val).aestronglyMeasurable
  have hint_F : Integrable
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        f (s • (u : EuclideanSpace ℝ (Fin 3)))) σ :=
    (hcont₀.comp ((continuous_const_smul s).comp continuous_subtype_val))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s one_pos)
    (Filter.Eventually.of_forall hmeas_F) hint_F hmeas_F'
    (Filter.Eventually.of_forall hbound) (integrable_const M₁)
    (Filter.Eventually.of_forall hdiff)).2

/-- For a `C²` function `f` on `ℝ³`, the radial spherical average `sphereAvg f` satisfies the exact
ODE `s₀ ^ 2 * deriv (sphereAvg f) s₀ = ∫ τ in 0..s₀, τ ^ 2 * sphereAvg (Δ f) τ` for `s₀ > 0`. -/
private lemma sq_mul_deriv_sphereAvg_eq_integral_laplacian {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiff ℝ 2 f) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    s₀ ^ 2 * _root_.deriv (sphereAvg f) s₀ =
      ∫ τ in (0 : ℝ)..s₀, τ ^ 2 * sphereAvg (Δ f) τ := by
  set σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  set R : ℝ := s₀ + 1
  have hR : 0 < R := by linarith
  have hvol_pos :
      (0 : ℝ) < (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ := by
    have : NeZero (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
      ⟨(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere_ne_zero⟩
    exact measureReal_univ_pos
  have hσ_eq : ∀ g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ,
      ∫ u, g u ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ *
          ∫ u, g u ∂σ := by
    intro g
    have hdef : σ = ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere Set.univ)⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
      TauCeti.Probability.uniformSphereMeasure_def (EuclideanSpace ℝ (Fin 3))
    rw [hdef, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ← Measure.real_def,
      mul_inv_cancel_left₀ hvol_pos.ne']
  have hΦ_diff : ∀ r : ℝ, HasDerivAt (sphereAvg f)
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        fderiv ℝ f (r • (u : EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3)) ∂σ) r :=
    fun r ↦ hasDerivAt_sphereAvg (hf.of_le (by norm_num)) r
  have hΦ_deriv_cont : Continuous (_root_.deriv (sphereAvg f)) := by
    have hderiv_eq : _root_.deriv (sphereAvg f) = fun r : ℝ ↦
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          fderiv ℝ f (r • (u : EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3)) ∂σ :=
      funext fun r ↦ (hΦ_diff r).deriv
    rw [hderiv_eq]
    refine continuous_iff_continuousAt.mpr fun r₀ ↦ ?_
    have hcont₁ : Continuous (fderiv ℝ f) := (hf.of_le (by norm_num)).continuous_fderiv one_ne_zero
    obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (|r₀| + 1))
      |>.exists_bound_of_continuousOn hcont₁.continuousOn
    refine continuousAt_of_dominated (bound := fun _ ↦ M₁) ?_ ?_ (integrable_const M₁) ?_
    · exact Filter.Eventually.of_forall fun r ↦
        ((hcont₁.comp ((continuous_const_smul r).comp continuous_subtype_val)).clm_apply
          continuous_subtype_val).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds r₀ one_pos] with r hr
      refine Filter.Eventually.of_forall fun u ↦ ?_
      have hmem : r • (u : EuclideanSpace ℝ (Fin 3)) ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (|r₀| + 1) := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere u, mul_one,
          Real.norm_eq_abs]
        have hrr₀ : |r - r₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hr
        have htri : |r| ≤ |r - r₀| + |r₀| := by simpa [sub_add_cancel] using abs_add_le (r - r₀) r₀
        linarith
      calc
        ‖fderiv ℝ f (r • (u : EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3))‖
            ≤ ‖fderiv ℝ f (r • (u : EuclideanSpace ℝ (Fin 3)))‖ *
                ‖(u : EuclideanSpace ℝ (Fin 3))‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ f (r • (u : EuclideanSpace ℝ (Fin 3)))‖ := by
          rw [norm_eq_of_mem_sphere u, mul_one]
        _ ≤ M₁ := hM₁ _ hmem
    · exact Filter.Eventually.of_forall fun u ↦
        ((hcont₁.comp (continuous_id.smul continuous_const)).clm_apply
          continuous_const).continuousAt
  have hΦΔ_cont : Continuous (sphereAvg (Δ f)) := by
    have hcomp : sphereAvg (Δ f) = fun r : ℝ ↦
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (fun y ↦ Δ f (-y)) (0 - r • (u : EuclideanSpace ℝ (Fin 3))) ∂σ := by
      funext r
      simp [sphereAvg, σ]
    rw [hcomp]
    exact continuous_integral_uniformSphere_sub_smul (hf.continuous_laplacian.comp continuous_neg) 0
  set P : ℝ → ℝ := fun r ↦ ∫ τ in (0 : ℝ)..r, τ ^ 2 * sphereAvg (Δ f) τ
  have hP_deriv : ∀ r : ℝ, HasDerivAt P (r ^ 2 * sphereAvg (Δ f) r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right
      (((continuous_pow 2).mul hΦΔ_cont).intervalIntegrable _ _)
      (((continuous_pow 2).mul hΦΔ_cont).stronglyMeasurableAtFilter _ _)
      (((continuous_pow 2).mul hΦΔ_cont).continuousAt)
  have hP_cont : Continuous P :=
    continuous_iff_continuousAt.mpr fun r ↦ (hP_deriv r).continuousAt
  have htest : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Set.Ioo 0 R →
      ∫ r, ψ r • (_root_.deriv (sphereAvg f) r - P r / r ^ 2) = 0 := by
    intro ψ hψ _ hψs
    have hd3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
    obtain ⟨R', hR'0, hR'R, ρ, hρ, hρ0, -, hψρ⟩ :=
      TauCeti.exists_contDiff_eq_pow_mul_deriv 3 hR hψ hψs
    have hρ' : ContDiff ℝ ∞ (_root_.deriv ρ) := (contDiff_infty_iff_deriv.1 hρ).2
    set Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, Metric.isOpen_ball⟩
    have hχ_supp : tsupport (fun y : EuclideanSpace ℝ (Fin 3) ↦ ρ (‖y‖ ^ 2)) ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R' := by
      refine (closure_mono fun y hy ↦ ?_).trans Metric.closure_ball_subset_closedBall
      rw [mem_ball_zero_iff]
      by_contra h
      exact hy (hρ0 _ (pow_le_pow_left₀ hR'0.le (not_lt.mp h) 2))
    have hχΩ : tsupport (fun y : EuclideanSpace ℝ (Fin 3) ↦ ρ (‖y‖ ^ 2)) ⊆ Ω :=
      hχ_supp.trans (Metric.closedBall_subset_ball hR'R)
    let χ : 𝓓(Ω, ℝ) :=
      ⟨fun y ↦ ρ (‖y‖ ^ 2), hρ.comp (contDiff_norm_sq ℝ),
        (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hχ_supp, hχΩ⟩
    have hχ_coe : (χ : EuclideanSpace ℝ (Fin 3) → ℝ) = fun y ↦ ρ (‖y‖ ^ 2) := rfl
    have hgreen := hf.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) χ
    have hΔχ : Δ (χ : EuclideanSpace ℝ (Fin 3) → ℝ) = fun y ↦
        4 * ‖y‖ ^ 2 * _root_.deriv (_root_.deriv ρ) (‖y‖ ^ 2) +
          2 * (3 : ℝ) * _root_.deriv ρ (‖y‖ ^ 2) := by
      funext y
      rw [hχ_coe, (hρ.of_le (by simp)).laplacian_comp_norm_sq, hd3]
      norm_num
    have hΔχ_cont : Continuous (Δ (χ : EuclideanSpace ℝ (Fin 3) → ℝ)) :=
      ((hρ.comp (contDiff_norm_sq ℝ)).of_le (by simp)).continuous_laplacian
    have hlhs_int : Integrable (fun y ↦ Δ (χ : EuclideanSpace ℝ (Fin 3) → ℝ) y • f y) volume :=
      (hΔχ_cont.smul hf.continuous).integrable_of_hasCompactSupport
        (χ.hasCompactSupport.laplacian.smul_right)
    have hrhs_int : Integrable (fun y ↦ (χ : EuclideanSpace ℝ (Fin 3) → ℝ) y • Δ f y) volume :=
      (χ.contDiff.continuous.smul hf.continuous_laplacian).integrable_of_hasCompactSupport
        χ.hasCompactSupport.smul_right
    have hlhs_polar :
        ∫ y, Δ (χ : EuclideanSpace ℝ (Fin 3) → ℝ) y • f y ∂volume =
          (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ *
            (2 * ∫ r in (0 : ℝ)..R, _root_.deriv ψ r * sphereAvg f r) := by
      rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hlhs_int]
      have hinner : ∀ r ∈ Set.Ioi (0 : ℝ),
          r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) •
            ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
              Δ (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (r • (u : EuclideanSpace ℝ (Fin 3))) •
                f (r • (u : EuclideanSpace ℝ (Fin 3)))
                  ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
          (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ *
            (2 * (_root_.deriv ψ r * sphereAvg f r)) := by
        intro r hr
        have hrpos : 0 < r := hr
        have hnorm : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ‖r • (u : EuclideanSpace ℝ (Fin 3))‖ = r := fun u ↦ by
          rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hrpos.le]
        simp_rw [hΔχ, hnorm, smul_eq_mul]
        rw [integral_const_mul, hσ_eq, hd3]
        have hpow := TauCeti.pow_mul_add_eq_two_mul_deriv (n := 3) (by norm_num)
          (hρ'.differentiable (by simp) (r ^ 2)) hψρ hrpos
        have hpow' : r ^ (3 - 1) * (4 * r ^ 2 * _root_.deriv (_root_.deriv ρ) (r ^ 2) +
            2 * (3 : ℝ) * _root_.deriv ρ (r ^ 2)) = 2 * _root_.deriv ψ r := by
          simpa using hpow
        calc
          _ = (r ^ (3 - 1) * (4 * r ^ 2 * _root_.deriv (_root_.deriv ρ) (r ^ 2) +
                2 * (3 : ℝ) * _root_.deriv ρ (r ^ 2))) *
                ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ *
                  sphereAvg f r) := by
            simp only [sphereAvg]
            ring
          _ = (2 * _root_.deriv ψ r) *
                ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ *
                  sphereAvg f r) := by
            rw [hpow']
          _ = _ := by ring
      rw [setIntegral_congr_fun measurableSet_Ioi hinner]
      have hcut : ∫ r in Set.Ioi (0 : ℝ),
          (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ *
            (2 * (_root_.deriv ψ r * sphereAvg f r)) =
          ∫ r in Set.Ioc (0 : ℝ) R,
            (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ *
              (2 * (_root_.deriv ψ r * sphereAvg f r)) := by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          Set.Ioc_subset_Ioi_self fun r ⟨_, hnr⟩ ↦ ?_
        have hnot : r ∉ tsupport (_root_.deriv ψ) := fun h ↦
          hnr ⟨(hψs (tsupport_deriv_subset h)).1, (hψs (tsupport_deriv_subset h)).2.le⟩
        simp [image_eq_zero_of_notMem_tsupport hnot]
      rw [hcut, ← intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have hrhs_polar :
        ∫ y, (χ : EuclideanSpace ℝ (Fin 3) → ℝ) y • Δ f y ∂volume =
          (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ *
            ∫ r in (0 : ℝ)..R, ρ (r ^ 2) * (r ^ 2 * sphereAvg (Δ f) r) := by
      rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hrhs_int]
      have hinner : ∀ r ∈ Set.Ioi (0 : ℝ),
          r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) •
            ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
              (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (r • (u : EuclideanSpace ℝ (Fin 3))) •
                Δ f (r • (u : EuclideanSpace ℝ (Fin 3)))
                  ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
          (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ *
            (ρ (r ^ 2) * (r ^ 2 * sphereAvg (Δ f) r)) := by
        intro r hr
        have hrpos : 0 < r := hr
        have hnorm : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ‖r • (u : EuclideanSpace ℝ (Fin 3))‖ = r := fun u ↦ by
          rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hrpos.le]
        simp_rw [hχ_coe, hnorm, smul_eq_mul]
        rw [integral_const_mul, hσ_eq, hd3]
        simp only [sphereAvg]
        norm_num
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hinner]
      have hcut : ∫ r in Set.Ioi (0 : ℝ),
          (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ *
            (ρ (r ^ 2) * (r ^ 2 * sphereAvg (Δ f) r)) =
          ∫ r in Set.Ioc (0 : ℝ) R,
            (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ *
              (ρ (r ^ 2) * (r ^ 2 * sphereAvg (Δ f) r)) := by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          Set.Ioc_subset_Ioi_self fun r ⟨hr, hnr⟩ ↦ ?_
        have hge : R ≤ r := le_of_not_ge fun hle ↦ hnr ⟨hr, hle⟩
        have hsq : R' ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hR'0.le (hR'R.le.trans hge) 2
        simp [hρ0 _ hsq]
      rw [hcut, ← intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_const_mul]
    rw [hlhs_polar, hrhs_polar] at hgreen
    have hbal : 2 * ∫ r in (0 : ℝ)..R, _root_.deriv ψ r * sphereAvg f r =
        ∫ r in (0 : ℝ)..R, ρ (r ^ 2) * (r ^ 2 * sphereAvg (Δ f) r) :=
      mul_left_cancel₀ hvol_pos.ne' hgreen
    have hψ0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hψs h).1.ne rfl
    have hψR : ψ R = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hψs h).2.ne rfl
    have hibp1 : ∫ r in (0 : ℝ)..R, _root_.deriv ψ r * sphereAvg f r =
        -∫ r in (0 : ℝ)..R, ψ r * _root_.deriv (sphereAvg f) r := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (a := 0) (b := R) (u := ψ) (u' := _root_.deriv ψ)
        (v := sphereAvg f) (v' := _root_.deriv (sphereAvg f))
        (fun r _ ↦ (hψ.differentiable (by simp) r).hasDerivAt)
        (fun r _ ↦ (hΦ_diff r).deriv ▸ hΦ_diff r)
        ((hψ.continuous_deriv (by simp)).intervalIntegrable 0 R)
        (hΦ_deriv_cont.intervalIntegrable 0 R)
      rw [hψR, hψ0, zero_mul, zero_mul, sub_self, zero_sub] at h
      linarith
    have hρR : ρ (R ^ 2) = 0 := hρ0 _ (pow_le_pow_left₀ hR'0.le hR'R.le 2)
    have hP0 : P 0 = 0 := by simp [P]
    have hρsq_deriv : ∀ r : ℝ, HasDerivAt (fun τ : ℝ ↦ ρ (τ ^ 2))
        (2 * r * _root_.deriv ρ (r ^ 2)) r := fun r ↦ by
      have h := ((hρ.differentiable (by simp) (r ^ 2)).hasDerivAt).comp r (hasDerivAt_pow 2 r)
      have hval : _root_.deriv ρ (r ^ 2) * ((2 : ℕ) * r ^ (2 - 1)) =
          2 * r * _root_.deriv ρ (r ^ 2) := by
        norm_num
        ring
      rw [hval] at h
      exact h
    have hibp2 : ∫ r in (0 : ℝ)..R, ρ (r ^ 2) * (r ^ 2 * sphereAvg (Δ f) r) =
        -∫ r in (0 : ℝ)..R, (2 * r * _root_.deriv ρ (r ^ 2)) * P r := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (a := 0) (b := R) (u := fun r ↦ ρ (r ^ 2)) (u' := fun r ↦ 2 * r * _root_.deriv ρ (r ^ 2))
        (v := P) (v' := fun r ↦ r ^ 2 * sphereAvg (Δ f) r)
        (fun r _ ↦ hρsq_deriv r) (fun r _ ↦ hP_deriv r)
        ((((continuous_const.mul continuous_id).mul
          (hρ'.continuous.comp (continuous_pow 2)))).intervalIntegrable 0 R)
        (((continuous_pow 2).mul hΦΔ_cont).intervalIntegrable 0 R)
      rw [hρR, hP0, zero_mul, mul_zero, sub_self, zero_sub] at h
      exact h
    have hrhs_rew : ∫ r in (0 : ℝ)..R, (2 * r * _root_.deriv ρ (r ^ 2)) * P r =
        2 * ∫ r in (0 : ℝ)..R, ψ r * (P r / r ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ ?_)
      rw [Set.uIoc_of_le hR.le] at hr
      have hrpos : 0 < r := hr.1
      rw [hψρ r hrpos]
      field_simp [hrpos.ne']
    rw [hibp1, hibp2, hrhs_rew] at hbal
    have hIoc_eq : ∫ r in (0 : ℝ)..R, ψ r * _root_.deriv (sphereAvg f) r =
        ∫ r in (0 : ℝ)..R, ψ r * (P r / r ^ 2) := by linarith
    have hsub_int : ∫ r in (0 : ℝ)..R, ψ r * (_root_.deriv (sphereAvg f) r - P r / r ^ 2) = 0 := by
      have hint1 : IntervalIntegrable (fun r ↦ ψ r * _root_.deriv (sphereAvg f) r) volume 0 R :=
        (hψ.continuous.mul hΦ_deriv_cont).intervalIntegrable 0 R
      have hint2 : IntervalIntegrable (fun r ↦ ψ r * (P r / r ^ 2)) volume 0 R := by
        have hcont_on : ContinuousOn (fun r ↦ ψ r * (P r / r ^ 2)) (Set.Ioo 0 R) :=
          hψ.continuous.continuousOn.mul
            (hP_cont.continuousOn.div (continuousOn_pow 2) fun r hr ↦ pow_ne_zero 2 hr.1.ne')
        have hcont_p : Continuous (fun r ↦ ψ r * (P r / r ^ 2)) :=
          hcont_on.continuous_of_tsupport_subset isOpen_Ioo (tsupport_mul_subset_left.trans hψs)
        exact hcont_p.intervalIntegrable 0 R
      simp_rw [mul_sub]
      rw [intervalIntegral.integral_sub hint1 hint2, hIoc_eq, sub_self]
    rw [show (fun r ↦ ψ r • (_root_.deriv (sphereAvg f) r - P r / r ^ 2)) =
        fun r ↦ ψ r * (_root_.deriv (sphereAvg f) r - P r / r ^ 2) from rfl,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc 0 R) fun r hr ↦ ?_,
      ← intervalIntegral.integral_of_le hR.le]
    · exact hsub_int
    · have hnot : r ∉ tsupport ψ := fun h ↦ hr ⟨(hψs h).1, (hψs h).2.le⟩
      simp [image_eq_zero_of_notMem_tsupport hnot]
  have hcont_g : ContinuousOn (fun r ↦ _root_.deriv (sphereAvg f) r - P r / r ^ 2)
      (Set.Ioo 0 R) :=
    hΦ_deriv_cont.continuousOn.sub
      (hP_cont.continuousOn.div (continuousOn_pow 2) fun r hr ↦ pow_ne_zero 2 hr.1.ne')
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hcont_g.locallyIntegrableOn measurableSet_Ioo) htest
  have hae' : (fun r ↦ _root_.deriv (sphereAvg f) r - P r / r ^ 2) =ᵐ[volume.restrict (Set.Ioo 0 R)]
      0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact hae
  have heqOn := Measure.eqOn_open_of_ae_eq hae' isOpen_Ioo hcont_g continuousOn_const
  have hs₀_mem : s₀ ∈ Set.Ioo 0 R := ⟨hs₀, by linarith⟩
  have hdiv : _root_.deriv (sphereAvg f) s₀ = P s₀ / s₀ ^ 2 := sub_eq_zero.mp (heqOn hs₀_mem)
  rw [hdiv, mul_div_cancel₀ _ (pow_ne_zero 2 hs₀.ne')]

/-- Core Kirchhoff–Laplacian identity at the origin for nonnegative radius `t ≥ 0`:
`sphereAvg f t + t * deriv (sphereAvg f) t = f 0 + ∫ s in 0..t, s * sphereAvg (Δ f) s`. -/
private lemma sphereAvg_add_mul_deriv_eq_of_nonneg {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiff ℝ 2 f) {t : ℝ} (ht : 0 ≤ t) :
    sphereAvg f t + t * _root_.deriv (sphereAvg f) t =
      f 0 + ∫ s in (0 : ℝ)..t, s * sphereAvg (Δ f) s := by
  set σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  rcases ht.eq_or_lt with rfl | htpos
  · simp [sphereAvg, integral_const]
  have hΦ_diff : ∀ r : ℝ, HasDerivAt (sphereAvg f)
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        fderiv ℝ f (r • (u : EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3)) ∂σ) r :=
    fun r ↦ hasDerivAt_sphereAvg (hf.of_le (by norm_num)) r
  have hΦ_cont : Continuous (sphereAvg f) :=
    continuous_iff_continuousAt.mpr fun r ↦ (hΦ_diff r).continuousAt
  have hΦΔ_cont : Continuous (sphereAvg (Δ f)) := by
    have hcomp : sphereAvg (Δ f) = fun r : ℝ ↦
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (fun y ↦ Δ f (-y)) (0 - r • (u : EuclideanSpace ℝ (Fin 3))) ∂σ := by
      funext r
      simp [sphereAvg, σ]
    rw [hcomp]
    exact continuous_integral_uniformSphere_sub_smul (hf.continuous_laplacian.comp continuous_neg) 0
  set P : ℝ → ℝ := fun r ↦ ∫ τ in (0 : ℝ)..r, τ ^ 2 * sphereAvg (Δ f) τ
  set Q : ℝ → ℝ := fun r ↦ ∫ τ in (0 : ℝ)..r, τ * sphereAvg (Δ f) τ
  have hP_deriv : ∀ r : ℝ, HasDerivAt P (r ^ 2 * sphereAvg (Δ f) r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right
      (((continuous_pow 2).mul hΦΔ_cont).intervalIntegrable _ _)
      (((continuous_pow 2).mul hΦΔ_cont).stronglyMeasurableAtFilter _ _)
      (((continuous_pow 2).mul hΦΔ_cont).continuousAt)
  have hQ_deriv : ∀ r : ℝ, HasDerivAt Q (r * sphereAvg (Δ f) r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_id.mul hΦΔ_cont).intervalIntegrable _ _)
      ((continuous_id.mul hΦΔ_cont).stronglyMeasurableAtFilter _ _)
      ((continuous_id.mul hΦΔ_cont).continuousAt)
  set H : ℝ → ℝ := fun r ↦ sphereAvg f r + P r / r - Q r
  have hH_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt H 0 r := by
    intro r hr
    have hrpos : 0 < r := hr
    have hode := sq_mul_deriv_sphereAvg_eq_integral_laplacian hf hrpos
    have hΦ' : _root_.deriv (sphereAvg f) r = P r / r ^ 2 := by
      dsimp only [P]
      rw [← hode, mul_div_cancel_left₀ _ (pow_ne_zero 2 hrpos.ne')]
    have h1 : HasDerivAt (sphereAvg f) (P r / r ^ 2) r := by
      simpa only [← hΦ', (hΦ_diff r).deriv] using hΦ_diff r
    have h2 : HasDerivAt (fun s ↦ P s / s) (((r ^ 2 * sphereAvg (Δ f) r) * r - P r * 1) / r ^ 2)
        r :=
      (hP_deriv r).div (hasDerivAt_id r) hrpos.ne'
    have h3 := (h1.add h2).sub (hQ_deriv r)
    convert h3 using 1
    field_simp [hrpos.ne']
    ring
  have hH_const : ∀ r ∈ Set.Ioi (0 : ℝ), H r = H t := fun r hr ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun s hs ↦ (hH_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hH_deriv s hs).deriv) hr htpos
  have hP_div_tendsto : Filter.Tendsto (fun r : ℝ ↦ P r / r) (𝓝[>] 0) (𝓝 0) := by
    have hP0 : P 0 = 0 := by simp [P]
    have hderiv0 := (hP_deriv 0).tendsto_slope_zero_right
    simpa [hP0, zero_pow two_ne_zero, div_eq_inv_mul] using hderiv0
  have hH_tendsto : Filter.Tendsto H (𝓝[>] 0) (𝓝 (f 0)) := by
    have hΦ0 : Filter.Tendsto (sphereAvg f) (𝓝[>] 0) (𝓝 (f 0)) := by
      have h : Filter.Tendsto (sphereAvg f) (𝓝[>] 0) (𝓝 (sphereAvg f 0)) :=
        (hΦ_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      simpa [sphereAvg, integral_const] using h
    have hQ0 : Filter.Tendsto Q (𝓝[>] 0) (𝓝 0) := by
      have hQcont : Continuous Q :=
        continuous_iff_continuousAt.mpr fun r ↦ (hQ_deriv r).continuousAt
      have h : Filter.Tendsto Q (𝓝[>] 0) (𝓝 (Q 0)) :=
        (hQcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      simpa [Q] using h
    simpa using (hΦ0.add hP_div_tendsto).sub hQ0
  have hH_const_tendsto : Filter.Tendsto H (𝓝[>] 0) (𝓝 (H t)) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hH_const r hr).symm
  have hHt : H t = f 0 := tendsto_nhds_unique hH_const_tendsto hH_tendsto
  have hode_t := sq_mul_deriv_sphereAvg_eq_integral_laplacian hf htpos
  have hPt : P t / t = t * _root_.deriv (sphereAvg f) t := by
    dsimp only [P]
    rw [← hode_t]
    field_simp [htpos.ne']
  have hHt' : sphereAvg f t + t * _root_.deriv (sphereAvg f) t - Q t = f 0 := by
    simpa [H, hPt] using hHt
  linarith [hHt']

/-- **Exact Kirchhoff–Laplacian representation of `kirchhoffPosIntegral`.** For every `C²` function
`v₀ : EuclideanSpace ℝ (Fin 3) → ℝ`, every `t : ℝ` (positive, zero, or negative), and every
`x : EuclideanSpace ℝ (Fin 3)`,
`kirchhoffPosIntegral v₀ t x = v₀ x + kirchhoffLaplacianIntegral v₀ t x`. -/
theorem kirchhoffPosIntegral_eq_add_kirchhoffLaplacianIntegral
    {v₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hv₀ : ContDiff ℝ 2 v₀) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    kirchhoffPosIntegral v₀ t x = v₀ x + kirchhoffLaplacianIntegral v₀ t x := by
  set σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  have hneg_pos : ∀ {g : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ 2 g →
      ∀ {r : ℝ}, 0 ≤ r →
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (g (r • (u : EuclideanSpace ℝ (Fin 3))) +
          r * fderiv ℝ g (r • (u : EuclideanSpace ℝ (Fin 3)))
            (u : EuclideanSpace ℝ (Fin 3))) ∂σ) =
      g 0 + ∫ s in (0 : ℝ)..r, s * sphereAvg (Δ g) s := by
    intro g hg r hr
    have hkey := sphereAvg_add_mul_deriv_eq_of_nonneg hg hr
    have hd := (hasDerivAt_sphereAvg (hg.of_le (by norm_num)) r).deriv
    rw [hd] at hkey
    have hint1 : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        g (r • (u : EuclideanSpace ℝ (Fin 3)))) σ :=
      (hg.continuous.comp ((continuous_const_smul r).comp continuous_subtype_val))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        r * fderiv ℝ g (r • (u : EuclideanSpace ℝ (Fin 3)))
          (u : EuclideanSpace ℝ (Fin 3))) σ :=
      (continuous_const.mul
        ((((hg.of_le (by norm_num)).continuous_fderiv one_ne_zero).comp
          ((continuous_const_smul r).comp continuous_subtype_val)).clm_apply
            continuous_subtype_val)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
    rw [integral_add hint1 hint2, integral_const_mul]
    exact hkey
  set f : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ v₀ (x - y)
  have hf : ContDiff ℝ 2 f := hv₀.comp (contDiff_const.sub contDiff_id)
  have hf_fderiv : ∀ y v, fderiv ℝ f y v = -fderiv ℝ v₀ (x - y) v := fun y v ↦ by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ x - z)
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) y := by
      simpa using (hasFDerivAt_const x y).fun_sub (hasFDerivAt_id y)
    have h2 : HasFDerivAt f
        ((fderiv ℝ v₀ (x - y)).comp (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) y :=
      ((hv₀.differentiable (by norm_num) (x - y)).hasFDerivAt).comp y h1
    rw [h2.fderiv]
    simp
  have hf_lap : ∀ y, Δ f y = Δ v₀ (x - y) := fun y ↦ by
    have hcomp : f = (fun z ↦ v₀ (z + x)) ∘ (LinearIsometryEquiv.neg ℝ) := by
      funext z
      simp [f, sub_eq_neg_add]
    rw [hcomp, TauCeti.laplacian_comp_linearIsometryEquiv_right, Function.comp_apply,
      TauCeti.laplacian_comp_add_right]
    simp [sub_eq_neg_add]
  rcases le_total 0 t with ht | ht
  · have h := hneg_pos hf ht
    rw [kirchhoffPosIntegral_def, kirchhoffLaplacianIntegral_def]
    have hlhs : (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          kirchhoffPosIntegrand v₀ t x u ∂σ) =
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (f (t • (u : EuclideanSpace ℝ (Fin 3))) +
            t * fderiv ℝ f (t • (u : EuclideanSpace ℝ (Fin 3)))
              (u : EuclideanSpace ℝ (Fin 3))) ∂σ := by
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [kirchhoffPosIntegrand_apply, hf_fderiv]
      simp [f, sub_eq_add_neg]
    have hrhs : (∫ s in (0 : ℝ)..t, waveSphereConv s (Δ v₀) x) =
        ∫ s in (0 : ℝ)..t, s * sphereAvg (Δ f) s := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [waveSphereConv_def]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun u ↦ (hf_lap _).symm)
    rw [hlhs, hrhs, h]
    simp [f]
  · set g : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ v₀ (x + y)
    have hg : ContDiff ℝ 2 g := hv₀.comp (contDiff_const.add contDiff_id)
    have hg_fderiv : ∀ y v, fderiv ℝ g y v = fderiv ℝ v₀ (x + y) v := fun y v ↦ by
      have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ x + z)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) y := by
        simpa using (hasFDerivAt_const x y).fun_add (hasFDerivAt_id y)
      have h2 : HasFDerivAt g
          ((fderiv ℝ v₀ (x + y)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) y :=
        ((hv₀.differentiable (by norm_num) (x + y)).hasFDerivAt).comp y h1
      rw [h2.fderiv]
      simp
    have hg_lap : ∀ y, Δ g y = Δ v₀ (x + y) := fun y ↦ by
      have hcomp : g = fun z ↦ v₀ (z + x) := by funext z; simp [g, add_comm]
      rw [hcomp, TauCeti.laplacian_comp_add_right, add_comm]
    have h := hneg_pos hg (neg_nonneg.mpr ht)
    rw [kirchhoffPosIntegral_def, kirchhoffLaplacianIntegral_def]
    have hlhs : (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          kirchhoffPosIntegrand v₀ t x u ∂σ) =
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (g ((-t) • (u : EuclideanSpace ℝ (Fin 3))) +
            (-t) * fderiv ℝ g ((-t) • (u : EuclideanSpace ℝ (Fin 3)))
              (u : EuclideanSpace ℝ (Fin 3))) ∂σ := by
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [kirchhoffPosIntegrand_apply, hg_fderiv]
      simp only [g, neg_smul, sub_eq_add_neg, neg_mul]
    have hrhs : (∫ s in (0 : ℝ)..t, waveSphereConv s (Δ v₀) x) =
        ∫ s in (0 : ℝ)..(-t), s * sphereAvg (Δ g) s := by
      have hsub := intervalIntegral.integral_comp_neg
        (f := fun s ↦ waveSphereConv s (Δ v₀) x) (a := 0) (b := -t)
      simp only [neg_zero, neg_neg] at hsub
      rw [intervalIntegral.integral_symm, ← hsub, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [waveSphereConv_def]
      have hneg_int : (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            Δ v₀ (x - (-s) • (u : EuclideanSpace ℝ (Fin 3))) ∂σ) = sphereAvg (Δ g) s := by
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only
        rw [hg_lap, neg_smul, sub_neg_eq_add]
      rw [hneg_int]
      ring
    rw [hlhs, hrhs, h]
    simp [g]

/-- **Main Kirchhoff identity:** for every `C²` initial position `v₀`, every initial velocity
`v₀Tilde`, every `t : ℝ`, and every `x : EuclideanSpace ℝ (Fin 3)`, the intrinsic derivative form
`kirchhoffWaveEvolution` coincides with the Laplacian-integral form `kirchhoffWaveOperator`. -/
theorem kirchhoffWaveEvolution_eq_kirchhoffWaveOperator
    {v₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hv₀ : ContDiff ℝ 2 v₀)
    (v₀Tilde : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    kirchhoffWaveEvolution v₀ v₀Tilde t x = kirchhoffWaveOperator v₀ v₀Tilde t x := by
  rw [kirchhoffWaveEvolution_eq (hv₀.of_le (by norm_num)),
    kirchhoffPosIntegral_eq_add_kirchhoffLaplacianIntegral hv₀, kirchhoffWaveOperator_def]

/-! ### Quantitative bounds using `TauCeti`'s Laplacian estimates -/

/-- Uniform bound on `kirchhoffLaplacianIntegral v₀ t x` in terms of a bound on `Δ v₀` over
`Metric.closedBall x t` (`0 ≤ t`). -/
theorem abs_kirchhoffLaplacianIntegral_le {v₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {t M : ℝ} (ht : 0 ≤ t) {x : EuclideanSpace ℝ (Fin 3)}
    (hΔ : ∀ y ∈ Metric.closedBall x t, |Δ v₀ y| ≤ M) :
    |kirchhoffLaplacianIntegral v₀ t x| ≤ (t ^ 2 / 2) * M := by
  rw [kirchhoffLaplacianIntegral_def]
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖waveSphereConv s (Δ v₀) x‖ ≤ s * M := fun s hs ↦ by
    rw [Real.norm_eq_abs]
    exact abs_waveSphereConv_le hs.1 fun y hy ↦
      hΔ y (Metric.closedBall_subset_closedBall hs.2 hy)
  calc
    |∫ s in (0 : ℝ)..t, waveSphereConv s (Δ v₀) x|
        = ‖∫ s in (0 : ℝ)..t, waveSphereConv s (Δ v₀) x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s in (0 : ℝ)..t, s * M :=
      intervalIntegral.norm_integral_le_of_norm_le ht
        (ae_of_all _ fun s hs ↦ hpt s ⟨hs.1.le, hs.2⟩)
        ((continuous_id.mul continuous_const).intervalIntegrable 0 t)
    _ = (t ^ 2 / 2) * M := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      ring

/-- Bound on `kirchhoffLaplacianIntegral v₀ t x` in terms of the second Fréchet derivative
`fderiv ℝ (fderiv ℝ v₀)` via `TauCeti.norm_laplacian_le`. -/
theorem abs_kirchhoffLaplacianIntegral_le_of_norm_fderiv_fderiv
    {v₀ : EuclideanSpace ℝ (Fin 3) → ℝ} {t M₂ : ℝ} (ht : 0 ≤ t)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hD₂ : ∀ y ∈ Metric.closedBall x t, ‖fderiv ℝ (fderiv ℝ v₀) y‖ ≤ M₂) :
    |kirchhoffLaplacianIntegral v₀ t x| ≤ (t ^ 2 / 2) * (3 * M₂) := by
  refine abs_kirchhoffLaplacianIntegral_le ht fun y hy ↦ ?_
  have hlap := TauCeti.norm_laplacian_le v₀ y
  rw [Real.norm_eq_abs, finrank_euclideanSpace_fin] at hlap
  norm_num at hlap
  exact hlap.trans (mul_le_mul_of_nonneg_left (hD₂ y hy) (by norm_num))

/-- Time-increment Lipschitz bound for `kirchhoffLaplacianIntegral`: for `0 ≤ s ≤ t` and a uniform
bound `|Δ v₀ y| ≤ M` on `Metric.closedBall x t`,
`|kirchhoffLaplacianIntegral v₀ t x - kirchhoffLaplacianIntegral v₀ s x| ≤ t * M * (t - s)`. -/
theorem abs_kirchhoffLaplacianIntegral_sub_time_le {v₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hv₀ : ContDiff ℝ 2 v₀) {s t M : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hΔ : ∀ y ∈ Metric.closedBall x t, |Δ v₀ y| ≤ M) :
    |kirchhoffLaplacianIntegral v₀ t x - kirchhoffLaplacianIntegral v₀ s x| ≤
      t * M * (t - s) := by
  have hcont : Continuous fun r : ℝ ↦ waveSphereConv r (Δ v₀) x :=
    continuous_waveSphereConv_time hv₀.continuous_laplacian x
  rw [kirchhoffLaplacianIntegral_def, kirchhoffLaplacianIntegral_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 s) (hcont.intervalIntegrable s t),
    add_sub_cancel_left]
  have hM : 0 ≤ M := (abs_nonneg _).trans (hΔ x (Metric.mem_closedBall_self (hs.trans hst)))
  have hpt : ∀ r ∈ Set.Icc s t, ‖waveSphereConv r (Δ v₀) x‖ ≤ t * M := fun r hr ↦ by
    rw [Real.norm_eq_abs]
    have hr0 : 0 ≤ r := hs.trans hr.1
    calc
      |waveSphereConv r (Δ v₀) x| ≤ r * M :=
        abs_waveSphereConv_le hr0 fun y hy ↦
          hΔ y (Metric.closedBall_subset_closedBall hr.2 hy)
      _ ≤ t * M := mul_le_mul_of_nonneg_right hr.2 hM
  calc
    |∫ r in s..t, waveSphereConv r (Δ v₀) x|
        = ‖∫ r in s..t, waveSphereConv r (Δ v₀) x‖ := (Real.norm_eq_abs _).symm
    _ ≤ t * M * |t - s| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ by
        rw [Set.uIoc_of_le hst] at hr
        exact hpt r ⟨hr.1.le, hr.2⟩
    _ = t * M * (t - s) := by rw [abs_of_nonneg (sub_nonneg.mpr hst)]

/-- Spatial difference bound for `kirchhoffLaplacianIntegral`: if
`|Δ v₀ (x - r u) - Δ v₀ (y - r u)| ≤ δ` for all `r ∈ [0, t]` and `u ∈ S²`, then
`|kirchhoffLaplacianIntegral v₀ t x - kirchhoffLaplacianIntegral v₀ t y| ≤ (t ^ 2 / 2) * δ`. -/
theorem abs_kirchhoffLaplacianIntegral_sub_space_le {v₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hv₀ : ContDiff ℝ 2 v₀) {t δ : ℝ} (ht : 0 ≤ t) {x y : EuclideanSpace ℝ (Fin 3)}
    (hδ : ∀ r ∈ Set.Icc (0 : ℝ) t, ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      |Δ v₀ (x - r • (u : EuclideanSpace ℝ (Fin 3))) -
        Δ v₀ (y - r • (u : EuclideanSpace ℝ (Fin 3)))| ≤ δ) :
    |kirchhoffLaplacianIntegral v₀ t x - kirchhoffLaplacianIntegral v₀ t y| ≤ (t ^ 2 / 2) * δ := by
  set σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  have hΔc : Continuous (Δ v₀) := hv₀.continuous_laplacian
  rw [kirchhoffLaplacianIntegral_def, kirchhoffLaplacianIntegral_def,
    ← intervalIntegral.integral_sub
      ((continuous_waveSphereConv_time hΔc x).intervalIntegrable 0 t)
      ((continuous_waveSphereConv_time hΔc y).intervalIntegrable 0 t)]
  have hpt : ∀ r ∈ Set.Icc (0 : ℝ) t,
      ‖waveSphereConv r (Δ v₀) x - waveSphereConv r (Δ v₀) y‖ ≤ r * δ := fun r hr ↦ by
    have hintx : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        Δ v₀ (x - r • (u : EuclideanSpace ℝ (Fin 3)))) σ :=
      (hΔc.comp (continuous_const.sub
        ((continuous_const_smul r).comp continuous_subtype_val))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hinty : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        Δ v₀ (y - r • (u : EuclideanSpace ℝ (Fin 3)))) σ :=
      (hΔc.comp (continuous_const.sub
        ((continuous_const_smul r).comp continuous_subtype_val))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [waveSphereConv_def, waveSphereConv_def, ← mul_sub, ← integral_sub hintx hinty,
      norm_mul, Real.norm_of_nonneg hr.1]
    refine mul_le_mul_of_nonneg_left ?_ hr.1
    refine (norm_integral_le_of_norm_le_const (C := δ)
      (Filter.Eventually.of_forall fun u ↦ ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      exact hδ r hr u
    · simp
  calc
    |∫ r in (0 : ℝ)..t, (waveSphereConv r (Δ v₀) x - waveSphereConv r (Δ v₀) y)|
        = ‖∫ r in (0 : ℝ)..t, (waveSphereConv r (Δ v₀) x - waveSphereConv r (Δ v₀) y)‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ∫ r in (0 : ℝ)..t, r * δ :=
      intervalIntegral.norm_integral_le_of_norm_le ht
        (ae_of_all _ fun r hr ↦ hpt r ⟨hr.1.le, hr.2⟩)
        ((continuous_id.mul continuous_const).intervalIntegrable 0 t)
    _ = (t ^ 2 / 2) * δ := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      ring

end PaperLib.MeasureTheory
