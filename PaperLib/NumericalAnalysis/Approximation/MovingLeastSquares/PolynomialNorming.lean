module

public import PaperLib.NumericalAnalysis.Approximation.Shepard.MeshPacking
public import PaperLib.NumericalAnalysis.Approximation.MovingLeastSquares.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Multivariate Polynomial Norming Sets and Separated Covering Nets

This module establishes multivariate polynomial norming-set stability on Euclidean closed balls,
existence of quasi-uniform separated covering nets on compact metric spaces, and one-dimensional
sharpness benchmarks for complex-valued moving least squares under standard Lean axioms:

1. **Complex Euclidean polynomial subspaces and Taylor polynomials**
   (`PaperLib.MovingLeastSquares`):
   the complexified total-degree-$K$ polynomial subspace `complexEuclideanPolySubspace`, affine
   invariance, complex dimension $\binom{s + K}{K}$, identity principle on positive-radius closed
   balls, and complex multivariate Taylor polynomial `complexTaylorPoly` with closed-ball
   remainder estimate.
2. **Norming-set stability on Euclidean closed balls (`PaperLib.MovingLeastSquares`)**:
   finite-dimensional Markov-Lipschitz bound `polyBallLipConst` on the closed unit ball and
   rescaled norming-set stability `norm_le_two_mul_sup'_of_fillDist_closedBall` at fill-distance
   threshold `r / normingScaleThreshold s K`.
3. **Maximal $\eta$-separated covering nets and mesh-cardinality criteria**
   (`PaperLib.MovingLeastSquares`):
   joint continuity for metric distances dominated by `dist`, positivity of global fill distance on
   proper or infinite ambient spaces, two-node cardinality criterion when diameter exceeds $2 h_X$,
   and existence of $\eta$-separated covering nets and quasi-uniform nets ($h_X / q_X \le 2$) on
   compact spaces.
4. **One-dimensional norming sharpness benchmarks (`PaperLib.MovingLeastSquares`)**:
   exact endpoint maximum principle `norm_le_max_endpoints_fin_one` for complex affine polynomials
   on $[-r, r]$ and failure of single-node norming `not_norm_le_mul_eval_zero_fin_one` when fill
   distance equals the ball radius.

## Main declarations

* `PaperLib.MovingLeastSquares.complexEuclideanPolySubspace`,
  `PaperLib.MovingLeastSquares.finrank_complexEuclideanPolySubspace`,
  `PaperLib.MovingLeastSquares.eq_zero_of_eq_zero_on_closedBall`,
  `PaperLib.MovingLeastSquares.complexTaylorPoly`,
  `PaperLib.MovingLeastSquares.norm_sub_complexTaylorPoly_le_closedBall`.
* `PaperLib.MovingLeastSquares.polyBallLipConst`,
  `PaperLib.MovingLeastSquares.norm_sub_le_polyBallLipConst`,
  `PaperLib.MovingLeastSquares.normingScaleThreshold`,
  `PaperLib.MovingLeastSquares.norm_le_two_mul_sup'_of_fillDist_closedBall`,
  `PaperLib.MovingLeastSquares.sSup_closedBall_le_two_mul_sup'_of_fillDist`.
* `PaperLib.MovingLeastSquares.fillDistWith_univ_pos_of_infinite`,
  `PaperLib.MovingLeastSquares.card_ge_two_of_fillDistWith_lt`,
  `PaperLib.MovingLeastSquares.exists_separated_net_of_compact`,
  `PaperLib.MovingLeastSquares.exists_quasiUniform_net_of_compact`,
  `PaperLib.MovingLeastSquares.exists_separated_net_dist`,
  `PaperLib.MovingLeastSquares.exists_quasiUniform_net_dist`.
* `PaperLib.MovingLeastSquares.norm_le_max_endpoints_fin_one`,
  `PaperLib.MovingLeastSquares.not_norm_le_mul_eval_zero_fin_one`.

## References

* David Levin, *The approximation power of moving least-squares*, Math. Comp. **67** (1998),
  no. 224, 1517–1531, `doi:10.1090/s0025-5718-98-00974-0`.
* Holger Wendland, *Scattered Data Approximation*, Cambridge Monographs on Applied and
  Computational Mathematics **17**, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511617539`.
-/

public section

open Set Filter Function QuasiUniformity
open scoped InnerProductSpace Topology ContDiff Polynomial

namespace PaperLib.MovingLeastSquares

/-! ### 1. Complex Euclidean polynomial subspace and multivariate Taylor polynomial -/

/-- Complex-valued multivariate polynomials on $\mathbb{R}^s$ of total degree at most $K$,
consisting of functions whose real and imaginary parts lie in
`RadialBasis.euclideanPolySubspace s K`. -/
def complexEuclideanPolySubspace (s K : ℕ) : Submodule ℂ (EuclideanSpace ℝ (Fin s) → ℂ) where
  carrier := {p | (fun u ↦ (p u).re) ∈ RadialBasis.euclideanPolySubspace s K ∧
    (fun u ↦ (p u).im) ∈ RadialBasis.euclideanPolySubspace s K}
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  add_mem' {p q} hp hq := ⟨(RadialBasis.euclideanPolySubspace s K).add_mem hp.1 hq.1,
    (RadialBasis.euclideanPolySubspace s K).add_mem hp.2 hq.2⟩
  smul_mem' c {p} hp := by
    refine ⟨?_, ?_⟩
    · have hre : (fun u ↦ ((c • p) u).re) =
          c.re • (fun u ↦ (p u).re) - c.im • (fun u ↦ (p u).im) := by
        ext u; simp [Pi.smul_apply, Complex.mul_re]
      rw [hre]
      exact sub_mem (Submodule.smul_mem _ c.re hp.1) (Submodule.smul_mem _ c.im hp.2)
    · have him : (fun u ↦ ((c • p) u).im) =
          c.re • (fun u ↦ (p u).im) + c.im • (fun u ↦ (p u).re) := by
        ext u; simp [Pi.smul_apply, Complex.mul_im]
      rw [him]
      exact add_mem (Submodule.smul_mem _ c.re hp.2) (Submodule.smul_mem _ c.im hp.1)

/-- Definitional carrier characterization of
`PaperLib.MovingLeastSquares.complexEuclideanPolySubspace`. -/
theorem complexEuclideanPolySubspace_def (s K : ℕ) (p : EuclideanSpace ℝ (Fin s) → ℂ) :
    p ∈ complexEuclideanPolySubspace s K ↔
      (fun u ↦ (p u).re) ∈ RadialBasis.euclideanPolySubspace s K ∧
        (fun u ↦ (p u).im) ∈ RadialBasis.euclideanPolySubspace s K := by rfl

@[grind =]
theorem mem_complexEuclideanPolySubspace_iff {s K : ℕ} {p : EuclideanSpace ℝ (Fin s) → ℂ} :
    p ∈ complexEuclideanPolySubspace s K ↔
      (fun u ↦ (p u).re) ∈ RadialBasis.euclideanPolySubspace s K ∧
        (fun u ↦ (p u).im) ∈ RadialBasis.euclideanPolySubspace s K := by rfl

/-- Every constant complex function belongs to `complexEuclideanPolySubspace s K`. -/
theorem const_mem_complexEuclideanPolySubspace (s K : ℕ) (c : ℂ) :
    (fun _ : EuclideanSpace ℝ (Fin s) ↦ c) ∈ complexEuclideanPolySubspace s K :=
  ⟨RadialBasis.const_mem_euclideanPolySubspace s K c.re,
    RadialBasis.const_mem_euclideanPolySubspace s K c.im⟩

/-- Every element of `complexEuclideanPolySubspace s K` is continuous on $\mathbb{R}^s$. -/
theorem continuous_of_mem_complexEuclideanPolySubspace {s K : ℕ}
    {p : EuclideanSpace ℝ (Fin s) → ℂ} (hp : p ∈ complexEuclideanPolySubspace s K) :
    Continuous p := by
  have hre := RadialBasis.continuous_of_mem_euclideanPolySubspace hp.1
  have him := RadialBasis.continuous_of_mem_euclideanPolySubspace hp.2
  have heq : p = fun u ↦ ((p u).re : ℂ) + ((p u).im : ℂ) * Complex.I := by
    ext u; exact (Complex.re_add_im (p u)).symm
  rw [heq]; fun_prop

/-- Composition of `p ∈ complexEuclideanPolySubspace s K` with an affine map `u ↦ A u + b`
remains in `complexEuclideanPolySubspace s K`. -/
theorem comp_linearMap_add_mem_complexEuclideanPolySubspace {s K : ℕ}
    {p : EuclideanSpace ℝ (Fin s) → ℂ} (hp : p ∈ complexEuclideanPolySubspace s K)
    (A : EuclideanSpace ℝ (Fin s) →ₗ[ℝ] EuclideanSpace ℝ (Fin s))
    (b : EuclideanSpace ℝ (Fin s)) :
    (fun u ↦ p (A u + b)) ∈ complexEuclideanPolySubspace s K :=
  ⟨RadialBasis.comp_linearMap_add_mem_euclideanPolySubspace hp.1 A b,
    RadialBasis.comp_linearMap_add_mem_euclideanPolySubspace hp.2 A b⟩

/-- Invariance of `complexEuclideanPolySubspace s K` under Euclidean shifts and scalings
`u ↦ p (x₀ + r • u)`. -/
theorem affine_mem_complexEuclideanPolySubspace {s K : ℕ} {p : EuclideanSpace ℝ (Fin s) → ℂ}
    (hp : p ∈ complexEuclideanPolySubspace s K) (x₀ : EuclideanSpace ℝ (Fin s)) (r : ℝ) :
    (fun u ↦ p (x₀ + r • u)) ∈ complexEuclideanPolySubspace s K := by
  convert comp_linearMap_add_mem_complexEuclideanPolySubspace hp (r • LinearMap.id) x₀ using 1
  ext u; simp [add_comm]

private noncomputable def complexEuclideanPolyEquivRealProd (s K : ℕ) :
    complexEuclideanPolySubspace s K ≃ₗ[ℝ]
      RadialBasis.euclideanPolySubspace s K × RadialBasis.euclideanPolySubspace s K where
  toFun p := (⟨fun u ↦ (p.1 u).re, p.2.1⟩, ⟨fun u ↦ (p.1 u).im, p.2.2⟩)
  invFun q := ⟨fun u ↦ (q.1.1 u : ℂ) + (q.2.1 u : ℂ) * Complex.I,
    by simp [q.1.2], by simp [q.2.2]⟩
  map_add' _ _ := rfl
  map_smul' r p := Prod.ext
    (Subtype.ext (funext fun u ↦ by simp [Complex.real_smul, Complex.mul_re]))
    (Subtype.ext (funext fun u ↦ by simp [Complex.real_smul, Complex.mul_im]))
  left_inv p := Subtype.ext (funext fun u ↦ by
    dsimp only; exact Complex.re_add_im (p.1 u))
  right_inv q := Prod.ext
    (Subtype.ext (funext fun u ↦ by simp))
    (Subtype.ext (funext fun u ↦ by simp))

/-- Finite-dimensionality of `complexEuclideanPolySubspace s K` over `ℂ`. -/
theorem finiteDimensional_complexEuclideanPolySubspace (s K : ℕ) :
    FiniteDimensional ℂ (complexEuclideanPolySubspace s K) := by
  have : FiniteDimensional ℝ (RadialBasis.euclideanPolySubspace s K) :=
    Module.Finite.of_basis (RadialBasis.euclideanPolyBasis s K)
  have : FiniteDimensional ℝ (complexEuclideanPolySubspace s K) :=
    (complexEuclideanPolyEquivRealProd s K).symm.finiteDimensional
  exact Module.Finite.of_restrictScalars_finite ℝ _ _

/-- Complex dimension of `complexEuclideanPolySubspace s K` equals `(s + K).choose K`. -/
theorem finrank_complexEuclideanPolySubspace (s K : ℕ) :
    Module.finrank ℂ (complexEuclideanPolySubspace s K) = (s + K).choose K := by
  have : FiniteDimensional ℝ (RadialBasis.euclideanPolySubspace s K) :=
    Module.Finite.of_basis (RadialBasis.euclideanPolyBasis s K)
  have hR : Module.finrank ℝ (complexEuclideanPolySubspace s K) = 2 * (s + K).choose K := by
    rw [(complexEuclideanPolyEquivRealProd s K).finrank_eq, Module.finrank_prod,
      RadialBasis.finrank_euclideanPolySubspace, ← two_mul]
  have hmul := Module.finrank_mul_finrank ℝ ℂ (complexEuclideanPolySubspace s K)
  rw [Complex.finrank_real_complex, hR] at hmul
  omega

private lemma realPoly_eq_zero_of_closedBall_unit {s K : ℕ} {p : EuclideanSpace ℝ (Fin s) → ℝ}
    (hp : p ∈ RadialBasis.euclideanPolySubspace s K)
    (hvan : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin s)) 1, p u = 0) : p = 0 := by
  ext x
  have hray : ∃ P : ℝ[X], ∀ t : ℝ, p (t • x) = P.eval t := by
    clear hvan
    induction hp using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨α, rfl⟩ := hq
      refine ⟨Polynomial.C (RadialBasis.euclideanMonomial s α.1 x) *
        Polynomial.X ^ (∑ j : Fin s, α.1 j), fun t ↦ ?_⟩
      simp only [RadialBasis.euclideanMonomial_def, PiLp.smul_apply, smul_eq_mul, mul_pow,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
    | zero => exact ⟨0, fun _ ↦ by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨Pf, hPf⟩ := hf; obtain ⟨Pg, hPg⟩ := hg
      exact ⟨Pf + Pg, fun t ↦ by simp [hPf t, hPg t]⟩
    | smul c f _ hf =>
      obtain ⟨Pf, hPf⟩ := hf
      exact ⟨Polynomial.C c * Pf, fun t ↦ by simp [hPf t]⟩
  obtain ⟨P, hP⟩ := hray
  let seq : ℕ → ℝ := fun n ↦ (((n : ℝ) + 1) * (‖x‖ + 1))⁻¹
  have hpos_x : 0 < ‖x‖ + 1 := by positivity
  have hinj : Function.Injective seq := fun m n hmn ↦ by
    have heq := inv_inj.mp hmn
    have hmn' : (m : ℝ) + 1 = (n : ℝ) + 1 := mul_right_cancel₀ hpos_x.ne' heq
    exact Nat.cast_injective (add_right_cancel hmn')
  have hroots : Set.Infinite {t : ℝ | P.IsRoot t} := by
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨n, rfl⟩
    change P.eval (seq n) = 0
    rw [← hP (seq n)]
    refine hvan _ ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    have hden : ‖x‖ ≤ ((n : ℝ) + 1) * (‖x‖ + 1) := by nlinarith [norm_nonneg x]
    exact (inv_mul_le_iff₀ (by positivity)).mpr (by simpa using hden)
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P hroots
  simpa [hP0] using hP 1

/-- Identity principle on closed balls: any `p ∈ complexEuclideanPolySubspace s K` vanishing on
a closed ball of positive radius vanishes identically on $\mathbb{R}^s$. -/
theorem eq_zero_of_eq_zero_on_closedBall {s K : ℕ} {p : EuclideanSpace ℝ (Fin s) → ℂ}
    (hp : p ∈ complexEuclideanPolySubspace s K) {x₀ : EuclideanSpace ℝ (Fin s)} {r : ℝ}
    (hr : 0 < r) (hvan : ∀ u ∈ Metric.closedBall x₀ r, p u = 0) : p = 0 := by
  let q : EuclideanSpace ℝ (Fin s) → ℂ := fun w ↦ p (x₀ + r • w)
  have hq : q ∈ complexEuclideanPolySubspace s K := affine_mem_complexEuclideanPolySubspace hp x₀ r
  have hq_van : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin s)) 1, q w = 0 := fun w hw ↦ by
    refine hvan (x₀ + r • w) ?_
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le]
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    exact mul_le_of_le_one_right hr.le hw
  have hre0 : (fun w ↦ (q w).re) = 0 :=
    realPoly_eq_zero_of_closedBall_unit hq.1 fun w hw ↦ by simp [hq_van w hw]
  have him0 : (fun w ↦ (q w).im) = 0 :=
    realPoly_eq_zero_of_closedBall_unit hq.2 fun w hw ↦ by simp [hq_van w hw]
  ext u
  have hu : u = x₀ + r • (r⁻¹ • (u - x₀)) := by
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  rw [hu]
  exact Complex.ext (congrFun hre0 (r⁻¹ • (u - x₀))) (congrFun him0 (r⁻¹ • (u - x₀)))

/-- Complex multivariate Taylor polynomial of degree $K$ at center $a$ for $g : \mathbb{R}^s \to
\mathbb{C}$, formed from the real and imaginary `Shepard.taylorPoly` expansions. -/
noncomputable def complexTaylorPoly {s : ℕ} (K : ℕ) (a : EuclideanSpace ℝ (Fin s))
    (g : EuclideanSpace ℝ (Fin s) → ℂ) (y : EuclideanSpace ℝ (Fin s)) : ℂ :=
  (Shepard.taylorPoly K a (fun u ↦ (g u).re) y : ℂ) +
    Complex.I * (Shepard.taylorPoly K a (fun u ↦ (g u).im) y : ℂ)

/-- Definitional formula for `PaperLib.MovingLeastSquares.complexTaylorPoly`. -/
theorem complexTaylorPoly_def {s : ℕ} (K : ℕ) (a : EuclideanSpace ℝ (Fin s))
    (g : EuclideanSpace ℝ (Fin s) → ℂ) (y : EuclideanSpace ℝ (Fin s)) :
    complexTaylorPoly K a g y =
      (Shepard.taylorPoly K a (fun u ↦ (g u).re) y : ℂ) +
        Complex.I * (Shepard.taylorPoly K a (fun u ↦ (g u).im) y : ℂ) := by rfl

@[simp, grind =]
theorem complexTaylorPoly_self {s : ℕ} (K : ℕ) (a : EuclideanSpace ℝ (Fin s))
    (g : EuclideanSpace ℝ (Fin s) → ℂ) : complexTaylorPoly K a g a = g a := by
  simp only [complexTaylorPoly_def, Shepard.taylorPoly_self]
  rw [mul_comm Complex.I, Complex.re_add_im]

/-- Every `complexTaylorPoly K a g` lies in `complexEuclideanPolySubspace s K`. -/
theorem complexTaylorPoly_mem_complexEuclideanPolySubspace {s : ℕ} (K : ℕ)
    (a : EuclideanSpace ℝ (Fin s)) (g : EuclideanSpace ℝ (Fin s) → ℂ) :
    complexTaylorPoly K a g ∈ complexEuclideanPolySubspace s K := by
  rw [mem_complexEuclideanPolySubspace_iff]
  have hre : (fun u ↦ (complexTaylorPoly K a g u).re) =
      Shepard.taylorPoly K a (fun u ↦ (g u).re) := by ext u; simp [complexTaylorPoly_def]
  have him : (fun u ↦ (complexTaylorPoly K a g u).im) =
      Shepard.taylorPoly K a (fun u ↦ (g u).im) := by ext u; simp [complexTaylorPoly_def]
  rw [hre, him]
  exact ⟨Shepard.taylorPoly_mem_euclideanPolySubspace K a _,
    Shepard.taylorPoly_mem_euclideanPolySubspace K a _⟩

/-- Closed-ball remainder estimate for `complexTaylorPoly` when the real and imaginary parts of `g`
are $C^{K+1}$ on an open neighborhood of `Metric.closedBall a R`. -/
theorem norm_sub_complexTaylorPoly_le_closedBall {s K : ℕ} {a y : EuclideanSpace ℝ (Fin s)}
    {R : ℝ} (hR : 0 ≤ R) {U : Set (EuclideanSpace ℝ (Fin s))} (hU : IsOpen U)
    (hsub : Metric.closedBall a R ⊆ U) {g : EuclideanSpace ℝ (Fin s) → ℂ}
    (hre : ContDiffOn ℝ (K + 1) (fun u ↦ (g u).re) U)
    (him : ContDiffOn ℝ (K + 1) (fun u ↦ (g u).im) U) (hy : y ∈ Metric.closedBall a R) :
    ‖g y - complexTaylorPoly K a g y‖ ≤
      ((s : ℝ) ^ (K + 1) * R ^ (K + 1) / ((K + 1).factorial : ℝ)) *
        (Shepard.derivSeminorm (K + 1) (Metric.ball a R) (fun u ↦ (g u).re) +
          Shepard.derivSeminorm (K + 1) (Metric.ball a R) (fun u ↦ (g u).im)) := by
  have hdecomp : g y - complexTaylorPoly K a g y =
      (((g y).re - Shepard.taylorPoly K a (fun u ↦ (g u).re) y : ℝ) : ℂ) +
        Complex.I * (((g y).im - Shepard.taylorPoly K a (fun u ↦ (g u).im) y : ℝ) : ℂ) := by
    rw [complexTaylorPoly_def]
    conv_lhs => rw [← Complex.re_add_im (g y)]
    push_cast; ring
  rw [hdecomp]
  have htri : ‖(((g y).re - Shepard.taylorPoly K a (fun u ↦ (g u).re) y : ℝ) : ℂ) +
      Complex.I * (((g y).im - Shepard.taylorPoly K a (fun u ↦ (g u).im) y : ℝ) : ℂ)‖ ≤
      |(g y).re - Shepard.taylorPoly K a (fun u ↦ (g u).re) y| +
        |(g y).im - Shepard.taylorPoly K a (fun u ↦ (g u).im) y| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  exact htri.trans ((add_le_add (Shepard.abs_sub_taylorPoly_le_closedBall hR hU hsub hre hy)
    (Shepard.abs_sub_taylorPoly_le_closedBall hR hU hsub him hy)).trans_eq (by ring))

/-! ### 2. Norming-set stability on Euclidean closed balls -/

private noncomputable def coordPolyEval (s K : ℕ)
    (c : EuclideanSpace ℝ (MvPolynomial.PrincipalLattice s K))
    (u : EuclideanSpace ℝ (Fin s)) : ℝ :=
  ∑ α : MvPolynomial.PrincipalLattice s K,
    c α * (RadialBasis.euclideanPolyBasis s K α : EuclideanSpace ℝ (Fin s) → ℝ) u

private lemma coordPolyEval_mem (s K : ℕ)
    (c : EuclideanSpace ℝ (MvPolynomial.PrincipalLattice s K)) :
    coordPolyEval s K c ∈ RadialBasis.euclideanPolySubspace s K := by
  have heq : coordPolyEval s K c = ∑ α : MvPolynomial.PrincipalLattice s K,
      c α • (RadialBasis.euclideanPolyBasis s K α : EuclideanSpace ℝ (Fin s) → ℝ) := by
    ext u; simp [coordPolyEval]
  rw [heq]
  exact Submodule.sum_mem _ fun α _ ↦
    Submodule.smul_mem _ _ (RadialBasis.euclideanPolyBasis s K α).2

private lemma abs_coordPolyEval_le_basisBallBound (s K : ℕ)
    (c : EuclideanSpace ℝ (MvPolynomial.PrincipalLattice s K)) {u : EuclideanSpace ℝ (Fin s)}
    (hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin s)) 1) :
    |coordPolyEval s K c u| ≤
      ‖c‖ * Shepard.basisBallBound (RadialBasis.euclideanPolyBasis s K) 1 := by
  let B := RadialBasis.euclideanPolyBasis s K
  have hcs := Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun α ↦ c α) (fun α ↦ (B α : EuclideanSpace ℝ (Fin s) → ℝ) u))
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hcs
  have hcn : Real.sqrt (∑ α, c α ^ 2) = ‖c‖ := by
    rw [EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun α _ ↦ by rw [Real.norm_eq_abs, sq_abs])
  rw [hcn] at hcs
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin s) ↦
      Real.sqrt (∑ α, ((B α : EuclideanSpace ℝ (Fin s) → ℝ) z) ^ 2)) := by
    have hB : ∀ α, Continuous (B α : EuclideanSpace ℝ (Fin s) → ℝ) := fun α ↦
      RadialBasis.continuous_of_mem_euclideanPolySubspace (B α).2
    fun_prop
  have hbdd := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin s)) 1).image hcont).bddAbove
  have hle : Real.sqrt (∑ α, ((B α : EuclideanSpace ℝ (Fin s) → ℝ) u) ^ 2) ≤
      Shepard.basisBallBound B 1 := by
    rw [Shepard.basisBallBound_def]; exact le_csSup hbdd (Set.mem_image_of_mem _ hu)
  exact hcs.trans (mul_le_mul_of_nonneg_left hle (norm_nonneg c))

private lemma exists_realPolyBallLipConst (s K : ℕ) :
    ∃ L > 0, ∀ p ∈ RadialBasis.euclideanPolySubspace s K,
      ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin s)) 1,
      ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin s)) 1,
        |p u - p v| ≤ L * ‖u - v‖ *
          Shepard.supNormOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin s)) 1) p := by
  let ιB := MvPolynomial.PrincipalLattice s K
  let B := RadialBasis.euclideanPolyBasis s K
  let B1 : Set (EuclideanSpace ℝ (Fin s)) := Metric.closedBall 0 1
  have hB1_ne : B1.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hB1_comp : IsCompact B1 := isCompact_closedBall 0 1
  let N : EuclideanSpace ℝ ιB → ℝ := fun c ↦ Shepard.supNormOn B1 (coordPolyEval s K c)
  have hN_bdd : ∀ c, BddAbove ((fun w ↦ |coordPolyEval s K c w|) '' B1) := fun c ↦
    (hB1_comp.image (continuous_abs.comp
      (RadialBasis.continuous_of_mem_euclideanPolySubspace (coordPolyEval_mem s K c)))).bddAbove
  have hN_lip : ∀ c₁ c₂, |N c₁ - N c₂| ≤ Shepard.basisBallBound B 1 * ‖c₁ - c₂‖ := fun c₁ c₂ ↦ by
    have hstep : ∀ a b, N a ≤ N b + Shepard.basisBallBound B 1 * ‖a - b‖ := fun a b ↦ by
      rw [show N a = sSup ((fun w ↦ |coordPolyEval s K a w|) '' B1) from
        Shepard.supNormOn_def B1 _]
      refine csSup_le (hB1_ne.image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      have hdiff : coordPolyEval s K a w - coordPolyEval s K b w =
          coordPolyEval s K (a - b) w := by
        simp only [coordPolyEval, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]
      have habs : |coordPolyEval s K a w| ≤
          |coordPolyEval s K b w| + |coordPolyEval s K (a - b) w| := by
        have hsub := abs_sub_abs_le_abs_sub (coordPolyEval s K a w) (coordPolyEval s K b w)
        rw [hdiff] at hsub; linarith
      have h1 := Shepard.abs_le_supNormOn (hN_bdd b) hw
      have h2 := abs_coordPolyEval_le_basisBallBound s K (a - b) hw
      linarith
    exact abs_sub_le_iff.mpr ⟨by linarith [hstep c₁ c₂],
      by rw [norm_sub_rev]; linarith [hstep c₂ c₁]⟩
  have hN_cont : Continuous N := continuous_iff_continuousAt.mpr fun c₀ ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε / (Shepard.basisBallBound B 1 + 1),
        div_pos hε (by linarith [Shepard.basisBallBound_nonneg B 1]), fun {c} hc ↦ by
          rw [Real.dist_eq]
          rw [dist_eq_norm] at hc
          calc |N c - N c₀| ≤ Shepard.basisBallBound B 1 * ‖c - c₀‖ := hN_lip c c₀
            _ ≤ (Shepard.basisBallBound B 1 + 1) * ‖c - c₀‖ :=
                mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            _ < (Shepard.basisBallBound B 1 + 1) * (ε / (Shepard.basisBallBound B 1 + 1)) :=
                mul_lt_mul_of_pos_left hc (by linarith [Shepard.basisBallBound_nonneg B 1])
            _ = ε := mul_div_cancel₀ ε (by linarith [Shepard.basisBallBound_nonneg B 1])⟩
  let α₀ : ιB := ⟨0, by simp⟩
  let S1 : Set (EuclideanSpace ℝ ιB) := Metric.sphere 0 1
  have hS1_ne : S1.Nonempty := ⟨EuclideanSpace.single α₀ 1, by simp [S1]⟩
  obtain ⟨cMin, hcMinS, hcMin⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ ιB) 1).exists_isMinOn hS1_ne hN_cont.continuousOn
  have hμ_pos : 0 < N cMin := by
    by_contra hle; push Not at hle
    have hN0 : N cMin = 0 := le_antisymm hle (Shepard.supNormOn_nonneg B1 _)
    have hvan : ∀ w ∈ B1, coordPolyEval s K cMin w = 0 := fun w hw ↦ by
      have hw0 := (Shepard.abs_le_supNormOn (hN_bdd cMin) hw).trans_eq hN0
      exact abs_nonpos_iff.mp hw0
    have hp0 := realPoly_eq_zero_of_closedBall_unit (coordPolyEval_mem s K cMin) hvan
    have hlin := B.linearIndependent
    rw [Fintype.linearIndependent_iff] at hlin
    have hsum : ∑ α : ιB, cMin α • B α = 0 := Subtype.ext (by
      ext u
      have hu := congrFun hp0 u
      simp only [coordPolyEval] at hu
      simpa only [B, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ZeroMemClass.coe_zero] using hu)
    have hc0 : cMin = 0 := by ext α; exact hlin cMin hsum α
    rw [Metric.mem_sphere, dist_zero_right, hc0, norm_zero] at hcMinS
    norm_num at hcMinS
  have hnorm_le : ∀ c : EuclideanSpace ℝ ιB, ‖c‖ ≤ (N cMin)⁻¹ * N c := fun c ↦ by
    rcases eq_or_ne c 0 with rfl | hc0
    · rw [norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hμ_pos.le) (Shepard.supNormOn_nonneg B1 _)
    · have hunit : ‖c‖⁻¹ • c ∈ S1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc0)]
      have hle_scale : N (‖c‖⁻¹ • c) ≤ ‖c‖⁻¹ * N c := by
        have hpos : 0 ≤ ‖c‖⁻¹ := inv_nonneg.mpr (norm_nonneg c)
        rw [show N (‖c‖⁻¹ • c) = _ from Shepard.supNormOn_def B1 _]
        refine csSup_le (hB1_ne.image _) ?_
        rintro _ ⟨w, hw, rfl⟩
        dsimp only
        have heval : coordPolyEval s K (‖c‖⁻¹ • c) w = ‖c‖⁻¹ * coordPolyEval s K c w := by
          simp only [coordPolyEval, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        rw [heval, abs_mul, abs_of_nonneg hpos]
        exact mul_le_mul_of_nonneg_left (Shepard.abs_le_supNormOn (hN_bdd c) hw) hpos
      have h1 : N cMin ≤ ‖c‖⁻¹ * N c := (hcMin hunit).trans hle_scale
      have h2 : ‖c‖ * N cMin ≤ N c := (le_inv_mul_iff₀ (norm_pos_iff.mpr hc0)).mp h1
      exact (le_inv_mul_iff₀ hμ_pos).mpr (by linarith)
  have hderiv : ∀ α : ιB, ∃ Mα : ℝ, 0 ≤ Mα ∧
      ∀ u ∈ B1, ∀ v ∈ B1,
        |(B α : EuclideanSpace ℝ (Fin s) → ℝ) u - (B α : EuclideanSpace ℝ (Fin s) → ℝ) v| ≤
          Mα * ‖u - v‖ := fun α ↦ by
    let bα : EuclideanSpace ℝ (Fin s) → ℝ := B α
    have hcd : ContDiff ℝ (1 : WithTop ℕ∞) bα :=
      RadialBasis.contDiff_of_mem_euclideanPolySubspace (B α).2 (1 : WithTop ℕ∞)
    have hcont_fd : Continuous (fun x ↦ ‖fderiv ℝ bα x‖) :=
      continuous_norm.comp (hcd.continuous_fderiv one_ne_zero)
    obtain ⟨xMax, _, hxMax⟩ := hB1_comp.exists_isMaxOn hB1_ne hcont_fd.continuousOn
    refine ⟨‖fderiv ℝ bα xMax‖, norm_nonneg _, fun u hu v hv ↦ ?_⟩
    simpa [bα, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (fun x _ ↦ (hcd.differentiable one_ne_zero) x)
      (fun x hx ↦ hxMax hx) (convex_closedBall 0 1) hv hu
  choose Mα hMα_nn hMα_lip using hderiv
  let L : ℝ := max 1 ((N cMin)⁻¹ * ∑ α : ιB, Mα α)
  refine ⟨L, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun p hp u hu v hv ↦ ?_⟩
  let c : EuclideanSpace ℝ ιB := WithLp.toLp 2 (fun α ↦ B.repr ⟨p, hp⟩ α)
  have hp_eq : p = coordPolyEval s K c := by
    ext w
    have hsum := congrArg (Submodule.subtype (RadialBasis.euclideanPolySubspace s K))
      (B.sum_repr ⟨p, hp⟩)
    simp only [Submodule.subtype_apply, map_sum, map_smul] at hsum
    have hw := (congrFun hsum w).symm
    simpa only [coordPolyEval, B, c, Finset.sum_apply, Pi.smul_apply, PiLp.toLp_apply,
      smul_eq_mul] using hw
  have hsub : |p u - p v| ≤ (∑ α : ιB, Mα α) * ‖c‖ * ‖u - v‖ := by
    rw [hp_eq]
    calc |coordPolyEval s K c u - coordPolyEval s K c v|
        = |∑ α : ιB, c α * ((B α : _ → ℝ) u - (B α : _ → ℝ) v)| := by
          simp only [coordPolyEval, mul_sub, Finset.sum_sub_distrib]; rfl
      _ ≤ ∑ α : ιB, |c α * ((B α : _ → ℝ) u - (B α : _ → ℝ) v)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ α : ιB, ‖c‖ * (Mα α * ‖u - v‖) := Finset.sum_le_sum fun α _ ↦ by
          rw [abs_mul]
          have hca : |c α| ≤ ‖c‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le c α
          exact mul_le_mul hca (hMα_lip α u hu v hv) (abs_nonneg _) (norm_nonneg c)
      _ = (∑ α : ιB, Mα α) * ‖c‖ * ‖u - v‖ := by
          simp_rw [← mul_assoc, ← Finset.sum_mul, mul_comm ‖c‖, Finset.sum_mul]
  have hc_bound : ‖c‖ ≤ (N cMin)⁻¹ * Shepard.supNormOn B1 p := by
    rw [hp_eq]; exact hnorm_le c
  calc |p u - p v|
      ≤ (∑ α : ιB, Mα α) * ((N cMin)⁻¹ * Shepard.supNormOn B1 p) * ‖u - v‖ :=
        hsub.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc_bound (Finset.sum_nonneg fun α _ ↦ hMα_nn α))
          (norm_nonneg _))
    _ = ((N cMin)⁻¹ * ∑ α : ιB, Mα α) * ‖u - v‖ * Shepard.supNormOn B1 p := by ring
    _ ≤ L * ‖u - v‖ * Shepard.supNormOn B1 p :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
          (Shepard.supNormOn_nonneg B1 p)

/-- Positive Markov-Lipschitz constant on the unit Euclidean closed ball for polynomials in
`complexEuclideanPolySubspace s K`. -/
noncomputable def polyBallLipConst (s K : ℕ) : ℝ :=
  max 1 (2 * (exists_realPolyBallLipConst s K).choose)

/-- `polyBallLipConst s K` is always at least `1`. -/
theorem one_le_polyBallLipConst (s K : ℕ) : 1 ≤ polyBallLipConst s K := by
  exact le_max_left 1 _

/-- Strict positivity of `polyBallLipConst s K`. -/
theorem polyBallLipConst_pos (s K : ℕ) : 0 < polyBallLipConst s K :=
  lt_of_lt_of_le zero_lt_one (one_le_polyBallLipConst s K)

/-- Markov-Lipschitz inequality on the closed unit ball: for every
`p ∈ complexEuclideanPolySubspace s K` and `u, v ∈ Metric.closedBall 0 1`,
`‖p u - p v‖ ≤ polyBallLipConst s K * ‖u - v‖ * sSup ((fun w ↦ ‖p w‖) '' Metric.closedBall 0 1)`. -/
theorem norm_sub_le_polyBallLipConst {s K : ℕ} {p : EuclideanSpace ℝ (Fin s) → ℂ}
    (hp : p ∈ complexEuclideanPolySubspace s K)
    {u v : EuclideanSpace ℝ (Fin s)}
    (hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin s)) 1)
    (hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin s)) 1) :
    ‖p u - p v‖ ≤ polyBallLipConst s K * ‖u - v‖ *
      sSup ((fun w ↦ ‖p w‖) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin s)) 1) := by
  let B1 : Set (EuclideanSpace ℝ (Fin s)) := Metric.closedBall 0 1
  have hB1_ne : B1.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hbdd_p : BddAbove ((fun w ↦ ‖p w‖) '' B1) :=
    ((isCompact_closedBall 0 1).image
      (continuous_norm.comp (continuous_of_mem_complexEuclideanPolySubspace hp))).bddAbove
  have hL := (exists_realPolyBallLipConst s K).choose_spec
  have hre_sup : Shepard.supNormOn B1 (fun w ↦ (p w).re) ≤ sSup ((fun w ↦ ‖p w‖) '' B1) := by
    rw [Shepard.supNormOn_def]
    refine csSup_le (hB1_ne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (Complex.abs_re_le_norm (p w)).trans (le_csSup hbdd_p ⟨w, hw, rfl⟩)
  have him_sup : Shepard.supNormOn B1 (fun w ↦ (p w).im) ≤ sSup ((fun w ↦ ‖p w‖) '' B1) := by
    rw [Shepard.supNormOn_def]
    refine csSup_le (hB1_ne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (Complex.abs_im_le_norm (p w)).trans (le_csSup hbdd_p ⟨w, hw, rfl⟩)
  have htri : ‖p u - p v‖ ≤ |(p u).re - (p v).re| + |(p u).im - (p v).im| := by
    have heq : p u - p v = (((p u).re - (p v).re : ℝ) : ℂ) +
        Complex.I * (((p u).im - (p v).im : ℝ) : ℂ) := by
      conv_lhs => rw [← Complex.re_add_im (p u), ← Complex.re_add_im (p v)]
      push_cast; ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have hre_lip := hL.2 (fun w ↦ (p w).re) hp.1 u hu v hv
  have him_lip := hL.2 (fun w ↦ (p w).im) hp.2 u hu v hv
  have hL_nn : 0 ≤ (exists_realPolyBallLipConst s K).choose * ‖u - v‖ :=
    mul_nonneg hL.1.le (norm_nonneg _)
  have hsup_nn : 0 ≤ sSup ((fun w ↦ ‖p w‖) '' B1) :=
    Real.sSup_nonneg <| by rintro _ ⟨w, -, rfl⟩; exact norm_nonneg _
  calc ‖p u - p v‖
      ≤ (exists_realPolyBallLipConst s K).choose * ‖u - v‖ *
          (Shepard.supNormOn B1 (fun w ↦ (p w).re) +
            Shepard.supNormOn B1 (fun w ↦ (p w).im)) := by linarith
    _ ≤ (exists_realPolyBallLipConst s K).choose * ‖u - v‖ *
          (2 * sSup ((fun w ↦ ‖p w‖) '' B1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hL_nn
    _ = (2 * (exists_realPolyBallLipConst s K).choose) * ‖u - v‖ *
          sSup ((fun w ↦ ‖p w‖) '' B1) := by ring
    _ ≤ polyBallLipConst s K * ‖u - v‖ * sSup ((fun w ↦ ‖p w‖) '' B1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _)) hsup_nn

/-- Fill-distance scaling threshold $\theta_{s,K} = 2 L_{s,K}$ ensuring factor-$2$ polynomial
norming on Euclidean closed balls. -/
noncomputable def normingScaleThreshold (s K : ℕ) : ℝ := 2 * polyBallLipConst s K

/-- Definitional formula for `PaperLib.MovingLeastSquares.normingScaleThreshold`. -/
theorem normingScaleThreshold_def (s K : ℕ) :
    normingScaleThreshold s K = 2 * polyBallLipConst s K := by rfl

/-- `normingScaleThreshold s K` is at least `2`. -/
theorem two_le_normingScaleThreshold (s K : ℕ) : 2 ≤ normingScaleThreshold s K := by
  linarith [one_le_polyBallLipConst s K, normingScaleThreshold_def s K]

/-- `normingScaleThreshold s K` is at least `1`. -/
theorem one_le_normingScaleThreshold (s K : ℕ) : 1 ≤ normingScaleThreshold s K :=
  by linarith [two_le_normingScaleThreshold s K]

/-- Strict positivity of `normingScaleThreshold s K`. -/
theorem normingScaleThreshold_pos (s K : ℕ) : 0 < normingScaleThreshold s K :=
  by linarith [two_le_normingScaleThreshold s K]

/-- Rescaled Euclidean closed-ball norming bound: if a nonempty finite set `Z ⊆ closedBall x₀ r`
(`r > 0`) has fill distance at most `r / normingScaleThreshold s K` on `closedBall x₀ r`, then
every `p ∈ complexEuclideanPolySubspace s K` satisfies `‖p u‖ ≤ 2 * max_{z ∈ Z} ‖p z‖` on
`closedBall x₀ r`. -/
theorem norm_le_two_mul_sup'_of_fillDist_closedBall {s K : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin s)} {r : ℝ} (hr : 0 < r)
    {Z : Finset (EuclideanSpace ℝ (Fin s))} (hZ : Z.Nonempty)
    (hZ_sub : (Z : Set (EuclideanSpace ℝ (Fin s))) ⊆ Metric.closedBall x₀ r)
    (hfill : fillDistWith dist (Z : Set (EuclideanSpace ℝ (Fin s))) (Metric.closedBall x₀ r) ≤
      r / normingScaleThreshold s K)
    {p : EuclideanSpace ℝ (Fin s) → ℂ} (hp : p ∈ complexEuclideanPolySubspace s K)
    {u : EuclideanSpace ℝ (Fin s)} (hu : u ∈ Metric.closedBall x₀ r) :
    ‖p u‖ ≤ 2 * Z.sup' hZ (fun z ↦ ‖p z‖) := by
  let q : EuclideanSpace ℝ (Fin s) → ℂ := fun w ↦ p (x₀ + r • w)
  have hq : q ∈ complexEuclideanPolySubspace s K := affine_mem_complexEuclideanPolySubspace hp x₀ r
  let B1 : Set (EuclideanSpace ℝ (Fin s)) := Metric.closedBall 0 1
  have hB1_ne : B1.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hB1_comp : IsCompact B1 := isCompact_closedBall 0 1
  have hq_cont : Continuous (fun w ↦ ‖q w‖) :=
    continuous_norm.comp (continuous_of_mem_complexEuclideanPolySubspace hq)
  obtain ⟨wMax, hwMaxB, hwMax⟩ := hB1_comp.exists_isMaxOn hB1_ne hq_cont.continuousOn
  have hsup_eq : sSup ((fun w ↦ ‖q w‖) '' B1) = ‖q wMax‖ := by
    refine le_antisymm (csSup_le (hB1_ne.image _) ?_)
      (le_csSup (hB1_comp.image hq_cont).bddAbove ⟨wMax, hwMaxB, rfl⟩)
    rintro _ ⟨w, hw, rfl⟩; exact hwMax hw
  let yMax : EuclideanSpace ℝ (Fin s) := x₀ + r • wMax
  have hyMax : yMax ∈ Metric.closedBall x₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le]
    rw [Metric.mem_closedBall, dist_zero_right] at hwMaxB
    exact mul_le_of_le_one_right hr.le hwMaxB
  have hbdd_inf : BddAbove
      ((fun y ↦ infDistWith dist y (Z : Set (EuclideanSpace ℝ (Fin s)))) ''
        Metric.closedBall x₀ r) := by
    have hc : Continuous (fun y : EuclideanSpace ℝ (Fin s) ↦
        infDistWith dist y (Z : Set (EuclideanSpace ℝ (Fin s)))) := by
      simp_rw [infDistWith_dist]; exact Metric.continuous_infDist_pt _
    exact ((isCompact_closedBall x₀ r).image hc).bddAbove
  obtain ⟨z, hzZ, hdist_z⟩ := exists_mem_le_fillDistWith dist hZ hbdd_inf hyMax
  let wz : EuclideanSpace ℝ (Fin s) := r⁻¹ • (z - x₀)
  have hwzB : wz ∈ B1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    have hz_ball := hZ_sub (Finset.mem_coe.mpr hzZ)
    rw [Metric.mem_closedBall, dist_eq_norm] at hz_ball
    exact (inv_mul_le_iff₀ hr).mpr (by simpa using hz_ball)
  have hw_dist : ‖wMax - wz‖ ≤ (2 * polyBallLipConst s K)⁻¹ := by
    have hdiff : wMax - wz = r⁻¹ • (yMax - z) := by
      simp only [yMax, wz, smul_sub]
      rw [smul_add, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← dist_eq_norm]
    have hle := hdist_z.trans hfill
    rw [normingScaleThreshold_def] at hle
    exact (inv_mul_le_iff₀ hr).mpr (hle.trans_eq (by field_simp [hr.ne']))
  have hlip := norm_sub_le_polyBallLipConst hq hwMaxB hwzB
  rw [hsup_eq] at hlip
  have hqz : q wz = p z := by
    simp only [q, wz]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hhalf : polyBallLipConst s K * ‖wMax - wz‖ * ‖q wMax‖ ≤ (1 / 2 : ℝ) * ‖q wMax‖ := by
    have hLpos := polyBallLipConst_pos s K
    have h1 : polyBallLipConst s K * ‖wMax - wz‖ ≤ 1 / 2 := by
      calc polyBallLipConst s K * ‖wMax - wz‖
          ≤ polyBallLipConst s K * (2 * polyBallLipConst s K)⁻¹ :=
            mul_le_mul_of_nonneg_left hw_dist hLpos.le
        _ = 1 / 2 := by field_simp [hLpos.ne']
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hmax_le : ‖q wMax‖ ≤ 2 * ‖p z‖ := by
    have hrev : ‖q wMax‖ - ‖p z‖ ≤ ‖q wMax - q wz‖ := by
      rw [← hqz]; exact norm_sub_norm_le _ _
    linarith [hrev.trans (hlip.trans hhalf)]
  let wu : EuclideanSpace ℝ (Fin s) := r⁻¹ • (u - x₀)
  have hwuB : wu ∈ B1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    exact (inv_mul_le_iff₀ hr).mpr (by simpa using hu)
  have hqu : q wu = p u := by
    simp only [q, wu]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hpu : ‖p u‖ ≤ ‖q wMax‖ := by rw [← hqu]; exact hwMax hwuB
  have hpz_le : ‖p z‖ ≤ Z.sup' hZ (fun y ↦ ‖p y‖) := Finset.le_sup' (fun y ↦ ‖p y‖) hzZ
  linarith

/-- Supremum form of rescaled Euclidean closed-ball norming stability. -/
theorem sSup_closedBall_le_two_mul_sup'_of_fillDist {s K : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin s)} {r : ℝ} (hr : 0 < r)
    {Z : Finset (EuclideanSpace ℝ (Fin s))} (hZ : Z.Nonempty)
    (hZ_sub : (Z : Set (EuclideanSpace ℝ (Fin s))) ⊆ Metric.closedBall x₀ r)
    (hfill : fillDistWith dist (Z : Set (EuclideanSpace ℝ (Fin s))) (Metric.closedBall x₀ r) ≤
      r / normingScaleThreshold s K)
    {p : EuclideanSpace ℝ (Fin s) → ℂ} (hp : p ∈ complexEuclideanPolySubspace s K) :
    sSup ((fun u ↦ ‖p u‖) '' Metric.closedBall x₀ r) ≤ 2 * Z.sup' hZ (fun z ↦ ‖p z‖) := by
  have hBr_ne : (Metric.closedBall x₀ r).Nonempty := ⟨x₀, Metric.mem_closedBall_self hr.le⟩
  refine csSup_le (hBr_ne.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact norm_le_two_mul_sup'_of_fillDist_closedBall hr hZ hZ_sub hfill hp hu

/-! ### 3. Maximal $\eta$-separated covering nets and mesh-cardinality criteria -/

/-- Any metric distance `dX` bounded above by a constant multiple of `dist` on a pseudometric
space is jointly continuous on `α × α`. -/
theorem continuous_of_le_mul_dist {α : Type*} [PseudoMetricSpace α]
    {dX : α → α → ℝ} (hd : IsMetricDist dX) {L : ℝ} (hL : ∀ x y, dX x y ≤ L * dist x y) :
    Continuous (Function.uncurry dX) := by
  refine continuous_iff_continuousAt.mpr fun ⟨x₀, y₀⟩ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / (2 * max L 1), div_pos hε (by positivity), fun {p} hp ↦ ?_⟩
  rw [Real.dist_eq]
  dsimp only [Function.uncurry]
  have hdx : dist p.1 x₀ < ε / (2 * max L 1) := (le_max_left _ _).trans_lt hp
  have hdy : dist p.2 y₀ < ε / (2 * max L 1) := (le_max_right _ _).trans_lt hp
  have hstep : ∀ a₁ b₁ a₂ b₂, dX a₁ b₁ ≤ dX a₂ b₂ + max L 1 * (dist a₁ a₂ + dist b₁ b₂) :=
    fun a₁ b₁ a₂ b₂ ↦ by
      have ht1 := hd.isWeakMetric.triangle a₁ a₂ b₁
      have ht2 := hd.isWeakMetric.triangle a₂ b₂ b₁
      rw [hd.isPseudometric.symm b₂ b₁] at ht2
      have hd1 : dX a₁ a₂ ≤ max L 1 * dist a₁ a₂ :=
        (hL a₁ a₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
      have hd2 : dX b₁ b₂ ≤ max L 1 * dist b₁ b₂ :=
        (hL b₁ b₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
      linarith
  have hsum : max L 1 * (dist p.1 x₀ + dist p.2 y₀) < ε := by
    calc max L 1 * (dist p.1 x₀ + dist p.2 y₀)
        < max L 1 * (ε / (2 * max L 1) + ε / (2 * max L 1)) :=
          mul_lt_mul_of_pos_left (add_lt_add hdx hdy) (by positivity)
      _ = ε := by field_simp [(by positivity : (0 : ℝ) < max L 1).ne']; ring
  rw [abs_sub_lt_iff]
  constructor
  · linarith [hstep p.1 p.2 x₀ y₀]
  · rw [dist_comm p.1 x₀, dist_comm p.2 y₀] at hsum
    linarith [hstep x₀ y₀ p.1 p.2]

/-- On a compact space with jointly continuous `dX`, point-to-set distances `infDistWith dX · X`
are bounded above on `Set.univ`. -/
theorem bddAbove_infDistWith_of_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    {dX : α → α → ℝ} (hd : IsMetricDist dX) (hcont : Continuous (Function.uncurry dX))
    (X : Set α) : BddAbove ((fun y ↦ infDistWith dX y X) '' Set.univ) := by
  rcases isEmpty_or_nonempty α with hEmp | _
  · exact ⟨0, by rintro _ ⟨y, -, -⟩; exact isEmptyElim y⟩
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨0, ?_⟩; rintro _ ⟨y, -, rfl⟩; simp
  · have hcx₀ : Continuous (fun y ↦ dX y x₀) := hcont.comp (continuous_id.prodMk continuous_const)
    obtain ⟨M, hM⟩ := (isCompact_univ.image hcx₀).bddAbove
    refine ⟨M, ?_⟩; rintro _ ⟨y, -, rfl⟩
    dsimp only
    rw [infDistWith_of_nonempty dX y ⟨x₀, hx₀⟩]
    have hbdd_below : BddBelow (dX y '' X) :=
      ⟨0, by rintro _ ⟨u, -, rfl⟩; exact hd.isWeakMetric.nonneg y u⟩
    exact (csInf_le hbdd_below ⟨x₀, hx₀, rfl⟩).trans (hM ⟨y, mem_univ y, rfl⟩)

/-- For a nonempty proper finite node set `X` with bounded `infDistWith` on `Set.univ`, the global
fill distance `fillDistWith dX X Set.univ` is strictly positive. -/
theorem fillDistWith_univ_pos {α : Type*} {dX : α → α → ℝ} (hd : IsMetricDist dX)
    {X : Finset α} (hX : X.Nonempty)
    (hbdd : BddAbove ((fun z ↦ infDistWith dX z (X : Set α)) '' Set.univ))
    (hproper : (X : Set α) ≠ Set.univ) :
    0 < fillDistWith dX (X : Set α) Set.univ := by
  have hne_compl : ((X : Set α)ᶜ).Nonempty := nonempty_compl.mpr hproper
  obtain ⟨y, hy⟩ := hne_compl
  obtain ⟨u, huX, hu_le⟩ := exists_mem_le_fillDistWith_univ dX hX hbdd y
  have hyu : y ≠ u := fun h ↦ hy (h ▸ Finset.mem_coe.mpr huX)
  exact (hd.isWeakMetric.pos_iff.mpr hyu).trans_le hu_le

/-- On an infinite ambient type `α`, any nonempty finite node set `X : Finset α` with bounded
`infDistWith` on `Set.univ` automatically has strictly positive global fill distance. -/
theorem fillDistWith_univ_pos_of_infinite {α : Type*} [Infinite α] {dX : α → α → ℝ}
    (hd : IsMetricDist dX) {X : Finset α} (hX : X.Nonempty)
    (hbdd : BddAbove ((fun z ↦ infDistWith dX z (X : Set α)) '' Set.univ)) :
    0 < fillDistWith dX (X : Set α) Set.univ :=
  fillDistWith_univ_pos hd hX hbdd fun h ↦ Set.infinite_univ (h ▸ X.finite_toSet)

/-- Whenever two points `a, b : α` satisfy `2 * fillDistWith dX X Set.univ < dX a b` for a
nonempty finite node set `X : Finset α` with bounded `infDistWith` on `Set.univ`, `X` contains at
least two distinct nodes (`2 ≤ X.card`). -/
theorem card_ge_two_of_fillDistWith_lt {α : Type*} {dX : α → α → ℝ} (hd : IsMetricDist dX)
    {X : Finset α} (hX : X.Nonempty)
    (hbdd : BddAbove ((fun z ↦ infDistWith dX z (X : Set α)) '' Set.univ))
    {a b : α} (hab : 2 * fillDistWith dX (X : Set α) Set.univ < dX a b) :
    2 ≤ X.card := by
  by_contra hlt
  have hpos_c : 1 ≤ X.card := Finset.card_pos.mpr hX
  have hle1 : X.card ≤ 1 := Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)
  obtain ⟨x₀, rfl⟩ := Finset.card_eq_one.mp (Nat.le_antisymm hle1 hpos_c)
  obtain ⟨u₁, hu₁, hda⟩ := exists_mem_le_fillDistWith_univ dX hX hbdd a
  obtain ⟨u₂, hu₂, hdb⟩ := exists_mem_le_fillDistWith_univ dX hX hbdd b
  rw [Finset.mem_singleton] at hu₁ hu₂
  rw [hu₁] at hda; rw [hu₂] at hdb
  have htri : dX a b ≤ dX a x₀ + dX b x₀ := by
    rw [hd.isPseudometric.symm b x₀]; exact hd.isWeakMetric.triangle a x₀ b
  linarith

/-- For a finite subset `X : Finset α`, `sepRadiusWith dX X > 0` holds if and only if
`2 ≤ X.card`. -/
theorem sepRadiusWith_pos_iff_two_le_card {α : Type*} {dX : α → α → ℝ} (hd : IsMetricDist dX)
    (X : Finset α) : 0 < sepRadiusWith dX (X : Set α) ↔ 2 ≤ X.card := by
  refine ⟨fun hpos ↦ ?_, sepRadiusWith_pos hd⟩
  by_contra hlt
  have hle1 : X.card ≤ 1 := Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)
  rcases Nat.eq_zero_or_pos X.card with h0 | hpos_c
  · rw [Finset.card_eq_zero.mp h0, Finset.coe_empty, sepRadiusWith_empty] at hpos
    linarith
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (Nat.le_antisymm hle1 hpos_c)
    rw [Finset.coe_singleton, sepRadiusWith_singleton] at hpos
    linarith

private lemma card_le_of_separated_subcover {α : Type*} {dX : α → α → ℝ} (hd : IsMetricDist dX)
    {η : ℝ} {F Y : Finset α} (hcov : ∀ u : α, ∃ z ∈ F, dX z u < η / 2)
    (hsep : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → η ≤ dX u v) : Y.card ≤ F.card := by
  classical
  choose z hzF hzu using hcov
  refine Finset.card_le_card_of_injOn z (fun u _ ↦ hzF u) fun u hu v hv hzv ↦ ?_
  by_contra huv
  have htri : dX u v < η := by
    calc dX u v ≤ dX u (z u) + dX (z u) v := hd.isWeakMetric.triangle u (z u) v
      _ = dX (z u) u + dX (z v) v := by rw [hd.isPseudometric.symm u (z u), hzv]
      _ < η / 2 + η / 2 := add_lt_add (hzu u) (hzu v)
      _ = η := by ring
  linarith [hsep u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv) huv]

private lemma sep_insert_of_far {α : Type*} [DecidableEq α] {dX : α → α → ℝ}
    (hd : IsMetricDist dX) {η : ℝ} {X₀ : Finset α} {y : α}
    (hsep : ∀ u ∈ X₀, ∀ v ∈ X₀, u ≠ v → η ≤ dX u v) (hfar : ∀ u ∈ X₀, η < dX y u) :
    ∀ u ∈ insert y X₀, ∀ v ∈ insert y X₀, u ≠ v → η ≤ dX u v := fun u hu v hv huv ↦ by
  rcases Finset.mem_insert.mp hu with rfl | hu0 <;>
    rcases Finset.mem_insert.mp hv with rfl | hv0
  · exact (huv rfl).elim
  · exact (hfar v hv0).le
  · rw [hd.isPseudometric.symm]; exact (hfar u hu0).le
  · exact hsep u hu0 v hv0 huv

private lemma extend_separated_finset {α : Type*} {dX : α → α → ℝ} (hd : IsMetricDist dX)
    {η : ℝ} (hη : 0 < η) {F : Finset α} (hcov : ∀ u : α, ∃ z ∈ F, dX z u < η / 2) :
    ∀ (k : ℕ) (X₀ : Finset α), F.card - X₀.card ≤ k →
      (∀ u ∈ X₀, ∀ v ∈ X₀, u ≠ v → η ≤ dX u v) →
      ∃ X : Finset α, X₀ ⊆ X ∧ (∀ u ∈ X, ∀ v ∈ X, u ≠ v → η ≤ dX u v) ∧
        ∀ y : α, ∃ u ∈ X, dX y u ≤ η
  | 0, X₀, hk, hsep => by
    refine ⟨X₀, Subset.rfl, hsep, fun y ↦ ?_⟩
    by_contra! hfar
    classical
    have hy_not : y ∉ X₀ := fun hy ↦ by linarith [hfar y hy, hd.isWeakMetric.self y]
    have hle := card_le_of_separated_subcover hd hcov (sep_insert_of_far hd hsep hfar)
    have hc1 : (insert y X₀).card = X₀.card + 1 := Finset.card_insert_of_notMem hy_not
    omega
  | k + 1, X₀, hk, hsep => by
    by_cases hdone : ∀ y : α, ∃ u ∈ X₀, dX y u ≤ η
    · exact ⟨X₀, Subset.rfl, hsep, hdone⟩
    · push Not at hdone
      obtain ⟨y, hfar⟩ := hdone
      classical
      have hy_not : y ∉ X₀ := fun hy ↦ by linarith [hfar y hy, hd.isWeakMetric.self y]
      have hsep₁ := sep_insert_of_far hd hsep hfar
      have hle := card_le_of_separated_subcover hd hcov hsep₁
      have hc1 : (insert y X₀).card = X₀.card + 1 := Finset.card_insert_of_notMem hy_not
      obtain ⟨X, hsub, hsepX, hcovX⟩ :=
        extend_separated_finset hd hη hcov k (insert y X₀) (by omega) hsep₁
      exact ⟨X, (Finset.subset_insert y X₀).trans hsub, hsepX, hcovX⟩

private lemma exists_separated_superset_of_compact {α : Type*} [TopologicalSpace α]
    [CompactSpace α] {dX : α → α → ℝ} (hd : IsMetricDist dX)
    (hcont : Continuous (Function.uncurry dX)) {η : ℝ} (hη : 0 < η)
    {X₀ : Finset α} (hX₀ : X₀.Nonempty) (hsep₀ : ∀ u ∈ X₀, ∀ v ∈ X₀, u ≠ v → η ≤ dX u v) :
    ∃ X : Finset α, X₀ ⊆ X ∧ (∀ u ∈ X, ∀ v ∈ X, u ≠ v → η ≤ dX u v) ∧
      fillDistWith dX (X : Set α) Set.univ ≤ η := by
  have : Nonempty α := ⟨hX₀.choose⟩
  have hopen : ∀ z : α, IsOpen (forwardOpenBall dX z (η / 2)) := fun z ↦
    isOpen_Iio.preimage (hcont.comp (continuous_const.prodMk continuous_id))
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun z ↦ forwardOpenBall dX z (η / 2)) hopen
    fun u _ ↦ mem_iUnion.mpr ⟨u, by rw [mem_forwardOpenBall, hd.isWeakMetric.self]; positivity⟩
  have hcov : ∀ u : α, ∃ z ∈ F, dX z u < η / 2 := fun u ↦ by
    simpa [mem_forwardOpenBall] using hF (mem_univ u)
  obtain ⟨X, hsub, hsep, hfill_pt⟩ :=
    extend_separated_finset hd hη hcov F.card X₀ (Nat.sub_le _ _) hsep₀
  have hXne : X.Nonempty := hX₀.mono hsub
  refine ⟨X, hsub, hsep, ?_⟩
  rw [fillDistWith_def]
  refine csSup_le ((univ_nonempty : (Set.univ : Set α).Nonempty).image _) ?_
  rintro _ ⟨y, -, rfl⟩
  dsimp only
  obtain ⟨u, huX, hyu⟩ := hfill_pt y
  rw [infDistWith_of_nonempty dX y (Finset.coe_nonempty.mpr hXne)]
  have hbdd : BddBelow (dX y '' (X : Set α)) :=
    ⟨0, by rintro _ ⟨z, -, rfl⟩; exact hd.isWeakMetric.nonneg y z⟩
  exact (csInf_le hbdd ⟨u, Finset.mem_coe.mpr huX, rfl⟩).trans hyu

/-- Existence of a nonempty finite $\eta$-separated covering net on any nonempty compact space
equipped with a jointly continuous metric distance `dX`. -/
theorem exists_separated_net_of_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [Nonempty α] {dX : α → α → ℝ} (hd : IsMetricDist dX)
    (hcont : Continuous (Function.uncurry dX)) {η : ℝ} (hη : 0 < η) :
    ∃ X : Finset α, X.Nonempty ∧ (∀ u ∈ X, ∀ v ∈ X, u ≠ v → η ≤ dX u v) ∧
      fillDistWith dX (X : Set α) Set.univ ≤ η := by
  let x₀ : α := Classical.arbitrary α
  obtain ⟨X, hsub, hsep, hfill⟩ := exists_separated_superset_of_compact hd hcont hη
    (Finset.singleton_nonempty x₀) (fun u hu v hv huv ↦ by
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at huv; exact (huv rfl).elim)
  exact ⟨X, ⟨x₀, hsub (Finset.mem_singleton_self x₀)⟩, hsep, hfill⟩

/-- Existence of a quasi-uniform $\eta$-separated finite net on a compact space whenever two
points at distance at least $\eta$ exist, yielding $2 \le |X|$, $q_X \ge \eta / 2$, and
$h_X / q_X \le 2$. -/
theorem exists_quasiUniform_net_of_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    {dX : α → α → ℝ} (hd : IsMetricDist dX)
    (hcont : Continuous (Function.uncurry dX)) {η : ℝ} (hη : 0 < η) {a b : α} (hab : η ≤ dX a b) :
    ∃ X : Finset α, 2 ≤ X.card ∧ (∀ u ∈ X, ∀ v ∈ X, u ≠ v → η ≤ dX u v) ∧
      fillDistWith dX (X : Set α) Set.univ ≤ η ∧
      η / 2 ≤ sepRadiusWith dX (X : Set α) ∧
      fillDistWith dX (X : Set α) Set.univ / sepRadiusWith dX (X : Set α) ≤ 2 := by
  classical
  have hne_ab : a ≠ b := fun h ↦ by subst h; rw [hd.isWeakMetric.self] at hab; linarith
  have hc2 : ({a, b} : Finset α).card = 2 := Finset.card_pair hne_ab
  have hsep0 : ∀ u ∈ ({a, b} : Finset α), ∀ v ∈ ({a, b} : Finset α), u ≠ v → η ≤ dX u v := by
    intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · exact hab
    · rw [hd.isPseudometric.symm]; exact hab
    · exact (huv rfl).elim
  obtain ⟨X, hsub, hsep, hfill⟩ :=
    exists_separated_superset_of_compact hd hcont hη ⟨a, by simp⟩ hsep0
  have hcard : 2 ≤ X.card := hc2 ▸ Finset.card_le_card hsub
  let SX : Set α := (X : Set α)
  have hsep_rad : η / 2 ≤ sepRadiusWith dX SX := by
    rw [sepRadiusWith_def]
    have haX : a ∈ SX := Finset.mem_coe.mpr (hsub (by simp))
    have hbX : b ∈ SX := Finset.mem_coe.mpr (hsub (by simp))
    have hSne : ((fun p : SX × SX ↦ dX p.1.1 p.2.1) '' {p : SX × SX | p.1 ≠ p.2}).Nonempty :=
      ⟨dX a b, (⟨a, haX⟩, ⟨b, hbX⟩), fun h ↦ hne_ab (congrArg Subtype.val h), rfl⟩
    have hle : η ≤ sInf ((fun p : SX × SX ↦ dX p.1.1 p.2.1) '' {p : SX × SX | p.1 ≠ p.2}) := by
      refine le_csInf hSne ?_
      rintro _ ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, huv, rfl⟩
      exact hsep u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv) fun h ↦ huv (Subtype.ext h)
    linarith
  have hq_pos : 0 < sepRadiusWith dX SX := by linarith
  have hratio : fillDistWith dX SX Set.univ / sepRadiusWith dX SX ≤ 2 := by
    rw [div_le_iff₀ hq_pos]; linarith
  exact ⟨X, hcard, hsep, hfill, hsep_rad, hratio⟩

/-- Metric-space specialization of `exists_separated_net_of_compact` for `dist`. -/
theorem exists_separated_net_dist {α : Type*} [MetricSpace α] [CompactSpace α] [Nonempty α]
    {η : ℝ} (hη : 0 < η) :
    ∃ X : Finset α, X.Nonempty ∧ (∀ u ∈ X, ∀ v ∈ X, u ≠ v → η ≤ dist u v) ∧
      fillDistWith dist (X : Set α) Set.univ ≤ η :=
  exists_separated_net_of_compact (isMetricDist_dist α) continuous_dist hη

/-- Metric-space specialization of `exists_quasiUniform_net_of_compact` for `dist`. -/
theorem exists_quasiUniform_net_dist {α : Type*} [MetricSpace α] [CompactSpace α]
    {η : ℝ} (hη : 0 < η) {a b : α} (hab : η ≤ dist a b) :
    ∃ X : Finset α, 2 ≤ X.card ∧ (∀ u ∈ X, ∀ v ∈ X, u ≠ v → η ≤ dist u v) ∧
      fillDistWith dist (X : Set α) Set.univ ≤ η ∧
      η / 2 ≤ sepRadiusWith dist (X : Set α) ∧
      fillDistWith dist (X : Set α) Set.univ / sepRadiusWith dist (X : Set α) ≤ 2 :=
  exists_quasiUniform_net_of_compact (isMetricDist_dist α) continuous_dist hη hab

/-! ### 4. One-dimensional affine norming and node-deficiency sharpness benchmarks -/

private lemma exists_affine_of_mem_euclideanPolySubspace_fin_one
    {q : EuclideanSpace ℝ (Fin 1) → ℝ} (hq : q ∈ RadialBasis.euclideanPolySubspace 1 1) :
    ∃ a b : ℝ, ∀ u : EuclideanSpace ℝ (Fin 1), q u = a + b * u 0 := by
  rw [RadialBasis.euclideanPolySubspace_def] at hq
  induction hq using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨α, rfl⟩ := hf
    have hα : α.1 0 ≤ 1 := by simpa using α.2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hα with h0 | h1
    · refine ⟨1, 0, fun u ↦ ?_⟩
      simp [RadialBasis.euclideanMonomial_def, h0]
    · refine ⟨0, 1, fun u ↦ ?_⟩
      simp [RadialBasis.euclideanMonomial_def, h1]
  | zero => exact ⟨0, 0, fun _ ↦ by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨a₁, b₁, h₁⟩ := hf; obtain ⟨a₂, b₂, h₂⟩ := hg
    exact ⟨a₁ + a₂, b₁ + b₂, fun u ↦ by simp [h₁ u, h₂ u]; ring⟩
  | smul c f _ hf =>
    obtain ⟨a, b, h⟩ := hf
    exact ⟨c * a, c * b, fun u ↦ by simp [h u]; ring⟩

/-- Sharp endpoint norming bound on `Fin 1`: every complex affine polynomial
`p ∈ complexEuclideanPolySubspace 1 1` on `Metric.closedBall 0 r` (`0 ≤ r`) attains its supremum
modulus on the two boundary endpoints `{-r e₀, r e₀}` with constant `1`. -/
theorem norm_le_max_endpoints_fin_one {r : ℝ} (hr : 0 ≤ r)
    {p : EuclideanSpace ℝ (Fin 1) → ℂ} (hp : p ∈ complexEuclideanPolySubspace 1 1)
    {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r) :
    ‖p u‖ ≤ max ‖p (-EuclideanSpace.single 0 r)‖ ‖p (EuclideanSpace.single 0 r)‖ := by
  obtain ⟨a₁, b₁, hre⟩ := exists_affine_of_mem_euclideanPolySubspace_fin_one hp.1
  obtain ⟨a₂, b₂, him⟩ := exists_affine_of_mem_euclideanPolySubspace_fin_one hp.2
  let a : ℂ := (a₁ : ℂ) + Complex.I * (a₂ : ℂ)
  let b : ℂ := (b₁ : ℂ) + Complex.I * (b₂ : ℂ)
  have hp_eq : ∀ w : EuclideanSpace ℝ (Fin 1), p w = a + b * (w 0 : ℂ) := fun w ↦ by
    conv_lhs => rw [← Complex.re_add_im (p w)]
    rw [hre w, him w]
    push_cast; ring
  have hu_abs : |u 0| ≤ r := by
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have h0 : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 0
    exact h0.trans hu
  obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp hu_abs
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 r
  have he0 : e 0 = r := by simp [e]
  have hne0 : (-e) 0 = -r := by simp [e]
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hu0 : u 0 = 0 := by linarith
    have hpe : p u = p e := by simp [hp_eq, hu0, he0]
    rw [hpe]
    exact le_max_right _ _
  · let t : ℝ := (r - u 0) / (2 * r)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
    have ht1 : 0 ≤ 1 - t := by
      have : 1 - t = (r + u 0) / (2 * r) := by simp only [t]; field_simp [hr_pos.ne']; ring
      rw [this]; exact div_nonneg (by linarith) (by positivity)
    have hu_comb : u 0 = t * (-r) + (1 - t) * r := by
      simp only [t]; field_simp [hr_pos.ne']; ring
    have hp_comb : p u = (t : ℂ) * p (-e) + ((1 - t : ℝ) : ℂ) * p e := by
      rw [hp_eq u, hp_eq (-e), hp_eq e, hne0, he0, hu_comb]
      push_cast; ring
    rw [hp_comb]
    set M := max ‖p (-e)‖ ‖p e‖
    calc ‖(t : ℂ) * p (-e) + ((1 - t : ℝ) : ℂ) * p e‖
        ≤ ‖(t : ℂ) * p (-e)‖ + ‖((1 - t : ℝ) : ℂ) * p e‖ := norm_add_le _ _
      _ = t * ‖p (-e)‖ + (1 - t) * ‖p e‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ht0, Real.norm_of_nonneg ht1]
      _ ≤ t * M + (1 - t) * M :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht0)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) ht1)
      _ = M := by ring

/-- Hypothesis-sharpness witness on `Fin 1`: for `0 < r` and any constant `C : ℝ`, the single
origin node `{0}` (whose fill distance on `closedBall 0 r` equals
`r > r / normingScaleThreshold 1 1`) fails to norm `complexEuclideanPolySubspace 1 1` on
`Metric.closedBall 0 r`. -/
theorem not_norm_le_mul_eval_zero_fin_one {r : ℝ} (hr : 0 < r) (C : ℝ) :
    ¬ (∀ p ∈ complexEuclideanPolySubspace 1 1,
        ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r, ‖p u‖ ≤ C * ‖p 0‖) := by
  intro h
  let p : EuclideanSpace ℝ (Fin 1) → ℂ := fun u ↦ (u 0 : ℂ)
  have hp : p ∈ complexEuclideanPolySubspace 1 1 := by
    refine ⟨?_, ?_⟩
    · have hmem : RadialBasis.euclideanMonomial 1 (fun _ ↦ 1) ∈
          RadialBasis.euclideanPolySubspace 1 1 :=
        RadialBasis.euclideanMonomial_mem_euclideanPolySubspace (by simp)
      convert hmem using 1
      ext u; simp [p, RadialBasis.euclideanMonomial_def]
    · have hz : (fun u : EuclideanSpace ℝ (Fin 1) ↦ (p u).im) = 0 := by ext u; simp [p]
      rw [hz]; exact (RadialBasis.euclideanPolySubspace 1 1).zero_mem
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 r
  have he_mem : e ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r := by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp [e, Real.sqrt_sq hr.le]
  have hle := h p hp e he_mem
  have hp0 : p 0 = 0 := by simp [p]
  have hpe_eq : p e = (r : ℂ) := by simp [p, e]
  have hpe : ‖p e‖ = r := by rw [hpe_eq, Complex.norm_real, Real.norm_of_nonneg hr.le]
  rw [hp0, norm_zero, mul_zero, hpe] at hle
  linarith

end PaperLib.MovingLeastSquares

end
