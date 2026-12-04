module

public import PaperLib.Analysis.PDE.DoubleDivPoisson
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.FourierMultiplier

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Lp.SmoothApprox
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Hessian
import TauCeti.MeasureTheory.Function.Lp.Integral.BoundedSmul
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Real $L^p$ Riesz–Hessian Operators and Off-Support Cutoff Commutator Estimates

This module develops real-valued $L^p(\mathbb{R}^n)$ Riesz–Hessian operators
$-\partial_i \partial_j \Delta^{-1}$, off-support Newtonian Hessian kernel representations on
concentric balls and annuli, $L^p$ / $L^\infty$ cutoff commutator bounds, and sharpness witnesses.
All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.EllipticPDE.rieszDoubleRealCLM`: real-linear bounded $L^p(\mathbb{R}^n; \mathbb{R})$
  Riesz–Hessian operator $-\mathrm{Re} \circ \partial_{e_i}\partial_{e_j}\Delta^{-1} \circ \iota$.
* `PaperLib.EllipticPDE.newtonianHessianKernelIntegral`: off-support Newtonian Hessian integral
  $-\int D^2 G_n(x - y)(v, w) h(y)\,dy$.
* `PaperLib.EllipticPDE.newtonianHessianCommutator`: cutoff commutator integral
  $-\int (\eta(x) - \eta(y)) D^2 G_n(x - y)(v, w) f(y)\,dy$.

## Main results

* `PaperLib.EllipticPDE.norm_rieszDoubleRealCLM_le`,
  `PaperLib.EllipticPDE.integral_laplacian_mul_rieszDoubleRealCLM`, and
  `PaperLib.EllipticPDE.weaklyHarmonicOn_sub_rieszDoubleRealCLM_sum`: operator norm bounds,
  distributional Poisson pairing, and weak harmonicity of the double-divergence remainder.
* `PaperLib.EllipticPDE.norm_newtonianHessianKernelIntegral_le`,
  `PaperLib.EllipticPDE.continuousOn_newtonianHessianKernelIntegral`, and
  `PaperLib.EllipticPDE.eLpNorm_newtonianHessianKernelIntegral_le`: off-support kernel bounds.
* `PaperLib.EllipticPDE.ae_rieszHessianLpL_eq_newtonianHessianKernelIntegral` and
  `PaperLib.EllipticPDE.ae_rieszHessianLpL_two_eq_newtonianHessianKernelIntegral_of_memLp_top`:
  off-support kernel identification of `PaperLib.PDE.rieszHessianLpL` ($1 < p < \infty$ and
  $p = \infty$ via $L^2$ on bounded annuli).
* `PaperLib.EllipticPDE.eLpNorm_commutator_rieszDoubleRealCLM_le` and
  `PaperLib.EllipticPDE.eLpNorm_top_commutator_rieszDoubleRealCLM_le`: $L^p$ and endpoint $L^\infty$
  cutoff commutator estimates.
* `PaperLib.EllipticPDE.exists_separated_bump_commutator_pos`,
  `PaperLib.EllipticPDE.exists_exterior_cutoff_commutator_pos`, and
  `PaperLib.EllipticPDE.not_exists_uniform_linfty_commutator_bound_eq_radius`: non-vacuity and
  equal-radius sharpness witnesses.

## References

* A. P. Calderón and A. Zygmund, *On the existence of certain singular integrals*, Acta Math.
  **88** (1952), 85–139, `doi:10.1007/bf02392130`.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  Mathematical Series **30**, Princeton University Press, 1971, `doi:10.1515/9781400883882`.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, `doi:10.1007/978-3-642-61798-0`.
* B. Bongioanni, E. Harboure, and O. Salinas, *Commutators of Riesz transforms related to
  Schrödinger operators*, J. Fourier Anal. Appl. **17** (2011), 115–134,
  `doi:10.1007/s00041-010-9133-6`.

## Tags

Riesz transform, Calderón–Zygmund, Newtonian potential, elliptic PDE, cutoff commutator
-/

public section

noncomputable section

namespace PaperLib.EllipticPDE

open ContinuousLinearMap EuclideanSpace Filter InnerProductSpace MeasureTheory Metric
  PaperLib.PDE Set TauCeti TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Laplacian LineDeriv NNReal Real
  RealInnerProductSpace SchwartzMap Topology

/-! ### Real $L^p(\mathbb{R}^n)$ Riesz–Hessian operator -/

section RealRieszOperator

variable {n : ℕ}

private lemma ofRealCLM_compLpL_toLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g p volume) :
    Complex.ofRealCLM.compLpL p volume (hg.toLp g) =
      (Complex.ofRealCLM.comp_memLp' hg).toLp (Complex.ofRealCLM ∘ g) :=
  Lp.ext (by
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (hg.toLp g), hg.coeFn_toLp,
      (Complex.ofRealCLM.comp_memLp' hg).coeFn_toLp] with x h1 h2 h3
    simp [h1, h2, h3])

/-- The bounded real-linear $L^p(\mathbb{R}^n; \mathbb{R})$ Riesz–Hessian operator
$-\mathrm{Re} \circ \partial_{e_i} \partial_{e_j} \Delta^{-1} \circ
\iota_{\mathbb{R} \hookrightarrow \mathbb{C}}$ for $n \ge 3$ and $1 < p < \infty$. -/
@[expose] def rieszDoubleRealCLM (hn : 3 ≤ n) (i j : Fin n) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℝ]
      Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  -(Complex.reCLM.compLpL p volume).comp
    (((rieszHessianLpL hn (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) p hp hp_top).restrictScalars ℝ).comp
      (Complex.ofRealCLM.compLpL p volume))

/-- Defining formula for `PaperLib.EllipticPDE.rieszDoubleRealCLM`. -/
theorem rieszDoubleRealCLM_def (hn : 3 ≤ n) (i j : Fin n) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    rieszDoubleRealCLM hn i j p hp hp_top = -(Complex.reCLM.compLpL p volume).comp
        (((rieszHessianLpL hn (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ)) p hp hp_top).restrictScalars ℝ).comp
          (Complex.ofRealCLM.compLpL p volume)) := rfl
/-- Application formula for `PaperLib.EllipticPDE.rieszDoubleRealCLM`. -/
@[grind =] theorem rieszDoubleRealCLM_apply (hn : 3 ≤ n) (i j : Fin n)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (g : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    rieszDoubleRealCLM hn i j p hp hp_top g = -(Complex.reCLM.compLpL p volume)
        (rieszHessianLpL hn (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ)) p hp hp_top
          (Complex.ofRealCLM.compLpL p volume g)) := rfl
/-- Pointwise almost-everywhere evaluation of `PaperLib.EllipticPDE.rieszDoubleRealCLM`. -/
theorem coeFn_rieszDoubleRealCLM (hn : 3 ≤ n) (i j : Fin n) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (g : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (rieszDoubleRealCLM hn i j p hp hp_top g : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      fun x ↦ -(rieszHessianLpL hn (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) p hp hp_top
        (Complex.ofRealCLM.compLpL p volume g) x).re := by
  rw [rieszDoubleRealCLM_apply]; set z := rieszHessianLpL hn (EuclideanSpace.single i (1 : ℝ))
    (EuclideanSpace.single j (1 : ℝ)) p hp hp_top (Complex.ofRealCLM.compLpL p volume g)
  filter_upwards [Lp.coeFn_neg (Complex.reCLM.compLpL p volume z),
    Complex.reCLM.coeFn_compLpL (p := p) z] with x hneg hre
  rw [hneg, Pi.neg_apply, hre, Complex.reCLM_apply]
/-- The operator norm of `PaperLib.EllipticPDE.rieszDoubleRealCLM` is bounded by the operator norm
of the complex `Lᵖ` Riesz–Hessian multiplier `PaperLib.PDE.rieszHessianLpL`. -/
theorem norm_rieszDoubleRealCLM_le (hn : 3 ≤ n) (i j : Fin n) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ‖rieszDoubleRealCLM hn i j p hp hp_top‖ ≤ ‖rieszHessianLpL hn (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) p hp hp_top‖ := by
  rw [rieszDoubleRealCLM_def, norm_neg]
  have hre : ‖Complex.reCLM.compLpL p (volume : Measure (EuclideanSpace ℝ (Fin n)))‖ ≤ 1 :=
    (norm_compLpL_le Complex.reCLM).trans (opNorm_le_bound _ zero_le_one fun (z : ℂ) ↦ by
      simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z)
  have hof : ‖Complex.ofRealCLM.compLpL p (volume : Measure (EuclideanSpace ℝ (Fin n)))‖ ≤ 1 :=
    (norm_compLpL_le Complex.ofRealCLM).trans (opNorm_le_bound _ zero_le_one fun (r : ℝ) ↦ by simp)
  refine (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_right hre (norm_nonneg _)).trans ?_)
  rw [one_mul]; refine (opNorm_comp_le _ _).trans ?_; rw [norm_restrictScalars]
  exact (mul_le_mul_of_nonneg_left hof (norm_nonneg _)).trans_eq (mul_one _)
/-- Any `Lᵖ` bound on the `L²` Hessian Fourier multiplier transfers directly to
`PaperLib.EllipticPDE.rieszDoubleRealCLM`. -/
theorem norm_rieszDoubleRealCLM_le_of_bound (hn : 3 ≤ n) (i j : Fin n) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {C : ℝ≥0}
    (hC : ∀ u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      eLpNorm (Lp.fourierMultiplierCLM ℂ
        (hessianSymbolLp (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ))) u) p volume ≤
        C * eLpNorm u p volume) :
    ‖rieszDoubleRealCLM hn i j p hp hp_top‖ ≤ C :=
  (norm_rieszDoubleRealCLM_le hn i j p hp hp_top).trans
    (norm_rieszHessianLpL_le hn _ _ hp hp_top hC)
/-- At exponent `p = 2`, `PaperLib.EllipticPDE.rieszDoubleRealCLM` is a contraction. -/
theorem norm_rieszDoubleRealCLM_two_le (hn : 3 ≤ n) (i j : Fin n) :
    ‖rieszDoubleRealCLM hn i j 2 (by norm_num) (by norm_num)‖ ≤ 1 := by
  refine (norm_rieszDoubleRealCLM_le hn i j 2 (by norm_num) (by norm_num)).trans ?_
  rw [rieszHessianLpL_two]
  refine opNorm_le_bound _ zero_le_one
    fun (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ↦
      (Lp.norm_fourierMultiplierCLM_apply_le _ u).trans ?_
  have hsym := norm_hessianSymbolLp_le
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  simp only [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one] at hsym
  simpa using mul_le_mul_of_nonneg_right hsym (norm_nonneg u)

/-- Distributional Poisson pairing for `PaperLib.EllipticPDE.rieszDoubleRealCLM` against real test
functions `φ ∈ 𝓓(Ω, ℝ)`:
`∫ Δφ(x) (rieszDoubleRealCLM g)(x) dx = -∫ ∂_{e_i} ∂_{e_j} φ(x) g(x) dx`. -/
theorem integral_laplacian_mul_rieszDoubleRealCLM {n : ℕ} (hn : 3 ≤ n) (i j : Fin n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (g : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * rieszDoubleRealCLM hn i j p hp hp_top g x =
      -∫ x, ∂_{(EuclideanSpace.single i (1 : ℝ))}
          (∂_{(EuclideanSpace.single j (1 : ℝ))} φ) x * g x := by
  set Gc := Complex.ofRealCLM.compLpL p volume g
  rw [show (∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x *
      rieszDoubleRealCLM hn i j p hp hp_top g x) = -∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x *
        (rieszHessianLpL hn (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ)) p hp hp_top Gc x).re by
      rw [← integral_neg]
      refine integral_congr_ae ((coeFn_rieszDoubleRealCLM hn i j p hp hp_top g).mono fun x hx ↦ ?_)
      dsimp only; rw [hx]; ring,
    integral_laplacian_mul_re_rieszHessianLpL hn (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) hp hp_top Gc φ]
  congr 1; refine integral_congr_ae ((Complex.ofRealCLM.coeFn_compLpL g).mono fun x hx ↦ ?_)
  dsimp only; rw [hx]; simp

/-- Weak harmonicity of the remainder `u - ∑ i j, rieszDoubleRealCLM (F i j)` on an open set `Ω`
for any locally integrable solution `u` of `Δ u + ∑ i j, ∂_i ∂_j G_{ij} = 0` in `𝓓'(Ω)` with
`G_{ij} ∈ Lᵖ(Ω)`. -/
theorem weaklyHarmonicOn_sub_rieszDoubleRealCLM_sum {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {G : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_lp : ∀ i j : Fin n,
      MemLp ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (G i j)) p volume)
    (hu_loc : LocallyIntegrableOn u Ω volume)
    (hpois : ∀ φ : 𝓓(Ω, ℝ),
      (∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * u x) + ∑ i : Fin n, ∑ j : Fin n,
          ∫ x, ∂_{(EuclideanSpace.single i (1 : ℝ))}
            (∂_{(EuclideanSpace.single j (1 : ℝ))} φ) x * G i j x = 0) :
    let F := fun i j ↦ (hf_lp i j).toLp ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (G i j))
    let u₁ : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      ∑ i : Fin n, ∑ j : Fin n, rieszDoubleRealCLM hn i j p hp hp_top (F i j)
    WeaklyHarmonicOn volume Ω (fun x ↦ u x - u₁ x) := by
  intro F u₁; let T := fun i j ↦ rieszDoubleRealCLM hn i j p hp hp_top
  refine weaklyHarmonicOn_iff.mpr
    ⟨hu_loc.sub (((Lp.memLp u₁).locallyIntegrable hp.le).locallyIntegrableOn _), fun φ ↦ ?_⟩
  have hpair_ij (i j : Fin n) :
      (∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * T i j (F i j) x) =
        -∫ x, ∂_{(EuclideanSpace.single i (1 : ℝ))}
          (∂_{(EuclideanSpace.single j (1 : ℝ))} φ) x * G i j x := by
    rw [integral_laplacian_mul_rieszDoubleRealCLM hn i j hp hp_top (F i j) φ]
    refine congrArg Neg.neg (integral_congr_ae ((hf_lp i j).coeFn_toLp.mono fun x hx ↦ ?_))
    dsimp only; rw [hx]; by_cases hmem : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · simp [indicator_of_mem hmem]
    · simp [indicator_of_notMem hmem, image_eq_zero_of_notMem_tsupport fun hm ↦
        hmem ((∂_{(EuclideanSpace.single i (1 : ℝ))}
          (∂_{(EuclideanSpace.single j (1 : ℝ))} φ)).tsupport_subset hm)]
  let Δφ_tf : 𝓓(Ω, ℝ) := LineDeriv.laplacianCLM ℝ (EuclideanSpace ℝ (Fin n)) 𝓓(Ω, ℝ) φ
  have hΔ_int (g : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
      Integrable (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * g x) volume := by
    simpa only [Δφ_tf, smul_eq_mul, TestFunction.laplacianCLM_apply] using
      Δφ_tf.integrable_smul (((Lp.memLp g).locallyIntegrable hp.le).locallyIntegrableOn _)
  have hu₁_ae : (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * u₁ x) =ᵐ[volume]
      fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
        Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * T i j (F i j) x := by
    filter_upwards [(Lp.coeFn_finsetSum (Finset.univ : Finset (Fin n))
      fun i ↦ ∑ j : Fin n, T i j (F i j)).trans
      (eventuallyEq_sum fun i _ ↦ Lp.coeFn_finsetSum _ _)] with x hx
    rw [show u₁ x = ∑ i : Fin n, ∑ j : Fin n, T i j (F i j) x by
      rw [hx]; simp [Finset.sum_apply], Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [show (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • (u x - u₁ x)) = fun x ↦
      Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * u x -
        Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * u₁ x from
      funext fun x ↦ by rw [smul_eq_mul, mul_sub],
    integral_sub (by simpa only [Δφ_tf, smul_eq_mul, TestFunction.laplacianCLM_apply] using
      Δφ_tf.integrable_smul hu_loc) (hΔ_int u₁),
    integral_congr_ae hu₁_ae,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hΔ_int (T i j (F i j))]
  simp_rw [integral_finsetSum _ fun j _ ↦ hΔ_int (T _ j (F _ j)), hpair_ij, Finset.sum_neg_distrib]
  simpa only [sub_neg_eq_add] using hpois φ
end RealRieszOperator
/-! ### Off-support Newtonian Hessian integrals and commutators -/
section KernelAndCommutatorDefs

/-- The off-support Newtonian Hessian integral `-\int D^2 G_n(x - y)(v, w) h(y)\,dy`. -/
@[expose] def newtonianHessianKernelIntegral (n : ℕ) (v w : EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -∫ y, iteratedFDeriv ℝ 2 (newtonianKernel n) (x - y) ![v, w] * h y

/-- Defining formula for `PaperLib.EllipticPDE.newtonianHessianKernelIntegral`. -/
theorem newtonianHessianKernelIntegral_def (n : ℕ) (v w : EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    newtonianHessianKernelIntegral n v w h x =
      -∫ y, iteratedFDeriv ℝ 2 (newtonianKernel n) (x - y) ![v, w] * h y := rfl
/-- Pointwise evaluation of `PaperLib.EllipticPDE.newtonianHessianKernelIntegral`. -/
@[grind =] theorem newtonianHessianKernelIntegral_apply (n : ℕ) (v w : EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    newtonianHessianKernelIntegral n v w h x =
      -∫ y, iteratedFDeriv ℝ 2 (newtonianKernel n) (x - y) ![v, w] * h y := rfl
/-- `PaperLib.EllipticPDE.newtonianHessianKernelIntegral` vanishes on the zero function. -/
theorem newtonianHessianKernelIntegral_zero (n : ℕ) (v w : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : newtonianHessianKernelIntegral n v w 0 x = 0 := by
  simp [newtonianHessianKernelIntegral_apply]
/-- The Newtonian Hessian cutoff commutator integral
`-\int (\eta(x) - \eta(y)) D^2 G_n(x - y)(v, w) f(y)\,dy`. -/
@[expose] def newtonianHessianCommutator (n : ℕ) (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -∫ y, (η x - η y) * iteratedFDeriv ℝ 2 (newtonianKernel n) (x - y) ![v, w] * f y
/-- Defining formula for `PaperLib.EllipticPDE.newtonianHessianCommutator`. -/
theorem newtonianHessianCommutator_def (n : ℕ) (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : newtonianHessianCommutator n η v w f x =
      -∫ y, (η x - η y) * iteratedFDeriv ℝ 2 (newtonianKernel n) (x - y) ![v, w] * f y := rfl
/-- Pointwise evaluation of `PaperLib.EllipticPDE.newtonianHessianCommutator`. -/
@[grind =] theorem newtonianHessianCommutator_apply (n : ℕ)
    (η : EuclideanSpace ℝ (Fin n) → ℝ) (v w : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    newtonianHessianCommutator n η v w f x =
      -∫ y, (η x - η y) * iteratedFDeriv ℝ 2 (newtonianKernel n) (x - y) ![v, w] * f y := rfl
/-- `PaperLib.EllipticPDE.newtonianHessianCommutator` vanishes for constant cutoff functions. -/
theorem newtonianHessianCommutator_const (n : ℕ) (c : ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : newtonianHessianCommutator n (fun _ ↦ c) v w f x = 0 := by
  simp [newtonianHessianCommutator_apply]
/-- `PaperLib.EllipticPDE.newtonianHessianCommutator` vanishes on the zero function. -/
theorem newtonianHessianCommutator_zero (n : ℕ) (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    newtonianHessianCommutator n η v w 0 x = 0 := by
  simp [newtonianHessianCommutator_apply]
/-- Whenever `η x = 1`, `newtonianHessianCommutator n η v w f x` reduces to the kernel integral
`newtonianHessianKernelIntegral n v w (fun y ↦ (1 - η y) * f y) x`. -/
theorem newtonianHessianCommutator_eq_newtonianHessianKernelIntegral {n : ℕ}
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (v w : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : η x = 1) :
    newtonianHessianCommutator n η v w f x =
      newtonianHessianKernelIntegral n v w (fun y ↦ (1 - η y) * f y) x := by
  rw [newtonianHessianCommutator_def, newtonianHessianKernelIntegral_def, hx]
  refine congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun y ↦ ?_)); ring
end KernelAndCommutatorDefs
/-! ### Geometric separation and $L^p$ bounds on concentric annuli -/
section AnnulusEstimates
variable {n : ℕ}

/-- Geometric distance separation between an interior ball `ball 0 r₀` and the complement of a
larger ball `ball 0 r₁`: `r₁ - r₀ ≤ ‖x - y‖`. -/
theorem sub_le_norm_sub_of_mem_ball_of_notMem_ball {r₀ r₁ : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hy : y ∉ ball (0 : EuclideanSpace ℝ (Fin n)) r₁) : r₁ - r₀ ≤ ‖x - y‖ := by
  rw [mem_ball_zero_iff] at hx hy; push Not at hy; rw [norm_sub_rev]
  linarith [norm_sub_norm_le y x]

/-- Geometric distance separation between `ball 0 r₀` and the annulus `closedBall 0 R \ ball 0 r₁`:
`r₁ - r₀ ≤ ‖x - y‖`. -/
theorem sub_le_norm_sub_of_mem_ball_of_mem_diff {r₀ r₁ R : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
      ball (0 : EuclideanSpace ℝ (Fin n)) r₁) : r₁ - r₀ ≤ ‖x - y‖ :=
  sub_le_norm_sub_of_mem_ball_of_notMem_ball hx hy.2

/-- Pointwise kernel bound for `D² Gₙ(x - y)(v, w)` when `x ∈ ball 0 r₀`, `y ∉ ball 0 r₁`, and
`r₀ < r₁`. -/
theorem abs_iteratedFDeriv_two_newtonianKernel_sub_le (v w : EuclideanSpace ℝ (Fin n))
    {r₀ r₁ : ℝ} (hr₀₁ : r₀ < r₁) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hy : y ∉ ball (0 : EuclideanSpace ℝ (Fin n)) r₁) :
    |iteratedFDeriv ℝ 2 (newtonianKernel n) (x - y) ![v, w]| ≤
      ((n : ℝ) + 1) * ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        (r₁ - r₀) ^ (-(n : ℝ)) * (‖v‖ * ‖w‖) := by
  have hdist := sub_le_norm_sub_of_mem_ball_of_notMem_ball hx hy
  have hpos : 0 < r₁ - r₀ := sub_pos.mpr hr₀₁
  have hM : |iteratedFDeriv ℝ 2 (newtonianKernel n) (x - y) ![v, w]| ≤
      ‖iteratedFDeriv ℝ 2 (newtonianKernel n) (x - y)‖ * (‖v‖ * ‖w‖) := by
    simpa [Fin.prod_univ_two, Real.norm_eq_abs] using
      (iteratedFDeriv ℝ 2 (newtonianKernel n) (x - y)).le_opNorm ![v, w]
  have hV := volume_real_unitBall_pos n
  exact hM.trans (mul_le_mul_of_nonneg_right ((norm_iteratedFDeriv_two_newtonianKernel_le
    (x - y)).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hpos hdist
      (neg_nonpos.mpr (Nat.cast_nonneg n))) (by positivity))) (by positivity))

private lemma continuousOn_newtonianHessianKernel_of_ball {r₀ r₁ : ℝ} (hr₀₁ : r₀ < r₁)
    (v w : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀) :
    ContinuousOn (fun y ↦ iteratedFDeriv ℝ 2 (newtonianKernel n) (x - y) ![v, w])
      (ball (0 : EuclideanSpace ℝ (Fin n)) r₁)ᶜ := fun y hy ↦ by
  have hxy : x - y ≠ 0 :=
    norm_pos_iff.mp ((sub_pos.mpr hr₀₁).trans_le (sub_le_norm_sub_of_mem_ball_of_notMem_ball hx hy))
  exact (((contDiffAt_newtonianKernel n hxy).continuousAt_iteratedFDeriv le_rfl).comp
    (continuous_const.sub continuous_id).continuousAt).eval_const _ |>.continuousWithinAt

private lemma integrable_and_norm_newtonianHessianKernelIntegral_le
    (v w : EuclideanSpace ℝ (Fin n)) {p : ℝ≥0∞} (hp : 1 ≤ p) {r₀ r₁ R : ℝ} (hr₀₁ : r₀ < r₁)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : MemLp h p volume)
    (hh_supp : ∀ᵐ y, y ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
      ball (0 : EuclideanSpace ℝ (Fin n)) r₁ → h y = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀) :
    Integrable (fun y ↦ iteratedFDeriv ℝ 2 (newtonianKernel n) (x - y) ![v, w] * h y) volume ∧
    ‖newtonianHessianKernelIntegral n v w h x‖ ≤
      ((n : ℝ) + 1) * ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        (r₁ - r₀) ^ (-(n : ℝ)) * (‖v‖ * ‖w‖) *
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
          ball (0 : EuclideanSpace ℝ (Fin n)) r₁) ^ (1 - 1 / p.toReal) *
        (eLpNorm h p volume).toReal := by
  set W : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 R \ ball 0 r₁
  have hW_meas : MeasurableSet W := measurableSet_closedBall.diff measurableSet_ball
  have hμW : volume W ≠ ⊤ := (measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top |>.ne
  have hV := volume_real_unitBall_pos n
  have hpair := integrable_smul_and_norm_integral_smul_le
    (B := ((n : ℝ) + 1) * ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
      (r₁ - r₀) ^ (-(n : ℝ)) * (‖v‖ * ‖w‖)) hμW (by positivity)
    (((continuousOn_newtonianHessianKernel_of_ball (r₁ := r₁) hr₀₁ v w x hx).mono
      fun y (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
        ball (0 : EuclideanSpace ℝ (Fin n)) r₁) ↦ hy.2).aestronglyMeasurable hW_meas)
    (ae_restrict_of_forall_mem hW_meas fun y hy ↦ by
      simpa only [Real.norm_eq_abs] using
        abs_iteratedFDeriv_two_newtonianKernel_sub_le v w hr₀₁ hx hy.2) hp hh hh_supp
  simp only [smul_eq_mul] at hpair; refine ⟨hpair.1, ?_⟩
  rw [newtonianHessianKernelIntegral_apply, norm_neg]
  refine hpair.2.trans_eq ?_
  simp only [measureReal_def, ENNReal.toReal_mul, ← ENNReal.toReal_rpow]; ring

/-- Integrability of `y ↦ D² Gₙ(x - y)(v, w) * h(y)` for `x ∈ ball 0 r₀` when `h ∈ Lᵖ`
(`1 ≤ p ≤ ∞`) vanishes a.e. outside `closedBall 0 R \ ball 0 r₁`. -/
theorem integrable_iteratedFDeriv_two_newtonianKernel_mul (v w : EuclideanSpace ℝ (Fin n))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {r₀ r₁ R : ℝ} (hr₀₁ : r₀ < r₁)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : MemLp h p volume)
    (hh_supp : ∀ᵐ y, y ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
      ball (0 : EuclideanSpace ℝ (Fin n)) r₁ → h y = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀) :
    Integrable (fun y ↦ iteratedFDeriv ℝ 2 (newtonianKernel n) (x - y) ![v, w] * h y) volume :=
  (integrable_and_norm_newtonianHessianKernelIntegral_le v w hp hr₀₁ hh hh_supp hx).1

/-- Pointwise bound on `ball 0 r₀` for `PaperLib.EllipticPDE.newtonianHessianKernelIntegral`
across all exponents `1 ≤ p ≤ ∞`. -/
theorem norm_newtonianHessianKernelIntegral_le (v w : EuclideanSpace ℝ (Fin n))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {r₀ r₁ R : ℝ} (_hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) (_hr₁R : r₁ ≤ R)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : MemLp h p volume)
    (hh_supp : ∀ᵐ y, y ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
      ball (0 : EuclideanSpace ℝ (Fin n)) r₁ → h y = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀) :
    ‖newtonianHessianKernelIntegral n v w h x‖ ≤
      ((n : ℝ) + 1) * ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        (r₁ - r₀) ^ (-(n : ℝ)) * (‖v‖ * ‖w‖) *
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
          ball (0 : EuclideanSpace ℝ (Fin n)) r₁) ^ (1 - 1 / p.toReal) *
        (eLpNorm h p volume).toReal :=
  (integrable_and_norm_newtonianHessianKernelIntegral_le v w hp hr₀₁ hh hh_supp hx).2

/-- Continuity on `ball 0 r₀` of `PaperLib.EllipticPDE.newtonianHessianKernelIntegral` when
`h ∈ Lᵖ` (`1 ≤ p ≤ ∞`) vanishes a.e. outside `closedBall 0 R \ ball 0 r₁`. -/
theorem continuousOn_newtonianHessianKernelIntegral (v w : EuclideanSpace ℝ (Fin n))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {r₀ r₁ R : ℝ} (hr₀₁ : r₀ < r₁)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : MemLp h p volume)
    (hh_supp : ∀ᵐ y, y ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
      ball (0 : EuclideanSpace ℝ (Fin n)) r₁ → h y = 0) :
    ContinuousOn (newtonianHessianKernelIntegral n v w h)
      (ball (0 : EuclideanSpace ℝ (Fin n)) r₀) := by
  change ContinuousOn (fun x ↦ -∫ y, iteratedFDeriv ℝ 2 (newtonianKernel n) (x - y) ![v, w] * h y)
    (ball (0 : EuclideanSpace ℝ (Fin n)) r₀)
  refine ContinuousOn.neg ?_
  set W : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 R \ ball 0 r₁
  have hμW : volume W ≠ ⊤ := (measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top |>.ne
  have hV := volume_real_unitBall_pos n; have hpos : 0 < r₁ - r₀ := sub_pos.mpr hr₀₁
  set B : ℝ := ((n : ℝ) + 1) * ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
    (r₁ - r₀) ^ (-(n : ℝ)) * (‖v‖ * ‖w‖)
  have hB : 0 ≤ B := by positivity
  refine continuousOn_of_dominated
    (fun x hx ↦ (integrable_iteratedFDeriv_two_newtonianKernel_mul v w hp hr₀₁ hh hh_supp
      hx).aestronglyMeasurable)
    (fun x hx ↦ hh_supp.mono fun y hy ↦ by
      by_cases hyW : y ∈ W
      · rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (abs_iteratedFDeriv_two_newtonianKernel_sub_le v w hr₀₁ hx hyW.2) (norm_nonneg _)
      · simp [hy hyW])
    (by simpa only [smul_eq_mul] using (integrable_smul_and_norm_integral_smul_le hμW hB
      (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ ↦ B) (volume.restrict W))
      (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hB]) hp hh.norm
      (hh_supp.mono fun y hy hyW ↦ by simp [hy hyW])).1)
    (hh_supp.mono fun y hy ↦ by
      by_cases hyW : y ∈ W
      · refine ContinuousOn.mul (fun x hx ↦ ?_) continuousOn_const
        exact (ContinuousAt.comp (f := fun z ↦ z - y)
          ((contDiffAt_newtonianKernel n (norm_pos_iff.mp
            (hpos.trans_le (sub_le_norm_sub_of_mem_ball_of_notMem_ball hx hyW.2)))
            ).continuousAt_iteratedFDeriv le_rfl)
          (continuousAt_id.sub continuousAt_const)).eval_const _ |>.continuousWithinAt
      · simp [hy hyW, continuousOn_const])

/-- $L^p(B_{r_0}(0))$ bound for `PaperLib.EllipticPDE.newtonianHessianKernelIntegral` across all
exponents `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_newtonianHessianKernelIntegral_le (v w : EuclideanSpace ℝ (Fin n))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {r₀ r₁ R : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) (hr₁R : r₁ ≤ R)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : MemLp h p volume)
    (hh_supp : ∀ᵐ y, y ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
      ball (0 : EuclideanSpace ℝ (Fin n)) r₁ → h y = 0) :
    eLpNorm (newtonianHessianKernelIntegral n v w h) p
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r₀)) ≤
      ENNReal.ofReal (((n : ℝ) + 1) *
        ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        (r₁ - r₀) ^ (-(n : ℝ)) * (‖v‖ * ‖w‖) *
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
          ball (0 : EuclideanSpace ℝ (Fin n)) r₁) ^ (1 - 1 / p.toReal) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r₀) ^ (1 / p.toReal)) *
      eLpNorm h p volume := by
  have hV := volume_real_unitBall_pos n; have : 0 < r₁ - r₀ := sub_pos.mpr hr₀₁
  set C₀ : ℝ := ((n : ℝ) + 1) *
    ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
    (r₁ - r₀) ^ (-(n : ℝ)) * (‖v‖ * ‖w‖) *
    volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
      ball (0 : EuclideanSpace ℝ (Fin n)) r₁) ^ (1 - 1 / p.toReal)
  have hC₀ : 0 ≤ C₀ := by positivity
  have hbound := eLpNorm_le_of_ae_bound (p := p)
    (μ := volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r₀))
    ((continuousOn_newtonianHessianKernelIntegral v w hp hr₀₁ hh hh_supp).aestronglyMeasurable
      measurableSet_ball)
    (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦
      norm_newtonianHessianKernelIntegral_le v w hp hr₀ hr₀₁ hr₁R hh hh_supp hx)
  rw [Measure.restrict_apply_univ] at hbound
  refine hbound.trans_eq ?_
  rw [show volume (ball (0 : EuclideanSpace ℝ (Fin n)) r₀) ^ p.toReal⁻¹ =
        ENNReal.ofReal (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r₀) ^ (1 / p.toReal)) by
      rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← measureReal_def, ← one_div,
        ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg
          (div_nonneg zero_le_one ENNReal.toReal_nonneg)],
    ENNReal.ofReal_mul hC₀, ENNReal.ofReal_toReal hh.eLpNorm_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg measureReal_nonneg _), mul_comm _ C₀]

end AnnulusEstimates
/-! ### Identification of `rieszHessianLpL` off support (`1 < p < ∞` and `p = ∞`) -/
section KernelIdentification
variable {n : ℕ}

/-- At exponent `p = 2`, the real part of `PaperLib.PDE.rieszHessianLpL` applied to a real `L²`
function `h` vanishing a.e. outside `closedBall 0 R \ ball 0 r₁` agrees a.e. on `ball 0 r₀`
(`0 < r₀ < r₁ ≤ R`) with `PaperLib.EllipticPDE.newtonianHessianKernelIntegral n v w h`. -/
theorem ae_rieszHessianLpL_two_eq_newtonianHessianKernelIntegral (hn : 3 ≤ n)
    (v w : EuclideanSpace ℝ (Fin n)) {r₀ r₁ R : ℝ} (_hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁)
    (_hr₁R : r₁ ≤ R) {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : MemLp h 2 volume)
    (hh_supp : ∀ᵐ y, y ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
      ball (0 : EuclideanSpace ℝ (Fin n)) r₁ → h y = 0) :
    ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r₀)),
      (rieszHessianLpL hn v w 2 (by norm_num) (by norm_num)
        ((Complex.ofRealCLM.comp_memLp' hh).toLp (Complex.ofRealCLM ∘ h)) x).re =
        newtonianHessianKernelIntegral n v w h x := by
  set Hc := (Complex.ofRealCLM.comp_memLp' hh).toLp (Complex.ofRealCLM ∘ h)
  have hHc_coe := (Complex.ofRealCLM.comp_memLp' hh).coeFn_toLp
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [ae_fourierMultiplierCLM_hessianSymbolLp_eq_neg_integral (F := ℂ) hn v w Hc
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).diff isOpen_ball)
    (by filter_upwards [hHc_coe, hh_supp] with y hy hy0 hyW; rw [hy]; simp [hy0 hyW])]
    with x hx hx_ball
  rw [rieszHessianLpL_two, hx fun hm ↦ hm.2 (ball_subset_ball hr₀₁.le hx_ball),
    newtonianHessianKernelIntegral_apply,
    show (∫ y, iteratedFDeriv ℝ 2 (newtonianKernel n) (x - y) ![v, w] • Hc y) =
        Complex.ofRealCLM (∫ y, iteratedFDeriv ℝ 2 (newtonianKernel n) (x - y) ![v, w] * h y) by
      rw [← Complex.ofRealCLM.integral_comp_comm
        (integrable_iteratedFDeriv_two_newtonianKernel_mul v w one_le_two hr₀₁ hh hh_supp hx_ball)]
      exact integral_congr_ae
        (hHc_coe.mono fun y hy ↦ by dsimp only; rw [hy]; simp [Complex.real_smul]),
    Complex.neg_re, Complex.ofRealCLM_apply, Complex.ofReal_re]

/-- For every `1 < p < ∞`, the real part of `PaperLib.PDE.rieszHessianLpL` applied to a real `Lᵖ`
function `h` vanishing a.e. outside `closedBall 0 R \ ball 0 r₁` agrees a.e. on `ball 0 r₀`
(`0 < r₀ < r₁ ≤ R`) with `PaperLib.EllipticPDE.newtonianHessianKernelIntegral n v w h`. -/
theorem ae_rieszHessianLpL_eq_newtonianHessianKernelIntegral (hn : 3 ≤ n)
    (v w : EuclideanSpace ℝ (Fin n)) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {r₀ r₁ R : ℝ} (_hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) (_hr₁R : r₁ ≤ R)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : MemLp h p volume)
    (hh_supp : ∀ᵐ y, y ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
      ball (0 : EuclideanSpace ℝ (Fin n)) r₁ → h y = 0) :
    ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r₀)),
      (rieszHessianLpL hn v w p hp hp_top
        ((Complex.ofRealCLM.comp_memLp' hh).toLp (Complex.ofRealCLM ∘ h)) x).re =
        newtonianHessianKernelIntegral n v w h x := by
  set δ : ℝ := (r₁ - r₀) / 2; have hδ : 0 < δ := half_pos (sub_pos.mpr hr₀₁)
  set W' : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 (R + δ) \ ball 0 (r₁ - δ)
  have hW'_nhds : W' ∈ 𝓝ˢ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 r₁) :=
    mem_nhdsSet_iff_exists.mpr ⟨ball 0 (R + δ) \ closedBall 0 (r₁ - δ),
      isOpen_ball.sdiff isClosed_closedBall,
      fun z hz ↦ by
        rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff] at hz ⊢
        exact ⟨by linarith, by linarith⟩,
      fun z hz ↦ ⟨ball_subset_closedBall hz.1, fun hm ↦ hz.2 (ball_subset_closedBall hm)⟩⟩
  have hW'_meas : MeasurableSet W' := measurableSet_closedBall.diff measurableSet_ball
  have hμW' : volume W' ≠ ⊤ := (measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top |>.ne
  choose φ hφc hφ hφs hφh using fun k : ℕ ↦
    hh.exist_contDiff_tsupport_subset_eLpNorm_sub_le hp_top hp.le
      (isClosed_closedBall.sdiff isOpen_ball) hW'_nhds hh_supp (Nat.one_div_pos_of_nat (n := k))
  have hφLp (k : ℕ) : MemLp (φ k) p volume :=
    (hφ k).continuous.memLp_of_hasCompactSupport (hφc k)
  have hφ_lim : Tendsto (fun k : ℕ ↦ eLpNorm (φ k - h) p volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun _ ↦ bot_le) fun k ↦ (eLpNorm_sub_comm _ _ _ _).trans_le (hφh k)
  set Tc := rieszHessianLpL hn v w p hp hp_top
  set Φc : ℕ → Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))) := fun k ↦
    (Complex.ofRealCLM.comp_memLp' (hφLp k)).toLp (Complex.ofRealCLM ∘ φ k)
  have hΦc_tendsto : Tendsto (fun k ↦ Tc (Φc k)) atTop
      (𝓝 (Tc ((Complex.ofRealCLM.comp_memLp' hh).toLp (Complex.ofRealCLM ∘ h)))) := by
    simpa only [Φc, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ofRealCLM_compLpL_toLp] using
      (((Tc.restrictScalars ℝ).comp (Complex.ofRealCLM.compLpL p
        volume)).continuous.tendsto (hh.toLp h)).comp
        ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' φ hφLp h hh).2 hφ_lim)
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hΦc_tendsto).exists_seq_tendsto_ae
  have hsmooth : ∀ᵐ x, ∀ k : ℕ,
      Tc (Φc k) x =
        -iteratedFDeriv ℝ 2 (newtonianKernel n ⋆ (Complex.ofRealCLM ∘ φ k)) x ![v, w] := by
    rw [ae_all_iff]; intro k; have hφC_sm := Complex.ofRealCLM.contDiff.comp (hφ k)
    have hφC_supp := (hφc k).comp_left Complex.ofReal_zero
    let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := hφC_supp.toSchwartzMap hφC_sm
    rw [show Φc k = ψ.toLp p volume from Lp.ext ((Complex.ofRealCLM.comp_memLp'
      (hφLp k)).coeFn_toLp.trans (ψ.coeFn_toLp p volume).symm)]
    refine (rieszHessianLpL_toLp hn v w hp hp_top ψ).trans ?_
    rw [show ψ.toLp 2 volume = (hφC_sm.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2)
      hφC_supp).toLp (Complex.ofRealCLM ∘ φ k) from Lp.ext ((ψ.coeFn_toLp 2 volume).trans
        ((hφC_sm.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2)
          hφC_supp).coeFn_toLp.symm))]
    exact coeFn_fourierMultiplierCLM_hessianSymbolLp_toLp hn hφC_sm hφC_supp v w
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [hae, hsmooth] with x hx_lim hx_sm hx_ball
  have hr₀_mid : r₀ < r₁ - δ := by dsimp only [δ]; linarith
  have hV := volume_real_unitBall_pos n
  set B' : ℝ := ((n : ℝ) + 1) * ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
    (r₁ - δ - r₀) ^ (-(n : ℝ)) * (‖v‖ * ‖w‖)
  have hB' : 0 ≤ B' := by positivity
  have hk_cont : ContinuousOn
      (fun y ↦ iteratedFDeriv ℝ 2 (newtonianKernel n) (x - y) ![v, w]) W' :=
    (continuousOn_newtonianHessianKernel_of_ball (r₁ := r₁ - δ) hr₀_mid v w x hx_ball).mono
      fun y (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + δ) \
        ball (0 : EuclideanSpace ℝ (Fin n)) (r₁ - δ)) ↦ hy.2
  have hkB' : ∀ᵐ y ∂(volume.restrict W'),
      ‖iteratedFDeriv ℝ 2 (newtonianKernel n) (x - y) ![v, w]‖ ≤ B' :=
    ae_restrict_of_forall_mem hW'_meas fun y hy ↦ by
      simpa only [Real.norm_eq_abs] using
        abs_iteratedFDeriv_two_newtonianKernel_sub_le v w hr₀_mid hx_ball hy.2
  have hφ_suppW' (k : ℕ) : ∀ᵐ y, y ∉ W' → φ k y = 0 :=
    ae_of_all _ fun y hy ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hφs k hm)
  have hconv := tendsto_integral_smul_of_tendsto_eLpNorm_sub (μ := volume) hμW' hB'
    (hk_cont.aestronglyMeasurable hW'_meas) hkB' hp.le (Eventually.of_forall hφLp) hh
    (Eventually.of_forall hφ_suppW') (hh_supp.mono fun y hy hyW' ↦ hy fun ⟨h1, h2⟩ ↦ hyW'
      ⟨closedBall_subset_closedBall (by linarith) h1,
        fun hm ↦ h2 (ball_subset_ball (by linarith) hm)⟩) hφ_lim
  simp only [smul_eq_mul] at hconv; rw [newtonianHessianKernelIntegral_apply]
  refine tendsto_nhds_unique (Complex.continuous_re.continuousAt.tendsto.comp hx_lim)
    ((hconv.comp hns.tendsto_atTop).neg.congr fun i ↦ ?_)
  set k := ns i
  have hint_k : Integrable
      (fun y ↦ iteratedFDeriv ℝ 2 (newtonianKernel n) (x - y) ![v, w] * φ k y) volume := by
    simpa only [smul_eq_mul] using (integrable_smul_and_norm_integral_smul_le (B := B') hμW' hB'
      (hk_cont.aestronglyMeasurable hW'_meas) hkB' hp.le (hφLp k) (hφ_suppW' k)).1
  dsimp only [Function.comp_def]
  change -∫ y, iteratedFDeriv ℝ 2 (newtonianKernel n) (x - y) ![v, w] * φ k y = (Tc (Φc k) x).re
  rw [hx_sm k, iteratedFDeriv_two_newtonianKernel_convolution_apply_of_notMem_tsupport
    ((Complex.ofRealCLM.contDiff.comp (hφ k)).of_le (by simp))
    ((hφc k).comp_left Complex.ofReal_zero) (fun hm ↦
      (hφs k ((tsupport_comp_subset Complex.ofReal_zero (φ k)) hm)).2
        (ball_subset_ball hr₀_mid.le hx_ball)) v w,
    show (∫ y, iteratedFDeriv ℝ 2 (newtonianKernel n) (x - y) ![v, w] •
        (Complex.ofRealCLM ∘ φ k) y) = Complex.ofRealCLM
        (∫ y, iteratedFDeriv ℝ 2 (newtonianKernel n) (x - y) ![v, w] * φ k y) by
      rw [← Complex.ofRealCLM.integral_comp_comm hint_k]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [Complex.real_smul]),
    Complex.neg_re, Complex.ofRealCLM_apply, Complex.ofReal_re]
/-- A bounded measurable function `g ∈ L^∞(ℝⁿ)` vanishing a.e. outside a closed ball
`closedBall 0 R` belongs to `L²(ℝⁿ)`. -/
theorem memLp_two_of_memLp_top_of_ae_notMem_closedBall {R : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g ⊤ volume)
    (hg_supp : ∀ᵐ y, y ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) R → g y = 0) :
    MemLp g 2 volume := by
  have hfin : IsFiniteMeasure (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  refine ((memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).mpr
    ((hg.restrict (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)).mono_exponent le_top)).ae_eq
      (hg_supp.mono fun y hy ↦ ?_)
  by_cases hyR : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R <;> simp [hyR, hy]
/-- At exponent `p = ∞` (via `L²` on `closedBall 0 R`), the real part of
`PaperLib.PDE.rieszHessianLpL` at `p = 2` applied to `h ∈ L^∞` vanishing a.e. outside
`closedBall 0 R \ ball 0 r₁` agrees a.e. on `ball 0 r₀` (`0 < r₀ < r₁ ≤ R`) with
`PaperLib.EllipticPDE.newtonianHessianKernelIntegral n v w h`. -/
theorem ae_rieszHessianLpL_two_eq_newtonianHessianKernelIntegral_of_memLp_top (hn : 3 ≤ n)
    (v w : EuclideanSpace ℝ (Fin n)) {r₀ r₁ R : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁)
    (hr₁R : r₁ ≤ R) {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : MemLp h ⊤ volume)
    (hh_supp : ∀ᵐ y, y ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
      ball (0 : EuclideanSpace ℝ (Fin n)) r₁ → h y = 0) :
    let hh2 : MemLp h 2 volume := memLp_two_of_memLp_top_of_ae_notMem_closedBall hh
        (hh_supp.mono fun _ hy hyR ↦ hy fun hmem ↦ hyR hmem.1)
    ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r₀)),
      (rieszHessianLpL hn v w 2 (by norm_num) (by norm_num)
        ((Complex.ofRealCLM.comp_memLp' hh2).toLp (Complex.ofRealCLM ∘ h)) x).re =
        newtonianHessianKernelIntegral n v w h x :=
  ae_rieszHessianLpL_two_eq_newtonianHessianKernelIntegral hn v w hr₀ hr₀₁ hr₁R
    (memLp_two_of_memLp_top_of_ae_notMem_closedBall hh
      (hh_supp.mono fun _ hy hyR ↦ hy fun hmem ↦ hyR hmem.1))
    hh_supp
end KernelIdentification
/-! ### Riesz–Hessian cutoff commutator estimates (`1 ≤ p ≤ ∞`) -/
section CommutatorEstimates
variable {n : ℕ}
private lemma one_sub_mul_eq_one_sub_mul_indicator {r₁ R : ℝ}
    {η f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hη₁ : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁, η y = 1)
    (hsupp : Function.support f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∨
      Function.support (fun y ↦ 1 - η y) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    (y : EuclideanSpace ℝ (Fin n)) :
    (1 - η y) * f y = (1 - η y) * (closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
        ball (0 : EuclideanSpace ℝ (Fin n)) r₁).indicator f y := by
  by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
      ball (0 : EuclideanSpace ℝ (Fin n)) r₁
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy, mul_zero]
    by_cases hy₁ : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁
    · simp [hη₁ y hy₁]
    · have hyR : y ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := fun hmem ↦ hy ⟨hmem, hy₁⟩
      rcases hsupp with hf_supp | hη_supp <;>
        simp [Function.notMem_support.mp fun hm ↦ hyR (by solve_by_elim)]
private lemma ae_one_sub_mul_notMem_annulus {r₁ R : ℝ}
    {η f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hη₁ : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁, η y = 1)
    (hsupp : Function.support f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∨
      Function.support (fun y ↦ 1 - η y) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :
    ∀ᵐ y, y ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
      ball (0 : EuclideanSpace ℝ (Fin n)) r₁ → (1 - η y) * f y = 0 :=
  ae_of_all _ fun y hy ↦ by
    rw [one_sub_mul_eq_one_sub_mul_indicator hη₁ hsupp y, indicator_of_notMem hy, mul_zero]
/-- If `η = 1` on `ball 0 r₁`, `|η| ≤ M` a.e., either `f` or `1 - η` is supported in
`closedBall 0 R`, and `f ∈ L^∞(\overline{B_R} \setminus B_{r_1})`, then `(1 - η) f ∈ L²(ℝⁿ)`. -/
theorem memLp_two_one_sub_mul_annulus {r₁ R M : ℝ}
    {η f : EuclideanSpace ℝ (Fin n) → ℝ} (hη_meas : AEStronglyMeasurable η volume)
    (hη_bdd : ∀ᵐ y, |η y| ≤ M)
    (hη₁ : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁, η y = 1)
    (hsupp : Function.support f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∨
      Function.support (fun y ↦ 1 - η y) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    (hf_ind : MemLp ((closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
      ball (0 : EuclideanSpace ℝ (Fin n)) r₁).indicator f) ⊤ volume) :
    MemLp (fun y ↦ (1 - η y) * f y) 2 volume :=
  (memLp_two_of_memLp_top_of_ae_notMem_closedBall (R := R)
    ((memLp_top_of_bound ((aestronglyMeasurable_const (b := (1 : ℝ))).sub hη_meas) (1 + M)
      (hη_bdd.mono fun _ hy ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by linarith [(abs_one : |(1 : ℝ)| = 1)]))).mul hf_ind)
    ((ae_one_sub_mul_notMem_annulus hη₁ hsupp).mono fun y hy hyR ↦ by
      change (1 - η y) * (closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
        ball (0 : EuclideanSpace ℝ (Fin n)) r₁).indicator f y = 0
      rw [← one_sub_mul_eq_one_sub_mul_indicator hη₁ hsupp y]
      exact hy fun hm ↦ hyR hm.1)).ae_eq
    (ae_of_all _ fun y ↦ (one_sub_mul_eq_one_sub_mul_indicator hη₁ hsupp y).symm)

/-- Off-support $L^p(B_{r_0}(0))$ bound for `PaperLib.EllipticPDE.newtonianHessianCommutator`
across all exponents `1 ≤ p ≤ ∞` when `η = 1` on `ball 0 r₁`, `|η| ≤ M` a.e., and either
`support f` or `support (1 - η)` lies in `closedBall 0 R`. -/
theorem eLpNorm_newtonianHessianCommutator_le (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {r₀ r₁ R M : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) (hr₁R : r₁ ≤ R)
    (hη_meas : AEStronglyMeasurable η volume) (hη_bdd : ∀ᵐ y, |η y| ≤ M)
    (hη₁ : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁, η y = 1)
    (hsupp : Function.support f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∨
      Function.support (fun y ↦ 1 - η y) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    (hf : MemLp ((closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
      ball (0 : EuclideanSpace ℝ (Fin n)) r₁).indicator f) p volume) :
    eLpNorm (newtonianHessianCommutator n η v w f) p
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r₀)) ≤
      ENNReal.ofReal ((1 + M) * ((n : ℝ) + 1) *
        ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        (r₁ - r₀) ^ (-(n : ℝ)) * (‖v‖ * ‖w‖) *
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
          ball (0 : EuclideanSpace ℝ (Fin n)) r₁) ^ (1 - 1 / p.toReal) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r₀) ^ (1 / p.toReal)) *
      eLpNorm ((closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
        ball (0 : EuclideanSpace ℝ (Fin n)) r₁).indicator f) p volume := by
  set W : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 R \ ball 0 r₁
  have h1η_meas : AEStronglyMeasurable (fun y ↦ 1 - η y) volume :=
    (aestronglyMeasurable_const (b := (1 : ℝ))).sub hη_meas
  have h1η_bdd : ∀ᵐ y, ‖1 - η y‖ ≤ 1 + M := hη_bdd.mono fun y hy ↦ by
    rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by linarith [(abs_one : |(1 : ℝ)| = 1)])
  have hh_eq' : (fun y ↦ (1 - η y) * f y) = (fun y ↦ 1 - η y) * W.indicator f :=
    funext (one_sub_mul_eq_one_sub_mul_indicator hη₁ hsupp)
  have hh_smul : eLpNorm (fun y ↦ (1 - η y) * f y) p volume ≤
      ENNReal.ofReal (1 + M) * eLpNorm (W.indicator f) p volume := by
    rw [show (fun y ↦ (1 - η y) * f y) = (fun y ↦ 1 - η y) • W.indicator f from hh_eq']
    exact (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos p (zero_lt_one.trans_le hp)).trans
      (mul_le_mul_of_nonneg_right ((eLpNorm_exponent_top h1η_meas).symm ▸
        eLpNormEssSup_le_of_ae_bound h1η_bdd) bot_le)
  rw [eLpNorm_congr_ae (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦
    newtonianHessianCommutator_eq_newtonianHessianKernelIntegral v w f
      (hη₁ x (ball_subset_ball hr₀₁.le hx)))]
  refine (eLpNorm_newtonianHessianKernelIntegral_le v w hp hr₀ hr₀₁ hr₁R
    (hh_eq' ▸ (memLp_top_of_bound h1η_meas (1 + M) h1η_bdd).mul hf)
    (ae_one_sub_mul_notMem_annulus hη₁ hsupp)).trans
      ((mul_le_mul_of_nonneg_left hh_smul bot_le).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by
    have := volume_real_unitBall_pos n; have := sub_pos.mpr hr₀₁; positivity)]
  congr 2; ring

/-- Almost-everywhere identification of the $L^p(\mathbb{R}^n)$ commutator
`η(x) R_{ij}^{(p)}(f)(x) - R_{ij}^{(p)}(η f)(x)` on `ball 0 r₀` (`1 < p < ∞`, `0 < r₀ < r₁ ≤ R`)
with `-newtonianHessianCommutator n η e_i e_j f x`. -/
theorem ae_commutator_rieszDoubleRealCLM_eq (hn : 3 ≤ n) (i j : Fin n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {r₀ r₁ R : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) (hr₁R : r₁ ≤ R)
    {η f : EuclideanSpace ℝ (Fin n) → ℝ} (hη : MemLp η ⊤ volume)
    (hη₁ : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁, η y = 1)
    (hsupp : Function.support f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∨
      Function.support (fun y ↦ 1 - η y) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    (hf : MemLp f p volume) :
    ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r₀)),
      η x * rieszDoubleRealCLM hn i j p hp hp_top (hf.toLp f) x -
        rieszDoubleRealCLM hn i j p hp hp_top ((hη.mul hf).toLp (η * f)) x =
        -newtonianHessianCommutator n η
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) f x := by
  set T := rieszDoubleRealCLM hn i j p hp hp_top
  set F := hf.toLp f; set Fη := (hη.mul (r := p) hf).toLp (η * f)
  set h : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (1 - η y) * f y
  have hh : MemLp h p volume := ((memLp_top_const (1 : ℝ)).sub hη).mul (r := p) hf
  have hdiff_eq : hh.toLp h = F - Fη := by
    apply Lp.ext
    filter_upwards [hh.coeFn_toLp, Lp.coeFn_sub F Fη, hf.coeFn_toLp,
      (hη.mul (r := p) hf).coeFn_toLp] with y hy hsub hf_y hηf_y
    rw [hy, hsub, Pi.sub_apply, hf_y, hηf_y, Pi.mul_apply]; dsimp only [h]; ring
  have hcoe_T : (T (hh.toLp h) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      fun x ↦ -(rieszHessianLpL hn (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) p hp hp_top
        ((Complex.ofRealCLM.comp_memLp' hh).toLp (Complex.ofRealCLM ∘ h)) x).re :=
    (coeFn_rieszDoubleRealCLM hn i j p hp hp_top (hh.toLp h)).mono fun x hx ↦ by
      dsimp only; rw [hx, ofRealCLM_compLpL_toLp hh]
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [ae_imp_of_ae_restrict (ae_rieszHessianLpL_eq_newtonianHessianKernelIntegral hn
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) hp hp_top hr₀ hr₀₁ hr₁R
      hh (ae_one_sub_mul_notMem_annulus hη₁ hsupp)),
    hcoe_T, Lp.coeFn_sub (T F) (T Fη)] with x hk_x hT_x hsub_x hx_ball
  have hx1 : η x = 1 := hη₁ x (ball_subset_ball hr₀₁.le hx_ball)
  rw [hx1, one_mul, ← Pi.sub_apply, ← hsub_x, ← map_sub, ← hdiff_eq, hT_x, hk_x hx_ball,
    newtonianHessianCommutator_eq_newtonianHessianKernelIntegral _ _ f hx1]
/-- Quantitative $L^p(B_{r_0}(0)) \leftarrow L^p(\overline{B_R(0)} \setminus B_{r_1}(0))$ norm
bound for the $L^p$ Riesz–Hessian cutoff commutator (`1 < p < ∞`, `0 < r₀ < r₁ ≤ R`). -/
theorem eLpNorm_commutator_rieszDoubleRealCLM_le (hn : 3 ≤ n) (i j : Fin n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {r₀ r₁ R M : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) (hr₁R : r₁ ≤ R)
    {η f : EuclideanSpace ℝ (Fin n) → ℝ} (hη : MemLp η ⊤ volume) (hη_bdd : ∀ᵐ y, |η y| ≤ M)
    (hη₁ : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁, η y = 1)
    (hsupp : Function.support f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∨
      Function.support (fun y ↦ 1 - η y) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    (hf : MemLp f p volume) :
    eLpNorm (fun x ↦ η x * rieszDoubleRealCLM hn i j p hp hp_top (hf.toLp f) x -
        rieszDoubleRealCLM hn i j p hp hp_top ((hη.mul hf).toLp (η * f)) x) p
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r₀)) ≤
      ENNReal.ofReal ((1 + M) * ((n : ℝ) + 1) *
        ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ * (r₁ - r₀) ^ (-(n : ℝ)) *
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
          ball (0 : EuclideanSpace ℝ (Fin n)) r₁) ^ (1 - 1 / p.toReal) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r₀) ^ (1 / p.toReal)) *
      eLpNorm ((closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
        ball (0 : EuclideanSpace ℝ (Fin n)) r₁).indicator f) p volume := by
  rw [eLpNorm_congr_ae (ae_commutator_rieszDoubleRealCLM_eq hn i j hp hp_top hr₀ hr₀₁ hr₁R hη
    hη₁ hsupp hf)]
  change eLpNorm (-newtonianHessianCommutator n η
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) f) p
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r₀)) ≤ _
  rw [eLpNorm_neg]
  simpa [EuclideanSpace.single] using eLpNorm_newtonianHessianCommutator_le η
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) f hp.le hr₀ hr₀₁ hr₁R
    hη.aestronglyMeasurable hη_bdd hη₁ hsupp
    (MemLp.indicator (measurableSet_closedBall.diff measurableSet_ball).nullMeasurableSet hf)

/-- Endpoint `p = ∞` commutator estimate via $L^2(\overline{B_R(0)})$ under the general support
disjunction `support f ⊆ closedBall 0 R ∨ support (1 - η) ⊆ closedBall 0 R`. -/
theorem eLpNorm_top_rieszDoubleRealCLM_one_sub_mul_le (hn : 3 ≤ n) (i j : Fin n)
    {r₀ r₁ R M : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) (hr₁R : r₁ ≤ R)
    {η f : EuclideanSpace ℝ (Fin n) → ℝ} (hη : MemLp η ⊤ volume) (hη_bdd : ∀ᵐ y, |η y| ≤ M)
    (hη₁ : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁, η y = 1)
    (hsupp : Function.support f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∨
      Function.support (fun y ↦ 1 - η y) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    (hf_ind : MemLp ((closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
      ball (0 : EuclideanSpace ℝ (Fin n)) r₁).indicator f) ⊤ volume) :
    let h : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (1 - η y) * f y
    let hh2 : MemLp h 2 volume :=
      memLp_two_one_sub_mul_annulus hη.aestronglyMeasurable hη_bdd hη₁ hsupp hf_ind
    eLpNorm (rieszDoubleRealCLM hn i j 2 (by norm_num) (by norm_num) (hh2.toLp h)) ⊤
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r₀)) ≤
      ENNReal.ofReal ((1 + M) * ((n : ℝ) + 1) *
        ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ * (r₁ - r₀) ^ (-(n : ℝ)) *
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
          ball (0 : EuclideanSpace ℝ (Fin n)) r₁)) *
      eLpNorm ((closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
        ball (0 : EuclideanSpace ℝ (Fin n)) r₁).indicator f) ⊤ volume := by
  intro h hh2
  set eᵢ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
  set eⱼ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ)
  rw [eLpNorm_congr_ae (show ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r₀)),
      rieszDoubleRealCLM hn i j 2 (by norm_num) (by norm_num) (hh2.toLp h) x =
        -newtonianHessianCommutator n η eᵢ eⱼ f x by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [ae_imp_of_ae_restrict
        (ae_rieszHessianLpL_two_eq_newtonianHessianKernelIntegral hn eᵢ eⱼ hr₀ hr₀₁ hr₁R hh2
          (ae_one_sub_mul_notMem_annulus hη₁ hsupp)),
      coeFn_rieszDoubleRealCLM hn i j 2 (by norm_num) (by norm_num) (hh2.toLp h)]
      with x hk hx_coe hx_ball
    rw [hx_coe, ofRealCLM_compLpL_toLp hh2, hk hx_ball,
      newtonianHessianCommutator_eq_newtonianHessianKernelIntegral eᵢ eⱼ f
        (hη₁ x (ball_subset_ball hr₀₁.le hx_ball))])]
  change eLpNorm (-newtonianHessianCommutator n η eᵢ eⱼ f) ⊤
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r₀)) ≤ _
  rw [eLpNorm_neg]
  simpa [eᵢ, eⱼ, EuclideanSpace.single] using eLpNorm_newtonianHessianCommutator_le η eᵢ eⱼ f le_top
    hr₀ hr₀₁ hr₁R hη.aestronglyMeasurable hη_bdd hη₁ hsupp hf_ind

/-- Endpoint `p = ∞` commutator estimate via $L^2(\overline{B_R(0)})$: for `f ∈ L^∞(ℝⁿ)`
supported in `closedBall 0 R`, both `f` and `η f` belong to `L²(ℝⁿ)`, and the $L^2$
Riesz–Hessian commutator `η R_{ij}^{(2)} f - R_{ij}^{(2)} (η f)` satisfies the
$L^\infty(B_{r_0}(0)) \leftarrow L^\infty(\overline{B_R(0)} \setminus B_{r_1}(0))$ bound. -/
theorem eLpNorm_top_commutator_rieszDoubleRealCLM_le (hn : 3 ≤ n) (i j : Fin n)
    {r₀ r₁ R M : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) (hr₁R : r₁ ≤ R)
    {η f : EuclideanSpace ℝ (Fin n) → ℝ} (hη : MemLp η ⊤ volume) (hη_bdd : ∀ᵐ y, |η y| ≤ M)
    (hη₁ : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁, η y = 1)
    (hf_supp : Function.support f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    (hf_top : MemLp f ⊤ volume) :
    let hf2 : MemLp f 2 volume := memLp_two_of_memLp_top_of_ae_notMem_closedBall hf_top
        (ae_of_all _ fun y hy ↦ Function.notMem_support.mp fun hm ↦ hy (hf_supp hm))
    let hηf2 : MemLp (η * f) 2 volume :=
      memLp_two_of_memLp_top_of_ae_notMem_closedBall (hη.mul hf_top)
        (ae_of_all _ fun y hy ↦ by
          have : f y = 0 := Function.notMem_support.mp fun hm ↦ hy (hf_supp hm)
          simp [this])
    eLpNorm (fun x ↦ η x * rieszDoubleRealCLM hn i j 2 (by norm_num) (by norm_num)
          (hf2.toLp f) x -
        rieszDoubleRealCLM hn i j 2 (by norm_num) (by norm_num)
          (hηf2.toLp (η * f)) x) ⊤
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r₀)) ≤
      ENNReal.ofReal ((1 + M) * ((n : ℝ) + 1) *
        ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ * (r₁ - r₀) ^ (-(n : ℝ)) *
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
          ball (0 : EuclideanSpace ℝ (Fin n)) r₁)) *
      eLpNorm ((closedBall (0 : EuclideanSpace ℝ (Fin n)) R \
        ball (0 : EuclideanSpace ℝ (Fin n)) r₁).indicator f) ⊤ volume := by
  intro hf2 hηf2
  have hW_meas : MeasurableSet (closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 r₁) :=
    measurableSet_closedBall.diff measurableSet_ball
  have hf_ind := hf_top.indicator hW_meas.nullMeasurableSet
  have hh2 := memLp_two_one_sub_mul_annulus hη.aestronglyMeasurable hη_bdd hη₁ (Or.inl hf_supp)
    hf_ind
  set T := rieszDoubleRealCLM hn i j 2 (by norm_num) (by norm_num)
  have hdiff : hf2.toLp f - hηf2.toLp (η * f) = hh2.toLp (fun y ↦ (1 - η y) * f y) := by
    apply Lp.ext; filter_upwards [Lp.coeFn_sub (hf2.toLp f) (hηf2.toLp (η * f)), hf2.coeFn_toLp,
      hηf2.coeFn_toLp, hh2.coeFn_toLp] with y h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, Pi.mul_apply]; ring
  rw [eLpNorm_congr_ae (show (fun x ↦ η x * T (hf2.toLp f) x - T (hηf2.toLp (η * f)) x) =ᵐ[
      volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r₀)]
      T (hh2.toLp (fun y ↦ (1 - η y) * f y)) by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball]
    filter_upwards [Lp.coeFn_sub (T (hf2.toLp f)) (T (hηf2.toLp (η * f)))] with x hsub hx_ball
    rw [hη₁ x (ball_subset_ball hr₀₁.le hx_ball), one_mul, ← Pi.sub_apply, ← hsub, ← map_sub,
      hdiff])]
  exact eLpNorm_top_rieszDoubleRealCLM_one_sub_mul_le hn i j hr₀ hr₀₁ hr₁R hη hη_bdd hη₁
    (Or.inl hf_supp) hf_ind
end CommutatorEstimates
/-! ### Non-vacuity and sharpness witnesses -/
section Witnesses
private def uBallVol (m : ℕ) : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1)
private lemma uBallVol_pos (m : ℕ) : 0 < uBallVol m := volume_real_unitBall_pos m
private lemma iteratedFDeriv_two_newtonianKernel_three_single_zero
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0) :
    iteratedFDeriv ℝ 2 (newtonianKernel 3) (-y)
      ![EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)] =
      (3 * uBallVol 3)⁻¹ * ‖y‖ ^ (-(5 : ℝ)) * (2 * y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2) := by
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  rw [iteratedFDeriv_two_newtonianKernel_neg,
    iteratedFDeriv_two_newtonianKernel_apply (by norm_num) y e₀ e₀,
    show ⟪y, e₀⟫_ℝ = y 0 by simp [e₀, PiLp.inner_apply, EuclideanSpace.single],
    show ⟪e₀, e₀⟫_ℝ = 1 by simp [e₀, EuclideanSpace.single], show ((3 : ℕ) : ℝ) = 3 from rfl,
    show -(3 + 2 : ℝ) = -5 from by norm_num, show ‖y‖ ^ (-(3 : ℝ)) = ‖y‖ ^ (-(5 : ℝ)) * ‖y‖ ^ 2
      by rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_add (norm_pos_iff.mpr hy)]; norm_num,
    show ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]]
  have hV := (uBallVol_pos 3).ne'; dsimp [uBallVol]; field_simp [hV]; ring
private lemma eLpNorm_restrict_ball_pos_of_continuousOn_ne_zero {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ x : EuclideanSpace ℝ (Fin n)} {r : ℝ} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hcont : ContinuousOn g (ball x₀ r)) (hx : x ∈ ball x₀ r) (hgx : g x ≠ 0) :
    0 < eLpNorm g p (volume.restrict (ball x₀ r)) := by
  have hpos : 0 < (volume.restrict (ball x₀ r)) {z | g z ≠ 0} := by
    rw [Measure.restrict_apply' measurableSet_ball, Set.inter_comm]
    exact (hcont.isOpen_inter_preimage isOpen_ball isClosed_singleton.isOpen_compl).measure_pos
      volume ⟨x, hx, hgx⟩
  by_contra h0; rw [not_lt, le_zero_iff, eLpNorm_eq_zero_iff hp0] at h0
  exact hpos.ne' (ae_iff.mp h0)
private lemma support_bump_three_subset :
    let x₁ : EuclideanSpace ℝ (Fin 3) := (3 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    let b₁ : ContDiffBump x₁ := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
    Function.support (b₁ : EuclideanSpace ℝ (Fin 3) → ℝ) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  intro x₁ b₁ y hy; rw [b₁.support_eq, mem_ball_iff_norm, norm_sub_rev] at hy
  have hx₁_norm : ‖x₁‖ = 3 / 2 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; simp
  rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff]
  exact ⟨(norm_le_norm_add_norm_sub x₁ y).trans (by dsimp [b₁] at hy; linarith),
    by dsimp [b₁] at hy; linarith [norm_sub_norm_le x₁ y]⟩
private lemma memLp_top_bump {c : EuclideanSpace ℝ (Fin 3)} (b : ContDiffBump c) :
    MemLp (b : EuclideanSpace ℝ (Fin 3) → ℝ) ⊤ volume :=
  memLp_top_of_bound b.continuous.aestronglyMeasurable 1
    (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg b.nonneg]; exact b.le_one)
private lemma pos_integral_newtonianKernel_three_bump :
    let x₁ : EuclideanSpace ℝ (Fin 3) := (3 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    let b₁ : ContDiffBump x₁ := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
    0 < ∫ y, iteratedFDeriv ℝ 2 (newtonianKernel 3) (-y) ![e₀, e₀] * b₁ y := by
  intro x₁ b₁ e₀; have hV := uBallVol_pos 3; have hf_supp := support_bump_three_subset
  have hx₁_norm : ‖x₁‖ = 3 / 2 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; simp
  have hlower (y : EuclideanSpace ℝ (Fin 3)) :
      0 ≤ iteratedFDeriv ℝ 2 (newtonianKernel 3) (-y) ![e₀, e₀] * b₁ y := by
    by_cases hy : y ∈ Function.support (b₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    · have hy_ball : ‖y - x₁‖ < 1 / 4 := by rw [← mem_ball_iff_norm, ← b₁.support_eq]; exact hy
      have hy_ne : y ≠ 0 := norm_pos_iff.mp (by
        have := norm_sub_norm_le x₁ y; rw [norm_sub_rev] at this; linarith)
      have hcomp := fun k : Fin 3 ↦ (PiLp.norm_apply_le (y - x₁) k).trans_lt hy_ball
      have hy0 : 5 / 4 < y 0 := by
        have := hcomp 0; simp [x₁, Real.norm_eq_abs] at this; linarith [(abs_lt.mp this).1]
      have hy1 : |y 1| < 1 / 4 := by simpa [x₁, Real.norm_eq_abs] using hcomp 1
      have hy2 : |y 2| < 1 / 4 := by simpa [x₁, Real.norm_eq_abs] using hcomp 2
      rw [iteratedFDeriv_two_newtonianKernel_three_single_zero hy_ne]
      have h1 : (25 / 16 : ℝ) < y 0 ^ 2 := by nlinarith
      have h2 : y 1 ^ 2 < 1 / 16 := by rw [← sq_abs (y 1)]; nlinarith [abs_nonneg (y 1)]
      have h3 : y 2 ^ 2 < 1 / 16 := by rw [← sq_abs (y 2)]; nlinarith [abs_nonneg (y 2)]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by linarith))
        b₁.nonneg
    · rw [Function.notMem_support] at hy; simp [hy]
  have hint : Integrable (fun y ↦
      iteratedFDeriv ℝ 2 (newtonianKernel 3) (-y) ![e₀, e₀] * b₁ y) volume :=
    (integrable_iteratedFDeriv_two_newtonianKernel_mul e₀ e₀ le_top (by norm_num : (1 / 2 : ℝ) < 1)
      (memLp_top_bump b₁) (ae_of_all _ fun y hy ↦ Function.notMem_support.mp fun hm ↦
        hy (hf_supp hm)) (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))).congr
      (ae_of_all _ fun y ↦ by dsimp only; rw [zero_sub])
  refine lt_of_lt_of_le ((setIntegral_pos_iff_support_of_nonneg_ae (s := ball x₁ (1 / 8))
    (ae_of_all _ hlower) hint.integrableOn).mpr ?_)
    (setIntegral_le_integral hint (ae_of_all _ hlower))
  rw [Set.inter_comm]
  exact ((ContinuousOn.mul (fun y (hy : y ∈ ball x₁ (1 / 8)) ↦ by
    rw [mem_ball_iff_norm, norm_sub_rev] at hy
    exact (((contDiffAt_newtonianKernel 3 (neg_ne_zero.mpr (norm_pos_iff.mp
      (by linarith [norm_sub_norm_le x₁ y])))).continuousAt_iteratedFDeriv le_rfl).comp
      continuous_neg.continuousAt).eval_const _ |>.continuousWithinAt)
    b₁.continuous.continuousOn).isOpen_inter_preimage isOpen_ball
    isClosed_singleton.isOpen_compl).measure_pos volume ⟨x₁, mem_ball_self (by norm_num), by
      have hx₁0 : x₁ 0 = 3 / 2 := by simp [x₁]
      have hx₁1 : x₁ 1 = 0 := by simp [x₁]
      have hx₁2 : x₁ 2 = 0 := by simp [x₁]
      rw [Set.mem_preimage, Pi.mul_apply,
        b₁.one_of_mem_closedBall (mem_closedBall_self (by norm_num)),
        mul_one, Set.mem_compl_iff, Set.mem_singleton_iff,
        iteratedFDeriv_two_newtonianKernel_three_single_zero (norm_pos_iff.mp (by linarith)),
        hx₁0, hx₁1, hx₁2]
      norm_num; refine ⟨(uBallVol_pos 3).ne', fun h ↦ ?_⟩
      have := congrArg (· 0) h; simp [x₁] at this⟩
/-- **Non-vacuity witness for separated radial bumps.**
In `ℝ³`, for every `1 < p < ∞`, there exist smooth compactly supported `η, f : ℝ³ → ℝ` with
`0 ≤ η ≤ 1`, `η = 1` on `ball 0 1`, `support f ⊆ closedBall 0 2 \ ball 0 1`, and `η * f = 0`,
whose $L^p$ Riesz–Hessian commutator has strictly positive $L^p(B_{1/2}(0))$ norm. -/
theorem exists_separated_bump_commutator_pos {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ η f : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ y, 0 ≤ η y ∧ η y ≤ 1) ∧ (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, η y = 1) ∧
      Function.support f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \
        ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      η * f = 0 ∧ ∃ hη : MemLp η ⊤ volume, ∃ hf : MemLp f p volume,
        0 < eLpNorm (fun x ↦ η x * rieszDoubleRealCLM (by norm_num) 0 0 p hp hp_top
            (hf.toLp f) x -
          rieszDoubleRealCLM (by norm_num) 0 0 p hp hp_top
            ((hη.mul hf).toLp (η * f)) x) p
          (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2))) ∧
        0 < eLpNorm ((closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \
          ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator f) p volume := by
  let b₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1, 5 / 4, by norm_num, by norm_num⟩
  set x₁ : EuclideanSpace ℝ (Fin 3) := (3 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  let b₁ : ContDiffBump x₁ := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hf_supp := support_bump_three_subset
  have hη₁ : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (b₀ : EuclideanSpace ℝ (Fin 3) → ℝ) y = 1 :=
    fun y hy ↦ b₀.one_of_mem_closedBall (ball_subset_closedBall hy)
  have hηf : (b₀ : EuclideanSpace ℝ (Fin 3) → ℝ) * b₁ = 0 := by
    ext y; by_cases hy : y ∈ Function.support (b₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    · have hy_ball : ‖x₁ - y‖ < 1 / 4 := by
        rw [norm_sub_rev, ← mem_ball_iff_norm, ← b₁.support_eq]; exact hy
      have hx₁_norm : ‖x₁‖ = 3 / 2 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; simp
      have hnot : y ∉ Function.support (b₀ : EuclideanSpace ℝ (Fin 3) → ℝ) := by
        rw [b₀.support_eq, mem_ball_zero_iff]; dsimp only [b₀]; linarith [norm_sub_norm_le x₁ y]
      simp [Function.notMem_support.mp hnot]
    · rw [Function.notMem_support] at hy; simp [hy]
  have hη_mem := memLp_top_bump b₀
  have hf_mem :=
    b₁.continuous.memLp_of_hasCompactSupport b₁.hasCompactSupport (p := p) (μ := volume)
  refine ⟨b₀, b₁, b₀.contDiff, b₀.hasCompactSupport, b₁.contDiff, b₁.hasCompactSupport,
    fun y ↦ ⟨b₀.nonneg, b₀.le_one⟩, hη₁, hf_supp, hηf, hη_mem, hf_mem, ?_, ?_⟩
  · set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
    rw [eLpNorm_congr_ae (ae_commutator_rieszDoubleRealCLM_eq (by norm_num) 0 0 hp hp_top
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2)
      hη_mem hη₁ (Or.inl fun y hy ↦ (hf_supp hy).1) hf_mem)]
    change 0 < eLpNorm (-newtonianHessianCommutator 3 b₀ e₀ e₀ b₁) p
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)))
    rw [eLpNorm_neg]
    refine eLpNorm_restrict_ball_pos_of_continuousOn_ne_zero (zero_lt_one.trans hp).ne'
      ((continuousOn_newtonianHessianKernelIntegral e₀ e₀ hp.le (by norm_num : (1 / 2 : ℝ) < 1)
        (((memLp_top_const (1 : ℝ)).sub hη_mem).mul hf_mem) (ae_of_all _ fun y hy ↦ by
          by_cases hm : y ∈ Function.support (b₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
          · exact False.elim (hy (hf_supp hm))
          · rw [Function.notMem_support] at hm; simp [hm])).congr fun x hx ↦
        newtonianHessianCommutator_eq_newtonianHessianKernelIntegral e₀ e₀ b₁
          (hη₁ x (ball_subset_ball (by norm_num) hx))) (mem_ball_self (by norm_num)) (ne_of_lt ?_)
    rw [newtonianHessianCommutator_eq_newtonianHessianKernelIntegral e₀ e₀ b₁
        (hη₁ 0 (mem_ball_self zero_lt_one)),
      show (fun y ↦ (1 - b₀ y) * b₁ y) = b₁ from
        funext fun y ↦ by have : b₀ y * b₁ y = 0 := congrFun hηf y; linarith,
      newtonianHessianKernelIntegral_apply, neg_lt_zero]
    simpa only [zero_sub] using pos_integral_newtonianKernel_three_bump
  · by_contra hzero
    rw [not_lt, le_zero_iff, eLpNorm_eq_zero_iff (zero_lt_one.trans hp).ne'] at hzero
    have hcont : Continuous ((closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \
        ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator (b₁ : EuclideanSpace ℝ (Fin 3) → ℝ)) := by
      rw [indicator_eq_self.mpr fun y hy ↦ hf_supp hy]; exact b₁.continuous
    have h0 := congrFun ((hcont.ae_eq_iff_eq volume continuous_zero).mp hzero) x₁
    rw [indicator_of_mem (hf_supp (b₁.support_eq ▸ mem_ball_self (by norm_num))),
      b₁.one_of_mem_closedBall (mem_closedBall_self (by norm_num))] at h0; exact one_ne_zero h0
/-- **Non-vacuity witness for the exterior-cutoff support branch.**
In `ℝ³` (`r₀ = 1 / 2`, `r₁ = 1`, `R = 2`, `f ≡ 1`), there exists a smooth cutoff `η` (`0 ≤ η ≤ 1`,
`η = 1` on `ball 0 1`, `support (1 - η) ⊆ closedBall 0 2`) with positive
$L^\infty(B_{1/2}(0))$ norm. -/
theorem exists_exterior_cutoff_commutator_pos :
    ∃ η : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ ∞ η ∧ (∀ y, 0 ≤ η y ∧ η y ≤ 1) ∧
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, η y = 1) ∧
      Function.support (fun y ↦ 1 - η y) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ∧
      0 < eLpNorm (newtonianHessianCommutator 3 η
        (EuclideanSpace.single 0 (1 : ℝ)) (EuclideanSpace.single 0 (1 : ℝ)) (fun _ ↦ 1)) ⊤
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2))) := by
  set x₁ : EuclideanSpace ℝ (Fin 3) := (3 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  let b₁ : ContDiffBump x₁ := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  set η : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ 1 - b₁ y
  have h1η_supp : Function.support (fun y ↦ 1 - η y) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \
      ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    simpa only [η, sub_sub_cancel] using support_bump_three_subset
  have hη₁ : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, η y = 1 :=
    fun y hy ↦ by linarith [Function.notMem_support.mp fun hm ↦ (h1η_supp hm).2 hy]
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  have heq : EqOn (newtonianHessianCommutator 3 η e₀ e₀ (fun _ ↦ 1))
      (newtonianHessianKernelIntegral 3 e₀ e₀ b₁) (ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)) :=
    fun x hx ↦ by
      rw [newtonianHessianCommutator_eq_newtonianHessianKernelIntegral e₀ e₀ _
        (hη₁ x (ball_subset_ball (by norm_num) hx))]; simp [η]
  exact ⟨η, contDiff_const.sub b₁.contDiff, fun y ↦ ⟨by dsimp [η]; linarith [b₁.le_one (x := y)],
    by dsimp [η]; linarith [b₁.nonneg (x := y)]⟩, hη₁, fun y hy ↦ (h1η_supp hy).1,
    eLpNorm_restrict_ball_pos_of_continuousOn_ne_zero ENNReal.top_ne_zero
      ((continuousOn_newtonianHessianKernelIntegral e₀ e₀ le_top (by norm_num : (1 / 2 : ℝ) < 1)
        (memLp_top_bump b₁) (ae_of_all _ fun y hy ↦ Function.notMem_support.mp fun hm ↦
          hy (h1η_supp (by simpa [η] using hm)))).congr heq)
      (mem_ball_self (by norm_num)) (ne_of_lt (by
        rw [heq (mem_ball_self (by norm_num)), newtonianHessianKernelIntegral_apply, neg_lt_zero]
        simpa only [zero_sub] using pos_integral_newtonianKernel_three_bump))⟩
private lemma consEquivL_norm_sq {m : ℕ} (z : ℝ × EuclideanSpace ℝ (Fin m)) :
    ‖EuclideanSpace.consEquivL ℝ m z‖ ^ 2 = z.1 ^ 2 + ‖z.2‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp only [consEquivL_apply_zero, consEquivL_apply_succ, EuclideanSpace.real_norm_sq_eq]
private def sharpnessSet (t : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  {p | p.1 ∈ Icc (1 + t) (5 / 4) ∧ p.2 ∈ ball 0 ((p.1 - (1 - t)) / 2)}
private def sharpnessFun (t : ℝ) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  (EuclideanSpace.consEquivL ℝ 2 '' sharpnessSet t).indicator (fun _ ↦ 1)
private def sharpnessBump {t : ℝ} (ht0 : 0 < t) : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
  ⟨1, 1 + t, zero_lt_one, by linarith⟩
private lemma sharpnessBall_subset {t : ℝ} (ht0 : 0 < t) (ht8 : t < 1 / 8) :
    ball (EuclideanSpace.consEquivL ℝ 2 (1 - t, 0)) (t / 4) ⊆
      ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x hx ↦ by
  rw [mem_ball_iff_norm] at hx; rw [mem_ball_zero_iff]
  have hxt : ‖EuclideanSpace.consEquivL ℝ 2 (1 - t, 0)‖ = 1 - t := by
    have := consEquivL_norm_sq (1 - t, (0 : EuclideanSpace ℝ (Fin 2)))
    simp at this; nlinarith [norm_nonneg (EuclideanSpace.consEquivL ℝ 2 (1 - t, 0))]
  linarith [norm_le_norm_add_norm_sub' x (EuclideanSpace.consEquivL ℝ 2 (1 - t, 0))]
private lemma exists_sharpness_radius (C : ℝ) : ∃ t : ℝ, 0 < t ∧ t < 1 / 8 ∧
    max C 0 < (uBallVol 2 / (1536 * uBallVol 3)) * Real.log ((1 / 4 + t) / (2 * t)) := by
  have hV₃ := uBallVol_pos 3; have hV₂ := uBallVol_pos 2
  set c : ℝ := uBallVol 2 / (1536 * uBallVol 3); have hc_pos : 0 < c := by positivity
  set A : ℝ := max C 0 / c + 1; set t : ℝ := min (1 / 16) (Real.exp (-A) / 16)
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have hinv : Real.exp A < 1 / (8 * t) := (lt_div_iff₀ (by positivity)).2 <| by
    have := mul_lt_mul_of_pos_left (show 8 * t < Real.exp (-A) by
      linarith [min_le_right (1 / 16) (Real.exp (-A) / 16), Real.exp_pos (-A)]) (Real.exp_pos A)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this; linarith
  have hlog_big : A < Real.log ((1 / 4 + t) / (2 * t)) := (Real.log_exp A).symm.trans_lt <|
    Real.log_lt_log (Real.exp_pos A) (hinv.trans (by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_pos ht0]))
  refine ⟨t, ht0, lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  rw [show max C 0 = c * (A - 1) by
    dsimp [A]; rw [add_sub_cancel_right, mul_div_cancel₀ _ hc_pos.ne']]
  linarith [mul_lt_mul_of_pos_left hlog_big hc_pos]
private lemma sharpnessSet_props {t : ℝ} (ht0 : 0 < t) (ht8 : t < 1 / 8) :
    let Φ := EuclideanSpace.consEquivL ℝ 2; let K := Φ '' sharpnessSet t
    let f := sharpnessFun t; let b := sharpnessBump ht0
    MeasurableSet (sharpnessSet t) ∧ MeasurableSet K ∧
    K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \ ball (0 : EuclideanSpace ℝ (Fin 3)) (1 + t) ∧
    Function.support f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \
      ball (0 : EuclideanSpace ℝ (Fin 3)) (1 + t) ∧
    (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, (b : EuclideanSpace ℝ (Fin 3) → ℝ) y = 1) ∧
    (∀ y ∈ K, (b : EuclideanSpace ℝ (Fin 3) → ℝ) y = 0) ∧
    (b : EuclideanSpace ℝ (Fin 3) → ℝ) * f = 0 ∧ MemLp f ⊤ volume ∧ MemLp f 2 volume ∧
    eLpNorm ((closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \
      ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator f) ⊤ volume ≤ 1 := by
  intro Φ K f b; have hfK : f = K.indicator (fun _ ↦ 1) := rfl
  have hS_meas : MeasurableSet (sharpnessSet t) := by
    simp_rw [sharpnessSet, mem_ball_zero_iff]
    exact (measurableSet_Icc.preimage measurable_fst).inter
      (measurableSet_lt (continuous_norm.comp continuous_snd).measurable
        ((continuous_fst.sub continuous_const).div_const 2).measurable)
  have hK_meas : MeasurableSet K :=
    Φ.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hS_meas
  have hK_sub : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \
      ball (0 : EuclideanSpace ℝ (Fin 3)) (1 + t) := fun y ⟨⟨y₀, w⟩, ⟨⟨h1, h2⟩, hw⟩, hy⟩ ↦ by
    subst hy; dsimp at h1 h2 hw; rw [mem_ball_zero_iff] at hw
    rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff]
    have := consEquivL_norm_sq (y₀, w)
    exact ⟨by nlinarith [norm_nonneg w, norm_nonneg (Φ (y₀, w))],
      not_lt.mpr (by nlinarith [sq_nonneg ‖w‖, norm_nonneg (Φ (y₀, w))])⟩
  have hf_supp : Function.support f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \
      ball (0 : EuclideanSpace ℝ (Fin 3)) (1 + t) :=
    fun y hy ↦ hK_sub (by_contra fun hn ↦ hy (indicator_of_notMem hn _))
  have hb_zero : ∀ y ∈ K, (b : EuclideanSpace ℝ (Fin 3) → ℝ) y = 0 := fun y hy ↦
    Function.notMem_support.mp (by
      rw [b.support_eq, mem_ball_zero_iff]; dsimp only [b, sharpnessBump]
      linarith [not_lt.mp (mem_ball_zero_iff.not.mp (hK_sub hy).2)])
  have hf_meas : AEStronglyMeasurable f volume :=
    (aestronglyMeasurable_const (b := (1 : ℝ))).indicator hK_meas
  have hf_top := memLp_top_of_bound hf_meas 1
    (ae_of_all _ fun y ↦ by rw [hfK]; by_cases hy : y ∈ K <;> simp [hy])
  refine ⟨hS_meas, hK_meas, hK_sub, hf_supp,
    fun y hy ↦ b.one_of_mem_closedBall (ball_subset_closedBall hy), hb_zero,
    by ext y; rw [Pi.mul_apply, hfK, Pi.zero_apply]; by_cases hy : y ∈ K
       · have hb0 := hb_zero y hy; simp [hy, hb0]
       · simp [hy],
    hf_top, memLp_two_of_memLp_top_of_ae_notMem_closedBall hf_top
      (ae_of_all _ fun y hy ↦ Function.notMem_support.mp fun hm ↦ hy (hf_supp hm).1), ?_⟩
  rw [eLpNorm_exponent_top (hf_meas.indicator (measurableSet_closedBall.diff measurableSet_ball))]
  refine (eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun y ↦ ?_)).trans_eq ENNReal.ofReal_one
  by_cases hy1 : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \ ball 0 1
  · rw [indicator_of_mem hy1, hfK]; by_cases hy2 : y ∈ K <;> simp [hy2]
  · rw [indicator_of_notMem hy1, norm_zero]; exact zero_le_one
private lemma sharpness_kernel_pointwise_lower {t : ℝ} (ht0 : 0 < t) (ht8 : t < 1 / 8)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ ball (EuclideanSpace.consEquivL ℝ 2 (1 - t, 0)) (t / 4)) :
    ∀ p ∈ sharpnessSet t,
      (384 * uBallVol 3)⁻¹ * (p.1 - (1 - t)) ^ (-(3 : ℝ)) ≤
        iteratedFDeriv ℝ 2 (newtonianKernel 3) (x - EuclideanSpace.consEquivL ℝ 2 p)
          ![EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)] := by
  set Φ := EuclideanSpace.consEquivL ℝ 2; set x_t : EuclideanSpace ℝ (Fin 3) := Φ (1 - t, 0)
  have hV₃ := uBallVol_pos 3; have hx_dist : ‖x - x_t‖ < t / 4 := mem_ball_iff_norm.mp hx
  have hx0_abs : |x 0 - (1 - t)| < t / 4 := by
    have := (PiLp.norm_apply_le (x - x_t) 0).trans_lt hx_dist
    rwa [PiLp.sub_apply, Real.norm_eq_abs, show x_t 0 = 1 - t from consEquivL_apply_zero _] at this
  have hx_tail_norm : ‖(Φ.symm x).2‖ < t / 4 := by
    have hnsq := (congrArg (· ^ 2) (congrArg norm (Φ.symm.injective (Prod.ext
      (by rw [map_sub, Φ.symm_apply_apply, Φ.symm_apply_apply, Prod.fst_sub,
        consEquivL_symm_apply_fst])
      (by rw [map_sub, Φ.symm_apply_apply, Φ.symm_apply_apply, Prod.snd_sub, sub_zero])) :
      x - x_t = Φ (x 0 - (1 - t), (Φ.symm x).2)))).trans (consEquivL_norm_sq _)
    nlinarith [sq_nonneg (x 0 - (1 - t)), norm_nonneg (x - x_t), norm_nonneg (Φ.symm x).2]
  rintro ⟨y₀, w⟩ ⟨⟨hy₀1, hy₀2⟩, hw⟩; rw [mem_ball_zero_iff] at hw
  set u : ℝ := y₀ - (1 - t); have : 2 * t ≤ u := by dsimp [u]; linarith
  have hu_pos : 0 < u := by linarith
  set z : EuclideanSpace ℝ (Fin 3) := Φ (y₀, w) - x
  have hz0_eq : z 0 = y₀ - x 0 := by rw [PiLp.sub_apply, consEquivL_apply_zero]
  have hz0 : (7 / 8 : ℝ) * u < z 0 := by rw [hz0_eq]; dsimp [u]; linarith [(abs_lt.mp hx0_abs).2]
  have hz0_high : z 0 < (9 / 8 : ℝ) * u := by
    rw [hz0_eq]; dsimp [u]; linarith [(abs_lt.mp hx0_abs).1]
  have hz_tail_sq_lt : z 1 ^ 2 + z 2 ^ 2 < (25 / 64 : ℝ) * u ^ 2 := by
    have hz_tail : ‖(Φ.symm z).2‖ < (5 / 8 : ℝ) * u := by
      rw [show (Φ.symm z).2 = w - (Φ.symm x).2 by
        dsimp only [z]; rw [map_sub, Φ.symm_apply_apply, Prod.snd_sub]]
      exact (norm_sub_le _ _).trans_lt ((add_lt_add hw hx_tail_norm).trans_le (by linarith))
    rw [show z 1 ^ 2 + z 2 ^ 2 = ‖(Φ.symm z).2‖ ^ 2 by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        consEquivL_symm_apply_snd z 0, consEquivL_symm_apply_snd z 1]; rfl]
    nlinarith [norm_nonneg (Φ.symm z).2]
  have hz_ne : z ≠ 0 := norm_pos_iff.mp ((lt_trans (by positivity) hz0).trans_le
    ((le_abs_self (z 0)).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0)))
  rw [show x - Φ (y₀, w) = -z from (neg_sub (Φ (y₀, w)) x).symm,
    iteratedFDeriv_two_newtonianKernel_three_single_zero hz_ne]
  have hquad : u ^ 2 < 2 * z 0 ^ 2 - z 1 ^ 2 - z 2 ^ 2 := by
    have : (49 / 64 : ℝ) * u ^ 2 < z 0 ^ 2 := by nlinarith
    linarith [sq_pos_of_pos hu_pos]
  have hznorm : ‖z‖ < 2 * u := by
    have : ‖z‖ ^ 2 < (2 * u) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have : z 0 ^ 2 < (81 / 64 : ℝ) * u ^ 2 := by nlinarith
      linarith [sq_pos_of_pos hu_pos]
    nlinarith [norm_nonneg z]
  have hzrpow : (1 / 32 : ℝ) * u ^ (-(5 : ℝ)) ≤ ‖z‖ ^ (-(5 : ℝ)) := by
    rw [show (1 / 32 : ℝ) * u ^ (-(5 : ℝ)) = (2 * u) ^ (-(5 : ℝ)) by
      rw [Real.mul_rpow (by norm_num) hu_pos.le]; norm_num,
      Real.rpow_neg (by positivity), Real.rpow_neg (norm_nonneg z)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz_ne) 5)
      (Real.rpow_le_rpow (norm_nonneg z) hznorm.le (by norm_num))
  rw [show u ^ (-(3 : ℝ)) = u ^ (-(5 : ℝ)) * u ^ 2 by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu_pos]; norm_num]
  calc (384 * uBallVol 3)⁻¹ * (u ^ (-(5 : ℝ)) * u ^ 2)
      = (3 * uBallVol 3)⁻¹ * ((1 / 32 : ℝ) * u ^ (-(5 : ℝ))) * (u ^ 2 / 4) := by ring
    _ ≤ (3 * uBallVol 3)⁻¹ * ((1 / 32 : ℝ) * u ^ (-(5 : ℝ))) * u ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ ≤ (3 * uBallVol 3)⁻¹ * ‖z‖ ^ (-(5 : ℝ)) * (2 * z 0 ^ 2 - z 1 ^ 2 - z 2 ^ 2) := by gcongr
private lemma sharpness_slice_integral_eval {t : ℝ} (ht0 : 0 < t) (ht8 : t < 1 / 8)
    (hS_meas : MeasurableSet (sharpnessSet t)) :
    IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (384 * uBallVol 3)⁻¹ * (p.1 - (1 - t)) ^ (-(3 : ℝ))) (sharpnessSet t) volume ∧
    (∫ p in sharpnessSet t, (384 * uBallVol 3)⁻¹ * (p.1 - (1 - t)) ^ (-(3 : ℝ))) =
      (uBallVol 2 / (1536 * uBallVol 3)) * Real.log ((1 / 4 + t) / (2 * t)) := by
  set S := sharpnessSet t
  let g_low : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ :=
    S.indicator fun p ↦ (384 * uBallVol 3)⁻¹ * (p.1 - (1 - t)) ^ (-(3 : ℝ))
  have hg_low_int : Integrable g_low (volume.prod volume) :=
    (((ContinuousOn.mul continuousOn_const ((continuousOn_fst.sub continuousOn_const).rpow_const
      fun p hp ↦ Or.inl (by dsimp; linarith [hp.1.1])) :
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        (384 * uBallVol 3)⁻¹ * (p.1 - (1 - t)) ^ (-(3 : ℝ)))
        (Icc (1 + t) (5 / 4) ×ˢ closedBall 0 1)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall 0 1))).mono_set fun ⟨_, _⟩ ⟨⟨h1, h2⟩, hw⟩ ↦
        ⟨⟨h1, h2⟩, ball_subset_closedBall (ball_subset_ball (by linarith) hw)⟩).integrable_indicator
      hS_meas
  refine ⟨(integrable_indicator_iff hS_meas).mp hg_low_int, ?_⟩
  rw [← integral_indicator hS_meas, Measure.volume_eq_prod, integral_prod _ hg_low_int]
  simp_rw [show ∀ y₀ : ℝ, ∫ w : EuclideanSpace ℝ (Fin 2), g_low (y₀, w) =
      (Icc (1 + t) (5 / 4)).indicator
        (fun s : ℝ ↦ (uBallVol 2 / (1536 * uBallVol 3)) * (s - (1 - t))⁻¹) y₀ from fun y₀ ↦ by
    by_cases hy₀ : y₀ ∈ Icc (1 + t) (5 / 4)
    · rw [indicator_of_mem hy₀]; set u := y₀ - (1 - t)
      have hu_pos : 0 < u := by dsimp [u]; linarith [hy₀.1]
      rw [show (fun w : EuclideanSpace ℝ (Fin 2) ↦ g_low (y₀, w)) =
            (ball (0 : EuclideanSpace ℝ (Fin 2)) (u / 2)).indicator
              (fun _ ↦ (384 * uBallVol 3)⁻¹ * u ^ (-(3 : ℝ))) from funext fun w ↦ by
            by_cases hw : w ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (u / 2)
            · rw [indicator_of_mem hw]; exact indicator_of_mem (⟨hy₀, hw⟩ : (y₀, w) ∈ S) _
            · rw [indicator_of_notMem hw]
              exact indicator_of_notMem (fun h : (y₀, w) ∈ S ↦ hw h.2) _,
        integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
        show volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) (u / 2)) =
            (u / 2) ^ 2 * uBallVol 2 by
          rw [Measure.real_def, Measure.addHaar_ball_of_pos _ _ (by positivity),
            finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
            ← Measure.real_def, uBallVol],
        show u ^ (-(3 : ℝ)) = (u ^ 2)⁻¹ * u⁻¹ by
          rw [Real.rpow_neg hu_pos.le]; norm_cast; rw [← mul_inv, pow_succ]]
      calc ((u / 2) ^ 2 * uBallVol 2) * ((384 * uBallVol 3)⁻¹ * ((u ^ 2)⁻¹ * u⁻¹))
          = (u ^ 2 * (u ^ 2)⁻¹) * ((uBallVol 2 / (1536 * uBallVol 3)) * u⁻¹) := by ring
        _ = (uBallVol 2 / (1536 * uBallVol 3)) * u⁻¹ := by
            rw [mul_inv_cancel₀ (pow_ne_zero 2 hu_pos.ne'), one_mul]
    · rw [indicator_of_notMem hy₀]
      simp [show (fun w : EuclideanSpace ℝ (Fin 2) ↦ g_low (y₀, w)) = 0 from
        funext fun w ↦ indicator_of_notMem (fun h : (y₀, w) ∈ S ↦ hy₀ h.1) _]]
  rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : 1 + t ≤ 5 / 4),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (·⁻¹) (1 - t),
    integral_inv_of_pos (by linarith : 0 < 1 + t - (1 - t)) (by linarith : 0 < 5 / 4 - (1 - t)),
    show (5 / 4 - (1 - t)) / (1 + t - (1 - t)) = (1 / 4 + t) / (2 * t) by ring]
private lemma lower_bound_sharpness_commutator_ball {t : ℝ} (ht0 : 0 < t) (ht8 : t < 1 / 8) :
    let b := sharpnessBump ht0; let f := sharpnessFun t
    let x_t : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.consEquivL ℝ 2 (1 - t, 0)
    (∀ y, 0 ≤ b y ∧ b y ≤ 1) ∧ (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, b y = 1) ∧
    Function.support f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \
      ball (0 : EuclideanSpace ℝ (Fin 3)) (1 + t) ∧
    (b : EuclideanSpace ℝ (Fin 3) → ℝ) * f = 0 ∧ MemLp f ⊤ volume ∧ MemLp f 2 volume ∧
    eLpNorm ((closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \
      ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator f) ⊤ volume ≤ 1 ∧
    AEStronglyMeasurable (newtonianHessianCommutator 3 b
      (EuclideanSpace.single 0 (1 : ℝ)) (EuclideanSpace.single 0 (1 : ℝ)) f)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
    ∀ x ∈ ball x_t (t / 4),
      (uBallVol 2 / (1536 * uBallVol 3)) * Real.log ((1 / 4 + t) / (2 * t)) ≤
        ‖newtonianHessianCommutator 3 b
          (EuclideanSpace.single 0 (1 : ℝ)) (EuclideanSpace.single 0 (1 : ℝ)) f x‖ := by
  intro b f x_t
  set Φ := EuclideanSpace.consEquivL ℝ 2; set S := sharpnessSet t
  set K : Set (EuclideanSpace ℝ (Fin 3)) := Φ '' S; have hfK : f = K.indicator (fun _ ↦ 1) := rfl
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  obtain ⟨hS_meas, hK_meas, _, hf_supp, hb₁, hb_zero, hbf, hf_top, hf_two, hf_ind_le⟩ :=
    sharpnessSet_props ht0 ht8
  have hf_supp_ann : ∀ᵐ y, y ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \
      ball (0 : EuclideanSpace ℝ (Fin 3)) (1 + t) → f y = 0 :=
    ae_of_all _ fun y hy ↦ Function.notMem_support.mp fun hm ↦ hy (hf_supp hm)
  refine ⟨fun y ↦ ⟨b.nonneg, b.le_one⟩, hb₁, hf_supp, hbf, hf_top, hf_two, hf_ind_le,
    ((continuousOn_newtonianHessianKernelIntegral e₀ e₀ one_le_two (by linarith : (1 : ℝ) < 1 + t)
      hf_two hf_supp_ann).congr fun x hx ↦ by
        rw [newtonianHessianCommutator_eq_newtonianHessianKernelIntegral e₀ e₀ f (hb₁ x hx)]
        congr 1; ext y; have := congrFun hbf y; simp only [Pi.mul_apply, Pi.zero_apply] at this
        linarith).aestronglyMeasurable measurableSet_ball,
    fun x hx ↦ ?_⟩
  rw [newtonianHessianCommutator_apply, hb₁ x (sharpnessBall_subset ht0 ht8 hx), norm_neg,
    show (fun y ↦ (1 - b y) * iteratedFDeriv ℝ 2 (newtonianKernel 3) (x - y) ![e₀, e₀] * f y) =
      K.indicator (fun y ↦ iteratedFDeriv ℝ 2 (newtonianKernel 3) (x - y) ![e₀, e₀]) by
      ext y; rw [hfK]; by_cases hy : y ∈ K
      · simp only [indicator_of_mem hy, mul_one]
        rw [show (b : EuclideanSpace ℝ (Fin 3) → ℝ) y = 0 from hb_zero y hy, sub_zero, one_mul]
      · simp [hy]]
  have hmp := measurePreserving_consEquivL 2; have hpre : Φ ⁻¹' K = S := Φ.toEquiv.preimage_image S
  obtain ⟨hS_int, hS_eval⟩ := sharpness_slice_integral_eval ht0 ht8 hS_meas
  rw [integral_indicator hK_meas, ← hmp.setIntegral_preimage_emb Φ.toHomeomorph.measurableEmbedding
    (fun y ↦ iteratedFDeriv ℝ 2 (newtonianKernel 3) (x - y) ![e₀, e₀]) K, hpre]
  have hS_int_real : IntegrableOn (fun p ↦
      iteratedFDeriv ℝ 2 (newtonianKernel 3) (x - Φ p) ![e₀, e₀]) S volume :=
    hpre ▸ (hmp.integrableOn_comp_preimage (s := K)
      (f := fun y ↦ iteratedFDeriv ℝ 2 (newtonianKernel 3) (x - y) ![e₀, e₀])
      Φ.toHomeomorph.measurableEmbedding).mpr
      ((integrable_indicator_iff (μ := volume) hK_meas).mp
        ((integrable_iteratedFDeriv_two_newtonianKernel_mul e₀ e₀ one_le_two
          (lt_add_of_pos_right 1 ht0) hf_two hf_supp_ann
          (sharpnessBall_subset ht0 ht8 hx)).congr (ae_of_all _ fun y ↦ by
            change iteratedFDeriv ℝ 2 (newtonianKernel 3) (x - y) ![e₀, e₀] * f y =
              K.indicator (fun y ↦ iteratedFDeriv ℝ 2 (newtonianKernel 3) (x - y) ![e₀, e₀]) y
            rw [hfK]; by_cases hy : y ∈ K <;> simp [hy])))
  exact ((setIntegral_mono_on hS_int hS_int_real hS_meas
    (sharpness_kernel_pointwise_lower ht0 ht8 hx)).trans_eq' hS_eval).trans (le_abs_self _)
private lemma not_eLpNorm_top_le_of_log_lower_bound (C t : ℝ) (ht0 : 0 < t) (ht8 : t < 1 / 8)
    (hval_gt : max C 0 < (uBallVol 2 / (1536 * uBallVol 3)) * Real.log ((1 / 4 + t) / (2 * t)))
    {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)))
    (hlow : ∀ x ∈ ball (EuclideanSpace.consEquivL ℝ 2 (1 - t, 0)) (t / 4),
      (uBallVol 2 / (1536 * uBallVol 3)) * Real.log ((1 / 4 + t) / (2 * t)) ≤ ‖g x‖)
    (hest : eLpNorm g ⊤ (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≤
      ENNReal.ofReal C * 1) : False := by
  set x_t : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.consEquivL ℝ 2 (1 - t, 0)
  have hest' : eLpNormEssSup g (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≤
      ENNReal.ofReal (max C 0) := by
    rw [← eLpNorm_exponent_top hg_meas]
    exact hest.trans (by rw [mul_one]; exact ENNReal.ofReal_le_ofReal (le_max_left C 0))
  have hball_pos : 0 < (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (ball x_t (t / 4)) := by
    rw [Measure.restrict_apply' measurableSet_ball,
      inter_eq_self_of_subset_left (sharpnessBall_subset ht0 ht8)]
    exact measure_ball_pos volume x_t (by positivity)
  have : NeZero ((volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).restrict
      (ball x_t (t / 4))) := ⟨by simp [hball_pos.ne']⟩
  obtain ⟨x, hx_mem, hx_le⟩ :=
    (ae_restrict_mem (measurableSet_ball (x := x_t) (ε := t / 4)) |>.and
      (ae_restrict_of_ae ((ae_le_eLpNormEssSup (f := g)
        (μ := volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1))).mono
        fun y (hy : ‖g y‖ₑ ≤ _) ↦
          (ENNReal.ofReal_le_ofReal_iff (le_max_right C 0)).mp
            ((ofReal_norm (g y)).trans_le (hy.trans hest'))))).exists
  linarith [hlow x hx_mem]

/-- **Sharpness witness: failure of uniform $L^\infty$ commutator bound when `r₀ = r₁`.**
In `ℝ³` (`r₀ = r₁ = 1`, `R = 2`), no constant `C` bounds the $L^\infty(B_1(0))$ norm of
`newtonianHessianCommutator 3 η e₀ e₀ f` by `C ‖1_{\overline{B_2} \setminus B_1} f‖_{L^\infty}`. -/
theorem not_exists_uniform_linfty_newtonianHessianCommutator_bound_eq_radius :
    ¬ ∃ C : ℝ, ∀ (η f : EuclideanSpace ℝ (Fin 3) → ℝ),
      ContDiff ℝ ∞ η → HasCompactSupport η → (∀ y, 0 ≤ η y ∧ η y ≤ 1) →
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, η y = 1) →
      Function.support f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 → MemLp f ⊤ volume →
      eLpNorm (newtonianHessianCommutator 3 η
        (EuclideanSpace.single 0 (1 : ℝ)) (EuclideanSpace.single 0 (1 : ℝ)) f) ⊤
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≤
        ENNReal.ofReal C * eLpNorm ((closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \
          ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator f) ⊤ volume := by
  rintro ⟨C, hC⟩; obtain ⟨t, ht0, ht8, hlog⟩ := exists_sharpness_radius C
  obtain ⟨hb01, hb1, hf_supp, _, hf_top, _, hf_ind_le, hg_meas, hlow⟩ :=
    lower_bound_sharpness_commutator_ball ht0 ht8
  exact not_eLpNorm_top_le_of_log_lower_bound C t ht0 ht8 hlog hg_meas hlow
    ((hC (sharpnessBump ht0) (sharpnessFun t) (sharpnessBump ht0).contDiff
      (sharpnessBump ht0).hasCompactSupport hb01 hb1 (fun y hy ↦ (hf_supp hy).1) hf_top).trans
      (mul_le_mul_of_nonneg_left hf_ind_le bot_le))

/-- **Sharpness witness for the $L^2$ Riesz–Hessian commutator at `r₀ = r₁`.**
In `ℝ³` (`r₀ = r₁ = 1`, `R = 2`), no constant `C` bounds the $L^\infty(B_1(0))$ norm of
`η R_{0,0}^{(2)} f - R_{0,0}^{(2)}(η f)` by `C ‖1_{\overline{B_2} \setminus B_1} f‖_{L^\infty}`. -/
theorem not_exists_uniform_linfty_commutator_bound_eq_radius :
    ¬ ∃ C : ℝ, ∀ (η f : EuclideanSpace ℝ (Fin 3) → ℝ),
      ContDiff ℝ ∞ η → HasCompactSupport η → (∀ y, 0 ≤ η y ∧ η y ≤ 1) →
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, η y = 1) →
      Function.support f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 → MemLp f ⊤ volume →
      ∀ (hf2 : MemLp f 2 volume) (hηf2 : MemLp (η * f) 2 volume),
        eLpNorm (fun x ↦ η x * rieszDoubleRealCLM (by norm_num) 0 0 2 (by norm_num) (by norm_num)
              (hf2.toLp f) x -
            rieszDoubleRealCLM (by norm_num) 0 0 2 (by norm_num) (by norm_num)
              (hηf2.toLp (η * f)) x) ⊤
          (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≤
          ENNReal.ofReal C * eLpNorm ((closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \
            ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator f) ⊤ volume := by
  rintro ⟨C, hC⟩; obtain ⟨t, ht0, ht8, hlog⟩ := exists_sharpness_radius C
  obtain ⟨hb01, hb1, hf_supp, hbf, hf_top, hf2, hf_ind_le, hg_meas, hlow⟩ :=
    lower_bound_sharpness_commutator_ball ht0 ht8
  set b := sharpnessBump ht0; set f := sharpnessFun t
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  have hηf2 : MemLp ((b : EuclideanSpace ℝ (Fin 3) → ℝ) * f) 2 volume := hbf ▸ MemLp.zero
  set T := rieszDoubleRealCLM (n := 3) (by norm_num) 0 0 2 (by norm_num) (by norm_num)
  have hest := (hC b f b.contDiff b.hasCompactSupport hb01 hb1 (fun y hy ↦ (hf_supp hy).1) hf_top
    hf2 hηf2).trans (mul_le_mul_of_nonneg_left hf_ind_le bot_le)
  have hzero_eq : hηf2.toLp ((b : EuclideanSpace ℝ (Fin 3) → ℝ) * f) = 0 :=
    Lp.ext (hηf2.coeFn_toLp.trans (hbf ▸ (Lp.coeFn_zero ℝ 2 volume).symm))
  have hf_eq : f = fun y ↦ (1 - b y) * f y := funext fun y ↦ by
    have := congrFun hbf y; simp only [Pi.mul_apply, Pi.zero_apply] at this; linarith
  rw [eLpNorm_congr_ae (show ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      b x * T (hf2.toLp f) x - T (hηf2.toLp ((b : EuclideanSpace ℝ (Fin 3) → ℝ) * f)) x =
        -newtonianHessianCommutator 3 b e₀ e₀ f x by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [ae_imp_of_ae_restrict (ae_rieszHessianLpL_two_eq_newtonianHessianKernelIntegral
        (n := 3) (by norm_num) e₀ e₀ zero_lt_one (by linarith : (1 : ℝ) < 1 + t)
        (by linarith : 1 + t ≤ 2) hf2 (ae_of_all _ fun y hy ↦
          Function.notMem_support.mp fun hm ↦ hy (hf_supp hm))),
      coeFn_rieszDoubleRealCLM (by norm_num) 0 0 2 (by norm_num) (by norm_num) (hf2.toLp f),
      Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))] with x hk hc hz hx_ball
    rw [hzero_eq, map_zero, hz, Pi.zero_apply, sub_zero, hb1 x hx_ball, one_mul, hc,
      ofRealCLM_compLpL_toLp hf2, hk hx_ball,
      newtonianHessianCommutator_eq_newtonianHessianKernelIntegral e₀ e₀ f (hb1 x hx_ball),
      ← hf_eq])] at hest
  exact not_eLpNorm_top_le_of_log_lower_bound C t ht0 ht8 hlog hg_meas hlow (by
    change eLpNorm (-newtonianHessianCommutator 3 b e₀ e₀ f) ⊤
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≤ ENNReal.ofReal C * 1 at hest
    rwa [eLpNorm_neg] at hest)
end Witnesses
end PaperLib.EllipticPDE
