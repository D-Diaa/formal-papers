/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.StokesOseenExterior.TorusTrigApprox

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.Fourier.GaussianWindow
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.SchwartzSpace.Prod
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Gaussian Windowing Limit for Torus-Space Trigonometric-Schwartz Polynomials

This module establishes the Gaussian-windowing transference estimates for periodic-in-time
trigonometric-Schwartz polynomials on $\mathbb{T}_{\mathcal{T}} \times E$, where $E$ is a
finite-dimensional real inner product space identified with a space-time inner product space $F$
via a measure-preserving inner-product-splitting equivalence $e : \mathbb{R} \times E
\simeq_L F$, together with the sharp (constant $1$) $L^q$ multiplier estimate on
$\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$ (under standard Lean axioms):

* `PaperLib.Analysis.windowTerm`, `PaperLib.Analysis.windowTerm_apply`,
  `PaperLib.Analysis.fourier_windowTerm`: Gaussian-windowed space-time Schwartz lift of a single
  temporal mode $k$ and its exact space-time Fourier transform.
* `PaperLib.Analysis.windowedPoly`, `PaperLib.Analysis.windowedPoly_apply`,
  `PaperLib.Analysis.lpNorm_windowedPoly_le`: windowed space-time Schwartz lift of a finite
  trigonometric-Schwartz polynomial and its $L^p(F)$ norm bound
  $\|G_\varepsilon\|_{L^p(F)} \le (1 + 2\mathcal{T}\varepsilon^{1/2})^{1/p}
  \|G\|_{L^p(\mathbb{T}_{\mathcal{T}} \times E)}$.
* `PaperLib.Analysis.integral_fourierInv_mul_conj`,
  `PaperLib.Analysis.integral_euclideanFourierMultiplierOp_mul_conj`: Plancherel-type pairing
  identity for bounded continuous Fourier multipliers on Schwartz spaces.
* `PaperLib.Analysis.gaussian_pair_integral_tendsto`: convergence of the windowed Fourier
  multiplier pairing to the spatial frequency pairing as $\varepsilon \to 0^+$.
* `PaperLib.Analysis.eLpNorm_torusSpaceMultiplierOp_torusTrigPoly_le`: sharp (constant $1$) $L^q$
  multiplier estimate on finite trigonometric-Schwartz polynomials over
  $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$.

## References

* K. de Leeuw, *On $L_p$ multipliers*, Ann. of Math. (2) **81** (1965), 364–379.
* A. Kleppner, *Multipliers on Abelian groups*, Math. Ann. **158** (1965), 11–34.
* R. E. Edwards and G. I. Gaudry, *Littlewood–Paley and Multiplier Theory*, Springer, 1977.
* J. Duoandikoetxea, *Fourier Analysis*, Grad. Stud. Math. **29**, AMS, 2000.
-/

public section

noncomputable section

namespace PaperLib.Analysis

open Filter MeasureTheory Set PaperLib.Analysis.Fourier PaperLib.Analysis.StokesOseenExterior
  TauCeti.PDE
open scoped ComplexConjugate ContDiff ENNReal FourierTransform NNReal RealInnerProductSpace
  SchwartzMap Topology

/-! ### General-Dimension Gaussian Window Terms and Space-Time Lifts -/

section GeneralGaussianWindowing

private def realGauss1D {a : ℝ} (ha : 0 < a) : 𝓢(ℝ, ℝ) :=
  SchwartzMap.postcompCLM Complex.reCLM
    (SchwartzMap.gaussian (V := ℝ) (b := ((Real.pi * a : ℝ) : ℂ))
      (by simpa [Complex.ofReal_re] using mul_pos Real.pi_pos ha))

private lemma realGauss1D_apply {a : ℝ} (ha : 0 < a) (t : ℝ) :
    realGauss1D ha t = Real.exp (-Real.pi * a * t ^ 2) := by
  change Complex.reCLM (SchwartzMap.gaussian (V := ℝ) (b := ((Real.pi * a : ℝ) : ℂ)) _ t) = _
  rw [SchwartzMap.gaussian_apply]
  have hnorm : ((‖t‖ : ℝ) : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) := by
    rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
  have hexp : -((Real.pi * a : ℝ) : ℂ) * ((‖t‖ : ℝ) : ℂ) ^ 2 =
      ((-Real.pi * a * t ^ 2 : ℝ) : ℂ) := by
    rw [hnorm]; push_cast; ring
  rw [hexp, ← Complex.ofReal_exp]
  exact Complex.ofReal_re _

private lemma fourier_realGauss1D_ofReal {a : ℝ} (ha : 0 < a) (τ : ℝ) :
    𝓕 (fun t : ℝ ↦ (realGauss1D ha t : ℂ)) τ =
      ((a ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi / a * τ ^ 2) : ℝ) : ℂ) := by
  have hfn : (fun t : ℝ ↦ (realGauss1D ha t : ℂ)) =
      fun t : ℝ ↦ Complex.exp (-Real.pi * (a : ℂ) * (t : ℂ) ^ 2) := by
    ext t
    rw [realGauss1D_apply, Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [hfn]
  have hf := congrFun (fourier_gaussian_pi (b := (a : ℂ)) (by simpa using ha)) τ
  rw [hf]
  have hcpow : (a : ℂ) ^ (1 / 2 : ℂ) = ((a ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h12, Complex.ofReal_cpow ha.le]
  have hcoeff : (1 : ℂ) / (a : ℂ) ^ (1 / 2 : ℂ) = ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [hcpow, Real.rpow_neg ha.le, Complex.ofReal_inv, one_div]
  have hexp : Complex.exp (-Real.pi / (a : ℂ) * (τ : ℂ) ^ 2) =
      ((Real.exp (-Real.pi / a * τ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hcoeff, hexp, Complex.ofReal_mul]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Gaussian-windowed space-time Schwartz lift of a single temporal Fourier mode $k \in \mathbb{Z}$
with spatial Schwartz profile $u \in \mathcal{S}(E, \mathbb{C})$ under a continuous linear
equivalence $e : \mathbb{R} \times E \simeq_L F$. -/
def windowTerm (e : (ℝ × E) ≃L[ℝ] F) (T : ℝ) {a : ℝ} (ha : 0 < a) (k : ℤ) (u : 𝓢(E, ℂ)) :
    𝓢(F, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm
    (SchwartzMap.prodSMul (realGauss1D ha) u)).cutoffExponential 1
    ((2 * Real.pi) • e ((k : ℝ) / T, 0)) 1

/-- Pointwise evaluation of `windowTerm` at `e (t, x)` when `e` splits the inner product as
$\langle e(t, x), e(s, y) \rangle = t s + \langle x, y \rangle$. -/
theorem windowTerm_apply (e : (ℝ × E) ≃L[ℝ] F)
    (he_inner : ∀ (t s : ℝ) (x y : E), inner ℝ (e (t, x)) (e (s, y)) = t * s + inner ℝ x y)
    (T : ℝ) {a : ℝ} (ha : 0 < a) (k : ℤ) (u : 𝓢(E, ℂ)) (t : ℝ) (x : E) :
    windowTerm e T ha k u (e (t, x)) =
      (fourier k (t : AddCircle T) : ℂ) * ((Real.exp (-Real.pi * a * t ^ 2) : ℝ) : ℂ) * u x := by
  unfold windowTerm
  rw [SchwartzMap.cutoffExponential_apply _ one_ne_zero]
  have hsymm : e.symm (e (t, x)) = (t, x) := e.symm_apply_apply (t, x)
  simp only [one_smul, smul_eq_mul, mul_one, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, hsymm, SchwartzMap.prodSMul_apply, realGauss1D_apply, Complex.real_smul]
  have hinner : ⟪e (t, x), (2 * Real.pi) • e ((k : ℝ) / T, 0)⟫ =
      2 * Real.pi * ((k : ℝ) / T) * t := by
    rw [real_inner_smul_right, he_inner, inner_zero_right, add_zero]
    ring
  rw [hinner, fourier_coe_apply]
  have hexp : ((2 * Real.pi * ((k : ℝ) / T) * t : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (T : ℂ) := by
    push_cast; ring
  rw [hexp]
  ring

/-- Exact space-time Fourier transform of `windowTerm` at `e (τ, ξ)`. -/
theorem fourier_windowTerm [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : (ℝ × E) ≃L[ℝ] F)
    (he_inner : ∀ (t s : ℝ) (x y : E), inner ℝ (e (t, x)) (e (s, y)) = t * s + inner ℝ x y)
    (he_mp : MeasurePreserving e ((volume : Measure ℝ).prod (volume : Measure E))
      (volume : Measure F))
    (T : ℝ) {a : ℝ} (ha : 0 < a) (k : ℤ) (u : 𝓢(E, ℂ)) (τ : ℝ) (ξ : E) :
    𝓕 (windowTerm e T ha k u) (e (τ, ξ)) =
      ((a ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi / a * (τ - (k : ℝ) / T) ^ 2) : ℝ) : ℂ) *
        𝓕 u ξ := by
  let base : 𝓢(F, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm
      (SchwartzMap.prodSMul (realGauss1D ha) u)
  change 𝓕 (base.cutoffExponential 1
      ((2 * Real.pi) • e ((k : ℝ) / T, 0)) 1) (e (τ, ξ)) = _
  rw [SchwartzMap.fourier_cutoffExponential base one_ne_zero]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  simp only [one_pow, abs_one, inv_one, one_smul, smul_eq_mul, mul_one,
    smul_smul, inv_mul_cancel₀ h2pi]
  have hsub : e (τ, ξ) - e ((k : ℝ) / T, 0) = e (τ - (k : ℝ) / T, ξ) := by
    rw [← map_sub]; simp
  rw [hsub, SchwartzMap.fourier_coe, Real.fourier_eq]
  rw [← he_mp.integral_comp e.toHomeomorph.isOpenEmbedding.measurableEmbedding]
  have hprod : (fun q : ℝ × E ↦
        Real.fourierChar (-⟪e q, e (τ - (k : ℝ) / T, ξ)⟫) • base (e q)) =
      fun q : ℝ × E ↦
        ((Real.fourierChar (-inner ℝ q.1 (τ - (k : ℝ) / T)) : ℂ) * (realGauss1D ha q.1 : ℂ)) *
          ((Real.fourierChar (-inner ℝ q.2 ξ) : ℂ) * u q.2) := by
    ext ⟨t, x⟩
    have hsymm : e.symm (e (t, x)) = (t, x) := e.symm_apply_apply (t, x)
    simp only [base, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      Function.comp_apply, hsymm, SchwartzMap.prodSMul_apply, Complex.real_smul, Circle.smul_def,
      smul_eq_mul, he_inner, neg_add, Real.fourierChar.map_add_eq_mul, Circle.coe_mul]
    have h1 : inner ℝ t (τ - (k : ℝ) / T) = t * (τ - (k : ℝ) / T) := by
      simp [RCLike.inner_apply, mul_comm]
    rw [h1]; ring
  rw [hprod, MeasureTheory.integral_prod_mul
    (f := fun t : ℝ ↦ (Real.fourierChar (-inner ℝ t (τ - (k : ℝ) / T)) : ℂ) *
      (realGauss1D ha t : ℂ))
    (g := fun x : E ↦ (Real.fourierChar (-inner ℝ x ξ) : ℂ) * u x)]
  have h1 : (∫ t : ℝ, (Real.fourierChar (-inner ℝ t (τ - (k : ℝ) / T)) : ℂ) *
        (realGauss1D ha t : ℂ)) =
      𝓕 (fun t : ℝ ↦ (realGauss1D ha t : ℂ)) (τ - (k : ℝ) / T) := by
    rw [Real.fourier_eq]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp [Circle.smul_def]
  have h2 : (∫ x : E, (Real.fourierChar (-inner ℝ x ξ) : ℂ) * u x) = 𝓕 u ξ := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [Circle.smul_def]
  rw [h1, h2, fourier_realGauss1D_ofReal ha]

/-- Gaussian-windowed space-time Schwartz lift of a finite trigonometric-Schwartz polynomial
$G(t, x) = \sum_{k \in K} e_k(t)\,\varphi_k(x)$ on $\mathbb{T}_{\mathcal{T}} \times E$. -/
def windowedPoly (e : (ℝ × E) ≃L[ℝ] F) (T : ℝ) {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (K : Finset ℤ) (φ : ℤ → 𝓢(E, ℂ)) : 𝓢(F, ℂ) :=
  ((ε ^ (1 / (2 * p) : ℝ) : ℝ) : ℂ) • ∑ k ∈ K, windowTerm e T (div_pos hε hp) k (φ k)

/-- Pointwise evaluation of `windowedPoly` at `e (t, x)`. -/
theorem windowedPoly_apply (e : (ℝ × E) ≃L[ℝ] F)
    (he_inner : ∀ (t s : ℝ) (x y : E), inner ℝ (e (t, x)) (e (s, y)) = t * s + inner ℝ x y)
    (T : ℝ) {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (K : Finset ℤ) (φ : ℤ → 𝓢(E, ℂ)) (t : ℝ) (x : E) :
    windowedPoly e T hε hp K φ (e (t, x)) =
      ((ε ^ (1 / (2 * p) : ℝ) * Real.exp (-Real.pi * (ε / p) * t ^ 2) : ℝ) : ℂ) *
        ∑ k ∈ K, (fourier k (t : AddCircle T) : ℂ) * φ k x := by
  unfold windowedPoly
  rw [smul_apply, sum_apply, smul_eq_mul]
  simp_rw [windowTerm_apply e he_inner]
  rw [Complex.ofReal_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- $L^p(F)$ norm bound for the Gaussian-windowed Schwartz lift `windowedPoly` in terms of the
$L^p(\mathbb{T}_{\mathcal{T}} \times E)$ norm of the trigonometric-Schwartz polynomial. -/
theorem lpNorm_windowedPoly_le [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : (ℝ × E) ≃L[ℝ] F)
    (he_inner : ∀ (t s : ℝ) (x y : E), inner ℝ (e (t, x)) (e (s, y)) = t * s + inner ℝ x y)
    (he_mp : MeasurePreserving e ((volume : Measure ℝ).prod (volume : Measure E))
      (volume : Measure F))
    (T : ℝ) [hT : Fact (0 < T)] {ε p : ℝ} (hε : 0 < ε) (hp : 1 ≤ p)
    (K : Finset ℤ) (φ : ℤ → 𝓢(E, ℂ)) :
    lpNorm (windowedPoly e T hε (zero_lt_one.trans_le hp) K φ) (ENNReal.ofReal p) volume ≤
      (1 + 2 * T * ε ^ (1 / 2 : ℝ)) ^ (1 / p) *
        lpNorm (fun q : AddCircle T × E ↦ ∑ k ∈ K, (fourier k q.1 : ℂ) * φ k q.2)
          (ENNReal.ofReal p) ((@AddCircle.haarAddCircle T _).prod (volume : Measure E)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hpt : ENNReal.ofReal p ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  let μ : Measure (AddCircle T × E) := (@AddCircle.haarAddCircle T _).prod (volume : Measure E)
  let U := windowedPoly e T hε hp_pos K φ
  let G : AddCircle T × E → ℂ := fun q ↦ ∑ k ∈ K, (fourier k q.1 : ℂ) * φ k q.2
  have hU_mem : MemLp (U : F → ℂ) (ENNReal.ofReal p) volume :=
    U.memLp (ENNReal.ofReal p) volume
  have hG_cont : Continuous G :=
    continuous_finsetSum K fun k _ ↦
      ((fourier k).continuous.comp continuous_fst).mul ((φ k).continuous.comp continuous_snd)
  have hG_mem : MemLp G (ENNReal.ofReal p) μ := by
    refine memLp_finsetSum K fun k _ ↦ ?_
    have hsnd : MeasurePreserving (Prod.snd : AddCircle T × E → E) μ volume :=
      MeasureTheory.measurePreserving_snd
    have hφ : MemLp (fun q : AddCircle T × E ↦ φ k q.2) (ENNReal.ofReal p) μ :=
      ((φ k).memLp (ENNReal.ofReal p) volume).comp_measurePreserving hsnd
    refine hφ.norm.mono'
      ((((fourier k).continuous.comp continuous_fst).mul
        ((φ k).continuous.comp continuous_snd)).aestronglyMeasurable)
      (Eventually.of_forall fun q ↦ ?_)
    rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
  rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hpt hU_mem.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal hp0 hpt hG_mem.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le, ← one_div]
  have hnorm_pt (t : ℝ) (x : E) :
      ‖U (e (t, x))‖ ^ p = gaussianWeight ε t * ‖G ((t : AddCircle T), x)‖ ^ p := by
    rw [windowedPoly_apply e he_inner, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity),
      Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      ← Real.rpow_mul hε.le, ← Real.exp_mul]
    have h1 : 1 / (2 * p) * p = 1 / 2 := by field_simp
    have h2 : -Real.pi * (ε / p) * t ^ 2 * p = -Real.pi * ε * t ^ 2 := by field_simp
    rw [h1, h2]
    rfl
  have hU_int : Integrable (fun v : F ↦ ‖U v‖ ^ p) volume := by
    simpa [ENNReal.toReal_ofReal hp_pos.le] using hU_mem.integrable_norm_rpow hp0 hpt
  have hprod_int : Integrable (fun q : ℝ × E ↦
      gaussianWeight ε q.1 * ‖G ((q.1 : AddCircle T), q.2)‖ ^ p) (volume.prod volume) := by
    have h1 := he_mp.integrable_comp_emb
      e.toHomeomorph.isOpenEmbedding.measurableEmbedding |>.mpr hU_int
    refine h1.congr (Eventually.of_forall fun ⟨t, x⟩ ↦ ?_)
    exact hnorm_pt t x
  let f : ℝ → ℝ := fun t ↦ ∫ x : E, ‖G ((t : AddCircle T), x)‖ ^ p
  have hI_eq : (∫ v : F, ‖U v‖ ^ p) = ∫ t : ℝ, gaussianWeight ε t * f t := by
    rw [← he_mp.integral_comp e.toHomeomorph.isOpenEmbedding.measurableEmbedding]
    have hcongr : (fun q : ℝ × E ↦ ‖U (e q)‖ ^ p) =
        fun q : ℝ × E ↦ gaussianWeight ε q.1 * ‖G ((q.1 : AddCircle T), q.2)‖ ^ p := by
      ext ⟨t, x⟩; exact hnorm_pt t x
    rw [hcongr, integral_prod _ hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only [f]
    exact integral_const_mul _ _
  have hf_nn : ∀ t, 0 ≤ f t := fun t ↦ integral_nonneg fun x ↦ by positivity
  have hf_per : Function.Periodic f T := fun t ↦ by
    dsimp only [f]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    rw [AddCircle.coe_add_period]
  have hf_cont : Continuous f := by
    let B : E → ℝ := fun x ↦ (∑ k ∈ K, ‖φ k x‖) ^ p
    have hB_mem : MemLp (fun x : E ↦ ∑ k ∈ K, ‖φ k x‖) (ENNReal.ofReal p) volume :=
      memLp_finsetSum K fun k _ ↦ ((φ k).memLp (ENNReal.ofReal p) volume).norm
    have hB_int : Integrable B volume := by
      refine (hB_mem.integrable_norm_rpow hp0 hpt).congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only [B]
      rw [ENNReal.toReal_ofReal hp_pos.le,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    refine continuous_of_dominated (bound := B)
      (fun t ↦ ((hG_cont.comp (continuous_const.prodMk continuous_id)).norm.rpow_const
        fun _ ↦ Or.inr hp_pos.le).aestronglyMeasurable)
      (fun t ↦ Eventually.of_forall fun x ↦ ?_) hB_int
      (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (by positivity)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
      dsimp only [G]
      calc ‖∑ k ∈ K, (fourier k (t : AddCircle T) : ℂ) * φ k x‖
          ≤ ∑ k ∈ K, ‖(fourier k (t : AddCircle T) : ℂ) * φ k x‖ := norm_sum_le _ _
        _ = ∑ k ∈ K, ‖φ k x‖ := Finset.sum_congr rfl fun k _ ↦ by
            rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
    · exact ((hG_cont.comp ((AddCircle.continuous_mk' T).prodMk continuous_const)).norm.rpow_const
        fun _ ↦ Or.inr hp_pos.le)
  have hper_le := integral_gaussianWeight_mul_periodic_le hT.out hε hf_cont hf_per hf_nn
  let fBar : AddCircle T → ℝ := fun s ↦ ∫ x : E, ‖G (s, x)‖ ^ p
  have hf_int_eq : (∫ s in (0 : ℝ)..T, f s) = T * ∫ q, ‖G q‖ ^ p ∂μ := by
    have h0 : (∫ s in (0 : ℝ)..T, f s) = ∫ s : AddCircle T, fBar s ∂volume := by
      simpa only [zero_add] using AddCircle.intervalIntegral_preimage T 0 fBar
    have hhaar : (∫ s : AddCircle T, fBar s ∂(@AddCircle.haarAddCircle T _)) =
        T⁻¹ * ∫ s : AddCircle T, fBar s ∂volume := by
      simpa [smul_eq_mul] using AddCircle.integral_haarAddCircle (T := T) (f := fBar)
    have hG_int : Integrable (fun q ↦ ‖G q‖ ^ p) μ := by
      simpa [ENNReal.toReal_ofReal hp_pos.le] using hG_mem.integrable_norm_rpow hp0 hpt
    have hprod_G : (∫ q, ‖G q‖ ^ p ∂μ) =
        ∫ s : AddCircle T, fBar s ∂(@AddCircle.haarAddCircle T _) :=
      integral_prod _ hG_int
    rw [hprod_G, hhaar, h0, mul_inv_cancel_left₀ hT.out.ne']
  have hI_le : (∫ v : F, ‖U v‖ ^ p) ≤
      (1 + 2 * T * ε ^ (1 / 2 : ℝ)) * ∫ q, ‖G q‖ ^ p ∂μ := by
    rw [hI_eq]
    calc ∫ t : ℝ, gaussianWeight ε t * f t
        ≤ (1 / T + 2 * ε ^ (1 / 2 : ℝ)) * ∫ s in (0 : ℝ)..T, f s := hper_le
      _ = (1 / T + 2 * ε ^ (1 / 2 : ℝ)) * (T * ∫ q, ‖G q‖ ^ p ∂μ) := by rw [hf_int_eq]
      _ = (1 + 2 * T * ε ^ (1 / 2 : ℝ)) * ∫ q, ‖G q‖ ^ p ∂μ := by
          have hTne : T ≠ 0 := hT.out.ne'
          field_simp
  have hnn_int : 0 ≤ ∫ v : F, ‖U v‖ ^ p := integral_nonneg fun _ ↦ by positivity
  have hnn_G : 0 ≤ ∫ q, ‖G q‖ ^ p ∂μ := integral_nonneg fun _ ↦ by positivity
  have hnn_c : 0 ≤ 1 + 2 * T * ε ^ (1 / 2 : ℝ) := by
    have := hT.out; positivity
  calc (∫ v : F, ‖U v‖ ^ p) ^ (1 / p)
      ≤ ((1 + 2 * T * ε ^ (1 / 2 : ℝ)) * ∫ q, ‖G q‖ ^ p ∂μ) ^ (1 / p) :=
        Real.rpow_le_rpow hnn_int hI_le (by positivity)
    _ = (1 + 2 * T * ε ^ (1 / 2 : ℝ)) ^ (1 / p) * (∫ q, ‖G q‖ ^ p ∂μ) ^ (1 / p) :=
        Real.mul_rpow hnn_c hnn_G

private lemma integrable_mul_norm_fourier [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (u v : 𝓢(E, ℂ)) {C : ℝ} (hC : 0 ≤ C) :
    Integrable (fun ξ : E ↦ C * ‖𝓕 u ξ‖ * ‖𝓕 v ξ‖) volume := by
  let K : ℝ := SchwartzMap.seminorm ℂ 0 0 (𝓕 v)
  have hK (ξ : E) : ‖𝓕 v ξ‖ ≤ K := by
    simpa [K] using SchwartzMap.le_seminorm ℂ 0 0 (𝓕 v) ξ
  refine ((𝓕 u).integrable.norm.const_mul (C * max K 0)).mono'
    ((continuous_const.mul (𝓕 u).continuous.norm).mul (𝓕 v).continuous.norm).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hle : ‖𝓕 v ξ‖ ≤ max K 0 := (hK ξ).trans (le_max_left _ _)
  calc C * ‖𝓕 u ξ‖ * ‖𝓕 v ξ‖
      ≤ C * ‖𝓕 u ξ‖ * max K 0 := by gcongr
    _ = C * max K 0 * ‖𝓕 u ξ‖ := by ring

/-- Plancherel-type pairing identity for a continuous bounded Fourier multiplier on a
finite-dimensional real inner product space $F$:
$\int_F \mathcal{F}^{-1}[M \widehat{u}](x)\,\overline{v(x)}\,dx =
\int_F M(\zeta)\,\widehat{u}(\zeta)\,\overline{\widehat{v}(\zeta)}\,d\zeta$. -/
theorem integral_fourierInv_mul_conj [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {M : F → ℂ} {C_M : ℝ} (hM_cont : Continuous M) (hM_bdd : ∀ ζ, ‖M ζ‖ ≤ C_M)
    (u v : 𝓢(F, ℂ)) :
    (∫ x : F, 𝓕⁻ (fun ζ ↦ M ζ * 𝓕 u ζ) x * conj (v x)) =
      ∫ ζ : F, M ζ * 𝓕 u ζ * conj (𝓕 v ζ) := by
  have hC_nn : 0 ≤ C_M := (norm_nonneg (M 0)).trans (hM_bdd 0)
  have hprod_int : Integrable (fun p : F × F ↦
      Real.fourierChar (inner ℝ p.2 p.1) • (M p.2 * 𝓕 u p.2 * conj (v p.1)))
      (volume.prod volume) := by
    have hdom : Integrable (fun p : F × F ↦ ‖v p.1‖ * (C_M * ‖𝓕 u p.2‖)) (volume.prod volume) :=
      v.integrable.norm.mul_prod ((𝓕 u).integrable.norm.const_mul C_M)
    have hchar : Continuous (fun p : F × F ↦ Real.fourierChar (inner ℝ p.2 p.1)) :=
      Real.continuous_fourierChar.comp (continuous_snd.inner continuous_fst)
    have hcont : Continuous (fun p : F × F ↦
        Real.fourierChar (inner ℝ p.2 p.1) • (M p.2 * 𝓕 u p.2 * conj (v p.1))) :=
      hchar.smul (((hM_cont.comp continuous_snd).mul
        ((𝓕 u).continuous.comp continuous_snd)).mul
        (Complex.continuous_conj.comp (v.continuous.comp continuous_fst)))
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ⟨x, ζ⟩ ↦ ?_)
    dsimp only
    simp only [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, RCLike.norm_conj]
    calc ‖M ζ‖ * ‖𝓕 u ζ‖ * ‖v x‖
        ≤ C_M * ‖𝓕 u ζ‖ * ‖v x‖ := by gcongr; exact hM_bdd ζ
      _ = ‖v x‖ * (C_M * ‖𝓕 u ζ‖) := by ring
  have hlhs : (∫ x : F, 𝓕⁻ (fun ζ ↦ M ζ * 𝓕 u ζ) x * conj (v x)) =
      ∫ x : F, ∫ ζ : F, Real.fourierChar (inner ℝ ζ x) • (M ζ * 𝓕 u ζ * conj (v x)) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.fourierInv_eq, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
    dsimp only
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  rw [hlhs, integral_integral_swap hprod_int]
  refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
  dsimp only
  have hinner_eq : (∫ x : F, Real.fourierChar (inner ℝ ζ x) • (M ζ * 𝓕 u ζ * conj (v x))) =
      (M ζ * 𝓕 u ζ) * ∫ x : F, Real.fourierChar (inner ℝ ζ x) • conj (v x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  rw [hinner_eq]
  congr 1
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, map_mul, real_inner_comm]
  congr 1
  rw [← Circle.coe_inv_eq_conj, Real.fourierChar.map_neg_eq_inv, inv_inv]

/-- Plancherel-type pairing identity for `euclideanFourierMultiplierOp` on
`EuclideanSpace ℝ (Fin d)` for any dimension $d \in \mathbb{N}$. -/
theorem integral_euclideanFourierMultiplierOp_mul_conj {d : ℕ}
    {M : EuclideanSpace ℝ (Fin d) → ℂ} {C_M : ℝ}
    (hM_cont : Continuous M) (hM_bdd : ∀ ζ, ‖M ζ‖ ≤ C_M)
    (u v : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (∫ x : EuclideanSpace ℝ (Fin d), euclideanFourierMultiplierOp M u x * conj (v x)) =
      ∫ ζ : EuclideanSpace ℝ (Fin d), M ζ * 𝓕 u ζ * conj (𝓕 v ζ) := by
  simp_rw [euclideanFourierMultiplierOp_apply]
  exact integral_fourierInv_mul_conj hM_cont hM_bdd u v

/-- Convergence of the Gaussian-windowed Fourier multiplier pairing on $F$ to the frequency-sliced
spatial pairing on $E$ as $\varepsilon = (n + 1)^{-1} \to 0^+$. -/
theorem gaussian_pair_integral_tendsto
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : (ℝ × E) ≃L[ℝ] F)
    (he_inner : ∀ (t s : ℝ) (x y : E), inner ℝ (e (t, x)) (e (s, y)) = t * s + inner ℝ x y)
    (he_mp : MeasurePreserving e ((volume : Measure ℝ).prod (volume : Measure E))
      (volume : Measure F))
    (T : ℝ) [hT : Fact (0 < T)] {q : ℝ} (hq : 1 < q) {M : F → ℂ} {C_M : ℝ}
    (hM_cont : Continuous M) (hM_bdd : ∀ ζ, ‖M ζ‖ ≤ C_M)
    (k ℓ : ℤ) (u v : 𝓢(E, ℂ)) :
    let q' := Real.conjExponent q
    let hq_pos : 0 < q := zero_lt_one.trans hq
    let hq'_pos : 0 < q' :=
      zero_lt_one.trans ((Real.holderConjugate_iff_eq_conjExponent hq).2 rfl).symm.lt
    Tendsto (fun n : ℕ ↦
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      let hε : 0 < ε := by positivity
      ∫ ζ : F,
        M ζ * (((ε ^ (1 / (2 * q) : ℝ) : ℝ) : ℂ) *
          𝓕 (windowTerm e T (div_pos hε hq_pos) k u) ζ) *
          conj (((ε ^ (1 / (2 * q') : ℝ) : ℝ) : ℂ) *
            𝓕 (windowTerm e T (div_pos hε hq'_pos) ℓ v) ζ))
      atTop
      (𝓝 (if k = ℓ then
        ∫ ξ : E, M (e ((k : ℝ) / T, ξ)) * 𝓕 u ξ * conj (𝓕 v ξ)
      else 0)) := by
  intro q' hq_pos hq'_pos
  have hqq' : q.HolderConjugate q' := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  have hqq'_sum : q + q' = q * q' := by
    have hinv := hqq'.inv_add_inv_eq_one
    have hq0 : q ≠ 0 := hq_pos.ne'
    have hq'0 : q' ≠ 0 := hq'_pos.ne'
    field_simp at hinv
    linarith
  have hqq'_pos : 0 < q * q' := mul_pos hq_pos hq'_pos
  have hC_nn : 0 ≤ C_M := (norm_nonneg (M 0)).trans (hM_bdd 0)
  let α : ℝ := (k : ℝ) / T
  let β : ℝ := (ℓ : ℝ) / T
  let c : ℝ := (q * α + q' * β) / (q * q')
  have hsq (τ : ℝ) : q * (τ - α) ^ 2 + q' * (τ - β) ^ 2 =
      (q * q') * (τ - c) ^ 2 + (α - β) ^ 2 := by
    dsimp only [c]
    have hne : q * q' ≠ 0 := hqq'_pos.ne'
    field_simp
    linear_combination (q * q' * τ ^ 2 - q * α ^ 2 - q' * β ^ 2) * hqq'_sum
  have hrew (n : ℕ) :
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      let hε : 0 < ε := by positivity
      let σ : ℝ := (ε / (q * q')) ^ (1 / 2 : ℝ)
      (∫ ζ : F,
        M ζ * (((ε ^ (1 / (2 * q) : ℝ) : ℝ) : ℂ) *
          𝓕 (windowTerm e T (div_pos hε hq_pos) k u) ζ) *
          conj (((ε ^ (1 / (2 * q') : ℝ) : ℝ) : ℂ) *
            𝓕 (windowTerm e T (div_pos hε hq'_pos) ℓ v) ζ)) =
      ((Real.exp (-Real.pi * (α - β) ^ 2 / ε) : ℝ) : ℂ) *
        ∫ p : ℝ × E,
          ((Real.exp (-Real.pi * p.1 ^ 2) : ℝ) : ℂ) *
            M (e (σ * p.1 + c, p.2)) * 𝓕 u p.2 * conj (𝓕 v p.2) := by
    intro ε hε σ
    have hσ_pos : 0 < σ := Real.rpow_pos_of_pos (div_pos hε hqq'_pos) _
    have hσ_sq : σ ^ 2 = ε / (q * q') := by
      dsimp only [σ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hε hqq'_pos).le]
      norm_num
    have hpref : ε ^ (1 / (2 * q) : ℝ) * (ε / q) ^ (-(1 / 2 : ℝ)) *
        (ε ^ (1 / (2 * q') : ℝ) * (ε / q') ^ (-(1 / 2 : ℝ))) = σ⁻¹ := by
      have h1 : ε ^ (1 / (2 * q) : ℝ) * ε ^ (1 / (2 * q') : ℝ) = ε ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hε]
        congr 1
        have hinv := hqq'.inv_add_inv_eq_one
        have hq0 : q ≠ 0 := hq_pos.ne'
        have hq'0 : q' ≠ 0 := hq'_pos.ne'
        field_simp at hinv ⊢
        linarith
      have h2 : (ε / q) ^ (-(1 / 2 : ℝ)) * (ε / q') ^ (-(1 / 2 : ℝ)) =
          ε ^ (-1 : ℝ) * (q * q') ^ (1 / 2 : ℝ) := by
        rw [Real.div_rpow hε.le hq_pos.le, Real.div_rpow hε.le hq'_pos.le,
          Real.rpow_neg hq_pos.le, Real.rpow_neg hq'_pos.le,
          div_inv_eq_mul, div_inv_eq_mul, Real.mul_rpow hq_pos.le hq'_pos.le]
        have he : ε ^ (-(1 / 2 : ℝ)) * ε ^ (-(1 / 2 : ℝ)) = ε ^ (-1 : ℝ) := by
          rw [← Real.rpow_add hε]; norm_num
        calc ε ^ (-(1 / 2 : ℝ)) * q ^ (1 / 2 : ℝ) * (ε ^ (-(1 / 2 : ℝ)) * q' ^ (1 / 2 : ℝ))
            = (ε ^ (-(1 / 2 : ℝ)) * ε ^ (-(1 / 2 : ℝ))) *
                (q ^ (1 / 2 : ℝ) * q' ^ (1 / 2 : ℝ)) := by ring
          _ = ε ^ (-1 : ℝ) * (q ^ (1 / 2 : ℝ) * q' ^ (1 / 2 : ℝ)) := by rw [he]
      have h3 : ε ^ (1 / 2 : ℝ) * ε ^ (-1 : ℝ) = ε ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hε]; norm_num
      have h4 : σ⁻¹ = ε ^ (-(1 / 2 : ℝ)) * (q * q') ^ (1 / 2 : ℝ) := by
        dsimp only [σ]
        rw [← Real.rpow_neg (div_pos hε hqq'_pos).le, Real.div_rpow hε.le hqq'_pos.le,
          Real.rpow_neg hqq'_pos.le, div_inv_eq_mul]
      calc ε ^ (1 / (2 * q) : ℝ) * (ε / q) ^ (-(1 / 2 : ℝ)) *
            (ε ^ (1 / (2 * q') : ℝ) * (ε / q') ^ (-(1 / 2 : ℝ)))
          = (ε ^ (1 / (2 * q) : ℝ) * ε ^ (1 / (2 * q') : ℝ)) *
              ((ε / q) ^ (-(1 / 2 : ℝ)) * (ε / q') ^ (-(1 / 2 : ℝ))) := by ring
        _ = ε ^ (1 / 2 : ℝ) * (ε ^ (-1 : ℝ) * (q * q') ^ (1 / 2 : ℝ)) := by rw [h1, h2]
        _ = (ε ^ (1 / 2 : ℝ) * ε ^ (-1 : ℝ)) * (q * q') ^ (1 / 2 : ℝ) := by ring
        _ = ε ^ (-(1 / 2 : ℝ)) * (q * q') ^ (1 / 2 : ℝ) := by rw [h3]
        _ = σ⁻¹ := h4.symm
    rw [← he_mp.integral_comp e.toHomeomorph.isOpenEmbedding.measurableEmbedding]
    have hpt (τ : ℝ) (ξ : E) :
        M (e (τ, ξ)) *
          (((ε ^ (1 / (2 * q) : ℝ) : ℝ) : ℂ) *
            𝓕 (windowTerm e T (div_pos hε hq_pos) k u) (e (τ, ξ))) *
          conj (((ε ^ (1 / (2 * q') : ℝ) : ℝ) : ℂ) *
            𝓕 (windowTerm e T (div_pos hε hq'_pos) ℓ v) (e (τ, ξ))) =
        ((Real.exp (-Real.pi * (α - β) ^ 2 / ε) : ℝ) : ℂ) *
          (((σ⁻¹ : ℝ) : ℂ) *
            (((Real.exp (-Real.pi * ((τ - c) / σ) ^ 2) : ℝ) : ℂ) *
              M (e (τ, ξ)) * 𝓕 u ξ * conj (𝓕 v ξ))) := by
      rw [fourier_windowTerm e he_inner he_mp, fourier_windowTerm e he_inner he_mp,
        map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
      have hexp_eq :
          Real.exp (-Real.pi / (ε / q) * (τ - α) ^ 2) *
            Real.exp (-Real.pi / (ε / q') * (τ - β) ^ 2) =
          Real.exp (-Real.pi * (α - β) ^ 2 / ε) *
            Real.exp (-Real.pi * ((τ - c) / σ) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        have hσ2 : σ ^ 2 = ε / (q * q') := hσ_sq
        have hq0 : q ≠ 0 := hq_pos.ne'
        have hq'0 : q' ≠ 0 := hq'_pos.ne'
        have hε0 : ε ≠ 0 := hε.ne'
        have hσ0 : σ ≠ 0 := hσ_pos.ne'
        have hcomb : -Real.pi / (ε / q) * (τ - α) ^ 2 + -Real.pi / (ε / q') * (τ - β) ^ 2 =
            -(Real.pi / ε) * (q * (τ - α) ^ 2 + q' * (τ - β) ^ 2) := by
          field_simp; ring
        rw [hcomb, hsq τ, div_pow, hσ2]
        field_simp
        ring
      have hreal :
          (ε ^ (1 / (2 * q) : ℝ) * ((ε / q) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-Real.pi / (ε / q) * (τ - α) ^ 2))) *
            (ε ^ (1 / (2 * q') : ℝ) * ((ε / q') ^ (-(1 / 2 : ℝ)) *
              Real.exp (-Real.pi / (ε / q') * (τ - β) ^ 2))) =
          Real.exp (-Real.pi * (α - β) ^ 2 / ε) *
            (σ⁻¹ * Real.exp (-Real.pi * ((τ - c) / σ) ^ 2)) := by
        calc _ = (ε ^ (1 / (2 * q) : ℝ) * (ε / q) ^ (-(1 / 2 : ℝ)) *
                  (ε ^ (1 / (2 * q') : ℝ) * (ε / q') ^ (-(1 / 2 : ℝ)))) *
                (Real.exp (-Real.pi / (ε / q) * (τ - α) ^ 2) *
                  Real.exp (-Real.pi / (ε / q') * (τ - β) ^ 2)) := by ring
          _ = σ⁻¹ * (Real.exp (-Real.pi * (α - β) ^ 2 / ε) *
                Real.exp (-Real.pi * ((τ - c) / σ) ^ 2)) := by rw [hpref, hexp_eq]
          _ = _ := by ring
      have hC := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
      dsimp only [α, β] at hC
      simp only [Complex.ofReal_mul] at hC ⊢
      linear_combination (M (e (τ, ξ)) * 𝓕 u ξ * conj (𝓕 v ξ)) * hC
    have hcongr : (fun p : ℝ × E ↦
        M (e p) *
          (((ε ^ (1 / (2 * q) : ℝ) : ℝ) : ℂ) *
            𝓕 (windowTerm e T (div_pos hε hq_pos) k u) (e p)) *
          conj (((ε ^ (1 / (2 * q') : ℝ) : ℝ) : ℂ) *
            𝓕 (windowTerm e T (div_pos hε hq'_pos) ℓ v) (e p))) =
        fun p : ℝ × E ↦
          ((Real.exp (-Real.pi * (α - β) ^ 2 / ε) : ℝ) : ℂ) *
            (((σ⁻¹ : ℝ) : ℂ) *
              (((Real.exp (-Real.pi * ((p.1 - c) / σ) ^ 2) : ℝ) : ℂ) *
                M (e (p.1, p.2)) * 𝓕 u p.2 * conj (𝓕 v p.2))) := by
      ext ⟨τ, ξ⟩; exact hpt τ ξ
    rw [hcongr, integral_const_mul]
    congr 1
    have h2_int : Integrable (fun ξ : E ↦ C_M * ‖𝓕 u ξ‖ * ‖𝓕 v ξ‖) volume :=
      integrable_mul_norm_fourier u v hC_nn
    have hG_int : Integrable (fun p : ℝ × E ↦
        ((Real.exp (-Real.pi * ((p.1 - c) / σ) ^ 2) : ℝ) : ℂ) *
          M (e (p.1, p.2)) * 𝓕 u p.2 * conj (𝓕 v p.2)) (volume.prod volume) := by
      have h1 : Integrable (fun τ : ℝ ↦ Real.exp (-Real.pi * ((τ - c) / σ) ^ 2)) volume := by
        have hcomp :=
          (integrable_exp_neg_mul_sq Real.pi_pos).comp_mul_left' (inv_ne_zero hσ_pos.ne')
        have hshift := hcomp.comp_sub_right c
        refine hshift.congr (Eventually.of_forall fun τ ↦ ?_)
        simp only [div_eq_inv_mul]
      have hcont : Continuous (fun p : ℝ × E ↦
          ((Real.exp (-Real.pi * ((p.1 - c) / σ) ^ 2) : ℝ) : ℂ) *
            M (e (p.1, p.2)) * 𝓕 u p.2 * conj (𝓕 v p.2)) := by
        refine (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (((continuous_fst.sub continuous_const).div_const σ).pow 2)))).mul
          (hM_cont.comp e.continuous)).mul
          ((𝓕 u).continuous.comp continuous_snd)).mul
          (Complex.continuous_conj.comp ((𝓕 v).continuous.comp continuous_snd))
      refine (h1.mul_prod h2_int).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun ⟨τ, ξ⟩ ↦ ?_)
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        RCLike.norm_conj]
      have hM_le := hM_bdd (e (τ, ξ))
      calc Real.exp (-Real.pi * ((τ - c) / σ) ^ 2) * ‖M (e (τ, ξ))‖ *
            ‖𝓕 u ξ‖ * ‖𝓕 v ξ‖
          ≤ Real.exp (-Real.pi * ((τ - c) / σ) ^ 2) * C_M * ‖𝓕 u ξ‖ * ‖𝓕 v ξ‖ := by gcongr
        _ = Real.exp (-Real.pi * ((τ - c) / σ) ^ 2) * (C_M * ‖𝓕 u ξ‖ * ‖𝓕 v ξ‖) := by ring
    have hH_int : Integrable (fun p : ℝ × E ↦
        ((Real.exp (-Real.pi * p.1 ^ 2) : ℝ) : ℂ) *
          M (e (σ * p.1 + c, p.2)) * 𝓕 u p.2 * conj (𝓕 v p.2))
        (volume.prod volume) := by
      have h1 : Integrable (fun s : ℝ ↦ Real.exp (-Real.pi * s ^ 2)) volume := by
        simpa [mul_assoc] using integrable_exp_neg_mul_sq Real.pi_pos
      have hcont : Continuous (fun p : ℝ × E ↦
          ((Real.exp (-Real.pi * p.1 ^ 2) : ℝ) : ℂ) *
            M (e (σ * p.1 + c, p.2)) * 𝓕 u p.2 * conj (𝓕 v p.2)) := by
        refine (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (continuous_fst.pow 2)))).mul
          (hM_cont.comp (e.continuous.comp
            (((continuous_const.mul continuous_fst).add continuous_const).prodMk
              continuous_snd)))).mul
          ((𝓕 u).continuous.comp continuous_snd)).mul
          (Complex.continuous_conj.comp ((𝓕 v).continuous.comp continuous_snd))
      refine (h1.mul_prod h2_int).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun ⟨s, ξ⟩ ↦ ?_)
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        RCLike.norm_conj]
      have hM_le := hM_bdd (e (σ * s + c, ξ))
      calc Real.exp (-Real.pi * s ^ 2) * ‖M (e (σ * s + c, ξ))‖ *
            ‖𝓕 u ξ‖ * ‖𝓕 v ξ‖
          ≤ Real.exp (-Real.pi * s ^ 2) * C_M * ‖𝓕 u ξ‖ * ‖𝓕 v ξ‖ := by gcongr
        _ = Real.exp (-Real.pi * s ^ 2) * (C_M * ‖𝓕 u ξ‖ * ‖𝓕 v ξ‖) := by ring
    conv_rhs => rw [Measure.volume_eq_prod]
    rw [integral_const_mul, integral_prod_symm _ hG_int, integral_prod_symm _ hH_int,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    have hch := Measure.integral_comp_mul_left
      (fun τ : ℝ ↦ ((Real.exp (-Real.pi * (τ / σ) ^ 2) : ℝ) : ℂ) *
        M (e (τ + c, ξ)) * 𝓕 u ξ * conj (𝓕 v ξ)) σ
    rw [abs_of_pos (inv_pos.mpr hσ_pos), Complex.real_smul] at hch
    have hshift := integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun τ : ℝ ↦ ((Real.exp (-Real.pi * ((τ - c) / σ) ^ 2) : ℝ) : ℂ) *
        M (e (τ, ξ)) * 𝓕 u ξ * conj (𝓕 v ξ)) c
    simp only [add_sub_cancel_right] at hshift
    rw [← hshift, ← hch]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [mul_div_cancel_left₀ s hσ_pos.ne']
  simp_rw [hrew]
  have hε0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr
        fun _ ↦ by simp [one_div]
  have hσ0 : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1)) / (q * q')) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) / (q * q')) atTop (𝓝 0) := by
      simpa using hε0.div_const (q * q')
    have hcomp := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0).comp h0
    rw [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hcomp
    exact hcomp
  have hbound_int : Integrable (fun p : ℝ × E ↦
      Real.exp (-Real.pi * p.1 ^ 2) * (C_M * ‖𝓕 u p.2‖ * ‖𝓕 v p.2‖))
      (volume.prod volume) := by
    have h1 : Integrable (fun s : ℝ ↦ Real.exp (-Real.pi * s ^ 2)) volume := by
      simpa [mul_assoc] using integrable_exp_neg_mul_sq Real.pi_pos
    exact h1.mul_prod (integrable_mul_norm_fourier u v hC_nn)
  have hdct : Tendsto (fun n : ℕ ↦
      ∫ p : ℝ × E,
        ((Real.exp (-Real.pi * p.1 ^ 2) : ℝ) : ℂ) *
          M (e (((1 / ((n : ℝ) + 1)) / (q * q')) ^ (1 / 2 : ℝ) * p.1 + c, p.2)) *
          𝓕 u p.2 * conj (𝓕 v p.2))
      atTop
      (𝓝 (∫ p : ℝ × E,
        ((Real.exp (-Real.pi * p.1 ^ 2) : ℝ) : ℂ) *
          M (e (c, p.2)) * 𝓕 u p.2 * conj (𝓕 v p.2))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun p : ℝ × E ↦ Real.exp (-Real.pi * p.1 ^ 2) * (C_M * ‖𝓕 u p.2‖ * ‖𝓕 v p.2‖))
      (fun n ↦ (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_fst.pow 2)))).mul
        (hM_cont.comp (e.continuous.comp
          (((continuous_const.mul continuous_fst).add continuous_const).prodMk
            continuous_snd)))).mul
        ((𝓕 u).continuous.comp continuous_snd)).mul
        (Complex.continuous_conj.comp ((𝓕 v).continuous.comp continuous_snd))
        |>.aestronglyMeasurable)
      hbound_int
      (fun n ↦ Eventually.of_forall fun ⟨s, ξ⟩ ↦ ?_)
      (Eventually.of_forall fun ⟨s, ξ⟩ ↦ ?_)
    · simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        RCLike.norm_conj]
      have hM_le := hM_bdd (e
        (((1 / ((n : ℝ) + 1)) / (q * q')) ^ (1 / 2 : ℝ) * s + c, ξ))
      calc Real.exp (-Real.pi * s ^ 2) *
            ‖M (e (((1 / ((n : ℝ) + 1)) / (q * q')) ^ (1 / 2 : ℝ) * s + c, ξ))‖ *
            ‖𝓕 u ξ‖ * ‖𝓕 v ξ‖
          ≤ Real.exp (-Real.pi * s ^ 2) * C_M * ‖𝓕 u ξ‖ * ‖𝓕 v ξ‖ := by gcongr
        _ = Real.exp (-Real.pi * s ^ 2) * (C_M * ‖𝓕 u ξ‖ * ‖𝓕 v ξ‖) := by ring
    · have harg : Tendsto (fun n : ℕ ↦
          e (((1 / ((n : ℝ) + 1)) / (q * q')) ^ (1 / 2 : ℝ) * s + c, ξ))
          atTop (𝓝 (e (c, ξ))) := by
        have h1 : Tendsto (fun n : ℕ ↦
            (((1 / ((n : ℝ) + 1)) / (q * q')) ^ (1 / 2 : ℝ) * s + c, ξ))
            atTop (𝓝 (c, ξ)) := by
          simpa using ((hσ0.mul_const s).add tendsto_const_nhds).prodMk_nhds tendsto_const_nhds
        exact (e.continuous.tendsto (c, ξ)).comp h1
      exact ((tendsto_const_nhds.mul ((hM_cont.tendsto _).comp harg)).mul
        tendsto_const_nhds).mul tendsto_const_nhds
  have hlim_val : (∫ p : ℝ × E,
      ((Real.exp (-Real.pi * p.1 ^ 2) : ℝ) : ℂ) *
        M (e (c, p.2)) * 𝓕 u p.2 * conj (𝓕 v p.2)) =
      ∫ ξ : E, M (e (c, ξ)) * 𝓕 u ξ * conj (𝓕 v ξ) := by
    have hsplit : (fun p : ℝ × E ↦
        ((Real.exp (-Real.pi * p.1 ^ 2) : ℝ) : ℂ) *
          M (e (c, p.2)) * 𝓕 u p.2 * conj (𝓕 v p.2)) =
        fun p : ℝ × E ↦
          ((Real.exp (-Real.pi * p.1 ^ 2) : ℝ) : ℂ) *
            (M (e (c, p.2)) * 𝓕 u p.2 * conj (𝓕 v p.2)) := by
      ext p; ring
    rw [hsplit, Measure.volume_eq_prod, MeasureTheory.integral_prod_mul
      (f := fun s : ℝ ↦ ((Real.exp (-Real.pi * s ^ 2) : ℝ) : ℂ))
      (g := fun ξ : E ↦ M (e (c, ξ)) * 𝓕 u ξ * conj (𝓕 v ξ)),
      integral_complex_ofReal]
    have hg1 : ∫ s : ℝ, Real.exp (-Real.pi * s ^ 2) = 1 := by
      simpa [mul_assoc, Real.pi_ne_zero] using integral_gaussian Real.pi
    rw [hg1, Complex.ofReal_one, one_mul]
  rw [hlim_val] at hdct
  by_cases hkl : k = ℓ
  · subst hkl
    have hαβ : α = β := rfl
    have hc_eq : c = α := by
      dsimp only [c, α, β]
      have hne : q * q' ≠ 0 := hqq'_pos.ne'
      have hTne : T ≠ 0 := hT.out.ne'
      field_simp
      linear_combination (k : ℝ) * hqq'_sum
    simp only [ite_true]
    have hfn : (fun n : ℕ ↦
        ((Real.exp (-Real.pi * (α - β) ^ 2 / (1 / ((n : ℝ) + 1))) : ℝ) : ℂ) *
          ∫ p : ℝ × E,
            ((Real.exp (-Real.pi * p.1 ^ 2) : ℝ) : ℂ) *
              M (e (((1 / ((n : ℝ) + 1)) / (q * q')) ^ (1 / 2 : ℝ) * p.1 + c, p.2)) *
              𝓕 u p.2 * conj (𝓕 v p.2)) =
        fun n : ℕ ↦
          ∫ p : ℝ × E,
            ((Real.exp (-Real.pi * p.1 ^ 2) : ℝ) : ℂ) *
              M (e (((1 / ((n : ℝ) + 1)) / (q * q')) ^ (1 / 2 : ℝ) * p.1 + c, p.2)) *
              𝓕 u p.2 * conj (𝓕 v p.2) := by
      ext n
      simp [hαβ]
    rw [hfn]
    change Tendsto _ atTop (𝓝 (∫ ξ : E, M (e (α, ξ)) * 𝓕 u ξ * conj (𝓕 v ξ)))
    rw [← hc_eq]
    exact hdct
  · simp only [hkl, ite_false]
    have hne : α ≠ β := by
      intro h; apply hkl
      have hT0 : T ≠ 0 := hT.out.ne'
      have hcast : (k : ℝ) = (ℓ : ℝ) := by
        dsimp only [α, β] at h
        exact (div_left_inj₀ hT0).mp h
      exact Int.cast_injective hcast
    have hpos : 0 < Real.pi * (α - β) ^ 2 :=
      mul_pos Real.pi_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    have hexp0 : Tendsto (fun n : ℕ ↦
        ((Real.exp (-Real.pi * (α - β) ^ 2 / (1 / ((n : ℝ) + 1))) : ℝ) : ℂ))
        atTop (𝓝 (0 : ℂ)) := by
      have harg : Tendsto (fun n : ℕ ↦ -Real.pi * (α - β) ^ 2 / (1 / ((n : ℝ) + 1)))
          atTop atBot := by
        have heq : (fun n : ℕ ↦ -Real.pi * (α - β) ^ 2 / (1 / ((n : ℝ) + 1))) =
            fun n : ℕ ↦ (-(Real.pi * (α - β) ^ 2)) * ((n : ℝ) + 1) := by
          ext n; field_simp
        rw [heq]
        exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hreal0 : Tendsto (fun n : ℕ ↦
          Real.exp (-Real.pi * (α - β) ^ 2 / (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp harg
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp hreal0
    simpa using hexp0.mul hdct

end GeneralGaussianWindowing

/-! ### Sharp $L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3)$ Trigonometric-Schwartz Estimate -/

section TorusSpaceSpecialization

private abbrev spaceTimeEquiv : (ℝ × Euclid3) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  prodSuccEquiv 3

private lemma spaceTimeEquiv_apply (p : ℝ × Euclid3) :
    spaceTimeEquiv p = spaceTimeToEuclid4 p.1 p.2 := by
  ext i; fin_cases i <;> rfl

private lemma measurePreserving_spaceTimeEquiv :
    MeasurePreserving spaceTimeEquiv
      ((volume : Measure ℝ).prod (volume : Measure Euclid3))
      (volume : Measure (EuclideanSpace ℝ (Fin 4))) :=
  measurePreserving_prodSuccEquiv 3

/-- Sharp (constant $1$) $L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3)$ multiplier bound
on every finite trigonometric-Schwartz polynomial for the frequency-rescaled symbol
$(k, \xi) \mapsto M(k / \mathcal{T}, \xi)$. -/
theorem eLpNorm_torusSpaceMultiplierOp_torusTrigPoly_le (T : ℝ) [hT : Fact (0 < T)]
    {q : ℝ} (hq : 1 < q) {C_M : ℝ} {M : EuclideanSpace ℝ (Fin 4) → ℂ}
    (hM_cont : Continuous M) (hM_mul : IsEuclideanLpMultiplier 4 q q C_M M)
    (F₁ : Finset ℤ) (φ : ℤ → 𝓢(Euclid3, ℂ)) :
    eLpNorm (torusSpaceMultiplierOp T
        (fun k ξ ↦ M (spaceTimeToEuclid4 ((k : ℝ) / T) ξ)) (torusTrigPoly T F₁ φ))
        (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
      ENNReal.ofReal C_M * eLpNorm (torusTrigPoly T F₁ φ) (ENNReal.ofReal q)
        (torusSpaceMeasure T) := by
  have hM_unfold := isEuclideanLpMultiplier_iff.mp hM_mul
  let μ := torusSpaceMeasure T
  let m : ℤ → Euclid3 → ℂ := fun k ξ ↦ M (spaceTimeToEuclid4 ((k : ℝ) / T) ξ)
  let G := torusTrigPoly T F₁ φ
  let q' := Real.conjExponent q
  have hqq' : q.HolderConjugate q' := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq'_gt1 : 1 < q' := hqq'.symm.lt
  have hq'_pos : 0 < q' := zero_lt_one.trans hq'_gt1
  have hHolder_enn : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal q') := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hq_pos,
      ← ENNReal.ofReal_inv_of_pos hq'_pos, ← ENNReal.ofReal_add (by positivity) (by positivity),
      hqq'.inv_add_inv_eq_one, ENNReal.ofReal_one]
  have hM_bdd : ∀ ζ, ‖M ζ‖ ≤ C_M := norm_le_of_isEuclideanLpMultiplier hq_pos hM_cont hM_mul
  have hm_meas : ∀ k, AEStronglyMeasurable (m k) volume := fun k ↦
    (hM_cont.comp (continuous_spaceTimeToEuclid4.comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  have hm_bdd : ∀ k ξ, ‖m k ξ‖ ≤ C_M := fun k ξ ↦ hM_bdd _
  have hG_mem : MemLp G (ENNReal.ofReal q) μ := memLp_torusTrigPoly T F₁ φ (ENNReal.ofReal q)
  have hC_top : ENNReal.ofReal C_M * eLpNorm G (ENNReal.ofReal q) μ ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG_mem.eLpNorm_ne_top
  refine eLpNorm_torusSpaceMultiplierOp_torusTrigPoly_le_of_pairing T hq hm_meas hm_bdd
    F₁ φ hC_top fun F₂ ψ ↦ ?_
  let H := torusTrigPoly T F₂ ψ
  have hH_mem : MemLp H (ENNReal.ofReal q') μ := memLp_torusTrigPoly T F₂ ψ (ENNReal.ofReal q')
  have he_inner : ∀ (t s : ℝ) (x y : Euclid3),
      inner ℝ (spaceTimeEquiv (t, x)) (spaceTimeEquiv (s, y)) = t * s + inner ℝ x y :=
    inner_prodSuccEquiv 3
  have hpair_real :
      ‖∫ p, torusSpaceMultiplierOp T m G p * conj (H p) ∂μ‖ ≤
        C_M * lpNorm G (ENNReal.ofReal q) μ * lpNorm H (ENNReal.ofReal q') μ := by
    let I : ℕ → ℂ := fun n ↦
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      let hε : 0 < ε := by positivity
      ∫ x : EuclideanSpace ℝ (Fin 4),
        euclideanFourierMultiplierOp M (windowedPoly spaceTimeEquiv T hε hq_pos F₁ φ) x *
          conj (windowedPoly spaceTimeEquiv T hε hq'_pos F₂ ψ x)
    have hI_tendsto : Tendsto I atTop
        (𝓝 (∫ p, torusSpaceMultiplierOp T m G p * conj (H p) ∂μ)) := by
      have hI_eq (n : ℕ) :
          I n = ∑ k ∈ F₁, ∑ ℓ ∈ F₂,
            let ε : ℝ := 1 / ((n : ℝ) + 1)
            let hε : 0 < ε := by positivity
            ∫ ζ : EuclideanSpace ℝ (Fin 4),
              M ζ * (((ε ^ (1 / (2 * q) : ℝ) : ℝ) : ℂ) *
                𝓕 (windowTerm spaceTimeEquiv T (div_pos hε hq_pos) k (φ k)) ζ) *
                conj (((ε ^ (1 / (2 * q') : ℝ) : ℝ) : ℂ) *
                  𝓕 (windowTerm spaceTimeEquiv T (div_pos hε hq'_pos) ℓ (ψ ℓ)) ζ) := by
        dsimp only [I]
        rw [integral_euclideanFourierMultiplierOp_mul_conj hM_cont hM_bdd]
        let ε : ℝ := 1 / ((n : ℝ) + 1)
        have hε : 0 < ε := by positivity
        have hFu (ζ : EuclideanSpace ℝ (Fin 4)) :
            𝓕 (windowedPoly spaceTimeEquiv T hε hq_pos F₁ φ) ζ =
              ∑ k ∈ F₁, ((ε ^ (1 / (2 * q) : ℝ) : ℝ) : ℂ) *
                𝓕 (windowTerm spaceTimeEquiv T (div_pos hε hq_pos) k (φ k)) ζ := by
          unfold windowedPoly
          rw [FourierTransform.fourier_smul, FourierTransform.fourier_sum,
            smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum]
        have hFv (ζ : EuclideanSpace ℝ (Fin 4)) :
            conj (𝓕 (windowedPoly spaceTimeEquiv T hε hq'_pos F₂ ψ) ζ) =
              ∑ ℓ ∈ F₂, conj (((ε ^ (1 / (2 * q') : ℝ) : ℝ) : ℂ) *
                𝓕 (windowTerm spaceTimeEquiv T (div_pos hε hq'_pos) ℓ (ψ ℓ)) ζ) := by
          unfold windowedPoly
          rw [FourierTransform.fourier_smul, FourierTransform.fourier_sum,
            smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum, map_sum]
        have hterm_int (k ℓ : ℤ) : Integrable (fun ζ : EuclideanSpace ℝ (Fin 4) ↦
            M ζ * (((ε ^ (1 / (2 * q) : ℝ) : ℝ) : ℂ) *
              𝓕 (windowTerm spaceTimeEquiv T (div_pos hε hq_pos) k (φ k)) ζ) *
              conj (((ε ^ (1 / (2 * q') : ℝ) : ℝ) : ℂ) *
                𝓕 (windowTerm spaceTimeEquiv T (div_pos hε hq'_pos) ℓ (ψ ℓ)) ζ)) volume := by
          let W1 := 𝓕 (windowTerm spaceTimeEquiv T (div_pos hε hq_pos) k (φ k))
          let W2 := 𝓕 (windowTerm spaceTimeEquiv T (div_pos hε hq'_pos) ℓ (ψ ℓ))
          let K : ℝ := SchwartzMap.seminorm ℂ 0 0 W2
          have hK (ζ : EuclideanSpace ℝ (Fin 4)) : ‖W2 ζ‖ ≤ K := by
            simpa [K] using SchwartzMap.le_seminorm ℂ 0 0 W2 ζ
          have hC_nn : 0 ≤ C_M := hM_unfold.1
          refine (W1.integrable.norm.const_mul
              (C_M * ε ^ (1 / (2 * q) : ℝ) * (ε ^ (1 / (2 * q') : ℝ) * max K 0))).mono'
            ((hM_cont.mul (continuous_const.mul W1.continuous)).mul
              (Complex.continuous_conj.comp
                (continuous_const.mul W2.continuous))).aestronglyMeasurable
            (Eventually.of_forall fun ζ ↦ ?_)
          simp only [norm_mul, RCLike.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg hε.le _)]
          have h1 : ‖M ζ‖ ≤ C_M := hM_bdd ζ
          have h2 : ‖W2 ζ‖ ≤ max K 0 := (hK ζ).trans (le_max_left _ _)
          calc ‖M ζ‖ * (ε ^ (1 / (2 * q) : ℝ) * ‖W1 ζ‖) *
                (ε ^ (1 / (2 * q') : ℝ) * ‖W2 ζ‖)
              ≤ C_M * (ε ^ (1 / (2 * q) : ℝ) * ‖W1 ζ‖) *
                (ε ^ (1 / (2 * q') : ℝ) * max K 0) := by gcongr
            _ = C_M * ε ^ (1 / (2 * q) : ℝ) *
                  (ε ^ (1 / (2 * q') : ℝ) * max K 0) * ‖W1 ζ‖ := by ring
        have hexp : (fun ζ : EuclideanSpace ℝ (Fin 4) ↦
            M ζ * 𝓕 (windowedPoly spaceTimeEquiv T hε hq_pos F₁ φ) ζ *
              conj (𝓕 (windowedPoly spaceTimeEquiv T hε hq'_pos F₂ ψ) ζ)) =
            fun ζ ↦ ∑ k ∈ F₁, ∑ ℓ ∈ F₂,
              M ζ * (((ε ^ (1 / (2 * q) : ℝ) : ℝ) : ℂ) *
                𝓕 (windowTerm spaceTimeEquiv T (div_pos hε hq_pos) k (φ k)) ζ) *
                conj (((ε ^ (1 / (2 * q') : ℝ) : ℝ) : ℂ) *
                  𝓕 (windowTerm spaceTimeEquiv T (div_pos hε hq'_pos) ℓ (ψ ℓ)) ζ) := by
          ext ζ
          rw [hFu, hFv, Finset.mul_sum]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_comm
        rw [hexp, integral_finsetSum F₁ fun k _ ↦
          integrable_finsetSum F₂ fun ℓ _ ↦ hterm_int k ℓ]
        refine Finset.sum_congr rfl fun k _ ↦
          integral_finsetSum F₂ fun ℓ _ ↦ hterm_int k ℓ
      have hsum_tendsto := tendsto_finsetSum F₁ fun k _ ↦
        tendsto_finsetSum F₂ fun ℓ _ ↦
          gaussian_pair_integral_tendsto spaceTimeEquiv he_inner
            measurePreserving_spaceTimeEquiv T hq hM_cont hM_bdd k ℓ (φ k) (ψ ℓ)
      simp_rw [spaceTimeEquiv_apply] at hsum_tendsto
      have hlim_eq : (∑ k ∈ F₁, ∑ ℓ ∈ F₂,
          if k = ℓ then
            ∫ ξ : Euclid3, m k ξ * 𝓕 (φ k) ξ * conj (𝓕 (ψ ℓ) ξ)
          else 0) =
          ∫ p, torusSpaceMultiplierOp T m G p * conj (H p) ∂μ := by
        rw [integral_mul_conj_torusTrigPoly T hm_meas hm_bdd F₁ F₂ φ ψ]
        have h1 : (∑ k ∈ F₁, ∑ ℓ ∈ F₂,
            if k = ℓ then
              ∫ ξ : Euclid3, m k ξ * 𝓕 (φ k) ξ * conj (𝓕 (ψ ℓ) ξ)
            else 0) =
            ∑ k ∈ F₁, if k ∈ F₂ then
              ∫ ξ : Euclid3, m k ξ * 𝓕 (φ k) ξ * conj (𝓕 (ψ k) ξ)
            else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_ite_eq F₂ k _
        rw [h1, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl
      rw [hlim_eq] at hsum_tendsto
      exact hsum_tendsto.congr fun n ↦ (hI_eq n).symm
    have hI_le (n : ℕ) : ‖I n‖ ≤
        (1 + 2 * T * (1 / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)) *
          (C_M * lpNorm G (ENNReal.ofReal q) μ * lpNorm H (ENNReal.ofReal q') μ) := by
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      let U := windowedPoly spaceTimeEquiv T hε hq_pos F₁ φ
      let V := windowedPoly spaceTimeEquiv T hε hq'_pos F₂ ψ
      obtain ⟨_, hTU_mem, hTU_le⟩ := hM_unfold.2 U
      have hV_mem : MemLp (V : EuclideanSpace ℝ (Fin 4) → ℂ) (ENNReal.ofReal q') volume :=
        V.memLp (ENNReal.ofReal q') volume
      have hconj_eLp : eLpNorm (fun x ↦ conj (V x)) (ENNReal.ofReal q') volume =
          eLpNorm (V : EuclideanSpace ℝ (Fin 4) → ℂ) (ENNReal.ofReal q') volume :=
        eLpNorm_congr_norm_ae
          (Complex.continuous_conj.comp V.continuous).aestronglyMeasurable
          V.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ RCLike.norm_conj _)
      have hholder_en : ‖I n‖ₑ ≤
          eLpNorm (euclideanFourierMultiplierOp M U) (ENNReal.ofReal q) volume *
            eLpNorm (V : EuclideanSpace ℝ (Fin 4) → ℂ) (ENNReal.ofReal q') volume := by
        rw [← hconj_eLp]
        exact @TauCeti.enorm_integral_mul_le _ _ _ _ _ _
          (ENNReal.ofReal q) (ENNReal.ofReal q') hHolder_enn _ _
      have hholder : ‖I n‖ ≤
          lpNorm (euclideanFourierMultiplierOp M U) (ENNReal.ofReal q) volume *
            lpNorm (V : EuclideanSpace ℝ (Fin 4) → ℂ) (ENNReal.ofReal q') volume := by
        have h1 := ENNReal.toReal_mono
          (ENNReal.mul_ne_top hTU_mem.eLpNorm_ne_top hV_mem.eLpNorm_ne_top) hholder_en
        simpa [ENNReal.toReal_mul, toReal_eLpNorm] using h1
      have hU_le : lpNorm (U : EuclideanSpace ℝ (Fin 4) → ℂ) (ENNReal.ofReal q) volume ≤
          (1 + 2 * T * ε ^ (1 / 2 : ℝ)) ^ (1 / q) * lpNorm G (ENNReal.ofReal q) μ := by
        have hG_eq : G = fun q : AddCircle T × Euclid3 ↦
            ∑ k ∈ F₁, (fourier k q.1 : ℂ) * φ k q.2 :=
          funext fun q ↦ torusTrigPoly_apply T F₁ φ q
        rw [hG_eq, show μ = (@AddCircle.haarAddCircle T _).prod volume from torusSpaceMeasure_def T]
        exact lpNorm_windowedPoly_le spaceTimeEquiv he_inner measurePreserving_spaceTimeEquiv
          T hε hq.le F₁ φ
      have hV_le : lpNorm (V : EuclideanSpace ℝ (Fin 4) → ℂ) (ENNReal.ofReal q') volume ≤
          (1 + 2 * T * ε ^ (1 / 2 : ℝ)) ^ (1 / q') * lpNorm H (ENNReal.ofReal q') μ := by
        have hH_eq : H = fun q : AddCircle T × Euclid3 ↦
            ∑ k ∈ F₂, (fourier k q.1 : ℂ) * ψ k q.2 :=
          funext fun q ↦ torusTrigPoly_apply T F₂ ψ q
        rw [hH_eq, show μ = (@AddCircle.haarAddCircle T _).prod volume from torusSpaceMeasure_def T]
        exact lpNorm_windowedPoly_le spaceTimeEquiv he_inner measurePreserving_spaceTimeEquiv
          T hε hq'_gt1.le F₂ ψ
      have hr_pos : 0 < 1 + 2 * T * ε ^ (1 / 2 : ℝ) := by have := hT.out; positivity
      have hr_mul : (1 + 2 * T * ε ^ (1 / 2 : ℝ)) ^ (1 / q) *
          (1 + 2 * T * ε ^ (1 / 2 : ℝ)) ^ (1 / q') = 1 + 2 * T * ε ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hr_pos, one_div q, one_div q', hqq'.inv_add_inv_eq_one, Real.rpow_one]
      have hC_nn : 0 ≤ C_M := hM_unfold.1
      calc ‖I n‖
          ≤ lpNorm (euclideanFourierMultiplierOp M U) (ENNReal.ofReal q) volume *
              lpNorm (V : EuclideanSpace ℝ (Fin 4) → ℂ) (ENNReal.ofReal q') volume := hholder
        _ ≤ (C_M * lpNorm (U : EuclideanSpace ℝ (Fin 4) → ℂ) (ENNReal.ofReal q) volume) *
              lpNorm (V : EuclideanSpace ℝ (Fin 4) → ℂ) (ENNReal.ofReal q') volume :=
            mul_le_mul_of_nonneg_right hTU_le lpNorm_nonneg
        _ ≤ (C_M * ((1 + 2 * T * ε ^ (1 / 2 : ℝ)) ^ (1 / q) * lpNorm G (ENNReal.ofReal q) μ)) *
              ((1 + 2 * T * ε ^ (1 / 2 : ℝ)) ^ (1 / q') * lpNorm H (ENNReal.ofReal q') μ) := by
            have h1 := mul_le_mul_of_nonneg_left hU_le hC_nn
            exact mul_le_mul h1 hV_le lpNorm_nonneg
              (mul_nonneg hC_nn (mul_nonneg (by positivity) lpNorm_nonneg))
        _ = ((1 + 2 * T * ε ^ (1 / 2 : ℝ)) ^ (1 / q) *
              (1 + 2 * T * ε ^ (1 / 2 : ℝ)) ^ (1 / q')) *
              (C_M * lpNorm G (ENNReal.ofReal q) μ * lpNorm H (ENNReal.ofReal q') μ) := by ring
        _ = (1 + 2 * T * ε ^ (1 / 2 : ℝ)) *
              (C_M * lpNorm G (ENNReal.ofReal q) μ * lpNorm H (ENNReal.ofReal q') μ) := by
            rw [hr_mul]
    have hrhs_tendsto : Tendsto (fun n : ℕ ↦
        (1 + 2 * T * (1 / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)) *
          (C_M * lpNorm G (ENNReal.ofReal q) μ * lpNorm H (ENNReal.ofReal q') μ))
        atTop
        (𝓝 (C_M * lpNorm G (ENNReal.ofReal q) μ * lpNorm H (ENNReal.ofReal q') μ)) := by
      have hε0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr
            fun _ ↦ by simp [one_div]
      have hsqrt0 : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ))
          atTop (𝓝 0) := by
        have hc := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0).comp hε0
        rwa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hc
      have h1 : Tendsto (fun n : ℕ ↦ 1 + 2 * T * ((1 : ℝ) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ))
          atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hsqrt0)
      simpa using h1.mul_const _
    exact le_of_tendsto_of_tendsto hI_tendsto.norm hrhs_tendsto (Eventually.of_forall hI_le)
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖∫ p, torusSpaceMultiplierOp T m G p * conj (H p) ∂μ‖
      ≤ ENNReal.ofReal (C_M * lpNorm G (ENNReal.ofReal q) μ * lpNorm H (ENNReal.ofReal q') μ) :=
        ENNReal.ofReal_le_ofReal hpair_real
    _ = ENNReal.ofReal C_M * eLpNorm G (ENNReal.ofReal q) μ * eLpNorm H (ENNReal.ofReal q') μ := by
        rw [ENNReal.ofReal_mul (mul_nonneg hM_unfold.1 lpNorm_nonneg),
          ENNReal.ofReal_mul hM_unfold.1, ofReal_lpNorm hG_mem, ofReal_lpNorm hH_mem]

end TorusSpaceSpecialization

end PaperLib.Analysis
