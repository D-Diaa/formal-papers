/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.BrownianMotion.Filtered

import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.Continuity
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.InfinitePi

/-!
# Paley–Wiener Construction of Real Pre-Brownian Motion

This module realizes real pre-Brownian motion on the countable product of standard Gaussian
probability spaces `(ℕ → ℝ, gaussPi)` using the classical Paley–Wiener (Wiener–Hermite)
expansion: expanding `1_{(0, t]} ∈ L²(ℝ)` in the orthonormal Hermite function Hilbert basis
`TauCeti.hermiteHilbertBasis ℝ` and summing against independent standard normal coordinates.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.ProbabilityTheory.gaussPi`: infinite product of standard Gaussian measures on `ℕ → ℝ`.
* `PaperLib.ProbabilityTheory.gaussCoordLp`: coordinate projection `ω ↦ ω k` as an element of
  `Lp ℝ 2 gaussPi`.
* `PaperLib.ProbabilityTheory.paleyWienerIso`: the linear isometry
  `Lp ℝ 2 volume →ₗᵢ[ℝ] Lp ℝ 2 gaussPi` sending the `k`-th Hermite function to `gaussCoordLp k`.
* `PaperLib.ProbabilityTheory.paleyWienerStepLp`: the indicator `1_{(0, t]}` in `Lp ℝ 2 volume`.
* `PaperLib.ProbabilityTheory.paleyWienerBM`: strongly measurable representative of
  `paleyWienerIso (paleyWienerStepLp t)`.

## Main results

* `PaperLib.ProbabilityTheory.isProbabilityMeasure_gaussPi`,
  `PaperLib.ProbabilityTheory.hasLaw_gaussPi`,
  `PaperLib.ProbabilityTheory.iIndepFun_gaussPi`,
  `PaperLib.ProbabilityTheory.orthonormal_gaussCoordLp`: probability, i.i.d. standard normal laws,
  and `L²` orthonormality of coordinate projections on `(ℕ → ℝ, gaussPi)`.
* `PaperLib.ProbabilityTheory.hasLaw_paleyWienerIso`,
  `PaperLib.ProbabilityTheory.inner_paleyWienerIso`: Gaussian marginal law `𝓝(0, ‖v‖₊^2)` and
  covariance isometry of `paleyWienerIso`.
* `PaperLib.ProbabilityTheory.isPreBrownianReal_paleyWienerBM`,
  `PaperLib.ProbabilityTheory.isFilteredPreBrownianReal_paleyWienerBM`,
  `PaperLib.ProbabilityTheory.exists_filteredPreBrownianReal_paleyWiener`: filtered real
  pre-Brownian motion properties of `paleyWienerBM`.

## References

* R. E. A. C. Paley and N. Wiener, *Fourier Transforms in the Complex Domain*, Amer. Math. Soc.
  Colloq. Publ. 19, 1934.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer,
  1998, doi:10.1007/978-1-4612-0949-2.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer, 1999,
  doi:10.1007/978-3-662-06400-9.
* S. Janson, *Gaussian Hilbert Spaces*, Cambridge Tracts in Math. 129, Cambridge Univ. Press,
  1997, doi:10.1017/cbo9780511526169.
-/

public section

noncomputable section

open MeasureTheory Filter Finset ProbabilityTheory TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace PaperLib.ProbabilityTheory

section GaussianProduct

/-- Infinite product of standard normal distributions `𝓝(0, 1)` on `ℕ → ℝ`. -/
def gaussPi : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1

/-- `gaussPi` is a probability measure on `ℕ → ℝ`. -/
theorem isProbabilityMeasure_gaussPi : IsProbabilityMeasure gaussPi :=
  show IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) from inferInstance

attribute [local instance] isProbabilityMeasure_gaussPi

/-- Each coordinate evaluation `ω ↦ ω k` has standard normal law `𝓝(0, 1)` under `gaussPi`. -/
theorem hasLaw_gaussPi (k : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω k) (gaussianReal 0 1) gaussPi :=
  ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩

/-- The coordinate evaluations `ω ↦ ω k` (`k : ℕ`) are mutually independent under `gaussPi`. -/
theorem iIndepFun_gaussPi : iIndepFun (fun k (ω : ℕ → ℝ) ↦ ω k) gaussPi :=
  iIndepFun_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)

/-- The `k`-th standard normal coordinate evaluation viewed in `Lp ℝ 2 gaussPi`. -/
def gaussCoordLp (k : ℕ) : Lp ℝ 2 gaussPi :=
  (hasLaw_gaussPi k).hasGaussianLaw.memLp_two.toLp _

/-- `gaussCoordLp k` agrees `gaussPi`-almost everywhere with `ω ↦ ω k`. -/
theorem gaussCoordLp_ae_eq (k : ℕ) :
    (gaussCoordLp k : (ℕ → ℝ) → ℝ) =ᵐ[gaussPi] fun ω ↦ ω k :=
  (hasLaw_gaussPi k).hasGaussianLaw.memLp_two.coeFn_toLp

/-- The Gaussian coordinate variables `gaussCoordLp` form an orthonormal family in
`Lp ℝ 2 gaussPi`. -/
theorem orthonormal_gaussCoordLp : Orthonormal ℝ gaussCoordLp := by
  rw [orthonormal_iff_ite]; intro i j; rw [L2.inner_def]; by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]
    refine (integral_congr_ae (g := fun ω ↦ (ω i) ^ 2) ?_).trans
      (((hasLaw_gaussPi i).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)).trans
        (by simp [integral_sq_gaussianReal]))
    filter_upwards [gaussCoordLp_ae_eq i] with ω hω
    change inner ℝ ((gaussCoordLp i : (ℕ → ℝ) → ℝ) ω) ((gaussCoordLp i : (ℕ → ℝ) → ℝ) ω) =
      (ω i) ^ 2
    rw [hω, RCLike.inner_apply, conj_trivial, pow_two]
  · rw [ite_eq_right hij]
    refine (integral_congr_ae (g := fun ω ↦ ω i * ω j) ?_).trans
      (((iIndepFun_gaussPi.indepFun hij).integral_fun_mul_eq_mul_integral
        (measurable_pi_apply i).aestronglyMeasurable
        (measurable_pi_apply j).aestronglyMeasurable).trans ?_)
    · filter_upwards [gaussCoordLp_ae_eq i, gaussCoordLp_ae_eq j] with ω hi hj
      change inner ℝ ((gaussCoordLp i : (ℕ → ℝ) → ℝ) ω) ((gaussCoordLp j : (ℕ → ℝ) → ℝ) ω) =
        ω i * ω j
      rw [hi, hj, RCLike.inner_apply, conj_trivial, mul_comm]
    · rw [(hasLaw_gaussPi i).integral_eq, integral_id_gaussianReal, zero_mul]

end GaussianProduct

section PaleyWienerIsometry

/-- The **Paley–Wiener isometry** `Lp ℝ 2 volume →ₗᵢ[ℝ] Lp ℝ 2 gaussPi`, expanding `v ∈ L²(ℝ)`
in the orthonormal Hermite basis `TauCeti.hermiteHilbertBasis ℝ` against `gaussCoordLp`. -/
def paleyWienerIso : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 gaussPi :=
  orthonormal_gaussCoordLp.orthogonalFamily.linearIsometry.comp
    (TauCeti.hermiteHilbertBasis ℝ).repr.toLinearIsometry

private lemma lp_sum_smul_ae {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (u : ι → Lp ℝ 2 gaussPi) (g : ι → (ℕ → ℝ) → ℝ)
    (hg : ∀ i ∈ s, (u i : (ℕ → ℝ) → ℝ) =ᵐ[gaussPi] g i) :
    ((∑ i ∈ s, a i • u i : Lp ℝ 2 gaussPi) : (ℕ → ℝ) → ℝ) =ᵐ[gaussPi]
      fun ω ↦ ∑ i ∈ s, a i * g i ω := by
  have : IsProbabilityMeasure gaussPi := isProbabilityMeasure_gaussPi
  filter_upwards [Lp.coeFn_finsetSum s (fun i ↦ a i • u i),
    (ae_ball_iff s.countable_toSet).mpr fun i hi ↦
      show (⇑(a i • u i) : (ℕ → ℝ) → ℝ) =ᵐ[gaussPi] fun ω ↦ a i * g i ω from
        (Lp.coeFn_smul (a i) (u i)).trans ((hg i hi).mono fun _ h ↦ by simp [h])] with ω hsum hterm
  rw [hsum, Finset.sum_apply]
  exact sum_congr rfl fun i hi ↦ hterm i hi

/-- For every `v ∈ Lp ℝ 2 volume`, the image `paleyWienerIso v` has centered Gaussian law
`gaussianReal 0 (‖v‖₊ ^ 2)` under `gaussPi`. -/
theorem hasLaw_paleyWienerIso (v : Lp ℝ 2 (volume : Measure ℝ)) :
    HasLaw (paleyWienerIso v : (ℕ → ℝ) → ℝ) (gaussianReal 0 (‖v‖₊ ^ 2)) gaussPi := by
  have : IsProbabilityMeasure gaussPi := isProbabilityMeasure_gaussPi
  let c : ℕ → ℝ := fun k ↦ (TauCeti.hermiteHilbertBasis ℝ).repr v k
  have hc : HasSum (fun k : ℕ ↦ c k • gaussCoordLp k) (paleyWienerIso v) := by
    simpa [paleyWienerIso, c] using
      orthonormal_gaussCoordLp.orthogonalFamily.hasSum_linearIsometry
        ((TauCeti.hermiteHilbertBasis ℝ).repr v)
  let f : ℕ → Lp ℝ 2 gaussPi := fun n ↦ ∑ k ∈ range n, c k • gaussCoordLp k
  let g : Lp ℝ 2 gaussPi := paleyWienerIso v
  have hlim : Tendsto f atTop (𝓝 g) := hc.tendsto_sum_nat
  have hae : ∀ n, (f n : (ℕ → ℝ) → ℝ) =ᵐ[gaussPi] fun ω ↦ ∑ k ∈ range n, c k * ω k := fun n ↦
    lp_sum_smul_ae (range n) c gaussCoordLp (fun k ω ↦ ω k) fun k _ ↦ gaussCoordLp_ae_eq k
  have hmean : ∀ n, ∫ ω, (f n : (ℕ → ℝ) → ℝ) ω ∂gaussPi = 0 := fun n ↦ by
    rw [integral_congr_ae (hae n), integral_finsetSum _ fun k _ ↦
      ((hasLaw_gaussPi k).hasGaussianLaw.integrable.const_mul _)]
    exact sum_eq_zero fun k _ ↦ by
      rw [integral_const_mul, (hasLaw_gaussPi k).integral_eq, integral_id_gaussianReal, mul_zero]
  have hgauss : ∀ n, HasGaussianLaw (f n : (ℕ → ℝ) → ℝ) gaussPi := fun n ↦ by
    have hind := (iIndepFun_gaussPi.precomp (Fin.val_injective (n := n))).comp
      (fun i : Fin n ↦ fun x : ℝ ↦ c i.1 * x) (fun _ ↦ measurable_const_mul _)
    refine ((hind.hasGaussianLaw fun i : Fin n ↦
      (hasLaw_gaussPi i.1).hasGaussianLaw.fun_smul (c i.1)).fun_sum).congr ?_
    filter_upwards [hae n] with ω hω
    simp only [smul_eq_mul]; rw [hω, ← Fin.sum_univ_eq_sum_range (fun k ↦ c k * ω k) n]
  have heLp : Tendsto (fun n ↦ eLpNorm ((f n : (ℕ → ℝ) → ℝ) - (g : (ℕ → ℝ) → ℝ)) 2 gaussPi)
      atTop (𝓝 0) := by
    have hnorm := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_iff_norm_sub_tendsto_zero.mp hlim)
    rw [Function.comp_def, ENNReal.ofReal_zero] at hnorm
    refine hnorm.congr' (Eventually.of_forall fun n ↦ ?_)
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (f n - g))]
    exact eLpNorm_congr_ae (Lp.coeFn_sub (f n) g)
  have htd := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero heLp).tendstoInDistribution fun n ↦
    (Lp.memLp (f n)).aemeasurable
  have hmap_n : ∀ n, gaussPi.map (f n : (ℕ → ℝ) → ℝ) = gaussianReal 0 (‖f n‖₊ ^ 2) := fun n ↦ by
    rw [(hgauss n).map_eq_gaussianReal, hmean n,
      variance_of_integral_eq_zero (Lp.memLp (f n)).aemeasurable (hmean n),
      show ∫ ω, ((f n : (ℕ → ℝ) → ℝ) ω) ^ 2 ∂gaussPi = ‖f n‖ ^ 2 by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])]
    congr 1; apply NNReal.eq; simp [Real.coe_toNNReal _ (sq_nonneg _)]
  have hgauss_lim := ((Continuous.gaussianReal (T := ℝ≥0) (m := fun _ ↦ (0 : ℝ)) (v := id)
    continuous_const continuous_id).tendsto (‖g‖₊ ^ 2)).comp
    (((continuous_nnNorm.tendsto g).comp hlim).pow 2)
  have htd_eq : Tendsto (fun n ↦ (gaussianReal 0 (‖f n‖₊ ^ 2)).toProbabilityMeasure) atTop
      (𝓝 ⟨gaussPi.map (g : (ℕ → ℝ) → ℝ), inferInstance⟩) :=
    htd.tendsto.congr fun n ↦ by apply ProbabilityMeasure.toMeasure_injective; simp [hmap_n n]
  have heq_m : gaussPi.map (g : (ℕ → ℝ) → ℝ) = gaussianReal 0 (‖v‖₊ ^ 2) := by
    rw [← show ‖g‖₊ = ‖v‖₊ from Subtype.ext (paleyWienerIso.norm_map v)]
    simpa using congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique htd_eq hgauss_lim)
  exact ⟨(Lp.memLp g).aemeasurable, heq_m⟩

/-- Covariance / inner-product isometry of `paleyWienerIso`:
`∫ ω, (paleyWienerIso u) ω * (paleyWienerIso v) ω ∂gaussPi = ⟪u, v⟫_ℝ`. -/
theorem inner_paleyWienerIso (u v : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ ω, (paleyWienerIso u : (ℕ → ℝ) → ℝ) ω * (paleyWienerIso v : (ℕ → ℝ) → ℝ) ω ∂gaussPi =
      inner ℝ u v := by
  rw [← paleyWienerIso.inner_map_map u v, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

end PaleyWienerIsometry

section PreBrownian

/-- Indicator `1_{(0, t]}` in `Lp ℝ 2 volume`. -/
def paleyWienerStepLp (t : ℝ≥0) : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 measurableSet_Ioc (by simp : volume (Set.Ioc (0 : ℝ) t) ≠ ∞) (1 : ℝ)

/-- At `t = 0`, `paleyWienerStepLp 0 = 0`. -/
@[simp]
theorem paleyWienerStepLp_zero : paleyWienerStepLp 0 = 0 := by
  simp [paleyWienerStepLp]

/-- Measurable representative on `ℕ → ℝ` of `paleyWienerIso (paleyWienerStepLp t)`. -/
def paleyWienerBM (t : ℝ≥0) : (ℕ → ℝ) → ℝ :=
  (Lp.memLp (paleyWienerIso (paleyWienerStepLp t))).aemeasurable.mk _

/-- Every coordinate `paleyWienerBM t` is strongly Borel measurable on `ℕ → ℝ`. -/
@[fun_prop]
theorem stronglyMeasurable_paleyWienerBM (t : ℝ≥0) : StronglyMeasurable (paleyWienerBM t) :=
  (Lp.memLp (paleyWienerIso (paleyWienerStepLp t))).aemeasurable.measurable_mk.stronglyMeasurable

/-- `paleyWienerBM t` agrees `gaussPi`-almost everywhere with
`paleyWienerIso (paleyWienerStepLp t)`. -/
theorem paleyWienerBM_ae_eq (t : ℝ≥0) :
    paleyWienerBM t =ᵐ[gaussPi] (paleyWienerIso (paleyWienerStepLp t) : (ℕ → ℝ) → ℝ) :=
  (Lp.memLp (paleyWienerIso (paleyWienerStepLp t))).aemeasurable.ae_eq_mk.symm

/-- Each marginal `paleyWienerBM t` has centered Gaussian law `𝓝(0, t)` under `gaussPi`. -/
theorem hasLaw_paleyWienerBM (t : ℝ≥0) :
    HasLaw (paleyWienerBM t) (gaussianReal 0 t) gaussPi := by
  have hnorm : ‖paleyWienerStepLp t‖₊ ^ 2 = t := by
    rw [paleyWienerStepLp, ← NNReal.coe_inj, NNReal.coe_pow, coe_nnNorm]
    have hsq := norm_indicatorConstLp (p := (2 : ℝ≥0∞))
      (hs := measurableSet_Ioc) (hμs := (by simp : volume (Set.Ioc (0 : ℝ) t) ≠ ∞)) (c := (1 : ℝ))
      two_ne_zero ENNReal.ofNat_ne_top
    simp only [Real.norm_eq_abs, abs_one, one_mul, ENNReal.toReal_ofNat,
      measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (NNReal.coe_nonneg t),
      one_div] at hsq
    rw [hsq, ← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg t)]
    norm_num
  simpa [hnorm] using (hasLaw_paleyWienerIso (paleyWienerStepLp t)).congr (paleyWienerBM_ae_eq t)

/-- `paleyWienerBM` is a real pre-Brownian motion (`IsPreBrownianReal`) under `gaussPi`. -/
theorem isPreBrownianReal_paleyWienerBM : IsPreBrownianReal paleyWienerBM gaussPi := by
  have : IsProbabilityMeasure gaussPi := isProbabilityMeasure_gaussPi
  have hGP : IsGaussianProcess paleyWienerBM gaussPi := ⟨fun I ↦ by
    have hm : Measurable (fun ω : ℕ → ℝ ↦ I.restrict (paleyWienerBM · ω)) :=
      Measurable.of_eval fun i ↦ (stronglyMeasurable_paleyWienerBM i.1).measurable
    refine ⟨hm.aemeasurable, isGaussian_of_isGaussian_map fun L ↦ ?_⟩
    rw [Measure.map_map L.measurable hm]; classical
    have hL_eq : ∀ x : I → ℝ, L x = ∑ i : I, L (Pi.single i 1) * x i := fun x ↦ by
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum]; refine sum_congr rfl fun i _ ↦ ?_
      rw [show Pi.single i (x i) = x i • Pi.single i (1 : ℝ) from by
        ext j; by_cases hij : j = i <;> simp [hij], L.map_smul, smul_eq_mul, mul_comm]
    let vL : Lp ℝ 2 (volume : Measure ℝ) :=
      ∑ i : I, L (Pi.single i 1) • paleyWienerStepLp i.1
    have hvL_ae : (L ∘ fun ω : ℕ → ℝ ↦ I.restrict (paleyWienerBM · ω)) =ᵐ[gaussPi]
        (paleyWienerIso vL : (ℕ → ℝ) → ℝ) := by
      rw [show paleyWienerIso vL =
          ∑ i : I, L (Pi.single i 1) • paleyWienerIso (paleyWienerStepLp i.1) by
        simp [vL, map_sum]]
      filter_upwards [lp_sum_smul_ae univ (fun i : I ↦ L (Pi.single i 1))
        (fun i : I ↦ paleyWienerIso (paleyWienerStepLp i.1))
        (fun i : I ↦ paleyWienerBM i.1) fun i _ ↦ (paleyWienerBM_ae_eq i.1).symm] with ω hω
      rw [Function.comp_apply, hL_eq]; exact hω.symm
    rw [Measure.map_congr hvL_ae, (hasLaw_paleyWienerIso vL).map_eq]; infer_instance⟩
  have hmean : ∀ t, gaussPi[paleyWienerBM t] = 0 := fun t ↦ by
    rw [(hasLaw_paleyWienerBM t).integral_eq, integral_id_gaussianReal]
  refine hGP.isPreBrownianReal_of_covariance hmean fun s t hst ↦ ?_
  rw [covariance_eq_sub (hGP.hasGaussianLaw_eval s).memLp_two
    (hGP.hasGaussianLaw_eval t).memLp_two, hmean s, hmean t, mul_zero, sub_zero]
  refine (?_ : ∫ ω, paleyWienerBM s ω * paleyWienerBM t ω ∂gaussPi =
      ∫ ω, (paleyWienerIso (paleyWienerStepLp s) : (ℕ → ℝ) → ℝ) ω *
        (paleyWienerIso (paleyWienerStepLp t) : (ℕ → ℝ) → ℝ) ω ∂gaussPi).trans
    ((inner_paleyWienerIso _ _).trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [paleyWienerBM_ae_eq s, paleyWienerBM_ae_eq t] with ω hs ht
    rw [hs, ht]
  · rw [paleyWienerStepLp, L2.inner_indicatorConstLp_one]
    have hcoe : (paleyWienerStepLp t : ℝ → ℝ) =ᵐ[volume]
        Set.indicator (Set.Ioc (0 : ℝ) t) (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
    refine (setIntegral_congr_ae (g := fun _ ↦ (1 : ℝ)) measurableSet_Ioc ?_).trans (by simp)
    filter_upwards [hcoe] with x hx hsx
    exact hx.trans (Set.indicator_of_mem
      (⟨hsx.1, hsx.2.trans (NNReal.coe_le_coe.mpr hst)⟩ : x ∈ Set.Ioc (0 : ℝ) t) _)

/-- `paleyWienerBM` is a filtered real pre-Brownian motion (`IsFilteredPreBrownianReal`)
with respect to its natural filtration on `(ℕ → ℝ, gaussPi)`. -/
theorem isFilteredPreBrownianReal_paleyWienerBM :
    IsFilteredPreBrownianReal (Filtration.natural paleyWienerBM stronglyMeasurable_paleyWienerBM)
      paleyWienerBM gaussPi :=
  isPreBrownianReal_paleyWienerBM.isFilteredPreBrownianReal_natural
    stronglyMeasurable_paleyWienerBM

/-- **Existence of filtered pre-Brownian motion via Paley–Wiener**: there exist a nontrivial
probability space `(Ω, P)`, filtration `ℱ`, and strongly measurable process `W` forming an
`IsFilteredPreBrownianReal` with `Var[W 1; P] = 1`. -/
theorem exists_filteredPreBrownianReal_paleyWiener :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsFilteredPreBrownianReal ℱ W P ∧
        (∀ t, StronglyMeasurable (W t)) ∧ Var[W 1; P] = 1 := by
  refine ⟨ℕ → ℝ, inferInstance, inferInstance, gaussPi,
    Filtration.natural paleyWienerBM stronglyMeasurable_paleyWienerBM, paleyWienerBM,
    isProbabilityMeasure_gaussPi, isFilteredPreBrownianReal_paleyWienerBM,
    stronglyMeasurable_paleyWienerBM, ?_⟩
  rw [(hasLaw_paleyWienerBM 1).variance_eq]
  simp

end PreBrownian

end PaperLib.ProbabilityTheory
