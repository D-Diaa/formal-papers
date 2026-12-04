/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.Smooth

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Smooth Torus Mean Bounds, Poincaré Spectral Gaps, and Scalar Modulation

This module develops quantitative harmonic analysis estimates for smooth complex-valued functions
on the $d$-dimensional unit torus `UnitAddTorus d = (ℝ / ℤ)^d` (`[Fintype d]`): uniform, $L^p$,
quadratic, and $q$-th moment bounds from `TauCeti.UnitAddTorus.DerivBound`, Parseval identities
for smooth functions and directional derivatives `UnitAddTorus.lineDeriv`, frame and coordinate
spectral-gap Poincaré inequalities for mean-zero functions, Wiener-algebra and weighted Sobolev
Fourier-coefficient decay bounds, and canonical complex scalar scaling, product, and Fourier
modulation bounds. All results are proved under standard Lean axioms.

## Main results

* `PaperLib.Analysis.Fourier.torusSmooth_norm_le_of_derivBound`,
  `PaperLib.Analysis.Fourier.torusSmooth_memLp`,
  `PaperLib.Analysis.Fourier.torusSmooth_derivBound_lpMean_le`,
  `PaperLib.Analysis.Fourier.torusSmooth_derivBound_sqMean_le`,
  `PaperLib.Analysis.Fourier.torusSmooth_derivBound_rpowMean_le`: uniform, $L^p$, quadratic, and
  $q$-th moment bounds from `TauCeti.UnitAddTorus.DerivBound`.
* `PaperLib.Analysis.Fourier.torusSmooth_hasSum_sq_mFourierCoeff`,
  `PaperLib.Analysis.Fourier.torusSmooth_parseval_sqMean`,
  `PaperLib.Analysis.Fourier.torusSmooth_hasSum_sq_lineDeriv`: Parseval identities for smooth
  torus functions and their directional derivatives.
* `PaperLib.Analysis.Fourier.torusSmooth_meanZero_frame_poincare`,
  `PaperLib.Analysis.Fourier.torusSmooth_meanZero_lineDeriv_poincare`,
  `PaperLib.Analysis.Fourier.torusSmooth_meanZero_poincare_sqMean_le`: frame, coordinate
  directional-derivative, and $C^N$-bound spectral-gap Poincaré inequalities for mean-zero smooth
  torus functions.
* `PaperLib.Analysis.Fourier.torusSmooth_norm_le_tsum_mFourierCoeff`,
  `PaperLib.Analysis.Fourier.torusSmooth_sqrt_sqMean_le_tsum_mFourierCoeff`,
  `PaperLib.Analysis.Fourier.torusSmooth_sobolev_fourierCoeff_decay_le`: Wiener-algebra and
  weighted Sobolev Fourier-decay bounds.
* `PaperLib.Analysis.Fourier.torusSmooth_smul_mem_smoothFunctions_iff`,
  `PaperLib.Analysis.Fourier.torusSmooth_smul_derivBound`,
  `PaperLib.Analysis.Fourier.torusSmooth_smul_derivBound_iff`,
  `PaperLib.Analysis.Fourier.torusSmooth_unitScalar_derivBound_iff`,
  `PaperLib.Analysis.Fourier.torusSmooth_unitScalar_eLpNorm`,
  `PaperLib.Analysis.Fourier.torusSmooth_smul_mFourier_derivBound`,
  `PaperLib.Analysis.Fourier.torusSmooth_mul_mem_smoothFunctions`,
  `PaperLib.Analysis.Fourier.torusSmooth_mul_derivBound`,
  `PaperLib.Analysis.Fourier.torusSmooth_mFourier_mul_mem_smoothFunctions`,
  `PaperLib.Analysis.Fourier.torusSmooth_mFourier_mul_derivBound`: scalar scaling, unimodular
  invariance, product, and Fourier modulation bounds on `UnitAddTorus d → ℂ`.

## References

* Antoni Zygmund, *Trigonometric Series*, Cambridge University Press, 2003,
  DOI: `10.1017/cbo9781316036587`.
* Yitzhak Katznelson, *An Introduction to Harmonic Analysis*, Cambridge University Press, 2004,
  DOI: `10.1017/cbo9781139165372`.
* Loukas Grafakos, *Classical Fourier Analysis*, Springer New York, 2014,
  DOI: `10.1007/978-1-4939-1194-3`.
* Constantin P. Niculescu and Lars-Erik Persson, *Convex Functions and Their Applications*,
  Springer, Cham, 2018, DOI: `10.1007/978-3-319-78337-6`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real ENNReal ContDiff

namespace PaperLib.Analysis.Fourier

/-! ### 1. Uniform, $L^p$, and Parseval Mean Bounds from `DerivBound` -/

/-- Any `TauCeti.UnitAddTorus.DerivBound N M f` gives the uniform pointwise bound `‖f z‖ ≤ M`. -/
theorem torusSmooth_norm_le_of_derivBound {d : Type*} [Fintype d] {f : UnitAddTorus d → ℂ}
    {N : ℕ} {M : ℝ} (hM : TauCeti.UnitAddTorus.DerivBound N M f) (z : UnitAddTorus d) :
    ‖f z‖ ≤ M := by
  obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  simpa [norm_iteratedFDeriv_zero] using hM.norm_iteratedFDeriv_le (Nat.zero_le N) x

/-- Every smooth function on `UnitAddTorus d` belongs to `MemLp f p volume` for all
`p : ℝ≥0∞`. -/
theorem torusSmooth_memLp {d : Type*} [Fintype d] {f : UnitAddTorus d → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d) (p : ℝ≥0∞) :
    MeasureTheory.MemLp f p MeasureTheory.volume := by
  obtain ⟨M, hM⟩ := TauCeti.UnitAddTorus.exists_derivBound hf 0
  have hcont : Continuous f := TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hf
  exact MeasureTheory.MemLp.of_bound hcont.aestronglyMeasurable M
    (Filter.Eventually.of_forall (torusSmooth_norm_le_of_derivBound hM))

/-- Every `TauCeti.UnitAddTorus.DerivBound N M f` bounds `eLpNorm f p volume` by
`ENNReal.ofReal M` for every `p : ℝ≥0∞`. -/
theorem torusSmooth_derivBound_lpMean_le {d : Type*} [Fintype d] {f : UnitAddTorus d → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d) {N : ℕ} {M : ℝ}
    (hM : TauCeti.UnitAddTorus.DerivBound N M f) (p : ℝ≥0∞) :
    MeasureTheory.eLpNorm f p MeasureTheory.volume ≤ ENNReal.ofReal M := by
  have hcont : Continuous f := TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hf
  have hle : MeasureTheory.eLpNorm f p MeasureTheory.volume ≤
      (MeasureTheory.volume (Set.univ : Set (UnitAddTorus d))) ^ p.toReal⁻¹ *
        ENNReal.ofReal M :=
    MeasureTheory.eLpNorm_le_of_ae_bound hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall (torusSmooth_norm_le_of_derivBound hM))
  simpa [MeasureTheory.measure_univ] using hle

/-- Quadratic mean bound `∫ z, ‖f z‖ ^ 2 ≤ M ^ 2` for smooth torus functions satisfying
`DerivBound N M f`. -/
theorem torusSmooth_derivBound_sqMean_le {d : Type*} [Fintype d] {f : UnitAddTorus d → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d) {N : ℕ} {M : ℝ}
    (hM : TauCeti.UnitAddTorus.DerivBound N M f) :
    ∫ z : UnitAddTorus d, ‖f z‖ ^ 2 ≤ M ^ 2 := by
  have hcont : Continuous f := TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hf
  have hint_sq : MeasureTheory.Integrable (fun z : UnitAddTorus d ↦ ‖f z‖ ^ 2) :=
    (hcont.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_const : MeasureTheory.Integrable (fun _ : UnitAddTorus d ↦ M ^ 2) :=
    MeasureTheory.integrable_const (M ^ 2)
  have hpt : ∀ z : UnitAddTorus d, ‖f z‖ ^ 2 ≤ M ^ 2 := fun z ↦ by
    have hz : ‖f z‖ ≤ M := torusSmooth_norm_le_of_derivBound hM z
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  calc
    ∫ z : UnitAddTorus d, ‖f z‖ ^ 2
        ≤ ∫ _ : UnitAddTorus d, M ^ 2 :=
          MeasureTheory.integral_mono hint_sq hint_const hpt
    _ = M ^ 2 := by simp [MeasureTheory.probReal_univ]

/-- Moment mean bound `(∫ z, ‖f z‖ ^ q) ^ q⁻¹ ≤ M` for `0 < q` and smooth torus functions
satisfying `DerivBound N M f`. -/
theorem torusSmooth_derivBound_rpowMean_le {d : Type*} [Fintype d] {f : UnitAddTorus d → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d) {N : ℕ} {M : ℝ}
    (hM : TauCeti.UnitAddTorus.DerivBound N M f) {q : ℝ} (hq : 0 < q) :
    (∫ z : UnitAddTorus d, ‖f z‖ ^ q) ^ q⁻¹ ≤ M := by
  have hp0 : ENNReal.ofReal q ≠ 0 := by simp [hq]
  have hptop : ENNReal.ofReal q ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hmem : MeasureTheory.MemLp f (ENNReal.ofReal q) MeasureTheory.volume :=
    torusSmooth_memLp hf (ENNReal.ofReal q)
  have hnorm := torusSmooth_derivBound_lpMean_le hf hM (ENNReal.ofReal q)
  rw [hmem.eLpNorm_eq_integral_rpow_norm hp0 hptop, ENNReal.toReal_ofReal hq.le] at hnorm
  exact (ENNReal.ofReal_le_ofReal_iff hM.nonneg).mp hnorm

/-- Parseval `HasSum` identity for smooth functions on `UnitAddTorus d`. -/
theorem torusSmooth_hasSum_sq_mFourierCoeff {d : Type*} [Fintype d] {f : UnitAddTorus d → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d) :
    HasSum (fun n : d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff f n‖ ^ 2)
      (∫ z : UnitAddTorus d, ‖f z‖ ^ 2) := by
  let g : C(UnitAddTorus d, ℂ) :=
    ⟨f, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hf⟩
  let gLp := g.toLp 2 (Measure.pi fun _ : d ↦ AddCircle.haarAddCircle) ℂ
  have hparseval : HasSum (fun n : d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff gLp n‖ ^ 2)
      (∫ z : UnitAddTorus d, ‖gLp z‖ ^ 2 ∂(Measure.pi fun _ : d ↦ AddCircle.haarAddCircle)) :=
    UnitAddTorus.hasSum_sq_mFourierCoeff gLp
  have hcoe : (gLp : UnitAddTorus d → ℂ) =ᵐ[Measure.pi fun _ : d ↦ AddCircle.haarAddCircle] g :=
    g.coeFn_toLp (Measure.pi fun _ : d ↦ AddCircle.haarAddCircle)
  have hcoeff : ∀ n : d → ℤ, UnitAddTorus.mFourierCoeff gLp n = UnitAddTorus.mFourierCoeff f n := by
    intro n
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    refine MeasureTheory.integral_congr_ae ?_
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact hcoe.mono fun z hz ↦ by simp [g, hz]
  have hint :
      (∫ z : UnitAddTorus d, ‖gLp z‖ ^ 2 ∂(Measure.pi fun _ : d ↦ AddCircle.haarAddCircle)) =
        ∫ z : UnitAddTorus d, ‖f z‖ ^ 2 := by
    calc
      (∫ z : UnitAddTorus d, ‖gLp z‖ ^ 2 ∂(Measure.pi fun _ : d ↦ AddCircle.haarAddCircle))
          = ∫ z : UnitAddTorus d, ‖f z‖ ^ 2
              ∂(Measure.pi fun _ : d ↦ AddCircle.haarAddCircle) :=
            MeasureTheory.integral_congr_ae (hcoe.mono fun z hz ↦ by simp [g, hz])
      _ = ∫ z : UnitAddTorus d, ‖f z‖ ^ 2 := by
            rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  rw [← hint]
  refine hparseval.congr_fun fun n ↦ ?_
  rw [hcoeff n]

/-- Parseval quadratic-mean identity for smooth functions on `UnitAddTorus d`. -/
theorem torusSmooth_parseval_sqMean {d : Type*} [Fintype d] {f : UnitAddTorus d → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d) :
    ∫ z : UnitAddTorus d, ‖f z‖ ^ 2 = ∑' n : d → ℤ, ‖UnitAddTorus.mFourierCoeff f n‖ ^ 2 :=
  (torusSmooth_hasSum_sq_mFourierCoeff hf).tsum_eq.symm

/-! ### 2. Poincaré Spectral-Gap and Sobolev Decay Inequalities -/

/-- Parseval `HasSum` identity for the directional derivative `UnitAddTorus.lineDeriv f w` of a
smooth torus function along an arbitrary direction `w : d → ℝ`. -/
theorem torusSmooth_hasSum_sq_lineDeriv {d : Type*} [Fintype d] {f : UnitAddTorus d → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d) (w : d → ℝ) :
    HasSum
      (fun n : d → ℤ ↦
        4 * Real.pi ^ 2 * (∑ j : d, (n j : ℝ) * w j) ^ 2 * ‖UnitAddTorus.mFourierCoeff f n‖ ^ 2)
      (∫ z : UnitAddTorus d, ‖UnitAddTorus.lineDeriv f w z‖ ^ 2) := by
  have hparseval :=
    torusSmooth_hasSum_sq_mFourierCoeff (UnitAddTorus.lineDeriv_mem_smoothFunctions hf w)
  refine hparseval.congr_fun fun n ↦ ?_
  rw [UnitAddTorus.mFourierCoeff_lineDeriv hf w n, norm_mul, mul_pow]
  have hdot : (∑ j : d, (n j : ℂ) * (w j : ℂ)) = ((∑ j : d, (n j : ℝ) * w j : ℝ) : ℂ) := by
    push_cast
    rfl
  have hpref :
      ‖2 * (Real.pi : ℂ) * Complex.I * ∑ j : d, (n j : ℂ) * (w j : ℂ)‖ ^ 2 =
        4 * Real.pi ^ 2 * (∑ j : d, (n j : ℝ) * w j) ^ 2 := by
    rw [hdot, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Real.norm_eq_abs, mul_one,
      mul_pow, mul_pow, sq_abs]
    ring
  rw [hpref]

/-- Coordinate-free frame spectral-gap Poincaré inequality for mean-zero smooth functions on
`UnitAddTorus d`: for any finite family of directions `v : ι → d → ℝ` whose Fourier symbol
`∑ i, (∑ j, n j * v i j) ^ 2` is bounded below by `c` on all nonzero frequencies `n ≠ 0`,
`4π² c ∫ ‖f‖² ≤ ∑ i, ∫ ‖lineDeriv f (v i)‖²`. -/
theorem torusSmooth_meanZero_frame_poincare {d ι : Type*} [Fintype d] [Fintype ι]
    {f : UnitAddTorus d → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d)
    (hmean : UnitAddTorus.mFourierCoeff f 0 = 0) (v : ι → d → ℝ) {c : ℝ}
    (hframe : ∀ n : d → ℤ, n ≠ 0 → c ≤ ∑ i : ι, (∑ j : d, (n j : ℝ) * v i j) ^ 2) :
    4 * Real.pi ^ 2 * c * ∫ z : UnitAddTorus d, ‖f z‖ ^ 2 ≤
      ∑ i : ι, ∫ z : UnitAddTorus d, ‖UnitAddTorus.lineDeriv f (v i) z‖ ^ 2 := by
  have hf_sum :
      HasSum (fun n : d → ℤ ↦ 4 * Real.pi ^ 2 * c * ‖UnitAddTorus.mFourierCoeff f n‖ ^ 2)
        (4 * Real.pi ^ 2 * c * ∫ z : UnitAddTorus d, ‖f z‖ ^ 2) :=
    (torusSmooth_hasSum_sq_mFourierCoeff hf).mul_left (4 * Real.pi ^ 2 * c)
  have htotal : HasSum
      (fun n : d → ℤ ↦ ∑ i : ι,
        4 * Real.pi ^ 2 * (∑ j : d, (n j : ℝ) * v i j) ^ 2 *
          ‖UnitAddTorus.mFourierCoeff f n‖ ^ 2)
      (∑ i : ι, ∫ z : UnitAddTorus d, ‖UnitAddTorus.lineDeriv f (v i) z‖ ^ 2) :=
    hasSum_sum fun i _ ↦ torusSmooth_hasSum_sq_lineDeriv hf (v i)
  rw [← hf_sum.tsum_eq, ← htotal.tsum_eq]
  refine hf_sum.summable.tsum_le_tsum (fun n ↦ ?_) htotal.summable
  by_cases hn : n = 0
  · subst hn
    simp [hmean]
  · have hfactor :
        4 * Real.pi ^ 2 * c ≤
          ∑ i : ι, 4 * Real.pi ^ 2 * (∑ j : d, (n j : ℝ) * v i j) ^ 2 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hframe n hn) (by positivity)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hfactor (sq_nonneg _)

/-- Spectral-gap Poincaré inequality relating the $L^2$ norm of a mean-zero smooth function on
`UnitAddTorus d` to the sum of the $L^2$ norms of its coordinate directional derivatives. -/
theorem torusSmooth_meanZero_lineDeriv_poincare {d : Type*} [Fintype d] [DecidableEq d]
    {f : UnitAddTorus d → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d)
    (hmean : UnitAddTorus.mFourierCoeff f 0 = 0) :
    4 * Real.pi ^ 2 * ∫ z : UnitAddTorus d, ‖f z‖ ^ 2 ≤
      ∑ i : d, ∫ z : UnitAddTorus d, ‖UnitAddTorus.lineDeriv f (Pi.single i 1) z‖ ^ 2 := by
  have hframe : ∀ n : d → ℤ, n ≠ 0 →
      (1 : ℝ) ≤ ∑ i : d, (∑ j : d, (n j : ℝ) * (Pi.single i (1 : ℝ) : d → ℝ) j) ^ 2 := by
    intro n hn
    have hcoord : ∀ i : d, (∑ j : d, (n j : ℝ) * (Pi.single i (1 : ℝ) : d → ℝ) j) = (n i : ℝ) := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp_rw [hcoord]
    obtain ⟨i₀, hi₀⟩ : ∃ i : d, n i ≠ 0 := Function.ne_iff.mp hn
    have hi₀_sq : (1 : ℝ) ≤ (n i₀ : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ |n i₀| := Int.one_le_abs hi₀
      have h1r : (1 : ℝ) ≤ |(n i₀ : ℝ)| := by exact_mod_cast h1
      have hsq : (1 : ℝ) ^ 2 ≤ |(n i₀ : ℝ)| ^ 2 := pow_le_pow_left₀ zero_le_one h1r 2
      simpa [sq_abs] using hsq
    exact hi₀_sq.trans (Finset.single_le_sum (fun i _ ↦ sq_nonneg (n i : ℝ)) (Finset.mem_univ i₀))
  simpa [mul_one] using
    torusSmooth_meanZero_frame_poincare hf hmean (fun i : d ↦ Pi.single i (1 : ℝ)) hframe

/-- Poincaré quadratic-mean bound in terms of the $C^N$ derivative bound (`1 ≤ N`) for
mean-zero smooth functions on `UnitAddTorus d`. -/
theorem torusSmooth_meanZero_poincare_sqMean_le {d : Type*} [Fintype d]
    {f : UnitAddTorus d → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d)
    (hmean : UnitAddTorus.mFourierCoeff f 0 = 0) {N : ℕ} (hN : 1 ≤ N) {M : ℝ}
    (hM : TauCeti.UnitAddTorus.DerivBound N M f) :
    ∫ z : UnitAddTorus d, ‖f z‖ ^ 2 ≤ (Fintype.card d : ℝ) / (4 * Real.pi ^ 2) * M ^ 2 := by
  classical
  have hderiv_le : ∀ i : d, ∀ z : UnitAddTorus d,
      ‖UnitAddTorus.lineDeriv f (Pi.single i 1) z‖ ≤ M := by
    intro i z
    obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    have hcd := TauCeti.UnitAddTorus.mem_smoothFunctions.mp hf
    rw [UnitAddTorus.lineDeriv_coe x (Pi.single i 1) (hcd.differentiable (by simp) x)]
    have hop := (fderiv ℝ (fun y : d → ℝ ↦ f fun j ↦ (y j : UnitAddCircle)) x).le_opNorm
      (Pi.single i 1)
    have h1 : ‖fderiv ℝ (fun y : d → ℝ ↦ f fun j ↦ (y j : UnitAddCircle)) x‖ ≤ M := by
      rw [← norm_iteratedFDeriv_one]
      exact hM.norm_iteratedFDeriv_le hN x
    have hsingle : ‖(Pi.single i (1 : ℝ) : d → ℝ)‖ ≤ 1 := by simp [Pi.norm_single]
    calc
      ‖(fderiv ℝ (fun y : d → ℝ ↦ f fun j ↦ (y j : UnitAddCircle)) x) (Pi.single i 1)‖
          ≤ ‖fderiv ℝ (fun y : d → ℝ ↦ f fun j ↦ (y j : UnitAddCircle)) x‖ *
              ‖(Pi.single i (1 : ℝ) : d → ℝ)‖ := hop
      _ ≤ M * 1 := mul_le_mul h1 hsingle (norm_nonneg _) hM.nonneg
      _ = M := mul_one M
  have hint_le : ∀ i : d,
      ∫ z : UnitAddTorus d, ‖UnitAddTorus.lineDeriv f (Pi.single i 1) z‖ ^ 2 ≤ M ^ 2 := by
    intro i
    have hdb : TauCeti.UnitAddTorus.DerivBound 0 M (UnitAddTorus.lineDeriv f (Pi.single i 1)) := by
      rw [TauCeti.UnitAddTorus.derivBound_iff]
      intro j hj x
      obtain rfl := Nat.le_zero.mp hj
      simpa [norm_iteratedFDeriv_zero] using hderiv_le i (fun k ↦ (x k : UnitAddCircle))
    exact torusSmooth_derivBound_sqMean_le
      (UnitAddTorus.lineDeriv_mem_smoothFunctions hf (Pi.single i 1)) hdb
  have hsum_le :
      (∑ i : d, ∫ z : UnitAddTorus d, ‖UnitAddTorus.lineDeriv f (Pi.single i 1) z‖ ^ 2) ≤
        (Fintype.card d : ℝ) * M ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hint_le i).trans_eq (by simp)
  have hmul_le := (torusSmooth_meanZero_lineDeriv_poincare hf hmean).trans hsum_le
  have hpi : 0 < 4 * Real.pi ^ 2 := by positivity
  calc
    ∫ z : UnitAddTorus d, ‖f z‖ ^ 2
        ≤ ((Fintype.card d : ℝ) * M ^ 2) / (4 * Real.pi ^ 2) :=
          (le_div_iff₀ hpi).mpr (by rw [mul_comm]; exact hmul_le)
    _ = (Fintype.card d : ℝ) / (4 * Real.pi ^ 2) * M ^ 2 := by ring

/-- Pointwise Wiener-algebra bound `‖f z‖ ≤ ∑' n, ‖mFourierCoeff f n‖` for smooth functions on
`UnitAddTorus d`. -/
theorem torusSmooth_norm_le_tsum_mFourierCoeff {d : Type*} [Fintype d] {f : UnitAddTorus d → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d) (z : UnitAddTorus d) :
    ‖f z‖ ≤ ∑' n : d → ℤ, ‖UnitAddTorus.mFourierCoeff f n‖ := by
  have hpt : HasSum (fun n : d → ℤ ↦ UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourier n z)
      (f z) :=
    (Pi.hasSum.mp (TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier hf)) z
  have hsum : Summable (fun n : d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff f n‖) := by
    simpa using TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow hf le_rfl 0
  have hsum_term : Summable (fun n : d → ℤ ↦
      ‖UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourier n z‖) := by
    refine hsum.congr fun n ↦ ?_
    rw [norm_smul, UnitAddTorus.norm_mFourier_apply, mul_one]
  have hbound := norm_tsum_le_tsum_norm hsum_term
  rw [hpt.tsum_eq] at hbound
  refine hbound.trans_eq (tsum_congr fun n ↦ ?_)
  rw [norm_smul, UnitAddTorus.norm_mFourier_apply, mul_one]

/-- Quadratic-mean Wiener-algebra bound `√(∫ z, ‖f z‖ ^ 2) ≤ ∑' n, ‖mFourierCoeff f n‖` for
smooth functions on `UnitAddTorus d`. -/
theorem torusSmooth_sqrt_sqMean_le_tsum_mFourierCoeff {d : Type*} [Fintype d]
    {f : UnitAddTorus d → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d) :
    Real.sqrt (∫ z : UnitAddTorus d, ‖f z‖ ^ 2) ≤
      ∑' n : d → ℤ, ‖UnitAddTorus.mFourierCoeff f n‖ := by
  have hcont : Continuous f := TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hf
  let S : ℝ := ∑' n : d → ℤ, ‖UnitAddTorus.mFourierCoeff f n‖
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun n ↦ norm_nonneg _
  have hint_sq : MeasureTheory.Integrable (fun z : UnitAddTorus d ↦ ‖f z‖ ^ 2) :=
    (hcont.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_const : MeasureTheory.Integrable (fun _ : UnitAddTorus d ↦ S ^ 2) :=
    MeasureTheory.integrable_const (S ^ 2)
  have hsq : ∫ z : UnitAddTorus d, ‖f z‖ ^ 2 ≤ S ^ 2 := by
    calc
      ∫ z : UnitAddTorus d, ‖f z‖ ^ 2
          ≤ ∫ _ : UnitAddTorus d, S ^ 2 :=
            MeasureTheory.integral_mono hint_sq hint_const fun z ↦
              pow_le_pow_left₀ (norm_nonneg _) (torusSmooth_norm_le_tsum_mFourierCoeff hf z) 2
      _ = S ^ 2 := by simp [MeasureTheory.probReal_univ]
  exact Real.sqrt_le_iff.mpr ⟨hS_nonneg, hsq⟩

/-- Weighted Sobolev Fourier-coefficient decay bound from `DerivBound (N + Fintype.card d + 1)`.
-/
theorem torusSmooth_sobolev_fourierCoeff_decay_le {d : Type*} [Fintype d]
    {f : UnitAddTorus d → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d)
    {N : ℕ} {M : ℝ} (hM : TauCeti.UnitAddTorus.DerivBound (N + Fintype.card d + 1) M f) :
    ∑' n : d → ℤ, (1 + ‖n‖) ^ N * ‖UnitAddTorus.mFourierCoeff f n‖ ≤
      2 ^ (N + Fintype.card d + 2) * M *
        ∑' n : d → ℤ, ((1 + ‖n‖) ^ (Fintype.card d + 1))⁻¹ := by
  have hcd : ContDiff ℝ (N + Fintype.card d + 1)
      (fun x : d → ℝ ↦ f fun i ↦ (x i : UnitAddCircle)) :=
    (TauCeti.UnitAddTorus.mem_smoothFunctions.mp hf).of_le (mod_cast le_top)
  have hsum_lhs : Summable (fun n : d → ℤ ↦ (1 + ‖n‖) ^ N * ‖UnitAddTorus.mFourierCoeff f n‖) := by
    simpa [mul_comm] using
      TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow hf zero_le_one N
  have hsum_rhs : Summable (fun n : d → ℤ ↦ 2 ^ (N + Fintype.card d + 2) * M *
      ((1 + ‖n‖) ^ (Fintype.card d + 1))⁻¹) :=
    (TauCeti.summable_pi_int_inv_one_add_norm_pow (d := d)).mul_left
      (2 ^ (N + Fintype.card d + 2) * M)
  rw [← tsum_mul_left]
  exact hsum_lhs.tsum_le_tsum
    (fun n ↦ TauCeti.UnitAddTorus.one_add_norm_pow_mul_norm_mFourierCoeff_le_mul_inv hcd hM n)
    hsum_rhs

/-! ### 3. Scalar Scaling, Product, and Fourier Modulation Bounds -/

/-- Scaling by a nonzero complex scalar `c ≠ 0` preserves membership in
`TauCeti.UnitAddTorus.smoothFunctions d` bijectively. -/
theorem torusSmooth_smul_mem_smoothFunctions_iff {d : Type*} [Fintype d]
    {c : ℂ} (hc : c ≠ 0) {f : UnitAddTorus d → ℂ} :
    c • f ∈ TauCeti.UnitAddTorus.smoothFunctions d ↔
      f ∈ TauCeti.UnitAddTorus.smoothFunctions d := by
  constructor
  · intro hcf
    have hsm := (TauCeti.UnitAddTorus.smoothFunctions d).smul_mem c⁻¹ hcf
    rwa [inv_smul_smul₀ hc] at hsm
  · intro hf
    exact (TauCeti.UnitAddTorus.smoothFunctions d).smul_mem c hf

private lemma iteratedFDeriv_const_smul_eq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    (c : ℂ) (j : ℕ) (g : E → F) (x : E) :
    iteratedFDeriv ℝ j (fun y ↦ c • g y) x = c • iteratedFDeriv ℝ j g x := by
  by_cases hc : c = 0
  · subst hc
    simp
  · induction j generalizing x with
    | zero =>
      ext v
      simp
    | succ j ih =>
      have hfun : iteratedFDeriv ℝ j (fun y ↦ c • g y) = fun y ↦ c • iteratedFDeriv ℝ j g y :=
        funext ih
      have hdiff_iff :
          DifferentiableAt ℝ (fun y ↦ c • iteratedFDeriv ℝ j g y) x ↔
            DifferentiableAt ℝ (iteratedFDeriv ℝ j g) x := by
        constructor
        · intro h
          have h' : (fun y ↦ c⁻¹ • (c • iteratedFDeriv ℝ j g y)) = iteratedFDeriv ℝ j g := by
            ext y v
            simp [inv_smul_smul₀ hc]
          rw [← h']
          exact h.const_smul c⁻¹
        · intro h
          exact h.const_smul c
      have hfderiv : fderiv ℝ (fun y ↦ c • iteratedFDeriv ℝ j g y) x =
          c • fderiv ℝ (iteratedFDeriv ℝ j g) x := by
        by_cases hd : DifferentiableAt ℝ (iteratedFDeriv ℝ j g) x
        · exact fderiv_const_smul hd c
        · have hd' : ¬ DifferentiableAt ℝ (fun y ↦ c • iteratedFDeriv ℝ j g y) x :=
            fun h ↦ hd (hdiff_iff.mp h)
          rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd',
            smul_zero]
      ext v
      simp only [iteratedFDeriv_succ_apply_left, smul_apply]
      rw [hfun, hfderiv]
      simp

/-- Scaling by any `c : ℂ` scales `TauCeti.UnitAddTorus.DerivBound N M f` to
`DerivBound N (‖c‖ * M) (c • f)`, without requiring smoothness of `f`. -/
theorem torusSmooth_smul_derivBound {d : Type*} [Fintype d]
    (c : ℂ) {N : ℕ} {M : ℝ} {f : UnitAddTorus d → ℂ}
    (hM : TauCeti.UnitAddTorus.DerivBound N M f) :
    TauCeti.UnitAddTorus.DerivBound N (‖c‖ * M) (c • f) := by
  rw [TauCeti.UnitAddTorus.derivBound_iff]
  intro j hj x
  have hlift : (fun y : d → ℝ ↦ (c • f) fun i ↦ (y i : UnitAddCircle)) =
      fun y ↦ c • f fun i ↦ (y i : UnitAddCircle) := rfl
  rw [hlift, iteratedFDeriv_const_smul_eq c j _ x, norm_smul]
  exact mul_le_mul_of_nonneg_left (hM.norm_iteratedFDeriv_le hj x) (norm_nonneg c)

/-- For any nonzero complex scalar `c ≠ 0`, `DerivBound N (‖c‖ * M) (c • f)` holds if and only if
`DerivBound N M f` holds. -/
theorem torusSmooth_smul_derivBound_iff {d : Type*} [Fintype d]
    {c : ℂ} (hc : c ≠ 0) {N : ℕ} {M : ℝ} {f : UnitAddTorus d → ℂ} :
    TauCeti.UnitAddTorus.DerivBound N (‖c‖ * M) (c • f) ↔
      TauCeti.UnitAddTorus.DerivBound N M f := by
  simp only [TauCeti.UnitAddTorus.derivBound_iff]
  refine forall_congr' fun j ↦ forall_congr' fun _ ↦ forall_congr' fun x ↦ ?_
  have hlift : (fun y : d → ℝ ↦ (c • f) fun i ↦ (y i : UnitAddCircle)) =
      fun y ↦ c • f fun i ↦ (y i : UnitAddCircle) := rfl
  rw [hlift, iteratedFDeriv_const_smul_eq c j _ x, norm_smul]
  exact mul_le_mul_iff_right₀ (norm_pos_iff.mpr hc)

/-- `TauCeti.UnitAddTorus.DerivBound` is invariant under scaling by any unimodular complex scalar
`‖c‖ = 1`. -/
theorem torusSmooth_unitScalar_derivBound_iff {d : Type*} [Fintype d]
    {c : ℂ} (hc : ‖c‖ = 1) {N : ℕ} {M : ℝ} {f : UnitAddTorus d → ℂ} :
    TauCeti.UnitAddTorus.DerivBound N M (c • f) ↔
      TauCeti.UnitAddTorus.DerivBound N M f := by
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hc
    norm_num at hc
  simpa [hc] using torusSmooth_smul_derivBound_iff (N := N) (M := M) (f := f) hc_ne

/-- Scaling by any unimodular complex scalar `‖c‖ = 1` preserves `eLpNorm` for every `p : ℝ≥0∞`.
-/
theorem torusSmooth_unitScalar_eLpNorm {d : Type*} [Fintype d]
    {c : ℂ} (hc : ‖c‖ = 1) (f : UnitAddTorus d → ℂ) (p : ℝ≥0∞) :
    MeasureTheory.eLpNorm (c • f) p MeasureTheory.volume =
      MeasureTheory.eLpNorm f p MeasureTheory.volume := by
  rw [MeasureTheory.eLpNorm_const_smul, ← ofReal_norm, hc, ENNReal.ofReal_one, one_mul]

/-- Explicit $C^N$ derivative bound for a complex-scaled Fourier monomial
`c • (UnitAddTorus.mFourier n : UnitAddTorus d → ℂ)`. -/
theorem torusSmooth_smul_mFourier_derivBound {d : Type*} [Fintype d]
    (c : ℂ) (n : d → ℤ) (N : ℕ) :
    TauCeti.UnitAddTorus.DerivBound N
      (‖c‖ * (1 + 2 * Real.pi * Fintype.card d * ‖n‖) ^ N)
      (c • (UnitAddTorus.mFourier n : UnitAddTorus d → ℂ)) :=
  torusSmooth_smul_derivBound c (TauCeti.UnitAddTorus.derivBound_mFourier n N)

/-- Pointwise multiplication preserves `TauCeti.UnitAddTorus.smoothFunctions d`. -/
theorem torusSmooth_mul_mem_smoothFunctions {d : Type*} [Fintype d]
    {f g : UnitAddTorus d → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d)
    (hg : g ∈ TauCeti.UnitAddTorus.smoothFunctions d) :
    f * g ∈ TauCeti.UnitAddTorus.smoothFunctions d := by
  rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
  exact (TauCeti.UnitAddTorus.mem_smoothFunctions.mp hf).mul
    (TauCeti.UnitAddTorus.mem_smoothFunctions.mp hg)

/-- Uniform Leibniz derivative bound `DerivBound N (2 ^ N * (M₁ * M₂)) (f * g)` for the pointwise
product of two smooth torus functions. -/
theorem torusSmooth_mul_derivBound {d : Type*} [Fintype d]
    {f g : UnitAddTorus d → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d)
    (hg : g ∈ TauCeti.UnitAddTorus.smoothFunctions d)
    {N : ℕ} {M₁ M₂ : ℝ}
    (hM₁ : TauCeti.UnitAddTorus.DerivBound N M₁ f)
    (hM₂ : TauCeti.UnitAddTorus.DerivBound N M₂ g) :
    TauCeti.UnitAddTorus.DerivBound N (2 ^ N * (M₁ * M₂)) (f * g) := by
  have hf_cd : ContDiff ℝ N (fun x : d → ℝ ↦ f fun i ↦ (x i : UnitAddCircle)) :=
    (TauCeti.UnitAddTorus.mem_smoothFunctions.mp hf).of_le (mod_cast le_top)
  have hg_cd : ContDiff ℝ N (fun x : d → ℝ ↦ g fun i ↦ (x i : UnitAddCircle)) :=
    (TauCeti.UnitAddTorus.mem_smoothFunctions.mp hg).of_le (mod_cast le_top)
  have hle := ContDiff.norm_iteratedFDeriv_mul_le_two_pow hf_cd hg_cd
    (fun j hj x ↦ hM₁.norm_iteratedFDeriv_le hj x)
    (fun j hj x ↦ hM₂.norm_iteratedFDeriv_le hj x)
  rw [TauCeti.UnitAddTorus.derivBound_iff]
  intro j hj x
  exact hle j hj x

/-- Complex-scaled Fourier modulation preserves `TauCeti.UnitAddTorus.smoothFunctions d`. -/
theorem torusSmooth_mFourier_mul_mem_smoothFunctions {d : Type*} [Fintype d]
    (c : ℂ) (n : d → ℤ) {f : UnitAddTorus d → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d) :
    (fun z : UnitAddTorus d ↦ c * UnitAddTorus.mFourier n z * f z) ∈
      TauCeti.UnitAddTorus.smoothFunctions d := by
  have hfun : (fun z : UnitAddTorus d ↦ c * UnitAddTorus.mFourier n z * f z) =
      c • ((UnitAddTorus.mFourier n : UnitAddTorus d → ℂ) * f) := by
    ext z
    simp [mul_assoc]
  rw [hfun]
  exact (TauCeti.UnitAddTorus.smoothFunctions d).smul_mem c
    (torusSmooth_mul_mem_smoothFunctions (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions n) hf)

/-- Explicit Leibniz derivative bound for complex-scaled Fourier modulation of a smooth torus
function `f`. -/
theorem torusSmooth_mFourier_mul_derivBound {d : Type*} [Fintype d]
    (c : ℂ) (n : d → ℤ) {f : UnitAddTorus d → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d) {N : ℕ} {M : ℝ}
    (hM : TauCeti.UnitAddTorus.DerivBound N M f) :
    TauCeti.UnitAddTorus.DerivBound N
      (‖c‖ * (2 * (1 + 2 * Real.pi * Fintype.card d * ‖n‖)) ^ N * M)
      (fun z : UnitAddTorus d ↦ c * UnitAddTorus.mFourier n z * f z) := by
  have hfun : (fun z : UnitAddTorus d ↦ c * UnitAddTorus.mFourier n z * f z) =
      c • ((UnitAddTorus.mFourier n : UnitAddTorus d → ℂ) * f) := by
    ext z
    simp [mul_assoc]
  have hprod := torusSmooth_mul_derivBound
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions n) hf
    (TauCeti.UnitAddTorus.derivBound_mFourier n N) hM
  have hscaled := torusSmooth_smul_derivBound c hprod
  have hconst :
      ‖c‖ * (2 ^ N * ((1 + 2 * Real.pi * Fintype.card d * ‖n‖) ^ N * M)) =
        ‖c‖ * (2 * (1 + 2 * Real.pi * Fintype.card d * ‖n‖)) ^ N * M := by
    rw [mul_pow]
    ring
  rw [hfun, ← hconst]
  exact hscaled

end PaperLib.Analysis.Fourier

end

end
