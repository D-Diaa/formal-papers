module

public import PaperLib.Analysis.Sobolev.WeightedSpace.Basic
public import PaperLib.Statistics.Nonparametric.WeakResidualCone
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weighted Sobolev Dual Norms, Space–Time Energy Norms, and Window Survival Weights

This module extends `PaperLib.Analysis.Sobolev.WeightedSpace.Basic` under standard Lean axioms
with:

* Classical-to-Sobolev embedding `WeightedSobolev.WeightedH1.ofContDiffMemLp` of $C^1$ functions
  in $L^2(w\,dx)$ with gradient in $L^2(w\,dx)$ into `WeightedH1 w ⊤`, together with its a.e.
  value/gradient characterizations and squared graph norm identity.
* The weighted $H^{-1}(w)$ dual norm `WeightedSobolev.weightedH1DualNorm`, its equivalence with
  the operator norm on continuous linear functionals, and the $L^2(w\,dx)$ domination bound
  `WeightedSobolev.weightedH1DualNormFun_le_L2`.
* Space–time Sobolev energy norms `WeightedSobolev.spaceTimeL2NormSq`,
  `WeightedSobolev.spaceTimeH1NormSq`, `WeightedSobolev.spaceTimeH1Norm`, and dual norms
  `WeightedSobolev.spaceTimeDualNormSq`, `WeightedSobolev.spaceTimeDualNorm`, showing that
  `spaceTimeH1Norm` is symmetric and positively homogeneous (`Statistics.IsSymPosHomog`) and
  establishing the time-integrated Cauchy–Schwarz pairing inequality.
* The affine window survival weight `WeightedSobolev.windowSurvivalWeight` and the Fubini
  endpoint-averaging identity `WeightedSobolev.integral_endpoint_avg_eq_weighted`.

tex` for the corresponding
mathematical exposition (`\label{wh1dual:sec:overview}`).
-/

namespace WeightedSobolev

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace

/-! ### Classical-to-Sobolev embedding -/

namespace WeightedH1

section OfContDiffMemLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Embed a `C¹` function `ψ : E → ℝ` with `ψ ∈ L²(w dx)` and `∇ ψ ∈ L²(w dx)` into the
whole-space weighted Hilbert–Sobolev space `WeightedH1 w ⊤`. -/
def ofContDiffMemLp (w : E → ℝ) (ψ : E → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hmem : MemLp ψ 2 (weightedLebesgue w)) (hgmem : MemLp (∇ ψ) 2 (weightedLebesgue w)) :
    WeightedH1 w ⊤ :=
  mkOfMemLp ψ (∇ ψ)
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using hmem)
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using hgmem)
    (hasWeakFDerivOn_gradient_of_contDiffOn hψ.contDiffOn)

/-- Unfolding lemma for `WeightedH1.ofContDiffMemLp`. -/
theorem ofContDiffMemLp_def (w : E → ℝ) (ψ : E → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hmem : MemLp ψ 2 (weightedLebesgue w)) (hgmem : MemLp (∇ ψ) 2 (weightedLebesgue w)) :
    ofContDiffMemLp w ψ hψ hmem hgmem =
      mkOfMemLp ψ (∇ ψ)
        (by simpa only [Opens.coe_top, Measure.restrict_univ] using hmem)
        (by simpa only [Opens.coe_top, Measure.restrict_univ] using hgmem)
        (hasWeakFDerivOn_gradient_of_contDiffOn hψ.contDiffOn) := by
  rfl

/-- Almost-everywhere value representative of `WeightedH1.ofContDiffMemLp`. -/
theorem value_ofContDiffMemLp_ae (w : E → ℝ) (ψ : E → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hmem : MemLp ψ 2 (weightedLebesgue w)) (hgmem : MemLp (∇ ψ) 2 (weightedLebesgue w)) :
    ⇑(value (ofContDiffMemLp w ψ hψ hmem hgmem)) =ᵐ[weightedLebesgue w] ψ := by
  rw [ofContDiffMemLp_def]
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    value_mkOfMemLp_ae (w := w) (Ω := ⊤) ψ (∇ ψ)
      (by simpa only [Opens.coe_top, Measure.restrict_univ] using hmem)
      (by simpa only [Opens.coe_top, Measure.restrict_univ] using hgmem)
      (hasWeakFDerivOn_gradient_of_contDiffOn hψ.contDiffOn)

/-- Almost-everywhere weak-gradient representative of `WeightedH1.ofContDiffMemLp`. -/
theorem gradient_ofContDiffMemLp_ae (w : E → ℝ) (ψ : E → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hmem : MemLp ψ 2 (weightedLebesgue w)) (hgmem : MemLp (∇ ψ) 2 (weightedLebesgue w)) :
    ⇑(gradient (ofContDiffMemLp w ψ hψ hmem hgmem)) =ᵐ[weightedLebesgue w] ∇ ψ := by
  rw [ofContDiffMemLp_def]
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    gradient_mkOfMemLp_ae (w := w) (Ω := ⊤) ψ (∇ ψ)
      (by simpa only [Opens.coe_top, Measure.restrict_univ] using hmem)
      (by simpa only [Opens.coe_top, Measure.restrict_univ] using hgmem)
      (hasWeakFDerivOn_gradient_of_contDiffOn hψ.contDiffOn)

/-- Squared graph norm identity for `WeightedH1.ofContDiffMemLp`. -/
theorem norm_sq_ofContDiffMemLp (w : E → ℝ) (ψ : E → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hmem : MemLp ψ 2 (weightedLebesgue w)) (hgmem : MemLp (∇ ψ) 2 (weightedLebesgue w)) :
    ‖ofContDiffMemLp w ψ hψ hmem hgmem‖ ^ 2 =
      (∫ x, ψ x ^ 2 ∂weightedLebesgue w) + ∫ x, ‖∇ ψ x‖ ^ 2 ∂weightedLebesgue w := by
  rw [norm_sq_eq_top]
  congr 1
  · exact integral_congr_ae <| (value_ofContDiffMemLp_ae w ψ hψ hmem hgmem).mono fun _ hx ↦ by
      dsimp only; rw [hx]
  · exact integral_congr_ae <| (gradient_ofContDiffMemLp_ae w ψ hψ hmem hgmem).mono fun _ hx ↦ by
      dsimp only; rw [hx]

end OfContDiffMemLp

end WeightedH1

/-! ### Weighted `H⁻¹(w)` dual norm -/

section DualNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Dual norm of a functional `ℓ : WeightedH1 w ⊤ → ℝ`, defined as the supremum of `ℓ ψ / ‖ψ‖`
over nonzero test elements `ψ ∈ WeightedH1 w ⊤`. -/
def weightedH1DualNorm (w : E → ℝ) (ℓ : WeightedH1 w ⊤ → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ ψ : WeightedH1 w ⊤, ψ ≠ 0 ∧ r = ℓ ψ / ‖ψ‖ }

/-- Unfolding lemma for `weightedH1DualNorm`. -/
theorem weightedH1DualNorm_def (w : E → ℝ) (ℓ : WeightedH1 w ⊤ → ℝ) :
    weightedH1DualNorm w ℓ =
      sSup { r : ℝ | ∃ ψ : WeightedH1 w ⊤, ψ ≠ 0 ∧ r = ℓ ψ / ‖ψ‖ } := by
  rfl

/-- The weighted dual norm of an odd functional is nonnegative. -/
theorem weightedH1DualNorm_nonneg {w : E → ℝ} {ℓ : WeightedH1 w ⊤ → ℝ}
    (hodd : ∀ ψ, ℓ (-ψ) = -ℓ ψ) :
    0 ≤ weightedH1DualNorm w ℓ := by
  rw [weightedH1DualNorm_def]
  set S : Set ℝ := { r : ℝ | ∃ ψ : WeightedH1 w ⊤, ψ ≠ 0 ∧ r = ℓ ψ / ‖ψ‖ }
  by_cases hne : S.Nonempty
  · by_cases hbdd : BddAbove S
    · rcases hne with ⟨r, ψ, hψ, rfl⟩
      rcases le_total 0 (ℓ ψ / ‖ψ‖) with hr | hr
      · exact le_trans hr (le_csSup hbdd ⟨ψ, hψ, rfl⟩)
      · have hneg_mem : -(ℓ ψ / ‖ψ‖) ∈ S := by
          refine ⟨-ψ, neg_ne_zero.mpr hψ, ?_⟩
          rw [hodd, norm_neg, neg_div]
        exact le_trans (neg_nonneg.mpr hr) (le_csSup hbdd hneg_mem)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- The weighted dual norm of the zero functional is `0`. -/
@[simp]
theorem weightedH1DualNorm_zero (w : E → ℝ) : weightedH1DualNorm w 0 = 0 := by
  refine le_antisymm ?_ (weightedH1DualNorm_nonneg fun _ ↦ by simp)
  rw [weightedH1DualNorm_def]
  refine Real.sSup_le ?_ le_rfl
  rintro r ⟨ψ, _, rfl⟩
  simp

/-- If `|ℓ ψ| ≤ C * ‖ψ‖` for all `ψ` with `0 ≤ C`, then `weightedH1DualNorm w ℓ ≤ C`. -/
theorem weightedH1DualNorm_le_of_bound {w : E → ℝ} {ℓ : WeightedH1 w ⊤ → ℝ} {C : ℝ}
    (hbound : ∀ ψ, |ℓ ψ| ≤ C * ‖ψ‖) (hC : 0 ≤ C) :
    weightedH1DualNorm w ℓ ≤ C := by
  rw [weightedH1DualNorm_def]
  refine Real.sSup_le ?_ hC
  rintro r ⟨ψ, hψ, rfl⟩
  have hpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  rw [div_le_iff₀ hpos]
  exact le_trans (le_abs_self (ℓ ψ)) (hbound ψ)

/-- Pointwise dual pairing bound `|ℓ ψ| ≤ weightedH1DualNorm w ℓ * ‖ψ‖` for an odd bounded
functional. -/
theorem abs_apply_le_weightedH1DualNorm_mul {w : E → ℝ} {ℓ : WeightedH1 w ⊤ → ℝ}
    (hodd : ∀ ψ, ℓ (-ψ) = -ℓ ψ) (hbdd : ∃ C, ∀ ψ, |ℓ ψ| ≤ C * ‖ψ‖) (ψ : WeightedH1 w ⊤) :
    |ℓ ψ| ≤ weightedH1DualNorm w ℓ * ‖ψ‖ := by
  by_cases hψ : ψ = 0
  · subst hψ
    have h0 : ℓ 0 = 0 := by
      have h := hodd 0
      rw [neg_zero] at h
      linarith
    simp [h0]
  · have hpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
    rw [weightedH1DualNorm_def]
    set S : Set ℝ := { r : ℝ | ∃ φ : WeightedH1 w ⊤, φ ≠ 0 ∧ r = ℓ φ / ‖φ‖ }
    have hbddS : BddAbove S := by
      rcases hbdd with ⟨C, hC⟩
      refine ⟨C, ?_⟩
      rintro r ⟨φ, hφ, rfl⟩
      have hφpos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
      rw [div_le_iff₀ hφpos]
      exact le_trans (le_abs_self (ℓ φ)) (hC φ)
    have h1 : ℓ ψ / ‖ψ‖ ≤ sSup S := le_csSup hbddS ⟨ψ, hψ, rfl⟩
    have h2 : -(ℓ ψ / ‖ψ‖) ≤ sSup S := by
      refine le_csSup hbddS ⟨-ψ, neg_ne_zero.mpr hψ, ?_⟩
      rw [hodd, norm_neg, neg_div]
    have habs : |ℓ ψ / ‖ψ‖| ≤ sSup S := abs_le.mpr ⟨by linarith, h1⟩
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at habs
    exact habs

/-- For a continuous linear functional `ℓ : WeightedH1 w ⊤ →L[ℝ] ℝ`, `weightedH1DualNorm w ℓ`
coincides with the operator norm `‖ℓ‖`. -/
theorem weightedH1DualNorm_clm_eq_opNorm {w : E → ℝ} (ℓ : WeightedH1 w ⊤ →L[ℝ] ℝ) :
    weightedH1DualNorm w ℓ = ‖ℓ‖ := by
  refine le_antisymm ?_ ?_
  · refine weightedH1DualNorm_le_of_bound (fun ψ ↦ ?_) (norm_nonneg ℓ)
    simpa only [Real.norm_eq_abs] using ℓ.le_opNorm ψ
  · refine ContinuousLinearMap.opNorm_le_bound ℓ
      (weightedH1DualNorm_nonneg fun ψ ↦ map_neg ℓ ψ) fun ψ ↦ ?_
    rw [Real.norm_eq_abs]
    exact abs_apply_le_weightedH1DualNorm_mul (fun φ ↦ map_neg ℓ φ)
      ⟨‖ℓ‖, fun φ ↦ by simpa only [Real.norm_eq_abs] using ℓ.le_opNorm φ⟩ ψ

/-- Weighted `H⁻¹(w)` dual norm of a function `F : E → ℝ` acting by `L²(w dx)` integration
against `WeightedH1.value`. -/
def weightedH1DualNormFun (w : E → ℝ) (F : E → ℝ) : ℝ :=
  weightedH1DualNorm w (fun ψ ↦ ∫ x, F x * WeightedH1.value ψ x ∂weightedLebesgue w)

/-- Unfolding lemma for `weightedH1DualNormFun`. -/
theorem weightedH1DualNormFun_def (w : E → ℝ) (F : E → ℝ) :
    weightedH1DualNormFun w F =
      weightedH1DualNorm w (fun ψ ↦ ∫ x, F x * WeightedH1.value ψ x ∂weightedLebesgue w) := by
  rfl

private lemma memLp_toLp_norm_eq_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  have hsq : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (hf.toLp f)]
    refine integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, Real.norm_eq_abs, sq_abs]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hinner : ∫ x, f x * g x ∂μ = ⟪hf.toLp f, hg.toLp g⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ((hf.coeFn_toLp.and hg.coeFn_toLp).mono fun x ⟨hfx, hgx⟩ ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, hfx, hgx, mul_comm]
  rw [hinner, ← memLp_toLp_norm_eq_sqrt_integral_sq hf, ← memLp_toLp_norm_eq_sqrt_integral_sq hg]
  exact abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)

/-- The weighted `H⁻¹(w)` dual norm of `F ∈ L²(w dx)` is bounded by its `L²(w dx)` norm. -/
theorem weightedH1DualNormFun_le_L2 {w : E → ℝ} {F : E → ℝ}
    (hF : MemLp F 2 (weightedLebesgue w)) :
    weightedH1DualNormFun w F ≤ Real.sqrt (∫ x, F x ^ 2 ∂weightedLebesgue w) := by
  rw [weightedH1DualNormFun_def]
  refine weightedH1DualNorm_le_of_bound (fun ψ ↦ ?_) (Real.sqrt_nonneg _)
  have hψ : MemLp (WeightedH1.value ψ) 2 (weightedLebesgue w) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (WeightedH1.value ψ)
  have hcs := abs_integral_mul_le_sqrt_mul_sqrt hF hψ
  have hval_norm :
      Real.sqrt (∫ x, WeightedH1.value ψ x ^ 2 ∂weightedLebesgue w) = ‖WeightedH1.value ψ‖ := by
    have hsq : ∫ x, WeightedH1.value ψ x ^ 2 ∂weightedLebesgue w = ‖WeightedH1.value ψ‖ ^ 2 := by
      have h1 :
          ∫ x, ‖WeightedH1.value ψ x‖ ^ 2 ∂weightedLebesgue w = ‖WeightedH1.value ψ‖ ^ 2 := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          Lp.integral_norm_sq_eq_norm_sq (WeightedH1.value ψ)
      rw [← h1]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
    rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hval_norm] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left (WeightedH1.norm_value_le ψ) (Real.sqrt_nonneg _))

end DualNorm

/-! ### Space–time Sobolev norms and dual norms -/

section SpaceTimeNorms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Squared space–time weighted `L²` norm
`∫ t in I, (∫ x, φ t x ^ 2 ∂weightedLebesgue (ρ t)) ∂ν`. -/
def spaceTimeL2NormSq (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ) (φ : ℝ → E → ℝ) : ℝ :=
  ∫ t in I, (∫ x, φ t x ^ 2 ∂weightedLebesgue (ρ t)) ∂ν

/-- Unfolding lemma for `spaceTimeL2NormSq`. -/
theorem spaceTimeL2NormSq_def (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ) (φ : ℝ → E → ℝ) :
    spaceTimeL2NormSq ν I ρ φ =
      ∫ t in I, (∫ x, φ t x ^ 2 ∂weightedLebesgue (ρ t)) ∂ν := by
  rfl

/-- Squared space–time weighted `H¹` norm integrating the weighted `L²` norm squared of `ψ t`
plus the weighted `L²` norm squared of `∇ (ψ t)` over `t ∈ I` with respect to `ν`. -/
def spaceTimeH1NormSq (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ) (ψ : ℝ → E → ℝ) : ℝ :=
  ∫ t in I,
    ((∫ x, ψ t x ^ 2 ∂weightedLebesgue (ρ t)) +
      ∫ x, ‖∇ (ψ t) x‖ ^ 2 ∂weightedLebesgue (ρ t)) ∂ν

/-- Unfolding lemma for `spaceTimeH1NormSq`. -/
theorem spaceTimeH1NormSq_def (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ) (ψ : ℝ → E → ℝ) :
    spaceTimeH1NormSq ν I ρ ψ =
      ∫ t in I,
        ((∫ x, ψ t x ^ 2 ∂weightedLebesgue (ρ t)) +
          ∫ x, ‖∇ (ψ t) x‖ ^ 2 ∂weightedLebesgue (ρ t)) ∂ν := by
  rfl

/-- Space–time weighted `H¹` norm, defined as the square root of `spaceTimeH1NormSq`. -/
def spaceTimeH1Norm (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ) (ψ : ℝ → E → ℝ) : ℝ :=
  Real.sqrt (spaceTimeH1NormSq ν I ρ ψ)

/-- Unfolding lemma for `spaceTimeH1Norm`. -/
theorem spaceTimeH1Norm_def (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ) :
    spaceTimeH1Norm ν I ρ = fun ψ ↦ Real.sqrt (spaceTimeH1NormSq ν I ρ ψ) := by
  rfl

/-- Pointwise evaluation of `spaceTimeH1Norm`. -/
@[simp]
theorem spaceTimeH1Norm_apply (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ) (ψ : ℝ → E → ℝ) :
    spaceTimeH1Norm ν I ρ ψ = Real.sqrt (spaceTimeH1NormSq ν I ρ ψ) := by
  rfl

/-- Squared space–time dual norm
`∫ t in I, (weightedH1DualNorm (ρ t) (a t)) ^ 2 ∂ν`. -/
def spaceTimeDualNormSq (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ)
    (a : (t : ℝ) → WeightedH1 (ρ t) ⊤ → ℝ) : ℝ :=
  ∫ t in I, (weightedH1DualNorm (ρ t) (a t)) ^ 2 ∂ν

/-- Unfolding lemma for `spaceTimeDualNormSq`. -/
theorem spaceTimeDualNormSq_def (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ)
    (a : (t : ℝ) → WeightedH1 (ρ t) ⊤ → ℝ) :
    spaceTimeDualNormSq ν I ρ a = ∫ t in I, (weightedH1DualNorm (ρ t) (a t)) ^ 2 ∂ν := by
  rfl

/-- Space–time dual norm, defined as the square root of `spaceTimeDualNormSq`. -/
def spaceTimeDualNorm (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ)
    (a : (t : ℝ) → WeightedH1 (ρ t) ⊤ → ℝ) : ℝ :=
  Real.sqrt (spaceTimeDualNormSq ν I ρ a)

/-- Unfolding lemma for `spaceTimeDualNorm`. -/
theorem spaceTimeDualNorm_def (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ) :
    spaceTimeDualNorm ν I ρ = fun a ↦ Real.sqrt (spaceTimeDualNormSq ν I ρ a) := by
  rfl

/-- Pointwise evaluation of `spaceTimeDualNorm`. -/
@[simp]
theorem spaceTimeDualNorm_apply (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ)
    (a : (t : ℝ) → WeightedH1 (ρ t) ⊤ → ℝ) :
    spaceTimeDualNorm ν I ρ a = Real.sqrt (spaceTimeDualNormSq ν I ρ a) := by
  rfl

/-- `spaceTimeL2NormSq` is always nonnegative. -/
theorem spaceTimeL2NormSq_nonneg (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ) (φ : ℝ → E → ℝ) :
    0 ≤ spaceTimeL2NormSq ν I ρ φ :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- `spaceTimeH1NormSq` is always nonnegative. -/
theorem spaceTimeH1NormSq_nonneg (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ) (ψ : ℝ → E → ℝ) :
    0 ≤ spaceTimeH1NormSq ν I ρ ψ :=
  integral_nonneg fun _ ↦
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- `spaceTimeH1Norm` is always nonnegative. -/
theorem spaceTimeH1Norm_nonneg (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ) (ψ : ℝ → E → ℝ) :
    0 ≤ spaceTimeH1Norm ν I ρ ψ :=
  Real.sqrt_nonneg _

/-- The square of `spaceTimeH1Norm` equals `spaceTimeH1NormSq`. -/
theorem spaceTimeH1Norm_sq (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ) (ψ : ℝ → E → ℝ) :
    spaceTimeH1Norm ν I ρ ψ ^ 2 = spaceTimeH1NormSq ν I ρ ψ :=
  Real.sq_sqrt (spaceTimeH1NormSq_nonneg ν I ρ ψ)

/-- The squared space–time `L²` norm is bounded above by the squared space–time `H¹` norm when
the inner spatial integrals are integrable on `I`. -/
theorem spaceTimeL2NormSq_le_spaceTimeH1NormSq {ν : Measure ℝ} {I : Set ℝ} {ρ : ℝ → E → ℝ}
    {ψ : ℝ → E → ℝ}
    (hL2 : IntegrableOn (fun t ↦ ∫ x, ψ t x ^ 2 ∂weightedLebesgue (ρ t)) I ν)
    (hgrad : IntegrableOn (fun t ↦ ∫ x, ‖∇ (ψ t) x‖ ^ 2 ∂weightedLebesgue (ρ t)) I ν) :
    spaceTimeL2NormSq ν I ρ ψ ≤ spaceTimeH1NormSq ν I ρ ψ := by
  rw [spaceTimeL2NormSq_def, spaceTimeH1NormSq_def]
  exact integral_mono hL2 (hL2.add hgrad) fun _ ↦
    le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma fderiv_const_smul_uncond (c : ℝ) (f : E → ℝ) (x : E) :
    fderiv ℝ (c • f) x = c • fderiv ℝ f x := by
  by_cases hc : c = 0
  · subst hc
    have h0 : ((0 : ℝ) • f) = fun _ ↦ (0 : ℝ) := by ext y; simp
    rw [h0, fderiv_const_apply, zero_smul]
  · by_cases hf : DifferentiableAt ℝ f x
    · exact fderiv_const_smul hf c
    · have hcf : ¬ DifferentiableAt ℝ (c • f) x := by
        intro hdiff
        have hinv : DifferentiableAt ℝ (c⁻¹ • (c • f)) x := hdiff.const_smul c⁻¹
        have heq : c⁻¹ • (c • f) = f := by ext y; simp [inv_mul_cancel_left₀ hc]
        rw [heq] at hinv
        exact hf hinv
      rw [fderiv_zero_of_not_differentiableAt hcf, fderiv_zero_of_not_differentiableAt hf,
        smul_zero]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma gradient_const_smul_uncond (c : ℝ) (f : E → ℝ) (x : E) :
    ∇ (c • f) x = c • ∇ f x :=
  (InnerProductSpace.toDual ℝ E).injective <| by
    rw [toDual_gradient, map_smul, toDual_gradient, fderiv_const_smul_uncond]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma gradient_neg_uncond (f : E → ℝ) (x : E) :
    ∇ (-f) x = -∇ f x := by
  have hneg : (-f) = (-1 : ℝ) • f := by ext y; simp
  rw [hneg, gradient_const_smul_uncond, neg_one_smul]

/-- The squared space–time `H¹` norm vanishes at `0`. -/
theorem spaceTimeH1NormSq_zero (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ) :
    spaceTimeH1NormSq ν I ρ 0 = 0 := by
  rw [spaceTimeH1NormSq_def]
  simp

/-- The space–time `H¹` norm vanishes at `0`. -/
theorem spaceTimeH1Norm_zero (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ) :
    spaceTimeH1Norm ν I ρ 0 = 0 := by
  rw [spaceTimeH1Norm_apply, spaceTimeH1NormSq_zero, Real.sqrt_zero]

/-- The squared space–time `H¹` norm is invariant under negation. -/
theorem spaceTimeH1NormSq_neg (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ) (ψ : ℝ → E → ℝ) :
    spaceTimeH1NormSq ν I ρ (-ψ) = spaceTimeH1NormSq ν I ρ ψ := by
  rw [spaceTimeH1NormSq_def, spaceTimeH1NormSq_def]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  have h1 : ∀ x, (-ψ) t x ^ 2 = ψ t x ^ 2 := fun x ↦ by simp
  have h2 : ∀ x, ‖∇ ((-ψ) t) x‖ ^ 2 = ‖∇ (ψ t) x‖ ^ 2 := fun x ↦ by
    change ‖∇ (-(ψ t)) x‖ ^ 2 = ‖∇ (ψ t) x‖ ^ 2
    rw [gradient_neg_uncond, norm_neg]
  simp_rw [h1, h2]

/-- The space–time `H¹` norm is invariant under negation. -/
theorem spaceTimeH1Norm_neg (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ) (ψ : ℝ → E → ℝ) :
    spaceTimeH1Norm ν I ρ (-ψ) = spaceTimeH1Norm ν I ρ ψ := by
  rw [spaceTimeH1Norm_apply, spaceTimeH1Norm_apply, spaceTimeH1NormSq_neg]

/-- The squared space–time `H¹` norm scales quadratically under scalar multiplication. -/
theorem spaceTimeH1NormSq_smul (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ) (c : ℝ)
    (ψ : ℝ → E → ℝ) :
    spaceTimeH1NormSq ν I ρ (c • ψ) = c ^ 2 * spaceTimeH1NormSq ν I ρ ψ := by
  rw [spaceTimeH1NormSq_def, spaceTimeH1NormSq_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  have h1 : (∫ x, (c • ψ) t x ^ 2 ∂weightedLebesgue (ρ t)) =
      c ^ 2 * ∫ x, ψ t x ^ 2 ∂weightedLebesgue (ρ t) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    simp [mul_pow]
  have h2 : (∫ x, ‖∇ ((c • ψ) t) x‖ ^ 2 ∂weightedLebesgue (ρ t)) =
      c ^ 2 * ∫ x, ‖∇ (ψ t) x‖ ^ 2 ∂weightedLebesgue (ρ t) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    change ‖∇ (c • ψ t) x‖ ^ 2 = c ^ 2 * ‖∇ (ψ t) x‖ ^ 2
    rw [gradient_const_smul_uncond, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [h1, h2, ← mul_add]

/-- The space–time `H¹` norm scales linearly under nonnegative scalar multiplication. -/
theorem spaceTimeH1Norm_smul_of_nonneg (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (ψ : ℝ → E → ℝ) :
    spaceTimeH1Norm ν I ρ (c • ψ) = c * spaceTimeH1Norm ν I ρ ψ := by
  rw [spaceTimeH1Norm_apply, spaceTimeH1Norm_apply, spaceTimeH1NormSq_smul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- `spaceTimeH1Norm ν I ρ` is symmetric and positively homogeneous (`Statistics.IsSymPosHomog`).
-/
theorem isSymPosHomog_spaceTimeH1Norm (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ) :
    Statistics.IsSymPosHomog (spaceTimeH1Norm ν I ρ) :=
  (Statistics.isSymPosHomog_iff _).mpr
    ⟨spaceTimeH1Norm_nonneg ν I ρ, spaceTimeH1Norm_neg ν I ρ,
      fun _ hc ψ ↦ spaceTimeH1Norm_smul_of_nonneg ν I ρ hc ψ⟩

/-- `spaceTimeDualNormSq` is always nonnegative. -/
theorem spaceTimeDualNormSq_nonneg (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ)
    (a : (t : ℝ) → WeightedH1 (ρ t) ⊤ → ℝ) :
    0 ≤ spaceTimeDualNormSq ν I ρ a :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- `spaceTimeDualNorm` is always nonnegative. -/
theorem spaceTimeDualNorm_nonneg (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ)
    (a : (t : ℝ) → WeightedH1 (ρ t) ⊤ → ℝ) :
    0 ≤ spaceTimeDualNorm ν I ρ a :=
  Real.sqrt_nonneg _

/-- The square of `spaceTimeDualNorm` equals `spaceTimeDualNormSq`. -/
theorem spaceTimeDualNorm_sq (ν : Measure ℝ) (I : Set ℝ) (ρ : ℝ → E → ℝ)
    (a : (t : ℝ) → WeightedH1 (ρ t) ⊤ → ℝ) :
    spaceTimeDualNorm ν I ρ a ^ 2 = spaceTimeDualNormSq ν I ρ a :=
  Real.sq_sqrt (spaceTimeDualNormSq_nonneg ν I ρ a)

/-- Almost-everywhere time-integrated Cauchy–Schwarz pairing bound between a time-indexed family
of functionals and a time-indexed family of weighted `H¹` test functions. -/
theorem abs_integral_le_spaceTimeDualNorm_mul_ae {ν : Measure ℝ} {I : Set ℝ} {ρ : ℝ → E → ℝ}
    {a : (t : ℝ) → WeightedH1 (ρ t) ⊤ → ℝ} {ψ : (t : ℝ) → WeightedH1 (ρ t) ⊤}
    (hbound : ∀ᵐ t ∂ν.restrict I, |a t (ψ t)| ≤ weightedH1DualNorm (ρ t) (a t) * ‖ψ t‖)
    (ha : MemLp (fun t ↦ weightedH1DualNorm (ρ t) (a t)) 2 (ν.restrict I))
    (hψ : MemLp (fun t ↦ ‖ψ t‖) 2 (ν.restrict I)) :
    |∫ t in I, a t (ψ t) ∂ν| ≤
      spaceTimeDualNorm ν I ρ a * Real.sqrt (∫ t in I, ‖ψ t‖ ^ 2 ∂ν) := by
  by_cases hint : Integrable (fun t ↦ a t (ψ t)) (ν.restrict I)
  · have hmul_int : Integrable (fun t ↦ weightedH1DualNorm (ρ t) (a t) * ‖ψ t‖) (ν.restrict I) :=
      ha.integrable_mul hψ
    have h1 : |∫ t in I, a t (ψ t) ∂ν| ≤ ∫ t in I, |a t (ψ t)| ∂ν :=
      abs_integral_le_integral_abs
    have h2 : ∫ t in I, |a t (ψ t)| ∂ν ≤ ∫ t in I, weightedH1DualNorm (ρ t) (a t) * ‖ψ t‖ ∂ν :=
      integral_mono_ae hint.abs hmul_int hbound
    have h3 : ∫ t in I, weightedH1DualNorm (ρ t) (a t) * ‖ψ t‖ ∂ν ≤
        spaceTimeDualNorm ν I ρ a * Real.sqrt (∫ t in I, ‖ψ t‖ ^ 2 ∂ν) := by
      have hcs := abs_integral_mul_le_sqrt_mul_sqrt ha hψ
      rw [spaceTimeDualNorm_apply, spaceTimeDualNormSq_def]
      exact (le_abs_self _).trans hcs
    exact (h1.trans h2).trans h3
  · rw [integral_undef hint, abs_zero]
    exact mul_nonneg (spaceTimeDualNorm_nonneg ν I ρ a) (Real.sqrt_nonneg _)

/-- Time-integrated Cauchy–Schwarz pairing bound on a measurable time set `I` between a
time-indexed family of functionals and a time-indexed family of weighted `H¹` test functions. -/
theorem abs_integral_le_spaceTimeDualNorm_mul {ν : Measure ℝ} {I : Set ℝ} {ρ : ℝ → E → ℝ}
    {a : (t : ℝ) → WeightedH1 (ρ t) ⊤ → ℝ} {ψ : (t : ℝ) → WeightedH1 (ρ t) ⊤}
    (hI : MeasurableSet I)
    (hbound : ∀ t ∈ I, |a t (ψ t)| ≤ weightedH1DualNorm (ρ t) (a t) * ‖ψ t‖)
    (ha : MemLp (fun t ↦ weightedH1DualNorm (ρ t) (a t)) 2 (ν.restrict I))
    (hψ : MemLp (fun t ↦ ‖ψ t‖) 2 (ν.restrict I)) :
    |∫ t in I, a t (ψ t) ∂ν| ≤
      spaceTimeDualNorm ν I ρ a * Real.sqrt (∫ t in I, ‖ψ t‖ ^ 2 ∂ν) :=
  abs_integral_le_spaceTimeDualNorm_mul_ae ((ae_restrict_iff' hI).mpr (Eventually.of_forall hbound))
    ha hψ

end SpaceTimeNorms

/-! ### Window survival weight and endpoint-averaging Fubini identity -/

section WindowSurvival

/-- Affine window survival weight `ω(t) = (t₁ - t) / (t₁ - t₀)` on an interval `[t₀, t₁]`. -/
def windowSurvivalWeight (t₀ t₁ t : ℝ) : ℝ :=
  (t₁ - t) / (t₁ - t₀)

/-- Unfolding lemma for `windowSurvivalWeight`. -/
theorem windowSurvivalWeight_def (t₀ t₁ : ℝ) :
    windowSurvivalWeight t₀ t₁ = fun t ↦ (t₁ - t) / (t₁ - t₀) := by
  rfl

/-- Pointwise evaluation of `windowSurvivalWeight`. -/
@[simp]
theorem windowSurvivalWeight_apply (t₀ t₁ t : ℝ) :
    windowSurvivalWeight t₀ t₁ t = (t₁ - t) / (t₁ - t₀) := by
  rfl

/-- The window survival weight equals `1` at the left endpoint `t₀` whenever `t₀ < t₁`. -/
theorem windowSurvivalWeight_left {t₀ t₁ : ℝ} (h : t₀ < t₁) :
    windowSurvivalWeight t₀ t₁ t₀ = 1 := by
  rw [windowSurvivalWeight_apply, div_self (sub_ne_zero.mpr h.ne')]

/-- The window survival weight vanishes at the right endpoint `t₁`. -/
theorem windowSurvivalWeight_right (t₀ t₁ : ℝ) :
    windowSurvivalWeight t₀ t₁ t₁ = 0 := by
  simp [windowSurvivalWeight_apply]

/-- The window survival weight is nonnegative for `t ≤ t₁` when `t₀ < t₁`. -/
theorem windowSurvivalWeight_nonneg {t₀ t₁ t : ℝ} (h : t₀ < t₁) (ht : t ≤ t₁) :
    0 ≤ windowSurvivalWeight t₀ t₁ t :=
  div_nonneg (sub_nonneg.mpr ht) (sub_pos.mpr h).le

/-- The window survival weight is at most `1` for `t₀ ≤ t` when `t₀ < t₁`. -/
theorem windowSurvivalWeight_le_one {t₀ t₁ t : ℝ} (h : t₀ < t₁) (ht : t₀ ≤ t) :
    windowSurvivalWeight t₀ t₁ t ≤ 1 := by
  rw [windowSurvivalWeight_apply, div_le_one (sub_pos.mpr h)]
  linarith

/-- On `[t₀, t₁]`, the squared window survival weight is bounded above by the weight itself. -/
theorem windowSurvivalWeight_sq_le {t₀ t₁ t : ℝ} (h : t₀ < t₁) (ht : t ∈ Set.Icc t₀ t₁) :
    windowSurvivalWeight t₀ t₁ t ^ 2 ≤ windowSurvivalWeight t₀ t₁ t := by
  have h0 : 0 ≤ windowSurvivalWeight t₀ t₁ t := windowSurvivalWeight_nonneg h ht.2
  have h1 : windowSurvivalWeight t₀ t₁ t ≤ 1 := windowSurvivalWeight_le_one h ht.1
  nlinarith

/-- Lower bound on `windowSurvivalWeight` away from the right endpoint `t₁`. -/
theorem windowSurvivalWeight_ge_of_le {t₀ t₁ t δ : ℝ} (h : t₀ < t₁)
    (ht : t ≤ t₁ - δ * (t₁ - t₀)) :
    δ ≤ windowSurvivalWeight t₀ t₁ t := by
  rw [windowSurvivalWeight_apply, le_div_iff₀ (sub_pos.mpr h)]
  linarith

/-- Derivative of `windowSurvivalWeight t₀ t₁` at every point `t : ℝ`. -/
theorem hasDerivAt_windowSurvivalWeight (t₀ t₁ t : ℝ) :
    HasDerivAt (windowSurvivalWeight t₀ t₁) (-(t₁ - t₀)⁻¹) t := by
  rw [windowSurvivalWeight_def]
  have h := ((hasDerivAt_id t).const_sub t₁).div_const (t₁ - t₀)
  simpa only [id_eq, neg_div, one_div] using h

/-- `windowSurvivalWeight t₀ t₁` is analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_windowSurvivalWeight (t₀ t₁ : ℝ) :
    ContDiff ℝ ⊤ (windowSurvivalWeight t₀ t₁) := by
  rw [windowSurvivalWeight_def]
  exact (contDiff_const.sub contDiff_id).div_const (t₁ - t₀)

/-- Fubini endpoint-averaging identity: averaging the cumulative integral `∫ t in Icc t₀ r, f t`
over `r ∈ [t₀, t₁]` equals the `windowSurvivalWeight`-weighted integral of `f` on `[t₀, t₁]`. -/
theorem integral_endpoint_avg_eq_weighted {t₀ t₁ : ℝ} {f : ℝ → ℝ} (h : t₀ < t₁)
    (hf : IntegrableOn f (Set.Icc t₀ t₁)) :
    ∫ r in Set.Icc t₀ t₁, (∫ t in Set.Icc t₀ r, f t) / (t₁ - t₀) =
      ∫ t in Set.Icc t₀ t₁, windowSurvivalWeight t₀ t₁ t * f t := by
  set S : Set ℝ := Set.Icc t₀ t₁
  set μ : Measure ℝ := (volume : Measure ℝ).restrict S
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, Measure.restrict_apply_univ, S, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  set T : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.2 ≤ p.1 }
  have hT : MeasurableSet T := (isClosed_le continuous_snd continuous_fst).measurableSet
  set g : ℝ × ℝ → ℝ := T.indicator fun p ↦ f p.2
  have hg_int : Integrable g (μ.prod μ) := by
    have hprod : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * f p.2) (μ.prod μ) :=
      (integrable_const (1 : ℝ)).mul_prod hf
    have hcomp : Integrable (fun p : ℝ × ℝ ↦ f p.2) (μ.prod μ) := by
      simpa only [one_mul] using hprod
    exact hcomp.indicator hT
  have hswap : (∫ r, (∫ t, g (r, t) ∂μ) ∂μ) = ∫ t, (∫ r, g (r, t) ∂μ) ∂μ :=
    integral_integral_swap hg_int
  have hlhs : (∫ r, (∫ t, g (r, t) ∂μ) ∂μ) = ∫ r in S, ∫ t in Set.Icc t₀ r, f t := by
    refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
    have hind : (fun t ↦ g (r, t)) = (Set.Iic r).indicator f := by
      ext t
      simp [g, T, Set.indicator]
    have hinter : S ∩ Set.Iic r = Set.Icc t₀ r := by
      ext t
      simp only [S, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hr.2⟩, h2⟩⟩
    rw [hind, setIntegral_indicator measurableSet_Iic, hinter]
  have hrhs : (∫ t, (∫ r, g (r, t) ∂μ) ∂μ) = ∫ t in S, (t₁ - t) * f t := by
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    have hind : (fun r ↦ g (r, t)) = (Set.Ici t).indicator (fun _ ↦ f t) := by
      ext r
      simp [g, T, Set.indicator]
    have hinter : S ∩ Set.Ici t = Set.Icc t t₁ := by
      ext r
      simp only [S, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
      exact ⟨fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨ht.1.trans h1, h2⟩, h1⟩⟩
    rw [hind, setIntegral_indicator measurableSet_Ici, hinter, setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]
  have hne : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr h.ne'
  refine mul_right_cancel₀ hne ?_
  rw [← integral_mul_const, ← integral_mul_const]
  have hlhs' :
      ∫ r in S, (∫ t in Set.Icc t₀ r, f t) / (t₁ - t₀) * (t₁ - t₀) =
        ∫ r in S, ∫ t in Set.Icc t₀ r, f t :=
    integral_congr_ae (Eventually.of_forall fun r ↦ div_mul_cancel₀ _ hne)
  have hrhs' :
      ∫ t in S, windowSurvivalWeight t₀ t₁ t * f t * (t₁ - t₀) =
        ∫ t in S, (t₁ - t) * f t :=
    integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only
      rw [windowSurvivalWeight_apply, mul_right_comm, div_mul_cancel₀ _ hne])
  rw [hlhs', hrhs', ← hlhs, hswap, hrhs]

end WindowSurvival

end

end

end WeightedSobolev
