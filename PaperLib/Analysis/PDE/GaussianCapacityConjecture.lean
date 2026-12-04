/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.GaussianEigenvalueConjecture
public import PaperLib.Analysis.NonlinearPotentialPDE.ChoquetCapacity
public import TauCeti.Analysis.Sobolev.W1p.Extension

import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gaussian Principal Frequency and Sobolev-Capacity Brunn–Minkowski Theory

Develops the Sobolev-capacity spectral invariance and reverse Brunn–Minkowski machinery for
`PaperLib.GaussianEigenvalue.GaussianEigenvalueBrunnMinkowskiEqualityConjecture` using the
canonical relative Sobolev outer `2`-capacity `MeasureTheory.relSobolevOuterCapacity`: domain
antitonicity, the Deny–Lions / Hedberg surjectivity characterization, Lebesgue-nullity of
capacity-null sets, capacity-null spectral invariance, and the unconditional reverse (`←`) direction
of `GaussianEigenvalueBrunnMinkowskiEqualityConjecture`.

## Main results

All declarations in this module live in `namespace PaperLib.GaussianEigenvalue`.

* `gaussianPrincipalFrequency_anti`: domain antitonicity `Ω ≤ C → λ_γ(C) ≤ λ_γ(Ω)` for nonempty
  open sets `Ω ≤ C`.
* `relSobolevOuterCapacity_sdiff_eq_zero_iff_surjective_extendByZeroL`: for bounded open `C ⊆ ℝⁿ`
  (`n > 0`) and `Ω ≤ C`, `C \ Ω` has zero relative Sobolev outer `2`-capacity in `C` if and only
  if zero extension `W^{1,2}_0(Ω) → W^{1,2}_0(C)` is surjective.
* `volume_eq_zero_of_relSobolevOuterCapacity_eq_zero`: zero relative Sobolev outer `2`-capacity of
  any subset `E` in a bounded open set `C ⊆ ℝⁿ` (`n > 0`) implies Lebesgue measure zero.
* `gaussianPrincipalFrequency_eq_of_relSobolevOuterCapacity_eq_zero`: invariance of `λ_γ` under
  removing a subset of zero relative Sobolev outer `2`-capacity from a bounded open set.
* `minkowskiCombination_eq_of_volume_sdiff_eq_zero`: for convex open `C` and open subsets
  `Ω₀, Ω₁ ≤ C` with Lebesgue-null complements in `C`, the Minkowski combination
  `(1 - t) • Ω₀ + t • Ω₁` equals `C` for every `t ∈ (0, 1)`.
* `gaussianPrincipalFrequency_minkowski_eq_of_relSobolevOuterCapacity_eq_zero`: the reverse (`←`)
  direction of `GaussianEigenvalueBrunnMinkowskiEqualityConjecture`.
* `gaussianPrincipalFrequency_minkowski_eq_self_of_convex`: self-equality for a single nonempty
  bounded convex open set `C`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010.
* A. Henrot, *Extremum Problems for Eigenvalues of Elliptic Operators*, Birkhäuser, 2006.
* L. I. Hedberg, *Spectral synthesis in Sobolev spaces, and uniqueness of solutions of the
  Dirichlet problem*, Acta Math. 147 (1981), 237–264.
-/

public section

noncomputable section

namespace PaperLib.GaussianEigenvalue

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal Pointwise RealInnerProductSpace Topology

/-! ### Gaussian Density and Rayleigh Quotient Helpers -/

private def stdGaussDensity (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)

private lemma stdGaussDensity_pos (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 < stdGaussDensity n x := by
  unfold stdGaussDensity
  positivity

private lemma continuous_stdGaussDensity (n : ℕ) : Continuous (stdGaussDensity n) := by
  unfold stdGaussDensity
  fun_prop

private lemma stdGaussian_eq_withDensity_density (n : ℕ) :
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (stdGaussDensity n x)) := by
  simpa [stdGaussDensity, Fintype.card_fin] using
    (TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin n))

private lemma setIntegral_stdGaussian_eq {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x in S, f x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ x in S, stdGaussDensity n x * f x ∂volume := by
  have hmeas : Measurable (fun x ↦ ENNReal.ofReal (stdGaussDensity n x)) :=
    (continuous_stdGaussDensity n).measurable.ennreal_ofReal
  rw [stdGaussian_eq_withDensity_density,
    setIntegral_withDensity_eq_setIntegral_toReal_smul hmeas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f hS]
  refine setIntegral_congr_fun hS fun x _ ↦ ?_
  rw [ENNReal.toReal_ofReal (stdGaussDensity_pos n x).le, smul_eq_mul]

private lemma setIntegral_stdGaussian_sq_pos_of_ne_zero {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} (v : W1p0 volume Omega 2)
    (hv : W1p.value (v : W1p volume Omega 2) ≠ 0) :
    0 < ∫ x in Omega, W1p.value (v : W1p volume Omega 2) x ^ 2
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  set f : EuclideanSpace ℝ (Fin n) → ℝ := ⇑(W1p.value (v : W1p volume Omega 2))
  have hf_mem : MemLp f 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    Lp.memLp (W1p.value (v : W1p volume Omega 2))
  have hf_sq_int : IntegrableOn (fun x ↦ f x ^ 2)
      (Omega : Set (EuclideanSpace ℝ (Fin n))) volume := hf_mem.integrable_sq
  have hdens_bdd : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))),
      ‖stdGaussDensity n x‖ ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (stdGaussDensity_pos n x).le, stdGaussDensity]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  have hint_prod : IntegrableOn (fun x ↦ stdGaussDensity n x * f x ^ 2)
      (Omega : Set (EuclideanSpace ℝ (Fin n))) volume :=
    hf_sq_int.bdd_mul (continuous_stdGaussDensity n).aestronglyMeasurable hdens_bdd
  have hnonneg : 0 ≤ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ stdGaussDensity n x * f x ^ 2 :=
    Filter.Eventually.of_forall fun x ↦ mul_nonneg (stdGaussDensity_pos n x).le (sq_nonneg _)
  have hf_pos : 0 < ∫ x in Omega, f x ^ 2 ∂volume := by
    refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (fun h0 ↦ hv ?_)
    have h0' : ∫ x in Omega, f x ^ 2 ∂volume = 0 := h0.symm
    rw [setIntegral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun x ↦ sq_nonneg (f x)) hf_sq_int] at h0'
    refine Lp.ext ?_
    filter_upwards
      [h0', Lp.coeFn_zero ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))]
      with x hx hzx
    exact (sq_eq_zero_iff.mp hx).trans hzx.symm
  have hsupp_pos : 0 < volume (Function.support (fun x ↦ f x ^ 2) ∩
      (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ sq_nonneg (f x)) hf_sq_int).mp hf_pos
  have hsupp_eq : Function.support (fun x ↦ f x ^ 2) ∩
      (Omega : Set (EuclideanSpace ℝ (Fin n))) =
      Function.support (fun x ↦ stdGaussDensity n x * f x ^ 2) ∩
        (Omega : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x
    simp [(stdGaussDensity_pos n x).ne']
  rw [setIntegral_stdGaussian_eq Omega.isOpen.measurableSet (fun x ↦ f x ^ 2),
    setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint_prod, ← hsupp_eq]
  exact hsupp_pos

private lemma rayleigh_set_nonempty {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    {r : ℝ | ∃ v : W1p0 volume Omega 2,
      0 < (∫ x in Omega, W1p.value (v : W1p volume Omega 2) x ^ 2
          ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
        (∫ x in Omega, inner ℝ (W1p.gradient (v : W1p volume Omega 2) x)
            (W1p.gradient (v : W1p volume Omega 2) x)
          ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) /
        (∫ x in Omega, W1p.value (v : W1p volume Omega 2) x ^ 2
          ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) = r}.Nonempty := by
  have hne : (W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)) ≠ 0 :=
    W1p0.valueL_ne_zero hOmega
  obtain ⟨v, hv⟩ : ∃ v : W1p0 volume Omega 2, W1p0.valueL v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (ContinuousLinearMap.ext hall)
  exact ⟨_, v, setIntegral_stdGaussian_sq_pos_of_ne_zero v (by simpa using hv), rfl⟩

private lemma rayleigh_set_bddBelow {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin n))) :
    BddBelow {r : ℝ | ∃ v : W1p0 volume Omega 2,
      0 < (∫ x in Omega, W1p.value (v : W1p volume Omega 2) x ^ 2
          ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
        (∫ x in Omega, inner ℝ (W1p.gradient (v : W1p volume Omega 2) x)
            (W1p.gradient (v : W1p volume Omega 2) x)
          ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) /
        (∫ x in Omega, W1p.value (v : W1p volume Omega 2) x ^ 2
          ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) = r} :=
  ⟨0, by
    rintro r ⟨v, -, rfl⟩
    exact div_nonneg (integral_nonneg fun _ ↦ real_inner_self_nonneg)
      (integral_nonneg fun _ ↦ sq_nonneg _)⟩

private lemma gaussianPrincipalFrequency_le_rayleigh {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} (v : W1p0 volume Omega 2)
    (hv : 0 < ∫ x in Omega, W1p.value (v : W1p volume Omega 2) x ^ 2
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) :
    gaussianPrincipalFrequency Omega ≤
      (∫ x in Omega, inner ℝ (W1p.gradient (v : W1p volume Omega 2) x)
          (W1p.gradient (v : W1p volume Omega 2) x)
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) /
      (∫ x in Omega, W1p.value (v : W1p volume Omega 2) x ^ 2
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  rw [gaussianPrincipalFrequency_def]
  exact csInf_le (rayleigh_set_bddBelow Omega) ⟨v, hv, rfl⟩

private lemma extendByZeroL_stdGaussian_value_sq {n : ℕ}
    {Omega C : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Omega ≤ C)
    (v : W1p0 volume Omega 2) :
    ∫ x in C, W1p.value ((W1p0.extendByZeroL hsub v : W1p0 volume C 2) : W1p volume C 2) x ^ 2
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ x in Omega, W1p.value (v : W1p volume Omega 2) x ^ 2
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  set w : W1p volume C 2 := (W1p0.extendByZeroL hsub v).1
  have hval_ae : (W1p.value w : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (C : Set (EuclideanSpace ℝ (Fin n)))]
        (Omega : Set (EuclideanSpace ℝ (Fin n))).indicator
          (W1p.value (v : W1p volume Omega 2) : EuclideanSpace ℝ (Fin n) → ℝ) := by
    rw [show w = (W1p0.extendByZeroL hsub v : W1p0 volume C 2).1 from rfl,
      W1p0.value_extendByZeroL]
    exact coeFn_extendByZeroLpₗᵢ _ _ _ _
  rw [setIntegral_stdGaussian_eq C.isOpen.measurableSet (fun x ↦ W1p.value w x ^ 2),
    setIntegral_stdGaussian_eq Omega.isOpen.measurableSet
      (fun x ↦ W1p.value (v : W1p volume Omega 2) x ^ 2)]
  have h1 : ∫ x in C, stdGaussDensity n x * W1p.value w x ^ 2 ∂volume =
      ∫ x in C, (Omega : Set (EuclideanSpace ℝ (Fin n))).indicator
        (fun y ↦ stdGaussDensity n y * W1p.value (v : W1p volume Omega 2) y ^ 2) x ∂volume := by
    refine integral_congr_ae (hval_ae.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx]
    by_cases hxo : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))
    · simp only [hxo, indicator_of_mem]
    · simp only [hxo, not_false_eq_true, indicator_of_notMem, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero]
  rw [h1, setIntegral_indicator Omega.isOpen.measurableSet, inter_eq_right.2 hsub]

private lemma extendByZeroL_stdGaussian_gradient_sq {n : ℕ}
    {Omega C : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Omega ≤ C)
    (v : W1p0 volume Omega 2) :
    ∫ x in C, inner ℝ
        (W1p.gradient ((W1p0.extendByZeroL hsub v : W1p0 volume C 2) : W1p volume C 2) x)
        (W1p.gradient ((W1p0.extendByZeroL hsub v : W1p0 volume C 2) : W1p volume C 2) x)
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ x in Omega, inner ℝ (W1p.gradient (v : W1p volume Omega 2) x)
        (W1p.gradient (v : W1p volume Omega 2) x)
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  set w : W1p volume C 2 := (W1p0.extendByZeroL hsub v).1
  have hgrad_ae : (W1p.gradient w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[volume.restrict (C : Set (EuclideanSpace ℝ (Fin n)))]
        (Omega : Set (EuclideanSpace ℝ (Fin n))).indicator
          (W1p.gradient (v : W1p volume Omega 2) : EuclideanSpace ℝ (Fin n) →
            EuclideanSpace ℝ (Fin n)) := by
    rw [show w = (W1p0.extendByZeroL hsub v : W1p0 volume C 2).1 from rfl,
      W1p0.gradient_extendByZeroL]
    exact coeFn_extendByZeroLpₗᵢ _ _ _ _
  rw [setIntegral_stdGaussian_eq C.isOpen.measurableSet
      (fun x ↦ inner ℝ (W1p.gradient w x) (W1p.gradient w x)),
    setIntegral_stdGaussian_eq Omega.isOpen.measurableSet
      (fun x ↦ inner ℝ (W1p.gradient (v : W1p volume Omega 2) x)
        (W1p.gradient (v : W1p volume Omega 2) x))]
  have h2 : ∫ x in C, stdGaussDensity n x * inner ℝ (W1p.gradient w x) (W1p.gradient w x) ∂volume =
      ∫ x in C, (Omega : Set (EuclideanSpace ℝ (Fin n))).indicator
        (fun y ↦ stdGaussDensity n y * inner ℝ (W1p.gradient (v : W1p volume Omega 2) y)
          (W1p.gradient (v : W1p volume Omega 2) y)) x ∂volume := by
    refine integral_congr_ae (hgrad_ae.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx]
    by_cases hxo : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))
    · simp only [hxo, indicator_of_mem]
    · simp only [hxo, not_false_eq_true, indicator_of_notMem, inner_zero_left, mul_zero]
  rw [h2, setIntegral_indicator Omega.isOpen.measurableSet, inter_eq_right.2 hsub]

/-! ### Domain Antitonicity -/

/-- Domain antitonicity of the Gaussian principal frequency: if `Omega ≤ C` and `Omega` is
nonempty, then `λ_γ(C) ≤ λ_γ(Omega)`. -/
theorem gaussianPrincipalFrequency_anti {n : ℕ}
    {Omega C : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Omega ≤ C)
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    gaussianPrincipalFrequency C ≤ gaussianPrincipalFrequency Omega := by
  rw [gaussianPrincipalFrequency_def Omega]
  refine le_csInf (rayleigh_set_nonempty hOmega) ?_
  rintro r ⟨v, hv, rfl⟩
  have hw_pos : 0 < ∫ x in C,
      W1p.value ((W1p0.extendByZeroL hsub v : W1p0 volume C 2) : W1p volume C 2) x ^ 2
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    rw [extendByZeroL_stdGaussian_value_sq hsub v]
    exact hv
  have hle := gaussianPrincipalFrequency_le_rayleigh (W1p0.extendByZeroL hsub v) hw_pos
  rwa [extendByZeroL_stdGaussian_value_sq hsub v,
    extendByZeroL_stdGaussian_gradient_sq hsub v] at hle

/-! ### Deny–Lions / Hedberg Capacity Characterization -/

private lemma exists_poincare_const {n : ℕ} (hn : 0 < n)
    {C : Opens (EuclideanSpace ℝ (Fin n))}
    (hC_bdd : Bornology.IsBounded (C : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ P : ℝ, 0 < P ∧ ∀ u : W1p0 volume C 2,
      ‖W1p.value (u : W1p volume C 2)‖ ≤ P * ‖W1p.gradient (u : W1p volume C 2)‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨R, hR⟩ := hC_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin (m + 1)))
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsub' : (C : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ Metric.ball 0 R' :=
    hR.trans (Metric.ball_subset_ball (le_max_left _ _))
  exact ⟨2 * R', by positivity, fun u ↦
    W1p.norm_value_le_mul_norm_gradient_of_subset_ball hsub' u.2⟩

private lemma norm_value_ofTestFunctionₗ_sq {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} (φ : 𝓓(Omega, ℝ)) :
    ‖W1p.value (W1p.ofTestFunctionₗ volume Omega 2 φ)‖ ^ 2 =
      ∫ x in Omega, (φ x) ^ 2 ∂volume := by
  rw [← W1p.integral_value_sq_eq_norm_value_sq]
  exact integral_congr_ae ((W1p.value_ofTestFunctionₗ_ae φ).mono fun x hx ↦ by
    dsimp only; rw [hx])

private lemma norm_gradient_ofTestFunctionₗ_sq {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} (φ : 𝓓(Omega, ℝ)) :
    ‖W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 φ)‖ ^ 2 =
      ∫ x in Omega, ‖gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 ∂volume := by
  rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  have hg : W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 φ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))]
        gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae 2 φ
  exact integral_congr_ae (hg.mono fun x hx ↦ by dsimp only; rw [hx])

private lemma coe_extendByZeroL_ofTestFunctionₗ {n : ℕ}
    {Omega C : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Omega ≤ C) (ψ : 𝓓(Omega, ℝ)) :
    ((W1p0.extendByZeroL (mu := volume) (p := 2) hsub
        ⟨W1p.ofTestFunctionₗ volume Omega 2 ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩ :
        W1p0 volume C 2) : W1p volume C 2) =
      W1p.ofTestFunctionₗ volume C 2 (TestFunction.monoCLM ℝ ψ) := by
  apply Subtype.ext
  rw [W1p0.coe_extendByZeroL]
  exact Sobolev1JetLp.extendByZeroₗᵢ_ofTestFunctionₗ hsub ψ

private lemma isClosed_range_coe_extendByZeroL {n : ℕ}
    {Omega C : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Omega ≤ C) :
    IsClosed (Set.range ((Submodule.subtypeL (W1p0 volume C 2)).comp
      (W1p0.extendByZeroL (mu := volume) (p := 2) hsub))) := by
  have hisom : Isometry ((Submodule.subtypeL (W1p0 volume C 2)).comp
      (W1p0.extendByZeroL (mu := volume) (p := 2) hsub)) :=
    AddMonoidHomClass.isometry_of_norm _ fun v ↦ W1p0.norm_extendByZeroL hsub v
  exact hisom.isClosedEmbedding.isClosed_range

private lemma deriv_smoothTransition_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  have hd : HasDerivWithinAt Real.smoothTransition (deriv Real.smoothTransition t) (Iic t) t :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable
      one_ne_zero t).hasDerivAt.hasDerivWithinAt
  have h0 : HasDerivWithinAt Real.smoothTransition 0 (Iic t) t :=
    (hasDerivWithinAt_const t (Iic t) (0 : ℝ)).congr
      (fun s hs ↦ Real.smoothTransition.zero_of_nonpos (hs.trans ht))
      (Real.smoothTransition.zero_of_nonpos ht)
  exact (uniqueDiffWithinAt_Iic t).eq_deriv (Iic t) hd h0

private lemma deriv_smoothTransition_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    deriv Real.smoothTransition t = 0 := by
  have hd : HasDerivWithinAt Real.smoothTransition (deriv Real.smoothTransition t) (Ici t) t :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable
      one_ne_zero t).hasDerivAt.hasDerivWithinAt
  have h0 : HasDerivWithinAt Real.smoothTransition 0 (Ici t) t :=
    (hasDerivWithinAt_const t (Ici t) (1 : ℝ)).congr
      (fun s hs ↦ Real.smoothTransition.one_of_one_le (ht.trans hs))
      (Real.smoothTransition.one_of_one_le ht)
  exact (uniqueDiffWithinAt_Ici t).eq_deriv (Ici t) hd h0

private lemma exists_smoothTransition_deriv_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ↦ ?_⟩
  by_cases h0 : t ≤ 0
  · rw [deriv_smoothTransition_eq_zero_of_nonpos h0, abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)
  · by_cases h1 : 1 ≤ t
    · rw [deriv_smoothTransition_eq_zero_of_one_le h1, abs_zero]
      exact le_trans zero_le_one (le_max_right _ _)
    · push Not at h0 h1
      have hmem : t ∈ Icc (0 : ℝ) 1 := ⟨h0.le, h1.le⟩
      have hMt : |deriv Real.smoothTransition t| ≤ M := by
        simpa only [Real.norm_eq_abs] using hM t hmem
      exact hMt.trans (le_max_left _ _)

private lemma gradient_comp_smooth {n : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη : ContDiff ℝ 1 η)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y ↦ h (η y)) x = deriv h (η x) • gradient η x := by
  have hfd_η : HasFDerivAt η (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (gradient η x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp ((hη.differentiable one_ne_zero x).hasGradientAt)
  have hfd : HasFDerivAt (fun y ↦ h (η y))
      (deriv h (η x) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient η x)) x :=
    ((hh.differentiable one_ne_zero (η x)).hasDerivAt).comp_hasFDerivAt x hfd_η
  have hg : HasGradientAt (fun y ↦ h (η y)) (deriv h (η x) • gradient η x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact hfd
  exact hg.gradient

private lemma gradient_mul_smooth {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y ↦ f y * g y) x = f x • gradient g x + g x • gradient f x := by
  have hff : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (gradient f x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp ((hf.differentiable one_ne_zero x).hasGradientAt)
  have hfg : HasFDerivAt g (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (gradient g x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp ((hg.differentiable one_ne_zero x).hasGradientAt)
  have hprod : HasGradientAt (fun y ↦ f y * g y) (f x • gradient g x + g x • gradient f x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul]
    exact hff.mul hfg
  exact hprod.gradient

private lemma integrableOn_sq_of_smooth_compact {n : ℕ}
    {C : Opens (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Continuous f) (hcpt : HasCompactSupport f) :
    IntegrableOn (fun x ↦ (f x) ^ 2) (C : Set (EuclideanSpace ℝ (Fin n))) volume := by
  have hcomp : HasCompactSupport (fun x ↦ (f x) ^ 2) :=
    hcpt.comp_left (g := fun r : ℝ ↦ r ^ 2) (by norm_num)
  exact ((hf.pow 2).integrable_of_hasCompactSupport hcomp).integrableOn

private lemma integrableOn_norm_gradient_sq_of_smooth_compact {n : ℕ}
    {C : Opens (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hcpt : HasCompactSupport f) :
    IntegrableOn (fun x ↦ ‖gradient f x‖ ^ 2) (C : Set (EuclideanSpace ℝ (Fin n))) volume := by
  have hcont : Continuous (fun x ↦ ‖gradient f x‖ ^ 2) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hf.continuous_fderiv one_ne_zero)).norm.pow 2
  have hcpt_g : HasCompactSupport (fun x ↦ ‖gradient f x‖ ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact hcpt.isCompact (fun x hx ↦ ?_)
    by_contra hnot
    have h0 : gradient f x = 0 := by
      have hev : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      rw [hev.gradient_eq]
      simp [gradient]
    exact hx (by simp [h0])
  exact (hcont.integrable_of_hasCompactSupport hcpt_g).integrableOn

private lemma setLIntegral_enorm_gradient_two_eq {n : ℕ}
    {C : Opens (EuclideanSpace ℝ (Fin n))} (η : 𝓓(C, ℝ)) :
    ∫⁻ x in C, ‖gradient (η : EuclideanSpace ℝ (Fin n) → ℝ) x‖ₑ ^ (2 : ℝ) ∂volume =
      ENNReal.ofReal
        (∫ x in C, ‖gradient (η : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 ∂volume) := by
  have hint := integrableOn_norm_gradient_sq_of_smooth_compact (C := C)
    (η.contDiff.of_le (by simp)) η.hasCompactSupport
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
    Real.rpow_two]

private lemma relSobolevCapacity_two_eq_zero_iff {n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) (C : Opens (EuclideanSpace ℝ (Fin n))) :
    MeasureTheory.relSobolevCapacity volume (2 : ℝ) K C = 0 ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ η : 𝓓(C, ℝ),
          (∀ x ∈ K, 1 ≤ η x) ∧
          ∫ x in C, ‖gradient (η : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 ∂volume < ε := by
  constructor
  · intro hcap ε hε
    by_contra hnone
    push Not at hnone
    have hle : ENNReal.ofReal ε ≤ MeasureTheory.relSobolevCapacity volume (2 : ℝ) K C := by
      rw [MeasureTheory.le_relSobolevCapacity_iff]
      intro η hη
      rw [setLIntegral_enorm_gradient_two_eq η]
      exact ENNReal.ofReal_le_ofReal (hnone η hη)
    rw [hcap] at hle
    exact (ENNReal.ofReal_pos.mpr hε).not_ge hle
  · intro h
    refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    rw [zero_add]
    obtain ⟨η, hη_ge, hη_lt⟩ := h (ε : ℝ) (NNReal.coe_pos.2 hε)
    calc MeasureTheory.relSobolevCapacity volume (2 : ℝ) K C
        ≤ ∫⁻ x in C, ‖gradient (η : EuclideanSpace ℝ (Fin n) → ℝ) x‖ₑ ^ (2 : ℝ) ∂volume :=
          MeasureTheory.relSobolevCapacity_le_lintegral volume (2 : ℝ) hη_ge
      _ = ENNReal.ofReal
            (∫ x in C, ‖gradient (η : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 ∂volume) :=
          setLIntegral_enorm_gradient_two_eq η
      _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hη_lt.le
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

private lemma exists_testFunction_approx_of_relSobolevOuterCapacity_eq_zero {n : ℕ} (hn : 0 < n)
    {Omega C : Opens (EuclideanSpace ℝ (Fin n))}
    (hC_bdd : Bornology.IsBounded (C : Set (EuclideanSpace ℝ (Fin n))))
    (hsub : Omega ≤ C)
    (hcap : MeasureTheory.relSobolevOuterCapacity volume (2 : ℝ)
      ((C : Set (EuclideanSpace ℝ (Fin n))) \ (Omega : Set (EuclideanSpace ℝ (Fin n)))) C = 0)
    (φ : 𝓓(C, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : 𝓓(Omega, ℝ),
      dist (W1p.ofTestFunctionₗ volume C 2 φ)
        (W1p.ofTestFunctionₗ volume C 2 (TestFunction.monoCLM ℝ ψ)) < ε := by
  obtain ⟨P, hP_pos, hP⟩ := exists_poincare_const hn hC_bdd
  obtain ⟨Mg, hMg_pos, hMg⟩ := exists_smoothTransition_deriv_bound
  obtain ⟨Mφ, hMφ_nn, hφ_le, hgradφ_le⟩ :=
    (φ.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le φ.hasCompactSupport
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) \ (Omega : Set (EuclideanSpace ℝ (Fin n)))
  have hK_cpt : IsCompact K := φ.hasCompactSupport.isCompact.diff Omega.isOpen
  have hK_sub : K ⊆ (C : Set (EuclideanSpace ℝ (Fin n))) \
      (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
    sdiff_subset_sdiff_left φ.tsupport_subset
  have hK_cap : MeasureTheory.relSobolevCapacity volume (2 : ℝ) K C = 0 := by
    have hle : MeasureTheory.relSobolevCapacity volume (2 : ℝ) K C ≤ 0 := by
      rw [← MeasureTheory.relSobolevOuterCapacity_eq_relSobolevCapacity_of_isCompact
        volume (2 : ℝ) hK_cpt C, ← hcap]
      exact MeasureTheory.relSobolevOuterCapacity_mono_set volume (2 : ℝ) hK_sub C
    exact nonpos_iff_eq_zero.mp hle
  let denom : ℝ := Mφ ^ 2 * (3 * P ^ 2 + 2) * (2 * Mg) ^ 2 + 1
  have hdenom_pos : 0 < denom := by positivity
  let δ : ℝ := ε ^ 2 / denom
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨η, hη_ge, hη_energy⟩ := (relSobolevCapacity_two_eq_zero_iff K C).mp hK_cap δ hδ_pos
  let htrans : ℝ → ℝ := fun s ↦ Real.smoothTransition (2 * s - 1 / 2)
  have htrans_cd : ContDiff ℝ ∞ htrans :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have htrans_deriv : ∀ s : ℝ, |deriv htrans s| ≤ 2 * Mg := by
    intro s
    have hd1 : HasDerivAt (fun r : ℝ ↦ 2 * r - 1 / 2) 2 s := by
      simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).sub_const (1 / 2 : ℝ)
    have hd2 : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (2 * s - 1 / 2)) (2 * s - 1 / 2) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have hcomp : HasDerivAt htrans (deriv Real.smoothTransition (2 * s - 1 / 2) * 2) s := by
      simpa only [Function.comp_def, htrans] using hd2.comp s hd1
    rw [hcomp.deriv, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith [hMg (2 * s - 1 / 2)]
  let ζFun : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ htrans (η x)
  have hζ_cd : ContDiff ℝ ∞ ζFun := htrans_cd.comp η.contDiff
  have hζ_tsupp : tsupport ζFun ⊆ tsupport (η : EuclideanSpace ℝ (Fin n) → ℝ) := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
    by_contra hnot
    have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hζ0 : ζFun x = 0 := by
      dsimp only [ζFun, htrans]
      rw [hη0]
      exact Real.smoothTransition.zero_of_nonpos (by norm_num)
    exact hx hζ0
  have hζ_cpt : HasCompactSupport ζFun :=
    HasCompactSupport.of_support_subset_isCompact η.hasCompactSupport.isCompact
      (subset_closure.trans hζ_tsupp)
  let ζ : 𝓓(C, ℝ) := ⟨ζFun, hζ_cd, hζ_cpt, hζ_tsupp.trans η.tsupport_subset⟩
  let ψFun : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 - ζFun x) * φ x
  have hψ_cd : ContDiff ℝ ∞ ψFun := (contDiff_const.sub hζ_cd).mul φ.contDiff
  have hψ_tsupp_φ : tsupport ψFun ⊆ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
    by_contra hnot
    have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
    exact hx (by simp [ψFun, hφ0])
  have hψ_cpt : HasCompactSupport ψFun :=
    HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact
      (subset_closure.trans hψ_tsupp_φ)
  have hψ_tsupp_O : tsupport ψFun ⊆ (Omega : Set (EuclideanSpace ℝ (Fin n))) := by
    intro x hx
    by_contra hxO
    have hxK : x ∈ K := ⟨hψ_tsupp_φ hx, hxO⟩
    have hη1 : 1 ≤ η x := hη_ge x hxK
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | (3 / 4 : ℝ) < η y} :=
      isOpen_lt continuous_const η.contDiff.continuous
    have hmem_open : x ∈ {y : EuclideanSpace ℝ (Fin n) | (3 / 4 : ℝ) < η y} := by
      change (3 / 4 : ℝ) < η x; linarith
    have hzero : ∀ y ∈ {y : EuclideanSpace ℝ (Fin n) | (3 / 4 : ℝ) < η y}, ψFun y = 0 := by
      intro y hy
      have h1 : ζFun y = 1 := by
        dsimp only [ζFun, htrans]
        exact Real.smoothTransition.one_of_one_le (by change (3 / 4 : ℝ) < η y at hy; linarith)
      simp [ψFun, h1]
    exact notMem_tsupport_iff_eventuallyEq.mpr
      (Filter.eventually_of_mem (hopen.mem_nhds hmem_open) hzero) hx
  let ψ : 𝓓(Omega, ℝ) := ⟨ψFun, hψ_cd, hψ_cpt, hψ_tsupp_O⟩
  let ψC : 𝓓(C, ℝ) := TestFunction.monoCLM ℝ ψ
  have hψC_apply : (ψC : EuclideanSpace ℝ (Fin n) → ℝ) = ψFun := by
    have h := TestFunction.monoCLM_apply (𝕜 := ℝ) (Ω₂ := C) (n₂ := (⊤ : ℕ∞)) ψ
    change (TestFunction.monoCLM ℝ ψ : EuclideanSpace ℝ (Fin n) → ℝ) = ψ
    simpa only [le_refl, hsub, and_self, ↓reduceIte] using h
  let diffTest : 𝓓(C, ℝ) := φ - ψC
  have hdiff_apply : (diffTest : EuclideanSpace ℝ (Fin n) → ℝ) = fun x ↦ ζFun x * φ x := by
    ext x
    change φ x - ψC x = ζFun x * φ x
    rw [hψC_apply]
    dsimp only [ψFun]
    ring
  refine ⟨ψ, ?_⟩
  rw [dist_eq_norm, ← map_sub]
  change ‖W1p.ofTestFunctionₗ volume C 2 diffTest‖ < ε
  have hint_ζ := integrableOn_sq_of_smooth_compact (C := C) hζ_cd.continuous hζ_cpt
  have hint_gζ := integrableOn_norm_gradient_sq_of_smooth_compact (C := C)
    (hζ_cd.of_le (by simp)) hζ_cpt
  have hint_gη := integrableOn_norm_gradient_sq_of_smooth_compact (C := C)
    (η.contDiff.of_le (by simp)) η.hasCompactSupport
  have hint_diff := integrableOn_sq_of_smooth_compact (C := C)
    diffTest.contDiff.continuous diffTest.hasCompactSupport
  have hint_gdiff := integrableOn_norm_gradient_sq_of_smooth_compact (C := C)
    (diffTest.contDiff.of_le (by simp)) diffTest.hasCompactSupport
  have hE_ζ : ∫ x in C, ‖gradient ζFun x‖ ^ 2 ∂volume ≤
      (2 * Mg) ^ 2 * ∫ x in C, ‖gradient (η : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 ∂volume := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_gζ (hint_gη.const_mul _) C.isOpen.measurableSet fun x _ ↦ ?_
    rw [gradient_comp_smooth (htrans_cd.of_le (by simp)) (η.contDiff.of_le (by simp)) x,
      norm_smul, Real.norm_eq_abs, mul_pow]
    have hsq : |deriv htrans (η x)| ^ 2 ≤ (2 * Mg) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (htrans_deriv (η x)) 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hPoinc_ζ : ∫ x in C, (ζFun x) ^ 2 ∂volume ≤
      P ^ 2 * ∫ x in C, ‖gradient ζFun x‖ ^ 2 ∂volume := by
    have h1 := hP ⟨W1p.ofTestFunctionₗ volume C 2 ζ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ζ⟩
    have h2 : ‖W1p.value (W1p.ofTestFunctionₗ volume C 2 ζ)‖ ^ 2 ≤
        (P * ‖W1p.gradient (W1p.ofTestFunctionₗ volume C 2 ζ)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, norm_value_ofTestFunctionₗ_sq ζ, norm_gradient_ofTestFunctionₗ_sq ζ] at h2
    exact h2
  have hval_diff : ∫ x in C, (diffTest x) ^ 2 ∂volume ≤
      Mφ ^ 2 * ∫ x in C, (ζFun x) ^ 2 ∂volume := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_diff (hint_ζ.const_mul _) C.isOpen.measurableSet fun x _ ↦ ?_
    have hx : diffTest x = ζFun x * φ x := congrFun hdiff_apply x
    rw [hx, mul_pow, mul_comm (Mφ ^ 2)]
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr (by rw [abs_of_nonneg hMφ_nn]; exact hφ_le x)) (sq_nonneg _)
  have hgrad_diff : ∫ x in C, ‖gradient (diffTest : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 ∂volume ≤
      2 * Mφ ^ 2 * (∫ x in C, (ζFun x) ^ 2 ∂volume +
        ∫ x in C, ‖gradient ζFun x‖ ^ 2 ∂volume) := by
    rw [← integral_add hint_ζ hint_gζ, ← integral_const_mul]
    refine setIntegral_mono_on hint_gdiff ((hint_ζ.add hint_gζ).const_mul _)
      C.isOpen.measurableSet fun x _ ↦ ?_
    have hg : gradient (diffTest : EuclideanSpace ℝ (Fin n) → ℝ) x =
        ζFun x • gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x + φ x • gradient ζFun x := by
      rw [hdiff_apply]
      exact gradient_mul_smooth (hζ_cd.of_le (by simp)) (φ.contDiff.of_le (by simp)) x
    rw [hg]
    have htr : ‖ζFun x • gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x +
        φ x • gradient ζFun x‖ ≤ Mφ * |ζFun x| + Mφ * ‖gradient ζFun x‖ := by
      calc ‖ζFun x • gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x + φ x • gradient ζFun x‖
          ≤ ‖ζFun x • gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ +
              ‖φ x • gradient ζFun x‖ := norm_add_le _ _
        _ = |ζFun x| * ‖gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ +
              |φ x| * ‖gradient ζFun x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |ζFun x| * Mφ + Mφ * ‖gradient ζFun x‖ :=
            add_le_add (mul_le_mul_of_nonneg_left (hgradφ_le x) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (hφ_le x) (norm_nonneg _))
        _ = Mφ * |ζFun x| + Mφ * ‖gradient ζFun x‖ := by ring
    have hsq : ‖ζFun x • gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x +
        φ x • gradient ζFun x‖ ^ 2 ≤ (Mφ * |ζFun x| + Mφ * ‖gradient ζFun x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htr 2
    have halg : (Mφ * |ζFun x| + Mφ * ‖gradient ζFun x‖) ^ 2 ≤
        2 * Mφ ^ 2 * (ζFun x ^ 2 + ‖gradient ζFun x‖ ^ 2) := by
      have hnn : 0 ≤ (Mφ * |ζFun x| - Mφ * ‖gradient ζFun x‖) ^ 2 := sq_nonneg _
      have habs : |ζFun x| ^ 2 = ζFun x ^ 2 := sq_abs _
      nlinarith
    exact hsq.trans halg
  have hnorm_sq : ‖W1p.ofTestFunctionₗ volume C 2 diffTest‖ ^ 2 < ε ^ 2 := by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      norm_value_ofTestFunctionₗ_sq diffTest, norm_gradient_ofTestFunctionₗ_sq diffTest]
    have hstep1 : (∫ x in C, (diffTest x) ^ 2 ∂volume) +
        ∫ x in C, ‖gradient (diffTest : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 ∂volume ≤
        Mφ ^ 2 * (3 * P ^ 2 + 2) * ∫ x in C, ‖gradient ζFun x‖ ^ 2 ∂volume := by
      have hnn : 0 ≤ Mφ ^ 2 := sq_nonneg _
      nlinarith
    have hstep2 : Mφ ^ 2 * (3 * P ^ 2 + 2) * ∫ x in C, ‖gradient ζFun x‖ ^ 2 ∂volume ≤
        Mφ ^ 2 * (3 * P ^ 2 + 2) * (2 * Mg) ^ 2 *
          ∫ x in C, ‖gradient (η : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 ∂volume := by
      have hnn : 0 ≤ Mφ ^ 2 * (3 * P ^ 2 + 2) := by positivity
      nlinarith
    have hstep3 : Mφ ^ 2 * (3 * P ^ 2 + 2) * (2 * Mg) ^ 2 *
        ∫ x in C, ‖gradient (η : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 ∂volume < denom * δ := by
      have hnn : 0 ≤ ∫ x in C, ‖gradient (η : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 ∂volume :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hc : 0 ≤ Mφ ^ 2 * (3 * P ^ 2 + 2) * (2 * Mg) ^ 2 := by positivity
      have hlt1 : Mφ ^ 2 * (3 * P ^ 2 + 2) * (2 * Mg) ^ 2 *
          ∫ x in C, ‖gradient (η : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 ∂volume ≤
          Mφ ^ 2 * (3 * P ^ 2 + 2) * (2 * Mg) ^ 2 * δ :=
        mul_le_mul_of_nonneg_left hη_energy.le hc
      dsimp only [denom]
      nlinarith
    have hstep4 : denom * δ = ε ^ 2 := mul_div_cancel₀ (ε ^ 2) hdenom_pos.ne'
    linarith
  nlinarith [norm_nonneg (W1p.ofTestFunctionₗ volume C 2 diffTest)]

private lemma norm_sub_ofTestFunction_le_of_extendByZeroL {n : ℕ}
    {Omega C : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Omega ≤ C)
    (φ : 𝓓(C, ℝ)) (ψ : 𝓓(Omega, ℝ)) (v : W1p0 volume Omega 2)
    (hv : ((W1p0.extendByZeroL (mu := volume) (p := 2) hsub v : W1p0 volume C 2) :
      W1p volume C 2) = W1p.ofTestFunctionₗ volume C 2 φ) :
    ‖W1p.gradient (W1p.ofTestFunctionₗ volume C 2 (φ - TestFunction.monoCLM ℝ ψ))‖ ≤
      ‖v - ⟨W1p.ofTestFunctionₗ volume Omega 2 ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩‖ := by
  let ψ0 : W1p0 volume Omega 2 :=
    ⟨W1p.ofTestFunctionₗ volume Omega 2 ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
  let uC : W1p0 volume C 2 := W1p0.extendByZeroL (mu := volume) (p := 2) hsub (v - ψ0)
  have heq : (uC : W1p volume C 2) =
      W1p.ofTestFunctionₗ volume C 2 (φ - TestFunction.monoCLM ℝ ψ) := by
    have hsub_u : uC = W1p0.extendByZeroL (mu := volume) (p := 2) hsub v -
        W1p0.extendByZeroL (mu := volume) (p := 2) hsub ψ0 :=
      map_sub (W1p0.extendByZeroL (mu := volume) (p := 2) hsub) v ψ0
    have hcoe : (uC : W1p volume C 2) =
        ((W1p0.extendByZeroL (mu := volume) (p := 2) hsub v : W1p0 volume C 2) : W1p volume C 2) -
          ((W1p0.extendByZeroL (mu := volume) (p := 2) hsub ψ0 : W1p0 volume C 2) :
            W1p volume C 2) := by
      rw [hsub_u]
      rfl
    rw [hcoe, hv, coe_extendByZeroL_ofTestFunctionₗ hsub ψ]
    exact (map_sub (W1p.ofTestFunctionₗ volume C 2) φ (TestFunction.monoCLM ℝ ψ)).symm
  calc ‖W1p.gradient (W1p.ofTestFunctionₗ volume C 2 (φ - TestFunction.monoCLM ℝ ψ))‖
      ≤ ‖W1p.ofTestFunctionₗ volume C 2 (φ - TestFunction.monoCLM ℝ ψ)‖ :=
        W1p.norm_gradient_le _
    _ = ‖(uC : W1p volume C 2)‖ := by rw [heq]
    _ = ‖uC‖ := rfl
    _ = ‖v - ψ0‖ := W1p0.norm_extendByZeroL hsub (v - ψ0)

private lemma relSobolevOuterCapacity_sdiff_eq_zero_of_surjective_extendByZeroL {n : ℕ}
    {Omega C : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Omega ≤ C)
    (hsurj : Function.Surjective (W1p0.extendByZeroL (mu := volume) (p := 2) hsub)) :
    MeasureTheory.relSobolevOuterCapacity volume (2 : ℝ)
      ((C : Set (EuclideanSpace ℝ (Fin n))) \ (Omega : Set (EuclideanSpace ℝ (Fin n)))) C = 0 := by
  have hcompact_cap : ∀ K : Set (EuclideanSpace ℝ (Fin n)),
      K ⊆ (C : Set (EuclideanSpace ℝ (Fin n))) \ (Omega : Set (EuclideanSpace ℝ (Fin n))) →
      IsCompact K → MeasureTheory.relSobolevOuterCapacity volume (2 : ℝ) K C = 0 := by
    intro K hK_sub hK_cpt
    rw [MeasureTheory.relSobolevOuterCapacity_eq_relSobolevCapacity_of_isCompact
      volume (2 : ℝ) hK_cpt C, relSobolevCapacity_two_eq_zero_iff]
    intro ε hε
    obtain ⟨φFun, hφ_cd, -, hK_int, hφ_cpt, hφ_tsupp⟩ :=
      hK_cpt.exists_contDiff_cutoff C.isOpen (hK_sub.trans sdiff_subset)
    let φ : 𝓓(C, ℝ) := ⟨φFun, hφ_cd, hφ_cpt, hφ_tsupp⟩
    let w : W1p0 volume C 2 :=
      ⟨W1p.ofTestFunctionₗ volume C 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    obtain ⟨v, hv⟩ := hsurj w
    have hv_coe : ((W1p0.extendByZeroL (mu := volume) (p := 2) hsub v : W1p0 volume C 2) :
        W1p volume C 2) = W1p.ofTestFunctionₗ volume C 2 φ :=
      congrArg Subtype.val hv
    have hv_cl : (v : W1p volume Omega 2) ∈
        closure (Set.range (W1p.ofTestFunctionₗ volume Omega 2)) := by
      rw [← coe_w1p0Submodule]
      exact v.2
    rw [Metric.mem_closure_iff] at hv_cl
    obtain ⟨_, ⟨ψ, rfl⟩, hdist⟩ := hv_cl (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    let ψC : 𝓓(C, ℝ) := TestFunction.monoCLM ℝ ψ
    have hψC_apply : (ψC : EuclideanSpace ℝ (Fin n) → ℝ) = ψ := by
      have h := TestFunction.monoCLM_apply (𝕜 := ℝ) (Ω₂ := C) (n₂ := (⊤ : ℕ∞)) ψ
      simpa only [ψC, le_refl, hsub, and_self, ↓reduceIte] using h
    refine ⟨φ - ψC, fun x hx ↦ ?_, ?_⟩
    · change φ x - ψC x ≥ 1
      have hφ1 : φ x = 1 := interior_subset (hK_int hx)
      have hxO : x ∉ (Omega : Set (EuclideanSpace ℝ (Fin n))) := (hK_sub hx).2
      have hψ0 : ψC x = 0 := by
        rw [hψC_apply]
        exact image_eq_zero_of_notMem_tsupport fun hm ↦ hxO (ψ.tsupport_subset hm)
      rw [hφ1, hψ0, sub_zero]
    · let ψ0 : W1p0 volume Omega 2 :=
        ⟨W1p.ofTestFunctionₗ volume Omega 2 ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
      have hgrad_le : ‖W1p.gradient (W1p.ofTestFunctionₗ volume C 2 (φ - ψC))‖ ≤ ‖v - ψ0‖ :=
        norm_sub_ofTestFunction_le_of_extendByZeroL hsub φ ψ v hv_coe
      have hlt : ‖v - ψ0‖ < Real.sqrt ε := by
        have hnorm :
            ‖v - ψ0‖ = ‖(v : W1p volume Omega 2) - W1p.ofTestFunctionₗ volume Omega 2 ψ‖ := rfl
        rw [hnorm, ← dist_eq_norm]
        exact hdist
      calc ∫ x in C, ‖gradient ((φ - ψC : 𝓓(C, ℝ)) : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 ∂volume
          = ‖W1p.gradient (W1p.ofTestFunctionₗ volume C 2 (φ - ψC))‖ ^ 2 :=
            (norm_gradient_ofTestFunctionₗ_sq (φ - ψC)).symm
        _ ≤ ‖v - ψ0‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2
        _ < (Real.sqrt ε) ^ 2 := by nlinarith [norm_nonneg (v - ψ0), Real.sqrt_nonneg ε]
        _ = ε := Real.sq_sqrt hε.le
  have : LocallyCompactSpace (C : Set (EuclideanSpace ℝ (Fin n))) :=
    C.isOpen.locallyCompactSpace
  let exh : CompactExhaustion (C : Set (EuclideanSpace ℝ (Fin n))) :=
    CompactExhaustion.choice (C : Set (EuclideanSpace ℝ (Fin n)))
  have hcov : (C : Set (EuclideanSpace ℝ (Fin n))) \ (Omega : Set (EuclideanSpace ℝ (Fin n))) =
      ⋃ m : ℕ, ((Subtype.val '' exh m) \ (Omega : Set (EuclideanSpace ℝ (Fin n)))) := by
    ext x
    constructor
    · rintro ⟨hxC, hxO⟩
      have hmem : (⟨x, hxC⟩ : (C : Set (EuclideanSpace ℝ (Fin n)))) ∈ ⋃ m : ℕ, exh m := by
        rw [exh.iUnion_eq]; trivial
      obtain ⟨m, hm⟩ := mem_iUnion.mp hmem
      exact mem_iUnion.mpr ⟨m, ⟨⟨⟨x, hxC⟩, hm, rfl⟩, hxO⟩⟩
    · intro hx
      obtain ⟨m, ⟨⟨y, hy, rfl⟩, hxO⟩⟩ := mem_iUnion.mp hx
      exact ⟨y.2, hxO⟩
  rw [hcov]
  refine MeasureTheory.relSobolevOuterCapacity_iUnion_eq_zero volume (p := (2 : ℝ)) (by norm_num)
    fun m ↦ hcompact_cap _ ?_ ?_
  · rintro x ⟨⟨⟨y, hyC⟩, _, rfl⟩, hxO⟩
    exact ⟨hyC, hxO⟩
  · exact ((exh.isCompact m).image continuous_subtype_val).diff Omega.isOpen

private lemma ofTestFunctionₗ_mem_range_coe_extendByZeroL {n : ℕ}
    {Omega C : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Omega ≤ C)
    (ψ : 𝓓(Omega, ℝ)) :
    W1p.ofTestFunctionₗ volume C 2 (TestFunction.monoCLM ℝ ψ) ∈
      Set.range ((Submodule.subtypeL (W1p0 volume C 2)).comp
        (W1p0.extendByZeroL (mu := volume) (p := 2) hsub)) :=
  ⟨⟨W1p.ofTestFunctionₗ volume Omega 2 ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩,
    coe_extendByZeroL_ofTestFunctionₗ hsub ψ⟩

private lemma ofTestFunctionₗ_mem_range_coe_extendByZeroL_of_relSobolevOuterCapacity_eq_zero
    {n : ℕ} (hn : 0 < n) {Omega C : Opens (EuclideanSpace ℝ (Fin n))}
    (hC_bdd : Bornology.IsBounded (C : Set (EuclideanSpace ℝ (Fin n))))
    (hsub : Omega ≤ C)
    (hcap : MeasureTheory.relSobolevOuterCapacity volume (2 : ℝ)
      ((C : Set (EuclideanSpace ℝ (Fin n))) \ (Omega : Set (EuclideanSpace ℝ (Fin n)))) C = 0)
    (φ : 𝓓(C, ℝ)) :
    W1p.ofTestFunctionₗ volume C 2 φ ∈
      Set.range ((Submodule.subtypeL (W1p0 volume C 2)).comp
        (W1p0.extendByZeroL (mu := volume) (p := 2) hsub)) := by
  refine (isClosed_range_coe_extendByZeroL hsub).closure_subset
    (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨ψ, hdist⟩ := exists_testFunction_approx_of_relSobolevOuterCapacity_eq_zero hn hC_bdd
    hsub hcap φ hε
  exact ⟨W1p.ofTestFunctionₗ volume C 2 (TestFunction.monoCLM ℝ ψ),
    ofTestFunctionₗ_mem_range_coe_extendByZeroL hsub ψ, hdist⟩

private lemma surjective_extendByZeroL_of_relSobolevOuterCapacity_eq_zero {n : ℕ} (hn : 0 < n)
    {Omega C : Opens (EuclideanSpace ℝ (Fin n))}
    (hC_bdd : Bornology.IsBounded (C : Set (EuclideanSpace ℝ (Fin n))))
    (hsub : Omega ≤ C)
    (hcap : MeasureTheory.relSobolevOuterCapacity volume (2 : ℝ)
      ((C : Set (EuclideanSpace ℝ (Fin n))) \ (Omega : Set (EuclideanSpace ℝ (Fin n)))) C = 0) :
    Function.Surjective (W1p0.extendByZeroL (mu := volume) (p := 2) hsub) := by
  intro w
  obtain ⟨v, hv⟩ := w1p0Submodule_subset_of_isClosed (isClosed_range_coe_extendByZeroL hsub)
    (ofTestFunctionₗ_mem_range_coe_extendByZeroL_of_relSobolevOuterCapacity_eq_zero hn hC_bdd hsub
      hcap)
    w.2
  exact ⟨v, Subtype.ext hv⟩

/-- Deny–Lions / Hedberg surjectivity characterization: for a bounded open set `C ⊆ ℝⁿ` (`n > 0`)
and an open subset `Omega ≤ C`, the relative complement `C \ Omega` has zero relative Sobolev
outer `2`-capacity in `C` if and only if zero extension `W^{1,2}_0(Omega) → W^{1,2}_0(C)` is
surjective. -/
theorem relSobolevOuterCapacity_sdiff_eq_zero_iff_surjective_extendByZeroL {n : ℕ} (hn : 0 < n)
    {Omega C : Opens (EuclideanSpace ℝ (Fin n))}
    (hC_bdd : Bornology.IsBounded (C : Set (EuclideanSpace ℝ (Fin n))))
    (hsub : Omega ≤ C) :
    MeasureTheory.relSobolevOuterCapacity volume (2 : ℝ)
        ((C : Set (EuclideanSpace ℝ (Fin n))) \ (Omega : Set (EuclideanSpace ℝ (Fin n)))) C = 0 ↔
      Function.Surjective (W1p0.extendByZeroL (mu := volume) (p := 2) hsub) :=
  ⟨surjective_extendByZeroL_of_relSobolevOuterCapacity_eq_zero hn hC_bdd hsub,
    relSobolevOuterCapacity_sdiff_eq_zero_of_surjective_extendByZeroL hsub⟩

/-! ### Capacity-Null Measure and Spectral Invariance -/

/-- Zero relative Sobolev outer `2`-capacity of a set `E` in a bounded open set `C ⊆ ℝⁿ` (`n > 0`)
implies that `E` has Lebesgue measure zero. -/
theorem volume_eq_zero_of_relSobolevOuterCapacity_eq_zero {n : ℕ} (hn : 0 < n)
    {C : Opens (EuclideanSpace ℝ (Fin n))}
    (hC_bdd : Bornology.IsBounded (C : Set (EuclideanSpace ℝ (Fin n))))
    {E : Set (EuclideanSpace ℝ (Fin n))}
    (hcap : MeasureTheory.relSobolevOuterCapacity volume (2 : ℝ) E C = 0) :
    volume E = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨R, hR⟩ := hC_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin (m + 1)))
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsub' : (C : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ Metric.ball 0 R' :=
    hR.trans (Metric.ball_subset_ball (le_max_left _ _))
  have hle := MeasureTheory.volume_le_mul_relSobolevOuterCapacity_of_subset_ball hR'_pos hsub'
    (p := (2 : ℝ)) (by norm_num) E
  rw [hcap, mul_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

private lemma gaussianPrincipalFrequency_le_of_surjective_extendByZeroL {n : ℕ}
    {Omega C : Opens (EuclideanSpace ℝ (Fin n))}
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hsub : Omega ≤ C)
    (hsurj : Function.Surjective (W1p0.extendByZeroL (mu := volume) (p := 2) hsub)) :
    gaussianPrincipalFrequency Omega ≤ gaussianPrincipalFrequency C := by
  have hC_ne : (C : Set (EuclideanSpace ℝ (Fin n))).Nonempty := hOmega_ne.mono hsub
  rw [gaussianPrincipalFrequency_def C]
  refine le_csInf (rayleigh_set_nonempty hC_ne) ?_
  rintro r ⟨w, hw, rfl⟩
  obtain ⟨v, hvw⟩ := hsurj w
  have hv_pos : 0 < ∫ x in Omega, W1p.value (v : W1p volume Omega 2) x ^ 2
      ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    rwa [← extendByZeroL_stdGaussian_value_sq hsub v, hvw]
  have hval : ∫ x in C, W1p.value (w : W1p volume C 2) x ^ 2
      ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ x in Omega, W1p.value (v : W1p volume Omega 2) x ^ 2
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    rw [← hvw]
    exact extendByZeroL_stdGaussian_value_sq hsub v
  have hgrad : ∫ x in C, inner ℝ (W1p.gradient (w : W1p volume C 2) x)
      (W1p.gradient (w : W1p volume C 2) x)
      ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ x in Omega, inner ℝ (W1p.gradient (v : W1p volume Omega 2) x)
        (W1p.gradient (v : W1p volume Omega 2) x)
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    rw [← hvw]
    exact extendByZeroL_stdGaussian_gradient_sq hsub v
  rw [hval, hgrad]
  exact gaussianPrincipalFrequency_le_rayleigh v hv_pos

/-- Spectral invariance under capacity-null excision: if `Omega ≤ C` is a nonempty open subset of a
bounded open set `C ⊆ ℝⁿ` (`n > 0`) and `C \ Omega` has zero relative Sobolev outer `2`-capacity
in `C`, then `λ_γ(Omega) = λ_γ(C)`. -/
theorem gaussianPrincipalFrequency_eq_of_relSobolevOuterCapacity_eq_zero {n : ℕ} (hn : 0 < n)
    {Omega C : Opens (EuclideanSpace ℝ (Fin n))}
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hC_bdd : Bornology.IsBounded (C : Set (EuclideanSpace ℝ (Fin n))))
    (hsub : Omega ≤ C)
    (hcap : MeasureTheory.relSobolevOuterCapacity volume (2 : ℝ)
      ((C : Set (EuclideanSpace ℝ (Fin n))) \ (Omega : Set (EuclideanSpace ℝ (Fin n)))) C = 0) :
    gaussianPrincipalFrequency Omega = gaussianPrincipalFrequency C :=
  le_antisymm
    (gaussianPrincipalFrequency_le_of_surjective_extendByZeroL hOmega_ne hsub
      (surjective_extendByZeroL_of_relSobolevOuterCapacity_eq_zero hn hC_bdd hsub hcap))
    (gaussianPrincipalFrequency_anti hsub hOmega_ne)

/-! ### Minkowski Combination of Lebesgue-Full Subsets and Capacity Equality -/

/-- If `Omega0, Omega1 ≤ C` are open subsets of a convex open set `C ⊆ ℝⁿ` whose complements
`C \ Omega0` and `C \ Omega1` have Lebesgue measure zero, then for every `t ∈ (0, 1)` the Minkowski
combination `(1 - t) • Omega0 + t • Omega1` equals `C`. -/
theorem minkowskiCombination_eq_of_volume_sdiff_eq_zero {n : ℕ}
    {Omega0 Omega1 C : Opens (EuclideanSpace ℝ (Fin n))}
    (hC_conv : Convex ℝ (C : Set (EuclideanSpace ℝ (Fin n))))
    (h0_le : Omega0 ≤ C) (h1_le : Omega1 ≤ C)
    (h0_null : volume ((C : Set (EuclideanSpace ℝ (Fin n))) \
      (Omega0 : Set (EuclideanSpace ℝ (Fin n)))) = 0)
    (h1_null : volume ((C : Set (EuclideanSpace ℝ (Fin n))) \
      (Omega1 : Set (EuclideanSpace ℝ (Fin n)))) = 0)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1 - t) • (Omega0 : Set (EuclideanSpace ℝ (Fin n))) +
      t • (Omega1 : Set (EuclideanSpace ℝ (Fin n))) =
      (C : Set (EuclideanSpace ℝ (Fin n))) := by
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact hC_conv (h0_le hx) (h1_le hy) ht1.le ht0.le (sub_add_cancel 1 t)
  · intro z hz
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp C.isOpen z hz
    let δ : ℝ := r * min 1 ((1 - t) / t)
    have hδ_pos : 0 < δ := mul_pos hr_pos (lt_min zero_lt_one (div_pos ht1 ht0))
    let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball z δ
    let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun y ↦ (1 - t)⁻¹ • z + (-t / (1 - t)) • y
    have hB_sub_C : B ⊆ (C : Set (EuclideanSpace ℝ (Fin n))) :=
      (Metric.ball_subset_ball (mul_le_of_le_one_right hr_pos.le (min_le_left _ _))).trans hr_sub
    have hTB_sub_C : ∀ y ∈ B, T y ∈ (C : Set (EuclideanSpace ℝ (Fin n))) := by
      intro y hy
      apply hr_sub
      rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
      have hdiff : T y - z = (-t / (1 - t)) • (y - z) := by
        dsimp only [T]
        have h1 : (1 - t)⁻¹ - 1 = t / (1 - t) := by
          field_simp [ht1.ne']
          ring
        calc (1 - t)⁻¹ • z + (-t / (1 - t)) • y - z
            = ((1 - t)⁻¹ - 1) • z + (-t / (1 - t)) • y := by
              rw [sub_smul, one_smul]; abel
          _ = (t / (1 - t)) • z + (-t / (1 - t)) • y := by rw [h1]
          _ = (-t / (1 - t)) • (y - z) := by
              rw [smul_sub, neg_div, neg_smul, neg_smul]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos ht0, abs_of_pos ht1]
      have hδ_le : δ ≤ r * ((1 - t) / t) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hr_pos.le
      calc t / (1 - t) * ‖y - z‖
          < t / (1 - t) * δ := mul_lt_mul_of_pos_left hy (div_pos ht0 ht1)
        _ ≤ t / (1 - t) * (r * ((1 - t) / t)) :=
            mul_le_mul_of_nonneg_left hδ_le (div_pos ht0 ht1).le
        _ = r := by field_simp [ht0.ne', ht1.ne']
    let S0 : Set (EuclideanSpace ℝ (Fin n)) :=
      B ∩ (T ⁻¹' ((C : Set (EuclideanSpace ℝ (Fin n))) \
        (Omega0 : Set (EuclideanSpace ℝ (Fin n)))))
    let S1 : Set (EuclideanSpace ℝ (Fin n)) :=
      B ∩ ((C : Set (EuclideanSpace ℝ (Fin n))) \ (Omega1 : Set (EuclideanSpace ℝ (Fin n))))
    have hS0_null : volume S0 = 0 := by
      refine measure_mono_null inter_subset_right ?_
      have hpre : T ⁻¹' ((C : Set (EuclideanSpace ℝ (Fin n))) \
          (Omega0 : Set (EuclideanSpace ℝ (Fin n)))) =
          (fun y : EuclideanSpace ℝ (Fin n) ↦ (-t / (1 - t)) • y) ⁻¹'
            ((fun w : EuclideanSpace ℝ (Fin n) ↦ (1 - t)⁻¹ • z + w) ⁻¹'
              ((C : Set (EuclideanSpace ℝ (Fin n))) \
                (Omega0 : Set (EuclideanSpace ℝ (Fin n))))) := rfl
      have hne0 : -t / (1 - t) ≠ 0 := div_ne_zero (neg_ne_zero.mpr ht0.ne') ht1.ne'
      rw [hpre, Measure.addHaar_preimage_smul volume hne0, measure_preimage_add, h0_null, mul_zero]
    have hS1_null : volume S1 = 0 := measure_mono_null inter_subset_right h1_null
    have hU_null : volume (S0 ∪ S1) = 0 := measure_union_null hS0_null hS1_null
    have hB_pos : 0 < volume B :=
      Metric.isOpen_ball.measure_pos volume ⟨z, Metric.mem_ball_self hδ_pos⟩
    have hne : (B \ (S0 ∪ S1)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hle : volume B ≤ 0 := (measure_mono hempty).trans hU_null.le
      exact hB_pos.not_ge hle
    obtain ⟨y, hyB, hy_not⟩ := hne
    have hyO1 : y ∈ (Omega1 : Set (EuclideanSpace ℝ (Fin n))) := by
      by_contra hnot
      exact hy_not (Or.inr ⟨hyB, hB_sub_C hyB, hnot⟩)
    have hTyO0 : T y ∈ (Omega0 : Set (EuclideanSpace ℝ (Fin n))) := by
      by_contra hnot
      exact hy_not (Or.inl ⟨hyB, hTB_sub_C y hyB, hnot⟩)
    refine ⟨(1 - t) • T y, ⟨T y, hTyO0, rfl⟩, t • y, ⟨y, hyO1, rfl⟩, ?_⟩
    dsimp only [T]
    rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ ht1.ne', one_smul]
    have hcancel : (1 - t) * (-t / (1 - t)) = -t := by field_simp [ht1.ne']
    rw [hcancel, neg_smul, add_assoc, neg_add_cancel, add_zero]

/-- Reverse (`←`) direction of the Sobolev-`2`-capacity Gaussian Brunn–Minkowski equality
conjecture: if `Omega0, Omega1 ≤ C` are nonempty open subsets of a bounded convex open set `C ⊆ ℝⁿ`
(`n > 0`) whose complements `C \ Omega0` and `C \ Omega1` have zero relative Sobolev outer
`2`-capacity in `C`, then
`λ_γ((1 - t) • Omega0 + t • Omega1) = (1 - t) λ_γ(Omega0) + t λ_γ(Omega1)` for every
`t ∈ (0, 1)`. -/
theorem gaussianPrincipalFrequency_minkowski_eq_of_relSobolevOuterCapacity_eq_zero {n : ℕ}
    (hn : 0 < n)
    {Omega0 Omega1 C : Opens (EuclideanSpace ℝ (Fin n))}
    (h0_ne : (Omega0 : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (h1_ne : (Omega1 : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hC_bdd : Bornology.IsBounded (C : Set (EuclideanSpace ℝ (Fin n))))
    (hC_conv : Convex ℝ (C : Set (EuclideanSpace ℝ (Fin n))))
    (h0_le : Omega0 ≤ C) (h1_le : Omega1 ≤ C)
    (hcap0 : MeasureTheory.relSobolevOuterCapacity volume (2 : ℝ)
      ((C : Set (EuclideanSpace ℝ (Fin n))) \ (Omega0 : Set (EuclideanSpace ℝ (Fin n)))) C = 0)
    (hcap1 : MeasureTheory.relSobolevOuterCapacity volume (2 : ℝ)
      ((C : Set (EuclideanSpace ℝ (Fin n))) \ (Omega1 : Set (EuclideanSpace ℝ (Fin n)))) C = 0)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    gaussianPrincipalFrequency
        ⟨(1 - t) • (Omega0 : Set (EuclideanSpace ℝ (Fin n))) +
          t • (Omega1 : Set (EuclideanSpace ℝ (Fin n))),
          isOpen_minkowskiCombination Omega0.isOpen ht⟩ =
      (1 - t) * gaussianPrincipalFrequency Omega0 + t * gaussianPrincipalFrequency Omega1 := by
  have h0_null := volume_eq_zero_of_relSobolevOuterCapacity_eq_zero hn hC_bdd hcap0
  have h1_null := volume_eq_zero_of_relSobolevOuterCapacity_eq_zero hn hC_bdd hcap1
  have hcomb : (⟨(1 - t) • (Omega0 : Set (EuclideanSpace ℝ (Fin n))) +
      t • (Omega1 : Set (EuclideanSpace ℝ (Fin n))),
      isOpen_minkowskiCombination Omega0.isOpen ht⟩ :
      Opens (EuclideanSpace ℝ (Fin n))) = C :=
    Opens.ext (minkowskiCombination_eq_of_volume_sdiff_eq_zero hC_conv h0_le h1_le h0_null
      h1_null ht)
  rw [hcomb,
    gaussianPrincipalFrequency_eq_of_relSobolevOuterCapacity_eq_zero hn h0_ne hC_bdd h0_le hcap0,
    gaussianPrincipalFrequency_eq_of_relSobolevOuterCapacity_eq_zero hn h1_ne hC_bdd h1_le hcap1]
  ring

/-- Self-equality for a single nonempty bounded convex open set `C ⊆ ℝⁿ` (`n > 0`):
`λ_γ((1 - t) • C + t • C) = (1 - t) λ_γ(C) + t λ_γ(C)` for all `t ∈ (0, 1)`. -/
theorem gaussianPrincipalFrequency_minkowski_eq_self_of_convex {n : ℕ} (hn : 0 < n)
    {C : Opens (EuclideanSpace ℝ (Fin n))}
    (hC_ne : (C : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hC_bdd : Bornology.IsBounded (C : Set (EuclideanSpace ℝ (Fin n))))
    (hC_conv : Convex ℝ (C : Set (EuclideanSpace ℝ (Fin n))))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    gaussianPrincipalFrequency
        ⟨(1 - t) • (C : Set (EuclideanSpace ℝ (Fin n))) +
          t • (C : Set (EuclideanSpace ℝ (Fin n))),
          isOpen_minkowskiCombination C.isOpen ht⟩ =
      (1 - t) * gaussianPrincipalFrequency C + t * gaussianPrincipalFrequency C := by
  have hcap : MeasureTheory.relSobolevOuterCapacity volume (2 : ℝ)
      ((C : Set (EuclideanSpace ℝ (Fin n))) \ (C : Set (EuclideanSpace ℝ (Fin n)))) C = 0 := by
    rw [Set.sdiff_self]
    exact MeasureTheory.relSobolevOuterCapacity_empty volume (by norm_num) C
  exact gaussianPrincipalFrequency_minkowski_eq_of_relSobolevOuterCapacity_eq_zero hn hC_ne hC_ne
    hC_bdd hC_conv le_rfl le_rfl hcap hcap ht

/-! ### Non-Vacuity Witness -/

example :
    ∃ (C : Opens (EuclideanSpace ℝ (Fin 1))),
      (C : Set (EuclideanSpace ℝ (Fin 1))).Nonempty ∧
      Bornology.IsBounded (C : Set (EuclideanSpace ℝ (Fin 1))) ∧
      Convex ℝ (C : Set (EuclideanSpace ℝ (Fin 1))) ∧
      IsPreconnected (C : Set (EuclideanSpace ℝ (Fin 1))) ∧
      MeasureTheory.relSobolevOuterCapacity volume (2 : ℝ)
        ((C : Set (EuclideanSpace ℝ (Fin 1))) \ (C : Set (EuclideanSpace ℝ (Fin 1)))) C = 0 ∧
      gaussianPrincipalFrequency
          ⟨(1 - (1 / 2 : ℝ)) • (C : Set (EuclideanSpace ℝ (Fin 1))) +
            (1 / 2 : ℝ) • (C : Set (EuclideanSpace ℝ (Fin 1))),
            isOpen_minkowskiCombination C.isOpen (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)⟩ =
        (1 - (1 / 2 : ℝ)) * gaussianPrincipalFrequency C +
          (1 / 2 : ℝ) * gaussianPrincipalFrequency C := by
  let C : Opens (EuclideanSpace ℝ (Fin 1)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, Metric.isOpen_ball⟩
  have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hne : (C : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hbdd : Bornology.IsBounded (C : Set (EuclideanSpace ℝ (Fin 1))) :=
    Metric.isBounded_ball
  have hconv : Convex ℝ (C : Set (EuclideanSpace ℝ (Fin 1))) :=
    convex_ball (0 : EuclideanSpace ℝ (Fin 1)) 1
  have hcap : MeasureTheory.relSobolevOuterCapacity volume (2 : ℝ)
      ((C : Set (EuclideanSpace ℝ (Fin 1))) \ (C : Set (EuclideanSpace ℝ (Fin 1)))) C = 0 := by
    rw [Set.sdiff_self]
    exact MeasureTheory.relSobolevOuterCapacity_empty volume (by norm_num) C
  exact ⟨C, hne, hbdd, hconv, hconv.isPreconnected, hcap,
    gaussianPrincipalFrequency_minkowski_eq_self_of_convex Nat.zero_lt_one hne hbdd hconv ht⟩

end PaperLib.GaussianEigenvalue

end
