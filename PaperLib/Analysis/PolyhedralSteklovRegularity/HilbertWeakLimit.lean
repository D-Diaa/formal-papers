/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.TraceSpectrum
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Hilbert-Space Weak Compactness, Weak `W^{2,2}` Limits, and Rigid Steklov Invariance

This module collects three general functional-analytic tools used in the convex Steklov
`H²` regularity proof:

1. **Hilbert-space weak sequential compactness and weak lower semicontinuity**
   (`surjective_inclusionInDoubleDual_hilbert`, `exists_subseq_weak_tendsto_hilbert`,
   `norm_sq_le_of_weak_tendsto_hilbert`).
2. **Weak `W^{2,2}` limit assembly** (`exists_w22_of_tendsto_lowerOrder_and_hessian_sq_le`):
   if a sequence `w_n ∈ W^{2,2}(Ω)` has `Wkp.lowerOrder 1 (w_n) → u₀` in `W^{1,2}(Ω)` and
   `‖Wkp.iteratedGradient 1 (w_n)‖² ≤ a_n → A`, then `u₀` admits a `W^{2,2}(Ω)` lift `W`
   with `‖Wkp.iteratedGradient 1 W‖² ≤ finrank ℝ X * A`.
3. **Rigid-motion invariance of `IsSteklovEigenfunction`**
   (`inner_frontierTrace_compAffineIsometryEquivL`,
   `isSteklovEigenfunction_compAffineIsometryEquivL`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal ContDiff Distributions InnerProductSpace

namespace TauCeti

/-! ### Section 1: Hilbert-space reflexivity, weak compactness, and lower semicontinuity -/

section HilbertWeak

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every real Hilbert space is reflexive: the canonical embedding into the double dual is
surjective. -/
theorem surjective_inclusionInDoubleDual_hilbert :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let e : H ≃ₗᵢ[ℝ] StrongDual ℝ H := InnerProductSpace.toDual ℝ H
  let x : H := e.symm (Φ.comp e.toLinearIsometry.toContinuousLinearMap)
  refine ⟨x, ?_⟩
  ext f
  have hf : f = e (e.symm f) := (e.apply_symm_apply f).symm
  rw [NormedSpace.dual_def, hf]
  change ⟪e.symm f, x⟫_ℝ = Φ (e (e.symm f))
  rw [real_inner_comm]
  change (e x) (e.symm f) = Φ (e (e.symm f))
  dsimp only [x]
  rw [e.apply_symm_apply]
  rfl

/-- **Hilbert-space weak sequential compactness**: every norm-bounded sequence in a real Hilbert
space admits a weakly convergent subsequence. -/
theorem exists_subseq_weak_tendsto_hilbert {u : ℕ → H} {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ x₀ : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ y : H, Tendsto (fun n ↦ ⟪u (φ n), y⟫_ℝ) atTop (𝓝 ⟪x₀, y⟫_ℝ) := by
  have hcomp : IsCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R) :=
    isCompact_toWeakSpace_closedBall (surjective_inclusionInDoubleDual_hilbert (H := H)) 0 R
  have hseq : IsSeqCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R) :=
    isSeqCompact_toWeakSpace_of_isCompact hcomp
  have hmem : ∀ n, toWeakSpace ℝ H (u n) ∈ toWeakSpace ℝ H '' Metric.closedBall (0 : H) R :=
    fun n ↦ Set.mem_image_of_mem _ (by simpa [Metric.mem_closedBall] using hu n)
  obtain ⟨_, ⟨x₀, _, rfl⟩, φ, hφ, hlim⟩ := hseq hmem
  refine ⟨x₀, φ, hφ, fun y ↦ ?_⟩
  have h1 := (tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hlim)
    (InnerProductSpace.toDual ℝ H y)
  simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm y] using h1

omit [CompleteSpace H] in
/-- **Weak lower semicontinuity of the squared Hilbert norm** along a sequence bounded by
`a n → A`. -/
theorem norm_sq_le_of_weak_tendsto_hilbert {u : ℕ → H} {x₀ : H}
    (hweak : Tendsto (fun n ↦ ⟪u n, x₀⟫_ℝ) atTop (𝓝 ⟪x₀, x₀⟫_ℝ))
    {a : ℕ → ℝ} {A : ℝ} (ha : ∀ n, ‖u n‖ ^ 2 ≤ a n) (hlim : Tendsto a atTop (𝓝 A)) :
    ‖x₀‖ ^ 2 ≤ A := by
  have hle : ∀ n, 2 * ⟪u n, x₀⟫_ℝ - ‖x₀‖ ^ 2 ≤ a n := fun n ↦ by
    have h0 : 0 ≤ ‖u n - x₀‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at h0
    linarith [ha n]
  have hLHS : Tendsto (fun n ↦ 2 * ⟪u n, x₀⟫_ℝ - ‖x₀‖ ^ 2) atTop (𝓝 (‖x₀‖ ^ 2)) := by
    have h1 := (hweak.const_mul 2).sub (tendsto_const_nhds (x := ‖x₀‖ ^ 2))
    have heq : 2 * ⟪x₀, x₀⟫_ℝ - ‖x₀‖ ^ 2 = ‖x₀‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq]; ring
    rwa [heq] at h1
  exact le_of_tendsto_of_tendsto hLHS hlim (Eventually.of_forall hle)

end HilbertWeak

/-! ### Section 2: Weak `W^{2,2}` limit assembly via Hilbert–Schmidt embedding -/

section WeakW22Limit

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- Hilbert–Schmidt coordinate embedding `(X →L[ℝ] X) →L[ℝ] EuclideanSpace ℝ (ι × ι)` with
respect to an orthonormal basis `b`. -/
private def opToEuclideanL {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ X) :
    (X →L[ℝ] X) →L[ℝ] EuclideanSpace ℝ (ι × ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T ↦ (WithLp.equiv 2 (ι × ι → ℝ)).symm fun p ↦ ⟪T (b p.1), b p.2⟫_ℝ
      map_add' := fun T₁ T₂ ↦ by
        ext p
        change ⟪(T₁ + T₂) (b p.1), b p.2⟫_ℝ = ⟪T₁ (b p.1), b p.2⟫_ℝ + ⟪T₂ (b p.1), b p.2⟫_ℝ
        simp [inner_add_left]
      map_smul' := fun c T ↦ by
        ext p
        change ⟪(c • T) (b p.1), b p.2⟫_ℝ = c * ⟪T (b p.1), b p.2⟫_ℝ
        simp [real_inner_smul_left] }

omit [MeasurableSpace X] [BorelSpace X] in
private theorem opToEuclideanL_apply {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ X)
    (T : X →L[ℝ] X) (p : ι × ι) :
    opToEuclideanL b T p = ⟪T (b p.1), b p.2⟫_ℝ := rfl

omit [MeasurableSpace X] [BorelSpace X] in
private theorem norm_sq_opToEuclideanL {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ X)
    (T : X →L[ℝ] X) :
    ‖opToEuclideanL b T‖ ^ 2 = ∑ i : ι, ‖T (b i)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← b.sum_sq_inner_right (T (b i))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [opToEuclideanL_apply, Real.norm_eq_abs, sq_abs, real_inner_comm]

omit [MeasurableSpace X] [BorelSpace X] in
private theorem norm_sq_opToEuclideanL_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ X)
    (T : X →L[ℝ] X) :
    ‖opToEuclideanL b T‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ‖T‖ ^ 2 := by
  rw [norm_sq_opToEuclideanL]
  calc ∑ i : ι, ‖T (b i)‖ ^ 2
      ≤ ∑ _i : ι, ‖T‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have h1 : ‖T (b i)‖ ≤ ‖T‖ := by
          simpa [b.orthonormal.1 i] using T.le_opNorm (b i)
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (Fintype.card ι : ℝ) * ‖T‖ ^ 2 := by simp

omit [MeasurableSpace X] [BorelSpace X] in
private theorem norm_sq_le_norm_sq_opToEuclideanL {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ X) (T : X →L[ℝ] X) :
    ‖T‖ ^ 2 ≤ ‖opToEuclideanL b T‖ ^ 2 := by
  have hle : ‖T‖ ≤ ‖opToEuclideanL b T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hx : T x = ∑ i : ι, ⟪b i, x⟫_ℝ • T (b i) := by
      conv_lhs => rw [← b.sum_repr' x]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]
    have htr : ‖T x‖ ≤ ∑ i : ι, |⟪b i, x⟫_ℝ| * ‖T (b i)‖ := by
      rw [hx]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
    have hsq : ‖T x‖ ^ 2 ≤ ‖opToEuclideanL b T‖ ^ 2 * ‖x‖ ^ 2 := by
      calc ‖T x‖ ^ 2
          ≤ (∑ i : ι, |⟪b i, x⟫_ℝ| * ‖T (b i)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htr 2
        _ ≤ (∑ i : ι, |⟪b i, x⟫_ℝ| ^ 2) * (∑ i : ι, ‖T (b i)‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = ‖x‖ ^ 2 * ‖opToEuclideanL b T‖ ^ 2 := by
            rw [← norm_sq_opToEuclideanL b T]
            congr 1
            simpa only [sq_abs] using b.sum_sq_inner_right x
        _ = ‖opToEuclideanL b T‖ ^ 2 * ‖x‖ ^ 2 := mul_comm _ _
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- **Weak `W^{2,2}` limit assembly**: if `w_n ∈ W^{2,2}(Ω)` satisfies
`Wkp.lowerOrder 1 (w_n) → u₀` in `W^{1,2}(Ω)` and `‖Wkp.iteratedGradient 1 (w_n)‖² ≤ a_n → A`,
then `u₀` admits a `W^{2,2}(Ω)` lift `W` with
`‖Wkp.iteratedGradient 1 W‖² ≤ finrank ℝ X * A`. -/
theorem exists_w22_of_tendsto_lowerOrder_and_hessian_sq_le
    {Ω : Opens X} {w : ℕ → Wkp volume Ω 2 2} {u₀ : W1p volume Ω 2}
    (hw_lim : Tendsto (fun n ↦ Wkp.lowerOrder 1 (w n)) atTop (𝓝 u₀))
    {a : ℕ → ℝ} {A : ℝ}
    (hw_hess : ∀ n, ‖Wkp.iteratedGradient 1 (w n)‖ ^ 2 ≤ a n)
    (ha_lim : Tendsto a atTop (𝓝 A)) :
    ∃ W : Wkp volume Ω 2 2,
      Wkp.lowerOrder 1 W = u₀ ∧
      ‖Wkp.iteratedGradient 1 W‖ ^ 2 ≤ (Module.finrank ℝ X : ℝ) * A := by
  let b := stdOrthonormalBasis ℝ X
  let d : ℕ := Module.finrank ℝ X
  let ι := Fin d
  let M : (X →L[ℝ] X) →L[ℝ] EuclideanSpace ℝ (ι × ι) := opToEuclideanL b
  let Hseq : ℕ → Lp (EuclideanSpace ℝ (ι × ι)) 2 (volume.restrict (Ω : Set X)) :=
    fun n ↦ M.compLp (Wkp.iteratedGradient 1 (w n))
  have hH_sq_le : ∀ n, ‖Hseq n‖ ^ 2 ≤ (d : ℝ) * a n := fun n ↦ by
    have h1 : ‖Hseq n‖ ^ 2 =
        ∫ x in (Ω : Set X), ‖M (Wkp.iteratedGradient 1 (w n) x)‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [M.coeFn_compLp (Wkp.iteratedGradient 1 (w n))] with x hx
      rw [hx]
    have h2 : ‖Wkp.iteratedGradient 1 (w n)‖ ^ 2 =
        ∫ x in (Ω : Set X), ‖Wkp.iteratedGradient 1 (w n) x‖ ^ 2 :=
      (Lp.integral_norm_sq_eq_norm_sq _).symm
    have hint1 : Integrable (fun x ↦ ‖M (Wkp.iteratedGradient 1 (w n) x)‖ ^ 2)
        (volume.restrict (Ω : Set X)) := by
      refine (Lp.memLp (Hseq n)).integrable_norm_rpow (by norm_num) (by norm_num) |>.congr ?_
      filter_upwards [M.coeFn_compLp (Wkp.iteratedGradient 1 (w n))] with x hx
      rw [hx]; simp
    have hint2 : Integrable (fun x ↦ (d : ℝ) * ‖Wkp.iteratedGradient 1 (w n) x‖ ^ 2)
        (volume.restrict (Ω : Set X)) := by
      have hbase := (Lp.memLp (Wkp.iteratedGradient 1 (w n))).integrable_norm_rpow
        (by norm_num) (by norm_num)
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hbase.const_mul (d : ℝ)
    have hmono : ∫ x in (Ω : Set X), ‖M (Wkp.iteratedGradient 1 (w n) x)‖ ^ 2 ≤
        (d : ℝ) * ∫ x in (Ω : Set X), ‖Wkp.iteratedGradient 1 (w n) x‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono_ae hint1 hint2 (Eventually.of_forall fun x ↦ ?_)
      simpa only [Fintype.card_fin] using
        norm_sq_opToEuclideanL_le b (Wkp.iteratedGradient 1 (w n) x)
    calc ‖Hseq n‖ ^ 2
        ≤ (d : ℝ) * ‖Wkp.iteratedGradient 1 (w n)‖ ^ 2 := by rw [h1, h2]; exact hmono
      _ ≤ (d : ℝ) * a n := mul_le_mul_of_nonneg_left (hw_hess n) (Nat.cast_nonneg _)
  -- Extract a uniform bound on `a n` from convergence `a n → A`.
  obtain ⟨R_a, hRa⟩ := ha_lim.isBoundedUnder_le
  have hbdd : ∃ R : ℝ, ∀ n, ‖Hseq n‖ ≤ R := by
    have hbdd_a : ∃ C : ℝ, ∀ n, a n ≤ C := by
      obtain ⟨N, hN⟩ := eventually_atTop.1 hRa
      let S := (Finset.range N).image a
      refine ⟨max R_a (if hne : S.Nonempty then S.max' hne else R_a), fun n ↦ ?_⟩
      by_cases hn : N ≤ n
      · exact (hN n hn).trans (le_max_left _ _)
      · have hmem : a n ∈ S := Finset.mem_image_of_mem a (Finset.mem_range.2 (not_le.1 hn))
        have hne : S.Nonempty := ⟨a n, hmem⟩
        refine (Finset.le_max' S (a n) hmem).trans ?_
        rw [dite_eq_left hne]
        exact le_max_right _ _
    obtain ⟨C, hC⟩ := hbdd_a
    refine ⟨√((d : ℝ) * max C 0), fun n ↦ ?_⟩
    have hle : ‖Hseq n‖ ^ 2 ≤ (d : ℝ) * max C 0 :=
      (hH_sq_le n).trans (mul_le_mul_of_nonneg_left ((hC n).trans (le_max_left _ _))
        (Nat.cast_nonneg _))
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hle
  obtain ⟨R, hR⟩ := hbdd
  obtain ⟨H₀, φ, hφ, hweak⟩ := exists_subseq_weak_tendsto_hilbert hR
  have hH₀_sq : ‖H₀‖ ^ 2 ≤ (d : ℝ) * A :=
    norm_sq_le_of_weak_tendsto_hilbert (hweak H₀) (fun n ↦ hH_sq_le (φ n))
      ((ha_lim.comp hφ.tendsto_atTop).const_mul (d : ℝ))
  -- Identify the componentwise weak derivatives of `∇ u₀` with the entries of `H₀`.
  have hcomp_deriv : ∀ i j : ι,
      HasWeakLineDerivOn volume Ω (fun x ↦ ⟪W1p.gradient u₀ x, b j⟫_ℝ)
        ((EuclideanSpace.proj (i, j) : StrongDual ℝ (EuclideanSpace ℝ (ι × ι))).compLp H₀)
        (b i) := fun i j ↦ by
    let g_ij : Lp ℝ 2 (volume.restrict (Ω : Set X)) :=
      (EuclideanSpace.proj (i, j) : StrongDual ℝ (EuclideanSpace ℝ (ι × ι))).compLp H₀
    rw [hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, ?_, Lp.locallyIntegrableOn g_ij (by norm_num), fun ψ ↦ ?_⟩
    · refine (Lp.locallyIntegrableOn ((innerSL ℝ (b j)).compLp (W1p.gradient u₀))
        (by norm_num)).congr ?_
      filter_upwards [(innerSL ℝ (b j)).coeFn_compLp (W1p.gradient u₀)] with x hx
      rw [hx, innerSL_apply_apply, real_inner_comm]
    · -- LHS limit from strong convergence `∇ (w (φ n)) → ∇ u₀` in `L²(Ω)`.
      have hld_cont : Continuous (fun x : X ↦ lineDeriv ℝ (ψ : X → ℝ) x (b i)) := by
        have h1 : (fun x : X ↦ lineDeriv ℝ (ψ : X → ℝ) x (b i)) =
            fun x ↦ fderiv ℝ (ψ : X → ℝ) x (b i) :=
          funext fun x ↦ (ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
        rw [h1]
        exact ((ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
      have hld_cpt : HasCompactSupport (fun x : X ↦ lineDeriv ℝ (ψ : X → ℝ) x (b i)) :=
        HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport.isCompact fun x hx ↦ by
          by_contra hnot
          exact hx (lineDeriv_of_notMem_tsupport hnot (b i))
      have hld_mem : MemLp (fun x : X ↦ lineDeriv ℝ (ψ : X → ℝ) x (b i)) 2
          (volume.restrict (Ω : Set X)) :=
        (hld_cont.memLp_of_hasCompactSupport hld_cpt).mono_measure Measure.restrict_le_self
      let ξ : Lp ℝ 2 (volume.restrict (Ω : Set X)) := hld_mem.toLp _
      have hLHS_eq : ∀ u : W1p volume Ω 2,
          ∫ x, lineDeriv ℝ (ψ : X → ℝ) x (b i) • ⟪W1p.gradient u x, b j⟫_ℝ =
            ⟪ξ, (innerSL ℝ (b j)).compLp (W1p.gradient u)⟫_ℝ := fun u ↦ by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set X)) (fun x hx ↦ by
          rw [lineDeriv_of_notMem_tsupport (fun hm ↦ hx (ψ.tsupport_subset hm)) (b i),
            zero_smul])]
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hld_mem.coeFn_toLp,
          (innerSL ℝ (b j)).coeFn_compLp (W1p.gradient u)] with x h1 h2
        rw [h1, h2, innerSL_apply_apply, real_inner_comm (b j), RCLike.inner_apply, conj_trivial,
          smul_eq_mul, mul_comm]
      have hLHS_lim : Tendsto (fun n ↦
          ∫ x, lineDeriv ℝ (ψ : X → ℝ) x (b i) •
            ⟪W1p.gradient (Wkp.lowerOrder 1 (w (φ n))) x, b j⟫_ℝ) atTop
          (𝓝 (∫ x, lineDeriv ℝ (ψ : X → ℝ) x (b i) • ⟪W1p.gradient u₀ x, b j⟫_ℝ)) := by
        have hfun : (fun n ↦ ∫ x, lineDeriv ℝ (ψ : X → ℝ) x (b i) •
            ⟪W1p.gradient (Wkp.lowerOrder 1 (w (φ n))) x, b j⟫_ℝ) =
            fun n ↦ ⟪ξ, (innerSL ℝ (b j)).compLp (W1p.gradient (Wkp.lowerOrder 1 (w (φ n))))⟫_ℝ :=
          funext fun n ↦ hLHS_eq (Wkp.lowerOrder 1 (w (φ n)))
        rw [hfun, hLHS_eq u₀]
        have hgrad_lim : Tendsto (fun n ↦ W1p.gradient (Wkp.lowerOrder 1 (w (φ n)))) atTop
            (𝓝 (W1p.gradient u₀)) := by
          have h1 := ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).continuous.tendsto
            u₀).comp (hw_lim.comp hφ.tendsto_atTop)
          rw [W1p.gradientL_apply] at h1
          exact h1.congr fun n ↦ W1p.gradientL_apply (Wkp.lowerOrder 1 (w (φ n)))
        let Pj : Lp X 2 (volume.restrict (Ω : Set X)) →L[ℝ]
            Lp ℝ 2 (volume.restrict (Ω : Set X)) :=
          (innerSL ℝ (b j)).compLpL 2 (volume.restrict (Ω : Set X))
        have hPj_eq : ∀ g : Lp X 2 (volume.restrict (Ω : Set X)),
            Pj g = (innerSL ℝ (b j)).compLp g := fun g ↦
          Lp.ext (((innerSL ℝ (b j)).coeFn_compLpL g).trans
            (EventuallyEq.symm ((innerSL ℝ (b j)).coeFn_compLp g)))
        have h2 := ((innerSL ℝ ξ).continuous.tendsto (Pj (W1p.gradient u₀))).comp
          ((Pj.continuous.tendsto (W1p.gradient u₀)).comp hgrad_lim)
        have hfn2 : ((innerSL ℝ ξ) ∘ (Pj ∘ fun n ↦ W1p.gradient (Wkp.lowerOrder 1 (w (φ n))))) =
            fun n ↦ ⟪ξ, (innerSL ℝ (b j)).compLp (W1p.gradient (Wkp.lowerOrder 1 (w (φ n))))⟫_ℝ :=
          funext fun n ↦ by
            simp only [Function.comp_apply, innerSL_apply_apply, hPj_eq]
        rwa [hfn2, innerSL_apply_apply, hPj_eq] at h2
      -- RHS limit from weak convergence `Hseq (φ n) ⇀ H₀` in `L²(Ω, EuclideanSpace)`.
      let Ψfun : X → EuclideanSpace ℝ (ι × ι) :=
        fun x ↦ (ψ : X → ℝ) x • EuclideanSpace.single (i, j) (1 : ℝ)
      have hΨ_cont : Continuous Ψfun :=
        ψ.continuous.smul continuous_const
      have hΨ_cpt : HasCompactSupport Ψfun := ψ.hasCompactSupport.smul_right
      have hΨ_mem : MemLp Ψfun 2 (volume.restrict (Ω : Set X)) :=
        (hΨ_cont.memLp_of_hasCompactSupport hΨ_cpt).mono_measure Measure.restrict_le_self
      let Ψ : Lp (EuclideanSpace ℝ (ι × ι)) 2 (volume.restrict (Ω : Set X)) := hΨ_mem.toLp Ψfun
      have hRHS_n : ∀ n, -∫ x, (ψ : X → ℝ) x •
          ⟪Wkp.iteratedGradient 1 (w (φ n)) x (b i), b j⟫_ℝ = -⟪Hseq (φ n), Ψ⟫_ℝ := fun n ↦ by
        congr 1
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set X)) (fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (ψ.tsupport_subset hm)), zero_smul])]
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [M.coeFn_compLp (Wkp.iteratedGradient 1 (w (φ n))), hΨ_mem.coeFn_toLp]
          with x h1 h2
        rw [h1, h2]
        change (ψ : X → ℝ) x * ⟪Wkp.iteratedGradient 1 (w (φ n)) x (b i), b j⟫_ℝ =
          ⟪M (Wkp.iteratedGradient 1 (w (φ n)) x),
            (ψ : X → ℝ) x • EuclideanSpace.single (i, j) (1 : ℝ)⟫_ℝ
        rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
        simp [M, opToEuclideanL_apply]
      have hRHS_0 : -∫ x, (ψ : X → ℝ) x • g_ij x = -⟪H₀, Ψ⟫_ℝ := by
        congr 1
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set X)) (fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (ψ.tsupport_subset hm)), zero_smul])]
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(EuclideanSpace.proj (i, j) :
            StrongDual ℝ (EuclideanSpace ℝ (ι × ι))).coeFn_compLp H₀,
          hΨ_mem.coeFn_toLp] with x h1 h2
        rw [h1, h2]
        change (ψ : X → ℝ) x * H₀ x (i, j) =
          ⟪H₀ x, (ψ : X → ℝ) x • EuclideanSpace.single (i, j) (1 : ℝ)⟫_ℝ
        rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
        simp
      have hIBP : ∀ n,
          ∫ x, lineDeriv ℝ (ψ : X → ℝ) x (b i) •
            ⟪W1p.gradient (Wkp.lowerOrder 1 (w (φ n))) x, b j⟫_ℝ =
          -∫ x, (ψ : X → ℝ) x • ⟪Wkp.iteratedGradient 1 (w (φ n)) x (b i), b j⟫_ℝ := fun n ↦ by
        have hderiv : HasWeakLineDerivOn volume Ω
            (fun x ↦ ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (w (φ n))) x, b j⟫_ℝ)
            (fun x ↦ ⟪Wkp.iteratedGradient 1 (w (φ n)) x (b i), b j⟫_ℝ) (b i) := by
          simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
            real_inner_comm (b j)] using
            ((Wkp.hasWeakFDerivOn_iteratedGradient 0 (w (φ n))).clm_comp
              (innerSL ℝ (b j))).hasWeakLineDerivOn (b i)
        rw [Wkp.iteratedGradient_zero] at hderiv
        exact hderiv.integral_lineDeriv_smul_eq_neg_integral_smul ψ
      have hRHS_lim : Tendsto (fun n ↦
          ∫ x, lineDeriv ℝ (ψ : X → ℝ) x (b i) •
            ⟪W1p.gradient (Wkp.lowerOrder 1 (w (φ n))) x, b j⟫_ℝ) atTop
          (𝓝 (-∫ x, (ψ : X → ℝ) x • g_ij x)) := by
        rw [hRHS_0]
        simpa only [hIBP, hRHS_n] using (hweak Ψ).neg
      exact tendsto_nhds_unique hLHS_lim hRHS_lim
  obtain ⟨W, hW⟩ := W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn u₀ b fun i j ↦
    ⟨(EuclideanSpace.proj (i, j) : StrongDual ℝ (EuclideanSpace ℝ (ι × ι))).compLp H₀,
      hcomp_deriv i j⟩
  refine ⟨W, hW, ?_⟩
  -- Identify `M (D² W x) = H₀ x` a.e. on `Ω` via uniqueness of weak directional derivatives.
  have hM_ae : ∀ᵐ x ∂volume.restrict (Ω : Set X),
      M (Wkp.iteratedGradient 1 W x) = H₀ x := by
    have hentry : ∀ i j : ι, ∀ᵐ x ∂volume.restrict (Ω : Set X),
        ⟪Wkp.iteratedGradient 1 W x (b i), b j⟫_ℝ = H₀ x (i, j) := fun i j ↦ by
      have h1 : HasWeakLineDerivOn volume Ω (fun x ↦ ⟪W1p.gradient u₀ x, b j⟫_ℝ)
          (fun x ↦ ⟪Wkp.iteratedGradient 1 W x (b i), b j⟫_ℝ) (b i) := by
        have hraw := ((Wkp.hasWeakFDerivOn_iteratedGradient 0 W).clm_comp
          (innerSL ℝ (b j))).hasWeakLineDerivOn (b i)
        rw [Wkp.iteratedGradient_zero, hW] at hraw
        simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
          real_inner_comm (b j)] using hraw
      filter_upwards [h1.ae_eq (hcomp_deriv i j),
        (EuclideanSpace.proj (i, j) :
          StrongDual ℝ (EuclideanSpace ℝ (ι × ι))).coeFn_compLp H₀] with x hx1 hx2
      exact hx1.trans hx2
    filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hentry i j] with x hx
    ext p
    exact hx p.1 p.2
  -- Integrate `‖D² W x‖² ≤ ‖M (D² W x)‖² = ‖H₀ x‖²`.
  have hnorm_le : ‖Wkp.iteratedGradient 1 W‖ ^ 2 ≤ ‖H₀‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    have hintW : Integrable (fun x ↦ ‖Wkp.iteratedGradient 1 W x‖ ^ 2)
        (volume.restrict (Ω : Set X)) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (Lp.memLp (Wkp.iteratedGradient 1 W)).integrable_norm_rpow (by norm_num) (by norm_num)
    have hintH : Integrable (fun x ↦ ‖H₀ x‖ ^ 2) (volume.restrict (Ω : Set X)) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (Lp.memLp H₀).integrable_norm_rpow (by norm_num) (by norm_num)
    refine integral_mono_ae hintW hintH ?_
    filter_upwards [hM_ae] with x hx
    rw [← hx]
    exact norm_sq_le_norm_sq_opToEuclideanL b (Wkp.iteratedGradient 1 W x)
  exact hnorm_le.trans hH₀_sq

end WeakW22Limit

/-! ### Section 3: Rigid-motion invariance of `IsSteklovEigenfunction` -/

section RigidSteklov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Precomposition with an affine isometry preserves the boundary trace `L²` inner product
on bounded Lipschitz domains. -/
theorem inner_frontierTrace_compAffineIsometryEquivL
    {Ω U : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (τ : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hUΩ : (U : Set (WithLp 2 (ℝ × E))) = τ ⁻¹' (Ω : Set (WithLp 2 (ℝ × E))))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hU : (U : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hbU : Bornology.IsBounded (U : Set (WithLp 2 (ℝ × E))))
    (u v : W1p volume Ω 2) :
    ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hU hbU
        (W1p.compAffineIsometryEquivL τ hUΩ u),
      W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hU hbU
        (W1p.compAffineIsometryEquivL τ hUΩ v)⟫_ℝ =
    ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u,
      W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ := by
  let X := WithLp 2 (ℝ × E)
  let T : W1p volume Ω 2 →L[ℝ] W1p volume U 2 := W1p.compAffineIsometryEquivL τ hUΩ
  let TrΩ := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
  let TrU := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hU hbU
  have hdense := W1p.denseRange_restrictL_ofTestFunctionₗ_top (p := 2)
    ENNReal.ofNat_ne_top hΩ hb
  -- First prove the identity for restrictions of global test functions `φ, ψ`.
  have htest : ∀ φ ψ : 𝓓((⊤ : Opens X), ℝ),
      ⟪TrU (T (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ))),
        TrU (T (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)))⟫_ℝ =
      ⟪TrΩ (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)),
        TrΩ (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ))⟫_ℝ := by
    intro φ ψ
    let wφ := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    let wψ := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
    have hvalφ : W1p.value wφ =ᵐ[volume.restrict (Ω : Set X)] (φ : X → ℝ) :=
      W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ
    have hvalψ : W1p.value wψ =ᵐ[volume.restrict (Ω : Set X)] (ψ : X → ℝ) :=
      W1p.value_restrictL_ofTestFunctionₗ_ae le_top ψ
    have hmp_U : MeasurePreserving τ (volume.restrict (U : Set X))
        (volume.restrict (Ω : Set X)) := by
      rw [hUΩ]
      exact τ.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
    have hTvalφ : W1p.value (T wφ) =ᵐ[volume.restrict (U : Set X)] fun x ↦ (φ : X → ℝ) (τ x) :=
      (W1p.value_compAffineIsometryEquivL_ae τ hUΩ wφ).trans
        (hmp_U.quasiMeasurePreserving.ae hvalφ)
    have hTvalψ : W1p.value (T wψ) =ᵐ[volume.restrict (U : Set X)] fun x ↦ (ψ : X → ℝ) (τ x) :=
      (W1p.value_compAffineIsometryEquivL_ae τ hUΩ wψ).trans
        (hmp_U.quasiMeasurePreserving.ae hvalψ)
    have hTrΩφ := W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ hb
      φ.continuous.continuousOn hvalφ
    have hTrΩψ := W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ hb
      ψ.continuous.continuousOn hvalψ
    have hTrUφ := W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hU hbU
      (φ.continuous.comp τ.continuous).continuousOn hTvalφ
    have hTrUψ := W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hU hbU
      (ψ.continuous.comp τ.continuous).continuousOn hTvalψ
    have hfr : frontier (U : Set X) = τ ⁻¹' frontier (Ω : Set X) := by
      rw [hUΩ]
      exact (τ.toHomeomorph.preimage_frontier (Ω : Set X)).symm
    have hμ_mp : MeasurePreserving τ (μHE[Module.finrank ℝ E] : Measure X)
        (μHE[Module.finrank ℝ E] : Measure X) :=
      ⟨τ.continuous.measurable, by
        rw [τ.isometry.map_euclideanHausdorffMeasure, τ.surjective.range_eq,
          Measure.restrict_univ]⟩
    have hL : ⟪TrU (T wφ), TrU (T wψ)⟫_ℝ =
        ∫ x in frontier (U : Set X), (φ : X → ℝ) (τ x) * (ψ : X → ℝ) (τ x)
          ∂μHE[Module.finrank ℝ E] := by
      rw [L2.inner_def (TrU (T wφ)) (TrU (T wψ))]
      refine integral_congr_ae ?_
      filter_upwards [hTrUφ, hTrUψ] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]; rfl
    have hR : ⟪TrΩ wφ, TrΩ wψ⟫_ℝ =
        ∫ x in frontier (Ω : Set X), (φ : X → ℝ) x * (ψ : X → ℝ) x
          ∂μHE[Module.finrank ℝ E] := by
      rw [L2.inner_def (TrΩ wφ) (TrΩ wψ)]
      refine integral_congr_ae ?_
      filter_upwards [hTrΩφ, hTrΩψ] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hL, hR, hfr]
    exact hμ_mp.setIntegral_preimage_emb τ.toHomeomorph.measurableEmbedding
      (fun y ↦ (φ : X → ℝ) y * (ψ : X → ℝ) y) (frontier (Ω : Set X))
  -- Extend first in `v`, then in `u` by density of global test functions in `W^{1,2}(Ω)`.
  have hv_all : ∀ φ : 𝓓((⊤ : Opens X), ℝ), ∀ v' : W1p volume Ω 2,
      ⟪TrU (T (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ))),
        TrU (T v')⟫_ℝ =
      ⟪TrΩ (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)),
        TrΩ v'⟫_ℝ := fun φ v' ↦ by
    refine hdense.induction_on v' (isClosed_eq ?_ ?_) fun ψ ↦ htest φ ψ
    · exact continuous_const.inner (TrU.continuous.comp T.continuous)
    · exact continuous_const.inner TrΩ.continuous
  refine hdense.induction_on u (isClosed_eq ?_ ?_) fun φ ↦ hv_all φ v
  · exact (TrU.continuous.comp T.continuous).inner continuous_const
  · exact TrΩ.continuous.inner continuous_const

/-- **Rigid-motion invariance of Steklov eigenfunctions**: precomposing a Steklov eigenfunction
on `Ω` with an affine isometry `τ` yields a Steklov eigenfunction with the same eigenvalue `σ`
on `U = τ ⁻¹' Ω`. -/
theorem isSteklovEigenfunction_compAffineIsometryEquivL
    {Ω U : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (τ : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hUΩ : (U : Set (WithLp 2 (ℝ × E))) = τ ⁻¹' (Ω : Set (WithLp 2 (ℝ × E))))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hU : (U : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hbU : Bornology.IsBounded (U : Set (WithLp 2 (ℝ × E))))
    {σ : ℝ} {u : W1p volume Ω 2}
    (hu : IsSteklovEigenfunction hΩ hb σ u) :
    IsSteklovEigenfunction hU hbU σ (W1p.compAffineIsometryEquivL τ hUΩ u) := by
  let X := WithLp 2 (ℝ × E)
  let T : W1p volume Ω 2 →L[ℝ] W1p volume U 2 := W1p.compAffineIsometryEquivL τ hUΩ
  have hΩU : (Ω : Set X) = τ.symm ⁻¹' (U : Set X) := by
    rw [hUΩ]; ext x; simp
  let Tinv : W1p volume U 2 →L[ℝ] W1p volume Ω 2 := W1p.compAffineIsometryEquivL τ.symm hΩU
  rw [isSteklovEigenfunction_iff] at hu ⊢
  refine ⟨fun h0 ↦ hu.1 ?_, fun v ↦ ?_⟩
  · have := congrArg Tinv h0
    simpa only [Tinv, T, map_zero,
      W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL] using this
  · let w : W1p volume Ω 2 := Tinv v
    have hv_eq : T w = v :=
      W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL τ.symm hΩU hUΩ v
    rw [← hv_eq]
    have hgrad_eq : ⟪W1p.gradient (T u), W1p.gradient (T w)⟫_ℝ =
        ⟪W1p.gradient u, W1p.gradient w⟫_ℝ := by
      rw [L2.inner_def (W1p.gradient (T u)) (W1p.gradient (T w)),
        L2.inner_def (W1p.gradient u) (W1p.gradient w)]
      have h1 : ∫ x in (U : Set X), ⟪W1p.gradient (T u) x, W1p.gradient (T w) x⟫_ℝ =
          ∫ x in (U : Set X), ⟪W1p.gradient u (τ x), W1p.gradient w (τ x)⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae τ hUΩ u,
          W1p.gradient_compAffineIsometryEquivL_ae τ hUΩ w] with x h1' h2'
        rw [h1', h2', LinearIsometryEquiv.inner_map_map]
      rw [h1, hUΩ]
      exact τ.measurePreserving.setIntegral_preimage_emb τ.toHomeomorph.measurableEmbedding
        (fun y ↦ ⟪W1p.gradient u y, W1p.gradient w y⟫_ℝ) (Ω : Set X)
    rw [hgrad_eq, inner_frontierTrace_compAffineIsometryEquivL τ hUΩ hΩ hb hU hbU u w]
    exact hu.2 w

end RigidSteklov

end TauCeti
