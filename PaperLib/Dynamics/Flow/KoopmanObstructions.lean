/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Flow.KoopmanLinearization
public import TauCeti.Analysis.ODE.Linear
public import TauCeti.Dynamics.Flow.Stable

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Dynamical Obstructions to Global Koopman Linearization

Connecting-orbit and multi-attractor obstructions to the existence of global Koopman linearizing
embeddings of smooth dynamical systems into finite-dimensional linear ODE systems, together with
positive and sharpness examples on `ℝ`. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **No non-constant doubly convergent linear trajectories
   (`PaperLib.Dynamics.Flow.eq_of_tendsto_linearFlow`)**: any vector `v` in a finite-dimensional
   real normed space whose linear trajectory `t ↦ exp(t A) v` converges both as `t → +∞` and as
   `t → -∞` must satisfy `A v = 0` and `exp(t A) v = v`.
2. **Connecting-orbit obstruction
   (`PaperLib.Dynamics.Flow.not_isLinearizingEmbeddingIn_of_connectingOrbit`)**: a dynamical system
   on a smooth manifold admitting a non-constant homoclinic or heteroclinic orbit cannot admit a
   linearizing embedding.
3. **Basin clopenness and multi-attractor obstruction
   (`PaperLib.Dynamics.Flow.basin_eq_preimage_linearStableSubspace`,
   `PaperLib.Dynamics.Flow.isClopen_basin_of_isLinearizingEmbeddingIn`,
   `PaperLib.Dynamics.Flow.not_isLinearizingEmbeddingIn_of_two_locallyAttracting`)**: the basin of
   attraction of an equilibrium pulls back the linear stable subspace `A.stableSubspace`, is open
   and closed whenever the equilibrium is locally attracting, and therefore forbids two distinct
   locally attracting equilibria on a connected Hausdorff manifold.
4. **Positive and sharpness examples (`PaperLib.Dynamics.Flow.expOneFlow1D`,
   `PaperLib.Dynamics.Flow.isGlobalSuperLinearizingEmbedding_expOneFlow1D`,
   `PaperLib.Dynamics.Flow.isKoopmanEigenfunction_expOneFlow1D`,
   `PaperLib.Dynamics.Flow.exists_diffeomorph_not_superLinearizingForm`)**: the expanding linear
   flow `x' = x` on `ℝ` is globally super-linearizable and admits `x ↦ x` as a Koopman
   eigenfunction of eigenvalue `1`, whereas super-linearizing graph form is not preserved under
   conjugation by nonlinear diffeomorphisms.

## Main definitions

* `PaperLib.Dynamics.Flow.expOneFlow1D`: the one-dimensional expanding linear flow `Φ(t, x) = eᵗ x`
  on `Fin 1 → ℝ`.

## Main results

* `PaperLib.Dynamics.Flow.eq_of_tendsto_linearFlow`,
  `PaperLib.Dynamics.Flow.not_isLinearizingEmbeddingIn_of_connectingOrbit`: connecting-orbit
  obstruction to global Koopman linearizability.
* `PaperLib.Dynamics.Flow.basin_eq_preimage_linearStableSubspace`,
  `PaperLib.Dynamics.Flow.isClopen_basin_of_isLinearizingEmbeddingIn`,
  `PaperLib.Dynamics.Flow.not_isLinearizingEmbeddingIn_of_two_locallyAttracting`: pullback of the
  linear stable subspace, clopenness of locally attracting basins, and multi-attractor obstruction.
* `PaperLib.Dynamics.Flow.expOneFlow1D_apply`,
  `PaperLib.Dynamics.Flow.isGlobalSuperLinearizingEmbedding_expOneFlow1D`,
  `PaperLib.Dynamics.Flow.isKoopmanEigenfunction_expOneFlow1D`,
  `PaperLib.Dynamics.Flow.exists_diffeomorph_not_superLinearizingForm`: global super-linearization
  and Koopman eigenfunction on `expOneFlow1D`, and failure of graph form under nonlinear conjugacy.

## References

* J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Applied Mathematical Sciences **42**, Springer-Verlag, New York, 1983, Ch. 1
  & Ch. 4, ISBN 0-387-90819-6.
* J. H. Hubbard and B. H. West, *Differential Equations: A Dynamical Systems Approach*, Ordinary
  Differential Equations, Vol. **5**, Springer, New York, 1991, ISBN 978-1-4612-8693-6,
  doi:10.1007/978-1-4612-4192-8.

## Tags

koopman linearization, dynamical systems, linear flow, connecting orbit, stable subspace, basin of
attraction
-/

public section

open Filter Set Topology
open scoped Manifold ContDiff TensorProduct

namespace PaperLib.Dynamics.Flow

open _root_.Dynamics.Flow

/-! ### 1. Doubly convergent linear trajectories and connecting-orbit obstruction -/

private lemma isConst_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ x : ℝ, HasDerivAt f 0 x) (x y : ℝ) : f x = f y :=
  is_const_of_deriv_eq_zero (fun z ↦ (hf z).differentiableAt) (fun z ↦ (hf z).deriv) x y

private lemma complex_exp_eq_zero_of_ne_zero_of_tendsto {lam c L₁ L₂ : ℂ} (hlam : lam ≠ 0)
    (h_top : Tendsto (fun t : ℝ ↦ Complex.exp (lam * (t : ℂ)) * c) atTop (𝓝 L₁))
    (h_bot : Tendsto (fun t : ℝ ↦ Complex.exp (lam * (t : ℂ)) * c) atBot (𝓝 L₂)) :
    c = 0 := by
  by_contra hc
  have hnorm_eq : ∀ t : ℝ, ‖Complex.exp (lam * (t : ℂ)) * c‖ =
      Real.exp (lam.re * t) * ‖c‖ := fun t ↦ by
    rw [norm_mul, Complex.norm_exp]
    simp [Complex.mul_re]
  have hnorm_top : Tendsto (fun t : ℝ ↦ Real.exp (lam.re * t) * ‖c‖) atTop (𝓝 ‖L₁‖) := by
    simpa only [hnorm_eq] using h_top.norm
  have hnorm_bot : Tendsto (fun t : ℝ ↦ Real.exp (lam.re * t) * ‖c‖) atBot (𝓝 ‖L₂‖) := by
    simpa only [hnorm_eq] using h_bot.norm
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rcases lt_trichotomy lam.re 0 with hneg | hzero | hpos
  · have hlim : Tendsto (fun t : ℝ ↦ Real.exp (lam.re * t) * ‖c‖) atBot atTop :=
      (Real.tendsto_exp_atTop.comp
        (Filter.Tendsto.const_mul_atBot_of_neg hneg tendsto_id)).atTop_mul_const hcpos
    exact not_tendsto_atTop_of_tendsto_nhds hnorm_bot hlim
  · have him : lam.im ≠ 0 := fun him0 ↦ hlam (Complex.ext hzero him0)
    let u : ℝ := 2 * Real.pi / |lam.im|
    have hu : 0 < u := by positivity
    let sgn : ℤ := if 0 < lam.im then 1 else -1
    have hlam_eq : lam = (lam.im : ℂ) * Complex.I :=
      Complex.ext (by simp [hzero]) (by simp)
    have hlam_u : lam.im * u = (sgn : ℝ) * (2 * Real.pi) := by
      rcases lt_or_gt_of_ne him with him_neg | him_pos
      · simp [u, sgn, him_neg.not_gt, abs_of_neg him_neg]
        field_simp [him]
      · simp [u, sgn, him_pos, abs_of_pos him_pos]
        field_simp [him]
    have harg_scale : ∀ r : ℝ, lam * ((u * r : ℝ) : ℂ) =
        (((sgn : ℝ) * (2 * Real.pi) * r : ℝ) : ℂ) * Complex.I := fun r ↦ by
      calc lam * ((u * r : ℝ) : ℂ)
          = (lam.im : ℂ) * Complex.I * ((u : ℂ) * (r : ℂ)) := by
            conv_lhs => rw [hlam_eq]
            push_cast; rfl
        _ = ((lam.im * u * r : ℝ) : ℂ) * Complex.I := by push_cast; ring
        _ = (((sgn : ℝ) * (2 * Real.pi) * r : ℝ) : ℂ) * Complex.I := by rw [hlam_u]
    have ht_eq : ∀ n : ℕ, Complex.exp (lam * ((u * (n : ℝ) : ℝ) : ℂ)) * c = c := fun n ↦ by
      rw [harg_scale]
      have harg : (((sgn : ℝ) * (2 * Real.pi) * (n : ℝ) : ℝ) : ℂ) * Complex.I =
          ((sgn * (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    have hexp_sgn_pi : Complex.exp ((sgn : ℂ) * (Real.pi * Complex.I)) = -1 := by
      rcases lt_or_gt_of_ne him with him_neg | him_pos
      · simp [sgn, him_neg.not_gt, Complex.exp_neg, Complex.exp_pi_mul_I]
      · simp [sgn, him_pos, Complex.exp_pi_mul_I]
    have hs_eq : ∀ n : ℕ,
        Complex.exp (lam * ((u * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)) * c = -c := fun n ↦ by
      rw [harg_scale]
      have harg : (((sgn : ℝ) * (2 * Real.pi) * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I =
          ((sgn * (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
            (sgn : ℂ) * (Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, hexp_sgn_pi]
      ring
    have ht_tendsto : Tendsto (fun n : ℕ ↦ u * (n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hu tendsto_natCast_atTop_atTop
    have hs_tendsto : Tendsto (fun n : ℕ ↦ u * ((n : ℝ) + 1 / 2)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hu
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hc1 : c = L₁ := tendsto_nhds_unique
      (tendsto_const_nhds.congr fun n ↦ (ht_eq n).symm) (h_top.comp ht_tendsto)
    have hc2 : -c = L₁ := tendsto_nhds_unique
      (tendsto_const_nhds.congr fun n ↦ (hs_eq n).symm) (h_top.comp hs_tendsto)
    exact hc (add_self_eq_zero.mp (calc c + c = c + -c := congr_arg (c + ·) (hc1.trans hc2.symm)
      _ = 0 := add_neg_cancel c))
  · have hlim : Tendsto (fun t : ℝ ↦ Real.exp (lam.re * t) * ‖c‖) atTop atTop :=
      (Real.tendsto_exp_atTop.comp
        (Filter.Tendsto.const_mul_atTop hpos tendsto_id)).atTop_mul_const hcpos
    exact not_tendsto_atTop_of_tendsto_nhds hnorm_top hlim

private noncomputable def cyclicPostSpan {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : W →L[ℝ] W) (v : W) : Submodule ℝ W :=
  Submodule.span ℝ (Set.range fun k : ℕ ↦ (A ^ (k + 1)) v)

private lemma apply_mem_cyclicPostSpan {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : W →L[ℝ] W) (v : W) {y : W} (hy : y ∈ cyclicPostSpan A v) :
    A y ∈ cyclicPostSpan A v := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k, rfl⟩ := hz
    have hpow : A ((A ^ (k + 1)) v) = (A ^ (k + 2)) v := by rw [pow_succ' A (k + 1)]; rfl
    rw [hpow]
    exact Submodule.subset_span ⟨k + 1, rfl⟩
  | zero => simp
  | add z₁ z₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c z _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

private lemma apply_linearFlow_mem_cyclicPostSpan {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] (A : W →L[ℝ] W) (v : W) (t : ℝ) :
    A (linearFlow A t v) ∈ cyclicPostSpan A v := by
  rw [linearFlow_comm_generator, linearFlow_apply]
  have hclosed : IsClosed (cyclicPostSpan A v : Set W) :=
    Submodule.isClosed_of_finiteDimensional (cyclicPostSpan A v)
  have hseries : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      ((t ^ k / (Nat.factorial k : ℝ)) • (A ^ k) (A v))) atTop
      (𝓝 (NormedSpace.exp (t • A) (A v))) := by
    have hexp_t := congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := W →L[ℝ] W)) (t • A)
    have htsum := (NormedSpace.expSeries_summable (𝕂 := ℝ) (t • A)).hasSum.tendsto_sum_nat
    simp only [NormedSpace.expSeries_apply_eq] at htsum
    rw [← hexp_t] at htsum
    refine ((ContinuousLinearMap.apply ℝ W (A v)).continuous.tendsto _ |>.comp htsum).congr
      fun N ↦ ?_
    simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_pow, smul_apply, smul_smul, inv_mul_eq_div]
  refine hclosed.mem_of_tendsto hseries (Eventually.of_forall fun N ↦ ?_)
  refine Submodule.sum_mem (cyclicPostSpan A v) fun k _ ↦ Submodule.smul_mem _ _ ?_
  have hpow_eq : (A ^ k) (A v) = (A ^ (k + 1)) v := by rw [← mul_apply_eq_comp, ← pow_succ]
  rw [hpow_eq]
  exact Submodule.subset_span ⟨k, rfl⟩

private lemma exists_complexDualEigenvector_extension {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] (A : W →L[ℝ] W) (V₁ : Submodule ℝ W)
    (hV₁_nt : Nontrivial V₁) (hV₁_inv : ∀ y ∈ V₁, A y ∈ V₁) :
    ∃ (lam : ℂ) (ℓ : (ℂ ⊗[ℝ] V₁) →ₗ[ℂ] ℂ) (L : W →L[ℝ] ℂ),
      ℓ ≠ 0 ∧ (∀ y : V₁, L y.1 = ℓ (1 ⊗ₜ[ℝ] y)) ∧ (∀ y : V₁, L (A y.1) = lam * L y.1) := by
  let A₁ : V₁ →ₗ[ℝ] V₁ :=
    { toFun := fun y ↦ ⟨A y.1, hV₁_inv y.1 y.2⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (map_add A y₁.1 y₂.1)
      map_smul' := fun c y ↦ Subtype.ext (map_smul A c y.1) }
  let Eℂ := ℂ ⊗[ℝ] V₁
  have hEℂ_nt : Nontrivial Eℂ := by
    have hpos : 0 < Module.finrank ℝ V₁ := Module.finrank_pos
    have hfin : Module.finrank ℂ Eℂ = Module.finrank ℝ V₁ := Module.finrank_baseChange
    exact Module.finrank_pos_iff.mp (hfin ▸ hpos)
  let Aℂ : Eℂ →ₗ[ℂ] Eℂ := LinearMap.baseChange ℂ A₁
  obtain ⟨lam, hlam_eig⟩ := Module.End.exists_eigenvalue (LinearMap.dualMap Aℂ)
  obtain ⟨ℓ, hℓ_eq, hℓ_ne⟩ := hlam_eig.exists_hasEigenvector
  have hℓ_app : ∀ y : Eℂ, ℓ (Aℂ y) = lam * ℓ y := fun y ↦ by
    rw [Module.End.mem_genEigenspace_one] at hℓ_eq
    simpa [LinearMap.dualMap_apply, mul_comm] using LinearMap.congr_fun hℓ_eq y
  have htmul_smul : ∀ (c : ℝ) (y : V₁),
      (1 : ℂ) ⊗ₜ[ℝ] (c • y) = (c : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] y) := fun c y ↦ by
    have h1 : (1 : ℂ) ⊗ₜ[ℝ] (c • y) = (c • (1 : ℂ)) ⊗ₜ[ℝ] y :=
      (TensorProduct.smul_tmul c (1 : ℂ) y).symm
    have h2 : c • (1 : ℂ) = (c : ℂ) := by rw [Algebra.smul_def, mul_one]; rfl
    rw [h1, h2, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  let ℓℝ : V₁ →ₗ[ℝ] ℂ :=
    { toFun := fun y ↦ ℓ (1 ⊗ₜ[ℝ] y)
      map_add' := fun y₁ y₂ ↦ by simp [TensorProduct.tmul_add]
      map_smul' := fun c y ↦ by
        rw [htmul_smul, map_smul, smul_eq_mul]
        exact Complex.real_smul.symm }
  obtain ⟨Φre, hΦre⟩ := (Complex.reCLM.toLinearMap.comp ℓℝ).exists_extend
  obtain ⟨Φim, hΦim⟩ := (Complex.imCLM.toLinearMap.comp ℓℝ).exists_extend
  let L : W →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp Φre.toContinuousLinearMap +
      (Complex.I • Complex.ofRealCLM).comp Φim.toContinuousLinearMap
  have hL_on_V₁ : ∀ y : V₁, L y.1 = ℓ (1 ⊗ₜ[ℝ] y) := fun y ↦ by
    have hre : Φre y.1 = (ℓ (1 ⊗ₜ[ℝ] y)).re := LinearMap.congr_fun hΦre y
    have him : Φim y.1 = (ℓ (1 ⊗ₜ[ℝ] y)).im := LinearMap.congr_fun hΦim y
    exact Complex.ext (by simp [L, hre]) (by simp [L, him])
  refine ⟨lam, ℓ, L, hℓ_ne, hL_on_V₁, fun y ↦ ?_⟩
  have hAy : L (A y.1) = L (A₁ y).1 := rfl
  rw [hAy, hL_on_V₁ (A₁ y), hL_on_V₁ y, ← LinearMap.baseChange_tmul A₁ (1 : ℂ) y, hℓ_app]

private lemma linearFlow_apply_map_eq_zero_of_tendsto {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] (A : W →L[ℝ] W) {v p₁ p₂ : W}
    (h_top : Tendsto (fun t : ℝ ↦ linearFlow A t v) atTop (𝓝 p₁))
    (h_bot : Tendsto (fun t : ℝ ↦ linearFlow A t v) atBot (𝓝 p₂))
    (V₁ : Submodule ℝ W) (h_inv : ∀ t : ℝ, A (linearFlow A t v) ∈ V₁)
    (L : W →L[ℝ] ℂ) (lam : ℂ) (hL_A : ∀ y : V₁, L (A y.1) = lam * L y.1) :
    L (A v) = 0 := by
  by_cases hlam0 : lam = 0
  · have hder : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ L (linearFlow A s v)) (L (A v)) t := by
      intro t
      have hcomp := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_linearFlow A v t)
      have hL_t : L (A (linearFlow A t v)) = L (A v) := by
        have hder2 : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ L (A (linearFlow A u v))) 0 s := by
          intro s
          have hc := (L.comp A).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_linearFlow A v s)
          have hz : (L.comp A) (A (linearFlow A s v)) = 0 := by
            simpa [hlam0] using hL_A ⟨A (linearFlow A s v), h_inv s⟩
          simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, hz] using hc
        simpa using isConst_of_hasDerivAt_zero hder2 t 0
      simpa only [Function.comp_def, hL_t] using hcomp
    let g : ℝ → ℂ := fun t ↦ L (linearFlow A t v) - (t : ℂ) * L (A v)
    have hg_der : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
      have ht_der : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * L (A v)) ((1 : ℂ) * L (A v)) t :=
        Complex.ofRealCLM.hasDerivAt.mul_const (L (A v))
      convert (hder t).sub ht_der using 1
      simp
    have hg_const : ∀ t : ℝ, g t = g 0 := fun t ↦ isConst_of_hasDerivAt_zero hg_der t 0
    have hlin_lim : Tendsto (fun t : ℝ ↦ (t : ℂ) * L (A v)) atTop (𝓝 (L p₁ - L v)) := by
      have heq_fn : (fun t : ℝ ↦ (t : ℂ) * L (A v)) =
          fun t : ℝ ↦ L (linearFlow A t v) - L v := by
        ext t
        have ht := hg_const t
        simp only [g, Complex.ofReal_zero, zero_mul, sub_zero, linearFlow_apply, zero_smul,
          NormedSpace.exp_zero, one_apply_eq_self] at ht ⊢
        calc (t : ℂ) * L (A v)
            = L (NormedSpace.exp (t • A) v) -
                (L (NormedSpace.exp (t • A) v) - (t : ℂ) * L (A v)) := (sub_sub_self _ _).symm
          _ = L (NormedSpace.exp (t • A) v) - L v := by rw [ht]
      rw [heq_fn]
      exact ((L.continuous.tendsto p₁).comp h_top).sub tendsto_const_nhds
    by_contra hAv_nz
    have hnorm_blow : Tendsto (fun t : ℝ ↦ ‖(t : ℂ) * L (A v)‖) atTop atTop := by
      have hfn : (fun t : ℝ ↦ ‖(t : ℂ) * L (A v)‖) = fun t : ℝ ↦ |t| * ‖L (A v)‖ := by
        ext t; simp
      rw [hfn]
      exact Filter.Tendsto.atTop_mul_const (norm_pos_iff.mpr hAv_nz)
        (tendsto_abs_atTop_atTop.comp tendsto_id)
    exact not_tendsto_atTop_of_tendsto_nhds hlin_lim.norm hnorm_blow
  · let f : ℝ → ℂ := fun t ↦ L (A (linearFlow A t v))
    have hf_der : ∀ t : ℝ, HasDerivAt f (lam * f t) t := fun t ↦ by
      have hcomp := (L.comp A).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_linearFlow A v t)
      have heq_t : (L.comp A) (A (linearFlow A t v)) = lam * f t :=
        hL_A ⟨A (linearFlow A t v), h_inv t⟩
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, f, heq_t] using hcomp
    let γ : ℝ → ℂ := fun t ↦ Complex.exp (-lam * (t : ℂ)) * f t
    have hγ_der : ∀ t : ℝ, HasDerivAt γ 0 t := fun t ↦ by
      have hexp_der : HasDerivAt (fun s : ℝ ↦ Complex.exp (-lam * (s : ℂ)))
          (Complex.exp (-lam * (t : ℂ)) * (-lam * (1 : ℂ))) t :=
        (Complex.hasDerivAt_exp (-lam * (t : ℂ))).comp t
          (Complex.ofRealCLM.hasDerivAt.const_mul (-lam))
      convert hexp_der.mul (hf_der t) using 1
      ring
    have hf_eq : ∀ t : ℝ, f t = Complex.exp (lam * (t : ℂ)) * L (A v) := fun t ↦ by
      have h0 := isConst_of_hasDerivAt_zero hγ_der t 0
      simp only [γ, f, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
        linearFlow_apply, zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at h0
      dsimp [f]
      rw [linearFlow_apply]
      calc L (A (NormedSpace.exp (t • A) v))
          = Complex.exp (lam * (t : ℂ)) *
              (Complex.exp (-lam * (t : ℂ)) * L (A (NormedSpace.exp (t • A) v))) := by
            rw [← mul_assoc, ← Complex.exp_add]
            have hz : lam * (t : ℂ) + -lam * (t : ℂ) = 0 := by ring
            rw [hz, Complex.exp_zero, one_mul]
        _ = Complex.exp (lam * (t : ℂ)) * L (A v) := by rw [h0]
    have hf_top : Tendsto (fun t : ℝ ↦ Complex.exp (lam * (t : ℂ)) * L (A v)) atTop
        (𝓝 (L (A p₁))) := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ← hf_eq] using
        ((L.comp A).continuous.tendsto p₁).comp h_top
    have hf_bot : Tendsto (fun t : ℝ ↦ Complex.exp (lam * (t : ℂ)) * L (A v)) atBot
        (𝓝 (L (A p₂))) := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ← hf_eq] using
        ((L.comp A).continuous.tendsto p₂).comp h_bot
    exact complex_exp_eq_zero_of_ne_zero_of_tendsto hlam0 hf_top hf_bot

/-- **No non-constant doubly convergent linear trajectories**: if `exp(t A) v` converges as
`t → +∞` and as `t → -∞` in a finite-dimensional real normed space `W`, then `A v = 0` and
`exp(t A) v = v` for all `t : ℝ`. -/
theorem eq_of_tendsto_linearFlow {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (A : W →L[ℝ] W) {v p₁ p₂ : W}
    (h1 : Tendsto (fun t : ℝ ↦ linearFlow A t v) atTop (𝓝 p₁))
    (h2 : Tendsto (fun t : ℝ ↦ linearFlow A t v) atBot (𝓝 p₂)) :
    A v = 0 ∧ ∀ t : ℝ, linearFlow A t v = v := by
  -- Step 1: Assume `A v ≠ 0` and restrict `A` to the nontrivial cyclic span `V₁`.
  have hAv : A v = 0 := by
    by_contra hAv0
    let V₁ : Submodule ℝ W := cyclicPostSpan A v
    have hV₁_nt : Nontrivial V₁ :=
      ⟨⟨⟨A v, Submodule.subset_span ⟨0, by simp⟩⟩, 0, fun h ↦ hAv0 (congr_arg Subtype.val h)⟩⟩
    -- Step 2: Obtain a complex dual eigenvector `ℓ` on `ℂ ⊗[ℝ] V₁` and extend to `L : W →L[ℝ] ℂ`.
    obtain ⟨lam, ℓ, L, hℓ_ne, hL_on_V₁, hL_A⟩ :=
      exists_complexDualEigenvector_extension A V₁ hV₁_nt fun _ ↦ apply_mem_cyclicPostSpan A v
    have hL_pow : ∀ k : ℕ, L ((A ^ (k + 1)) v) = lam ^ k * L (A v) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hmem : (A ^ (k + 1)) v ∈ V₁ := Submodule.subset_span ⟨k, rfl⟩
        have hstep : (A ^ (k + 2)) v = A (⟨(A ^ (k + 1)) v, hmem⟩ : V₁).1 := by
          rw [pow_succ' A (k + 1)]; rfl
        rw [hstep, hL_A ⟨(A ^ (k + 1)) v, hmem⟩, ih]
        ring
    -- Step 3: Convergence as `t → ±∞` forces `L (A v) = 0`, contradicting `ℓ ≠ 0`.
    have hL_Av_zero : L (A v) = 0 :=
      linearFlow_apply_map_eq_zero_of_tendsto A h1 h2 V₁
        (apply_linearFlow_mem_cyclicPostSpan A v) L lam hL_A
    have hℓ_zero : ℓ = 0 := by
      refine LinearMap.ext fun z ↦ ?_
      induction z using TensorProduct.inductionOn with
      | tmul c y =>
        rw [show c ⊗ₜ[ℝ] y = c • ((1 : ℂ) ⊗ₜ[ℝ] y) by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
          map_smul, LinearMap.zero_apply, smul_eq_mul]
        suffices h1y : ℓ (1 ⊗ₜ[ℝ] y) = 0 by rw [h1y, mul_zero]
        rw [← hL_on_V₁ y]
        obtain ⟨_, hy⟩ := y
        induction hy using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨k, rfl⟩ := hw
          rw [hL_pow k, hL_Av_zero, mul_zero]
        | zero => simp
        | add w₁ w₂ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
        | smul r w _ ih => rw [map_smul, ih, smul_zero]
      | add z₁ z₂ ih₁ ih₂ => simp [ih₁, ih₂]
    exact hℓ_ne hℓ_zero
  -- Step 4: Since `A v = 0`, `exp(t A) v = v` for every `t : ℝ`.
  refine ⟨hAv, fun t ↦ ?_⟩
  rw [linearFlow_apply]
  exact ContinuousLinearMap.exp_apply_of_apply_eq_zero (by simp [hAv])

/-- **Connecting-orbit obstruction**: a dynamical system on a smooth manifold admitting a
non-constant orbit converging at both `t → -∞` and `t → +∞` cannot admit a linearizing
embedding. -/
theorem not_isLinearizingEmbeddingIn_of_connectingOrbit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {Φ : _root_.Flow ℝ M} {x q₁ q₂ : M}
    (h_bot : Tendsto (fun t : ℝ ↦ Φ t x) atBot (𝓝 q₁))
    (h_top : Tendsto (fun t : ℝ ↦ Φ t x) atTop (𝓝 q₂))
    (h_nonconst : ¬ ∀ t : ℝ, Φ t x = x)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {A : W →L[ℝ] W} {f : M → W} :
    ¬ IsLinearizingEmbeddingIn I Φ A f := by
  intro ⟨⟨_, _, hemb⟩, heq⟩
  have hf_top : Tendsto (fun t : ℝ ↦ linearFlow A t (f x)) atTop (𝓝 (f q₂)) :=
    ((hemb.continuous.tendsto q₂).comp h_top).congr fun t ↦ (heq t x).symm
  have hf_bot : Tendsto (fun t : ℝ ↦ linearFlow A t (f x)) atBot (𝓝 (f q₁)) :=
    ((hemb.continuous.tendsto q₁).comp h_bot).congr fun t ↦ (heq t x).symm
  obtain ⟨_, hconst⟩ := eq_of_tendsto_linearFlow A hf_top hf_bot
  exact h_nonconst fun t ↦ hemb.injective (by rw [← heq t x, hconst t])

/-! ### 2. Basin clopenness and multi-attractor obstruction -/

/-- Along a linearizing embedding `f : M → W`, the basin of attraction `_root_.Flow.stableSet Φ x₀`
of an equilibrium `x₀` equals the preimage `f ⁻¹' (f x₀ + A.stableSubspace)`. -/
theorem basin_eq_preimage_linearStableSubspace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {Φ : _root_.Flow ℝ M} {x₀ : M} (hx₀ : ∀ t : ℝ, Φ t x₀ = x₀)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {A : W →L[ℝ] W} {f : M → W} (hf : IsLinearizingEmbeddingIn I Φ A f) :
    _root_.Flow.stableSet Φ x₀ =
      f ⁻¹' ((fun w ↦ f x₀ + w) '' (A.stableSubspace : Set W)) := by
  obtain ⟨⟨_, _, hemb⟩, heq⟩ := hf
  have hf_x₀ : ∀ t : ℝ, linearFlow A t (f x₀) = f x₀ := heq.map_fixed hx₀
  ext x
  simp only [Set.mem_preimage, Set.mem_image, SetLike.mem_coe,
    ContinuousLinearMap.mem_stableSubspace]
  rw [← hemb.isInducing.map_mem_stableSet_iff (fun t y ↦ (heq t y).symm), _root_.Flow.mem_stableSet]
  constructor
  · intro hx
    refine ⟨f x - f x₀, ?_, add_sub_cancel (f x₀) (f x)⟩
    have hsub : Tendsto (fun t : ℝ ↦ linearFlow A t (f x) - f x₀) atTop (𝓝 (f x₀ - f x₀)) :=
      hx.sub tendsto_const_nhds
    rw [sub_self] at hsub
    refine hsub.congr fun t ↦ ?_
    rw [← linearFlow_apply, linearFlow_map_sub, hf_x₀ t]
  · rintro ⟨w, hw, hw_eq⟩
    have hdiff_eq : f x - f x₀ = w := sub_eq_iff_eq_add.mpr (hw_eq.symm.trans (add_comm _ _))
    have hadd := hw.add (tendsto_const_nhds (x := f x₀))
    rw [zero_add] at hadd
    refine hadd.congr fun t ↦ ?_
    rw [← hdiff_eq, ← linearFlow_apply, linearFlow_map_sub, hf_x₀ t, sub_add_cancel]

/-- **Basin clopenness**: if `(M, Φ)` admits a linearizing embedding and `x₀` is a locally
attracting equilibrium (its basin `_root_.Flow.stableSet Φ x₀` is a neighborhood of `x₀`), then
`_root_.Flow.stableSet Φ x₀` is both open and closed in `M`. -/
theorem isClopen_basin_of_isLinearizingEmbeddingIn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {Φ : _root_.Flow ℝ M} {x₀ : M} (hx₀ : ∀ t : ℝ, Φ t x₀ = x₀)
    (hattr : _root_.Flow.stableSet Φ x₀ ∈ 𝓝 x₀)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {A : W →L[ℝ] W} {f : M → W} (hf : IsLinearizingEmbeddingIn I Φ A f) :
    IsClopen (_root_.Flow.stableSet Φ x₀) := by
  refine ⟨?_, ?_⟩
  · rw [basin_eq_preimage_linearStableSubspace hx₀ hf]
    have hsub_closed : IsClosed (A.stableSubspace : Set W) :=
      Submodule.isClosed_of_finiteDimensional A.stableSubspace
    have himg : ((fun w ↦ f x₀ + w) '' (A.stableSubspace : Set W)) =
        (fun w ↦ w - f x₀) ⁻¹' (A.stableSubspace : Set W) := by
      ext w
      simp only [Set.mem_image, SetLike.mem_coe, Set.mem_preimage]
      exact ⟨fun ⟨u, hu, huw⟩ ↦ by
          rwa [show w - f x₀ = u from sub_eq_iff_eq_add.mpr (huw.symm.trans (add_comm _ _))],
        fun hw ↦ ⟨w - f x₀, hw, add_sub_cancel (f x₀) w⟩⟩
    rw [himg]
    exact (hsub_closed.preimage (continuous_id.sub continuous_const)).preimage hf.1.2.2.continuous
  · rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_nhds_iff.mp hattr
    obtain ⟨T, hT⟩ := ((_root_.Flow.mem_stableSet.mp hy).eventually (hVopen.mem_nhds hxV)).exists
    have hpre : (fun z : M ↦ Φ T z) ⁻¹' V ∈ 𝓝 y :=
      (Φ.continuous_toFun T).continuousAt.preimage_mem_nhds (hVopen.mem_nhds hT)
    exact Filter.mem_of_superset hpre fun z hz ↦
      (_root_.Flow.apply_mem_stableSet_iff Φ T).mp (hVsub hz)

/-- **Multi-attractor obstruction**: no connected Hausdorff dynamical system having two distinct
locally attracting equilibria admits a linearizing embedding. -/
theorem not_isLinearizingEmbeddingIn_of_two_locallyAttracting
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [ConnectedSpace M] [T2Space M]
    {Φ : _root_.Flow ℝ M} {x₁ x₂ : M} (hne : x₁ ≠ x₂)
    (hx₁ : ∀ t : ℝ, Φ t x₁ = x₁) (hx₂ : ∀ t : ℝ, Φ t x₂ = x₂)
    (hattr₁ : _root_.Flow.stableSet Φ x₁ ∈ 𝓝 x₁)
    (hattr₂ : _root_.Flow.stableSet Φ x₂ ∈ 𝓝 x₂)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {A : W →L[ℝ] W} {f : M → W} :
    ¬ IsLinearizingEmbeddingIn I Φ A f := by
  intro hf
  have hcl₁ := isClopen_basin_of_isLinearizingEmbeddingIn hx₁ hattr₁ hf
  have hcl₂ := isClopen_basin_of_isLinearizingEmbeddingIn hx₂ hattr₂ hf
  have huniv₁ : _root_.Flow.stableSet Φ x₁ = Set.univ := hcl₁.eq_univ ⟨x₁, mem_of_mem_nhds hattr₁⟩
  have huniv₂ : _root_.Flow.stableSet Φ x₂ = Set.univ := hcl₂.eq_univ ⟨x₂, mem_of_mem_nhds hattr₂⟩
  have h1 : x₁ ∈ _root_.Flow.stableSet Φ x₁ := huniv₁ ▸ Set.mem_univ x₁
  have h2 : x₁ ∈ _root_.Flow.stableSet Φ x₂ := huniv₂ ▸ Set.mem_univ x₁
  rw [_root_.Flow.mem_stableSet] at h1 h2
  exact hne (tendsto_nhds_unique h1 h2)

/-! ### 3. Positive and sharpness examples on `ℝ` -/

/-- The expanding one-dimensional linear flow `Φ(t, x) = exp(t) • x` on `Fin 1 → ℝ`, generated by
`ContinuousLinearMap.id ℝ (Fin 1 → ℝ)`. -/
noncomputable def expOneFlow1D : _root_.Flow ℝ (Fin 1 → ℝ) :=
  linearFlow (ContinuousLinearMap.id ℝ (Fin 1 → ℝ))

/-- Explicit evaluation of `PaperLib.Dynamics.Flow.expOneFlow1D` at `(t, x)`. -/
@[simp]
theorem expOneFlow1D_apply (t : ℝ) (x : Fin 1 → ℝ) :
    expOneFlow1D t x = Real.exp t • x := by
  rw [expOneFlow1D, linearFlow_apply]
  have h := ContinuousLinearMap.exp_apply_of_apply_eq_smul
    (t • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) (x := x) (μ := t) (by simp)
  simpa only [← Real.exp_eq_exp_ℝ] using h

/-- The expanding one-dimensional linear flow `expOneFlow1D` is globally super-linearizable
(with `m = 0` auxiliary coordinates). -/
theorem isGlobalSuperLinearizingEmbedding_expOneFlow1D :
    IsGlobalSuperLinearizingEmbedding expOneFlow1D
      (fun x : Fin 1 → ℝ ↦ Fin.append x (0 : Fin 0 → ℝ)) := by
  refine isGlobalSuperLinearizingEmbedding_of_equivariant
    (A := ContinuousLinearMap.id ℝ (Fin (1 + 0) → ℝ)) contDiff_const fun t x ↦ ?_
  have happ : ∀ y : Fin 1 → ℝ, Fin.append y (0 : Fin 0 → ℝ) = y := fun y ↦ by
    ext j; fin_cases j; rfl
  dsimp only
  rw [expOneFlow1D_apply, linearFlow_apply, happ x, happ (Real.exp t • x)]
  have h := ContinuousLinearMap.exp_apply_of_apply_eq_smul
    (t • ContinuousLinearMap.id ℝ (Fin (1 + 0) → ℝ)) (x := x) (μ := t) (by simp)
  simpa only [← Real.exp_eq_exp_ℝ] using h

/-- The coordinate observable `x ↦ x 0` is a smooth Koopman eigenfunction of `expOneFlow1D`
with eigenvalue `1`. -/
theorem isKoopmanEigenfunction_expOneFlow1D :
    IsKoopmanEigenfunction expOneFlow1D 1 (fun x : Fin 1 → ℝ ↦ x 0) := by
  intro t x
  rw [expOneFlow1D_apply]
  simp only [Pi.smul_apply, smul_eq_mul, one_mul]

private noncomputable def cubicShiftDiffeomorph : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ :=
  let hfun : ℝ → ℝ := fun x ↦ x + x ^ 3
  let hder : ℝ → ℝ := fun x ↦ 1 + 3 * x ^ 2
  have hdiff : ContDiff ℝ ∞ hfun := contDiff_id.add (contDiff_id.pow 3)
  have hhasDeriv : ∀ x : ℝ, HasDerivAt hfun (hder x) x := fun x ↦ by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
    exact (hasDerivAt_id x).add hpow
  have hder_pos : ∀ x : ℝ, 0 < hder x := fun x ↦ by dsimp [hder]; positivity
  have hmono : StrictMono hfun := strictMono_of_deriv_pos fun x ↦ by
    rw [(hhasDeriv x).deriv]; exact hder_pos x
  have hsurj : Function.Surjective hfun := fun y ↦ by
    let R : ℝ := |y| + 1
    have hR : 0 ≤ R := by positivity
    have hlo : hfun (-R) ≤ y := by
      have hR_cube : 0 ≤ R ^ 3 := by positivity
      have : -R ≤ y := by linarith [neg_abs_le y, show R = |y| + 1 from rfl]
      dsimp [hfun]; linarith [show (-R) ^ 3 = -(R ^ 3) by ring]
    have hhi : y ≤ hfun R := by
      have hR_cube : 0 ≤ R ^ 3 := by positivity
      have : y ≤ R := by linarith [le_abs_self y, show R = |y| + 1 from rfl]
      dsimp [hfun]; linarith
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -R ≤ R)
      hdiff.continuous.continuousOn ⟨hlo, hhi⟩
    exact ⟨x, hx⟩
  let hequiv : ℝ ≃ ℝ := Equiv.ofBijective hfun ⟨hmono.injective, hsurj⟩
  have hinv_diff : ContDiff ℝ ∞ hequiv.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let x := hequiv.symm y
    let f' : ℝ ≃L[ℝ] ℝ :=
      ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (hder x) (hder_pos x).ne')
    have hf' : HasFDerivAt hfun (f' : ℝ →L[ℝ] ℝ) x := by
      convert (hhasDeriv x).hasFDerivAt using 1
      ext
      simp [f', ContinuousLinearEquiv.unitsEquivAut_apply, smul_eq_mul]
    let φ := (hdiff.contDiffAt (x := x)).toOpenPartialHomeomorph hfun hf' (by simp)
    have hcd := (hdiff.contDiffAt (x := x)).to_localInverse hf' (by simp)
    have hxy : hfun x = y := hequiv.apply_symm_apply y
    rw [hxy] at hcd
    refine hcd.congr_of_eventuallyEq ?_
    have hnhds : φ.target ∈ 𝓝 y := by
      rw [← hxy]
      exact φ.open_target.mem_nhds
        ((hdiff.contDiffAt (x := x)).image_mem_toOpenPartialHomeomorph_target hf' (by simp))
    filter_upwards [hnhds] with z hz
    have hleft : hfun (φ.symm z) = z := by
      simpa only [φ, (hdiff.contDiffAt (x := x)).toOpenPartialHomeomorph_coe] using φ.right_inv hz
    exact hequiv.injective (by
      change hfun (hequiv.symm z) = hfun (φ.symm z)
      exact (hequiv.apply_symm_apply z).trans hleft.symm)
  { toEquiv := hequiv
    contMDiff_toFun := hdiff.contMDiff
    contMDiff_invFun := hinv_diff.contMDiff }

/-- **Sharpness of super-linearizing graph form**: composing the identity super-linearizing
embedding on `ℝ` with the nonlinear diffeomorphism `h(x) = x + x^3` produces a smooth conjugacy
whose composition is no longer in super-linearizing graph form `x ↦ (x, p(x))`. -/
theorem exists_diffeomorph_not_superLinearizingForm :
    ∃ (h : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞),
      ¬ ∃ (p : ℝ → (Fin 0 → ℝ)),
        ∀ x : ℝ, (fun y : ℝ ↦ Fin.append (fun _ : Fin 1 ↦ y) (0 : Fin 0 → ℝ)) (h x) =
          Fin.append (fun _ : Fin 1 ↦ x) (p x) := by
  refine ⟨cubicShiftDiffeomorph, ?_⟩
  rintro ⟨p, hp⟩
  have h1 := congr_fun (hp 1) (Fin.castAdd 0 (0 : Fin 1))
  simp only [Fin.append_left] at h1
  have hval : (cubicShiftDiffeomorph 1 : ℝ) = 2 := by
    change (1 : ℝ) + (1 : ℝ) ^ 3 = 2; norm_num
  rw [hval] at h1
  norm_num at h1

end PaperLib.Dynamics.Flow
