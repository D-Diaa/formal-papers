/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Viscosity.ParabolicSemijet
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.ParabolicViscosity.ParabolicSums
import PaperLib.Analysis.Viscosity.GeneralCrandallIshii
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Order

/-!
# Uniform Local Temporal Slope Bounds and `δ`-Step Parabolic Crandall–Ishii Estimate

Defines the uniform local temporal slope bounds (Condition (8.5)) on parabolic upper and lower
semijets, proves exact negation duality, and establishes the localized `δ`-step parabolic
Crandall–Ishii estimate on compact cylinders.

## Main declarations

* `TauCeti.PDE.ParabolicTimeUpperJetBound`, `TauCeti.PDE.ParabolicTimeLowerJetBound`:
  uniform local temporal slope bounds on `parabolicUpperSemijet` and `parabolicLowerSemijet`
  with `_def`, `@[simp, grind =]` `_iff`, and `parabolicTimeLowerJetBound_iff_upper_neg`.
* `TauCeti.PDE.parabolic_crandall_ishii_delta`: localized `δ`-step parabolic Crandall–Ishii
  theorem on compact local spatial balls.
-/

public section

noncomputable section

open Asymptotics Filter InnerProductSpace Matrix Metric Set Topology
open scoped Gradient MatrixOrder Matrix.Norms.L2Operator

namespace TauCeti.PDE

/-! ### Section 1: Uniform Local Temporal Slope Bounds (Condition (8.5)) -/

section TimeJetBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Uniform upper bound `a ≤ C` on the temporal slope `a` of parabolic upper semijet elements
`(a, p, X) ∈ parabolicUpperSemijet Ω I u x t` near `(x₀, t₀, u x₀ t₀, p₀)` with `‖X‖ ≤ R`. -/
def ParabolicTimeUpperJetBound (Ω : Set H) (I : Set ℝ) (u : H → ℝ → ℝ) (x₀ : H) (t₀ : ℝ)
    (p₀ : H) (r R C : ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I, ∀ (a : ℝ) (p : H) (X : H →L[ℝ] H),
    ‖x - x₀‖ < r → |t - t₀| < r → |u x t - u x₀ t₀| < r → ‖p - p₀‖ < r → ‖X‖ ≤ R →
      (a, p, X) ∈ parabolicUpperSemijet Ω I u x t → a ≤ C

/-- Definitional unfolding of `TauCeti.PDE.ParabolicTimeUpperJetBound`. -/
theorem parabolicTimeUpperJetBound_def (Ω : Set H) (I : Set ℝ) (u : H → ℝ → ℝ) (x₀ : H)
    (t₀ : ℝ) (p₀ : H) (r R C : ℝ) :
    ParabolicTimeUpperJetBound Ω I u x₀ t₀ p₀ r R C =
      (∀ x ∈ Ω, ∀ t ∈ I, ∀ (a : ℝ) (p : H) (X : H →L[ℝ] H),
        ‖x - x₀‖ < r → |t - t₀| < r → |u x t - u x₀ t₀| < r → ‖p - p₀‖ < r → ‖X‖ ≤ R →
          (a, p, X) ∈ parabolicUpperSemijet Ω I u x t → a ≤ C) := by
  rw [ParabolicTimeUpperJetBound]

@[simp, grind =]
theorem parabolicTimeUpperJetBound_iff {Ω : Set H} {I : Set ℝ} {u : H → ℝ → ℝ} {x₀ : H}
    {t₀ : ℝ} {p₀ : H} {r R C : ℝ} :
    ParabolicTimeUpperJetBound Ω I u x₀ t₀ p₀ r R C ↔
      ∀ x ∈ Ω, ∀ t ∈ I, ∀ (a : ℝ) (p : H) (X : H →L[ℝ] H),
        ‖x - x₀‖ < r → |t - t₀| < r → |u x t - u x₀ t₀| < r → ‖p - p₀‖ < r → ‖X‖ ≤ R →
          (a, p, X) ∈ parabolicUpperSemijet Ω I u x t → a ≤ C := by
  rw [parabolicTimeUpperJetBound_def]

/-- Uniform lower bound `C ≤ a` on the temporal slope `a` of parabolic lower semijet elements
`(a, q, Y) ∈ parabolicLowerSemijet Ω I v y t` near `(y₀, t₀, v y₀ t₀, q₀)` with `‖Y‖ ≤ R`. -/
def ParabolicTimeLowerJetBound (Ω : Set H) (I : Set ℝ) (v : H → ℝ → ℝ) (y₀ : H) (t₀ : ℝ)
    (q₀ : H) (r R C : ℝ) : Prop :=
  ∀ y ∈ Ω, ∀ t ∈ I, ∀ (a : ℝ) (q : H) (Y : H →L[ℝ] H),
    ‖y - y₀‖ < r → |t - t₀| < r → |v y t - v y₀ t₀| < r → ‖q - q₀‖ < r → ‖Y‖ ≤ R →
      (a, q, Y) ∈ parabolicLowerSemijet Ω I v y t → C ≤ a

/-- Definitional unfolding of `TauCeti.PDE.ParabolicTimeLowerJetBound`. -/
theorem parabolicTimeLowerJetBound_def (Ω : Set H) (I : Set ℝ) (v : H → ℝ → ℝ) (y₀ : H)
    (t₀ : ℝ) (q₀ : H) (r R C : ℝ) :
    ParabolicTimeLowerJetBound Ω I v y₀ t₀ q₀ r R C =
      (∀ y ∈ Ω, ∀ t ∈ I, ∀ (a : ℝ) (q : H) (Y : H →L[ℝ] H),
        ‖y - y₀‖ < r → |t - t₀| < r → |v y t - v y₀ t₀| < r → ‖q - q₀‖ < r → ‖Y‖ ≤ R →
          (a, q, Y) ∈ parabolicLowerSemijet Ω I v y t → C ≤ a) := by
  rw [ParabolicTimeLowerJetBound]

@[simp, grind =]
theorem parabolicTimeLowerJetBound_iff {Ω : Set H} {I : Set ℝ} {v : H → ℝ → ℝ} {y₀ : H}
    {t₀ : ℝ} {q₀ : H} {r R C : ℝ} :
    ParabolicTimeLowerJetBound Ω I v y₀ t₀ q₀ r R C ↔
      ∀ y ∈ Ω, ∀ t ∈ I, ∀ (a : ℝ) (q : H) (Y : H →L[ℝ] H),
        ‖y - y₀‖ < r → |t - t₀| < r → |v y t - v y₀ t₀| < r → ‖q - q₀‖ < r → ‖Y‖ ≤ R →
          (a, q, Y) ∈ parabolicLowerSemijet Ω I v y t → C ≤ a := by
  rw [parabolicTimeLowerJetBound_def]

/-- Exact negation duality between `ParabolicTimeLowerJetBound` and `ParabolicTimeUpperJetBound`.
-/
theorem parabolicTimeLowerJetBound_iff_upper_neg {Ω : Set H} {I : Set ℝ} {v : H → ℝ → ℝ}
    {y₀ : H} {t₀ : ℝ} {q₀ : H} {r R C : ℝ} :
    ParabolicTimeLowerJetBound Ω I v y₀ t₀ q₀ r R C ↔
      ParabolicTimeUpperJetBound Ω I (fun y t ↦ -v y t) y₀ t₀ (-q₀) r R (-C) := by
  simp only [parabolicTimeLowerJetBound_iff, parabolicTimeUpperJetBound_iff]
  refine ⟨fun h y hy t ht a q Y hyd htd hvd hqd hYd hj ↦ ?_,
    fun h y hy t ht a q Y hyd htd hvd hqd hYd hj ↦ ?_⟩
  · linarith [h y hy t ht (-a) (-q) (-Y) hyd htd (by rwa [neg_sub_neg, abs_sub_comm] at hvd)
      (by rwa [show -q - q₀ = -(q - -q₀) by abel, norm_neg]) (by simpa using hYd)
      (mem_parabolicLowerSemijet_iff_neg_mem_parabolicUpperSemijet.mpr
        (by simpa only [neg_neg] using hj))]
  · linarith [h y hy t ht (-a) (-q) (-Y) hyd htd (by rwa [neg_sub_neg, abs_sub_comm])
      (by rwa [neg_sub_neg, norm_sub_rev]) (by simpa using hYd)
      (mem_parabolicLowerSemijet_iff_neg_mem_parabolicUpperSemijet.mp hj)]

private lemma slope_le_of_mem_closedParabolicUpperSemijet {Ω : Set H} {I : Set ℝ}
    {u : H → ℝ → ℝ} {x₀ p₀ : H} {t₀ r R C : ℝ}
    (hbdd : ParabolicTimeUpperJetBound Ω I u x₀ t₀ p₀ r R C)
    {x p : H} {t b : ℝ} {X : H →L[ℝ] H} (hx : ‖x - x₀‖ < r / 2) (ht : |t - t₀| < r / 2)
    (hu : |u x t - u x₀ t₀| < r / 2) (hp : ‖p - p₀‖ < r / 2) (hX : ‖X‖ < R)
    (hjet : (b, p, X) ∈ closedParabolicUpperSemijet Ω I u x t) : b ≤ C := by
  obtain ⟨-, -, -, xs, ts, bs, ps, Xs, hmem, hxs, hts, hus, hbs, hps, hXs⟩ :=
    mem_closedParabolicUpperSemijet_iff.mp hjet
  have hr : 0 < r := by linarith [norm_nonneg (x - x₀)]
  refine le_of_tendsto hbs ?_
  filter_upwards [hxs.eventually (ball_mem_nhds x (half_pos hr)),
    hts.eventually (ball_mem_nhds t (half_pos hr)),
    hus.eventually (ball_mem_nhds (u x t) (half_pos hr)),
    hps.eventually (ball_mem_nhds p (half_pos hr)),
    hXs.eventually (ball_mem_nhds X (sub_pos.mpr hX))] with m hxm htm hum hpm hXm
  simp only [dist_eq_norm, Real.norm_eq_abs] at hxm htm hum hpm hXm
  have hm := mem_parabolicUpperSemijet_iff.mp (hmem m)
  exact hbdd (xs m) hm.1 (ts m) hm.2.1 (bs m) (ps m) (Xs m)
    ((norm_sub_le_norm_sub_add_norm_sub (xs m) x x₀).trans_lt (by linarith))
    ((abs_sub_le (ts m) t t₀).trans_lt (by linarith))
    ((abs_sub_le (u (xs m) (ts m)) (u x t) (u x₀ t₀)).trans_lt (by linarith))
    ((norm_sub_le_norm_sub_add_norm_sub (ps m) p p₀).trans_lt (by linarith))
    (by linarith [norm_le_norm_sub_add (Xs m) X]) (hmem m)

private lemma le_slope_of_mem_closedParabolicLowerSemijet {Ω : Set H} {I : Set ℝ}
    {v : H → ℝ → ℝ} {y₀ q₀ : H} {t₀ r R C : ℝ}
    (hbdd : ParabolicTimeLowerJetBound Ω I v y₀ t₀ q₀ r R C)
    {y q : H} {t b : ℝ} {Y : H →L[ℝ] H} (hy : ‖y - y₀‖ < r / 2) (ht : |t - t₀| < r / 2)
    (hv : |v y t - v y₀ t₀| < r / 2) (hq : ‖q - q₀‖ < r / 2) (hY : ‖Y‖ < R)
    (hjet : (b, q, Y) ∈ closedParabolicLowerSemijet Ω I v y t) : C ≤ b := by
  linarith [slope_le_of_mem_closedParabolicUpperSemijet
    (parabolicTimeLowerJetBound_iff_upper_neg.mp hbdd) hy ht
    (by rwa [neg_sub_neg, abs_sub_comm]) (by rwa [neg_sub_neg, norm_sub_rev])
    (by simpa using hY)
    (mem_closedParabolicLowerSemijet_iff_neg_mem_closedParabolicUpperSemijet.mp hjet)]

end TimeJetBounds

/-! ### Section 2: Space-Time Packing, Matrix Coupling, and Semijet Bridges -/

section Bridges

private lemma continuous_spaceTimeSpatial {β : Type*} [Finite β] :
    Continuous (spaceTimeSpatial (β := β)) :=
  have := Fintype.ofFinite β
  (LipschitzWith.of_dist_le_mul (K := 1) fun z w ↦ by
    simpa [dist_eq_norm, ← spaceTimeSpatial_sub] using norm_spaceTimeSpatial_le (z - w)).continuous

private lemma continuous_spaceTimeTime {β : Type*} [Finite β] :
    Continuous (spaceTimeTime (β := β)) :=
  have := Fintype.ofFinite β
  (LipschitzWith.of_dist_le_mul (K := 1) fun z w ↦ by
    simpa [Real.dist_eq, dist_eq_norm, ← spaceTimeTime_sub] using
      abs_spaceTimeTime_le (z - w)).continuous

private lemma isSymmetric_toEuclideanCLM {β : Type*} [Fintype β] [DecidableEq β]
    {M : Matrix β β ℝ} (hM : M.IsSymm) : (Matrix.toEuclideanCLM (𝕜 := ℝ) M).IsSymmetric := by
  rw [← Matrix.isHermitian_iff_isSymm, ← Matrix.isSymmetric_toEuclideanLin_iff] at hM; exact hM

private def stEquiv (β : Type*) [Fintype β] :
    WithLp 2 (EuclideanSpace ℝ β × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Option β) where
  toFun z := spaceTimePack (WithLp.ofLp z).1 (WithLp.ofLp z).2
  invFun w := WithLp.toLp 2 (spaceTimeSpatial w, spaceTimeTime w)
  map_add' _ _ := spaceTimePack_add _ _ _ _
  map_smul' c _ := spaceTimePack_smul c _ _
  left_inv z := WithLp.ofLp_injective 2
    (Prod.ext (spaceTimeSpatial_spaceTimePack _ _) (spaceTimeTime_spaceTimePack _ _))
  right_inv w := spaceTimePack_spatial_time w
  norm_map' z := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖spaceTimePack (WithLp.ofLp z).1 (WithLp.ofLp z).2‖ ^ 2 = ‖z‖ ^ 2
    rw [norm_sq_spaceTimePack, WithLp.prod_norm_sq_eq_of_L2 z]; simp [Real.norm_eq_abs]

private lemma mem_parabolicUpperSemijet_of_mem_ellipticSuperjet {β : Type*} [Fintype β]
    [DecidableEq β] {K : Set (EuclideanSpace ℝ (Option β))} {Ω : Set (EuclideanSpace ℝ β)}
    {I : Set ℝ} {u : EuclideanSpace ℝ β → ℝ → ℝ} {x : EuclideanSpace ℝ β} {s ρ : ℝ}
    {q : EuclideanSpace ℝ (Option β)} {M : Matrix (Option β) (Option β) ℝ}
    (hx : x ∈ Ω) (hs : s ∈ I) (hρ : 0 < ρ)
    (hloc : K ∩ ball (spaceTimePack x s) ρ =
      {z | spaceTimeSpatial z ∈ Ω ∧ spaceTimeTime z ∈ I} ∩ ball (spaceTimePack x s) ρ)
    (hjet : (q, M) ∈ ellipticSuperjet K (fun z ↦ u (spaceTimeSpatial z) (spaceTimeTime z))
      (spaceTimePack x s)) :
    (spaceTimeTime q, spaceTimeSpatial q, Matrix.toEuclideanCLM (𝕜 := ℝ) (projSpatialMatrix M)) ∈
      parabolicUpperSemijet Ω I u x s := by
  obtain ⟨hM_symm, hM_est⟩ := mem_ellipticSuperjet_iff.mp hjet
  let E := EuclideanSpace ℝ β; let ST := WithLp 2 (E × ℝ); let eqv := stEquiv β
  set Xtilde : ST →L[ℝ] ST := eqv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).comp eqv.toContinuousLinearEquiv.toContinuousLinearMap)
  have hXtilde_symm : Xtilde.IsSymmetric := fun v w ↦ by
    change ⟪eqv.symm (Matrix.toEuclideanCLM (𝕜 := ℝ) M (eqv v)), w⟫_ℝ =
      ⟪v, eqv.symm (Matrix.toEuclideanCLM (𝕜 := ℝ) M (eqv w))⟫_ℝ
    rw [← eqv.inner_map_map _ w, eqv.apply_symm_apply, ← eqv.inner_map_map v _,
      eqv.apply_symm_apply]
    exact isSymmetric_toEuclideanCLM hM_symm (eqv v) (eqv w)
  have hjet_st : (WithLp.toLp 2 (spaceTimeSpatial q, spaceTimeTime q), Xtilde) ∈
      upperSemijet ((WithLp.ofLp (p := 2)) ⁻¹' (Ω ×ˢ I))
        (fun z : ST ↦ u (WithLp.ofLp z).1 (WithLp.ofLp z).2) (WithLp.toLp 2 (x, s)) := by
    refine mem_upperSemijet_iff.mpr ⟨⟨hx, hs⟩, hXtilde_symm, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hle⟩ := hM_est ε hε
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds (WithLp.toLp 2 (x, s)) (lt_min hδ hρ))] with w hwΩ hwball
    have hw_dist : ‖w - WithLp.toLp 2 (x, s)‖ < min δ ρ := by
      simpa [mem_ball, dist_eq_norm] using hwball
    have heqv_diff : eqv w - spaceTimePack x s = eqv (w - WithLp.toLp 2 (x, s)) :=
      (map_sub eqv w (WithLp.toLp 2 (x, s))).symm
    have heqv_norm : ‖eqv w - spaceTimePack x s‖ = ‖w - WithLp.toLp 2 (x, s)‖ := by
      rw [heqv_diff, eqv.norm_map]
    have hmain := hle (eqv w) (((Set.ext_iff.mp hloc (eqv w)).mpr
      ⟨⟨by simpa [eqv, stEquiv] using hwΩ.1, by simpa [eqv, stEquiv] using hwΩ.2⟩,
       by rw [mem_ball, dist_eq_norm, heqv_norm]; exact hw_dist.trans_le (min_le_right _ _)⟩).1)
      (by rw [heqv_norm]; exact hw_dist.trans_le (min_le_left _ _))
    have hlin : ⟪q, eqv w - spaceTimePack x s⟫_ℝ =
        ⟪WithLp.toLp 2 (spaceTimeSpatial q, spaceTimeTime q), w - WithLp.toLp 2 (x, s)⟫_ℝ := by
      conv_lhs => rw [show q = eqv (WithLp.toLp 2 (spaceTimeSpatial q, spaceTimeTime q)) from
        (spaceTimePack_spatial_time q).symm, heqv_diff]
      exact eqv.inner_map_map _ _
    have hquad : (eqv w - spaceTimePack x s).ofLp ⬝ᵥ
          (M *ᵥ (eqv w - spaceTimePack x s).ofLp) =
        ⟪Xtilde (w - WithLp.toLp 2 (x, s)), w - WithLp.toLp 2 (x, s)⟫_ℝ := by
      rw [heqv_diff, ← Matrix.inner_toEuclideanCLM, real_inner_comm]
      change _ = ⟪eqv.symm (Matrix.toEuclideanCLM (𝕜 := ℝ) M (eqv (w - WithLp.toLp 2 (x, s)))),
        w - WithLp.toLp 2 (x, s)⟫_ℝ
      rw [← eqv.inner_map_map _ (w - WithLp.toLp 2 (x, s)), eqv.apply_symm_apply]
    have heqv_sp : spaceTimeSpatial (eqv w) = w.ofLp.1 := spaceTimeSpatial_spaceTimePack _ _
    have heqv_tm : spaceTimeTime (eqv w) = w.ofLp.2 := spaceTimeTime_spaceTimePack _ _
    rwa [heqv_sp, heqv_tm, spaceTimeSpatial_spaceTimePack, spaceTimeTime_spaceTimePack,
      hlin, hquad, heqv_norm] at hmain
  have hres := mem_parabolicUpperSemijet_of_mem_upperSemijet hjet_st
  have hproj_eq : (WithLp.fstL 2 ℝ E ℝ).comp (Xtilde.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ E ℝ))) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (projSpatialMatrix M) := by
    ext v j
    change spaceTimeSpatial (Matrix.toEuclideanCLM (𝕜 := ℝ) M (spaceTimePack v 0)) j =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (projSpatialMatrix M) v) j
    rw [spaceTimeSpatial_apply, Matrix.toEuclideanCLM_apply_apply,
      Matrix.toEuclideanCLM_apply_apply, Fintype.sum_option]
    simp [projSpatialMatrix_apply]
  dsimp only at hres; rwa [hproj_eq] at hres

private lemma mem_closedParabolicUpperSemijet_of_mem_ellipticSuperjetClosure {β : Type*}
    [Fintype β] [DecidableEq β] {K : Set (EuclideanSpace ℝ (Option β))}
    {Ω : Set (EuclideanSpace ℝ β)} {I : Set ℝ} {u : EuclideanSpace ℝ β → ℝ → ℝ}
    {x : EuclideanSpace ℝ β} {s ρ : ℝ} {q : EuclideanSpace ℝ (Option β)}
    {M : Matrix (Option β) (Option β) ℝ} (hx : x ∈ Ω) (hs : s ∈ I) (hρ : 0 < ρ)
    (hloc : K ∩ ball (spaceTimePack x s) ρ =
      {z | spaceTimeSpatial z ∈ Ω ∧ spaceTimeTime z ∈ I} ∩ ball (spaceTimePack x s) ρ)
    (hjet : (q, M) ∈ ellipticSuperjetClosure K
      (fun z ↦ u (spaceTimeSpatial z) (spaceTimeTime z)) (spaceTimePack x s)) :
    (spaceTimeTime q, spaceTimeSpatial q, Matrix.toEuclideanCLM (𝕜 := ℝ) (projSpatialMatrix M)) ∈
      closedParabolicUpperSemijet Ω I u x s := by
  obtain ⟨hM_symm, zSeq, qSeq, MSeq, hzK, hzJet, hz_lim, hu_lim, hq_lim, hM_lim⟩ :=
    mem_ellipticSuperjetClosure_iff.mp hjet
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hz_lim.eventually (ball_mem_nhds _ (half_pos hρ)))
  have hcont_proj : Continuous (projSpatialMatrix (β := β)) := continuous_pi fun i ↦
    continuous_pi fun j ↦ by
      simp only [projSpatialMatrix_apply]
      exact (continuous_apply (some j)).comp (continuous_apply (some i) :
        Continuous fun A : Matrix (Option β) (Option β) ℝ ↦ A (some i))
  have hshift : Tendsto (fun m : ℕ ↦ m + N) atTop atTop := tendsto_add_atTop_nat N
  refine mem_closedParabolicUpperSemijet_iff.mpr
    ⟨hx, hs, isSymmetric_toEuclideanCLM (isSymm_projSpatialMatrix hM_symm),
      fun m ↦ spaceTimeSpatial (zSeq (m + N)), fun m ↦ spaceTimeTime (zSeq (m + N)),
      fun m ↦ spaceTimeTime (qSeq (m + N)), fun m ↦ spaceTimeSpatial (qSeq (m + N)),
      fun m ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (projSpatialMatrix (MSeq (m + N))), fun m ↦ ?_,
      by simpa only [Function.comp_def, spaceTimeSpatial_spaceTimePack] using
        (continuous_spaceTimeSpatial.tendsto (spaceTimePack x s)).comp (hz_lim.comp hshift),
      by simpa only [Function.comp_def, spaceTimeTime_spaceTimePack] using
        (continuous_spaceTimeTime.tendsto (spaceTimePack x s)).comp (hz_lim.comp hshift),
      by simpa only [Function.comp_def, spaceTimeSpatial_spaceTimePack,
        spaceTimeTime_spaceTimePack] using hu_lim.comp hshift,
      (continuous_spaceTimeTime.tendsto q).comp (hq_lim.comp hshift),
      (continuous_spaceTimeSpatial.tendsto q).comp (hq_lim.comp hshift),
      ((Matrix.continuous_toEuclideanCLM.comp hcont_proj).tendsto M).comp (hM_lim.comp hshift)⟩
  have hz_ball : zSeq (m + N) ∈ ball (spaceTimePack x s) (ρ / 2) := hN (m + N) (Nat.le_add_left N m)
  have hzm_mem : zSeq (m + N) ∈
      {z | spaceTimeSpatial z ∈ Ω ∧ spaceTimeTime z ∈ I} ∩ ball (spaceTimePack x s) ρ := by
    rw [← hloc]; exact ⟨hzK (m + N), ball_subset_ball (half_le_self hρ.le) hz_ball⟩
  have hloc_m : K ∩ ball (spaceTimePack (spaceTimeSpatial (zSeq (m + N)))
      (spaceTimeTime (zSeq (m + N)))) (ρ / 2) =
      {z | spaceTimeSpatial z ∈ Ω ∧ spaceTimeTime z ∈ I} ∩
        ball (spaceTimePack (spaceTimeSpatial (zSeq (m + N)))
          (spaceTimeTime (zSeq (m + N)))) (ρ / 2) := by
    have hsub : ball (zSeq (m + N)) (ρ / 2) ⊆ ball (spaceTimePack x s) ρ := fun z hz ↦ by
      rw [mem_ball] at hz hz_ball ⊢
      exact (dist_triangle z (zSeq (m + N)) (spaceTimePack x s)).trans_lt (by linarith)
    rw [spaceTimePack_spatial_time]; ext z
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨((Set.ext_iff.mp hloc z).mp ⟨h1, hsub h2⟩).1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨((Set.ext_iff.mp hloc z).mpr ⟨h1, hsub h2⟩).1, h2⟩⟩
  exact mem_parabolicUpperSemijet_of_mem_ellipticSuperjet hzm_mem.1.1 hzm_mem.1.2 (half_pos hρ)
    hloc_m (by rw [spaceTimePack_spatial_time]; exact hzJet (m + N))

private def prodL2BoolEquiv (d : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Σ _ : Bool, Fin d) where
  toFun z :=
    sigmaPack (α := fun _ : Bool ↦ Fin d) fun b ↦ cond b (WithLp.ofLp z).1 (WithLp.ofLp z).2
  invFun w := WithLp.toLp 2 (sigmaUnpack w true, sigmaUnpack w false)
  map_add' _ _ := by ext ⟨b, _⟩; cases b <;> simp
  map_smul' c _ := by ext ⟨b, _⟩; cases b <;> simp
  left_inv z := WithLp.ofLp_injective 2 (Prod.ext (by ext _; simp) (by ext _; simp))
  right_inv w := by ext ⟨b, _⟩; cases b <;> simp
  norm_map' z := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖sigmaPack fun b ↦ cond b (WithLp.ofLp z).1 (WithLp.ofLp z).2‖ ^ 2 = ‖z‖ ^ 2
    rw [norm_sq_sigmaPack, Fintype.sum_bool, WithLp.prod_norm_sq_eq_of_L2 z]; simp

@[simp] private lemma prodL2BoolEquiv_apply_true (d : ℕ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (j : Fin d) :
    (prodL2BoolEquiv d z).ofLp ⟨true, j⟩ = (WithLp.ofLp z).1 j := by simp [prodL2BoolEquiv]

@[simp] private lemma prodL2BoolEquiv_apply_false (d : ℕ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (j : Fin d) :
    (prodL2BoolEquiv d z).ofLp ⟨false, j⟩ = (WithLp.ofLp z).2 j := by simp [prodL2BoolEquiv]

private def timeCouplingMatrix (d : ℕ) :
    Matrix (Σ _ : Bool, Option (Fin d)) (Σ _ : Bool, Option (Fin d)) ℝ :=
  Matrix.of fun p q ↦ match p.2, q.2 with
    | none, none => if p.1 = q.1 then 1 else -1 | _, _ => 0

private lemma isSymm_timeCouplingMatrix (d : ℕ) : (timeCouplingMatrix d).IsSymm := by
  ext ⟨b₁, o₁⟩ ⟨b₂, o₂⟩; cases o₁ <;> cases o₂ <;> simp [timeCouplingMatrix, eq_comm]

private lemma timeCouplingMatrix_mulVec {d : ℕ} (v : (Σ _ : Bool, Option (Fin d)) → ℝ) (b : Bool)
    (o : Option (Fin d)) :
    (timeCouplingMatrix d *ᵥ v) ⟨b, o⟩ = match o with
      | none => v ⟨b, none⟩ - v ⟨!b, none⟩ | some _ => 0 := by
  cases o
  · cases b <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_option,
      timeCouplingMatrix] <;> ring
  · simp [Matrix.mulVec, dotProduct, timeCouplingMatrix]

private lemma quad_timeCouplingMatrix (d : ℕ) (v : EuclideanSpace ℝ (Σ _ : Bool, Option (Fin d))) :
    v.ofLp ⬝ᵥ (timeCouplingMatrix d *ᵥ v.ofLp) =
      (v.ofLp ⟨true, none⟩ - v.ofLp ⟨false, none⟩) ^ 2 := by
  simp only [dotProduct, Fintype.sum_sigma, Fintype.sum_option, Fintype.sum_bool,
    timeCouplingMatrix_mulVec, mul_zero, Finset.sum_const_zero, add_zero, Bool.not_true,
    Bool.not_false]; ring

private lemma l2_opNorm_timeCouplingMatrix_le (d : ℕ) : ‖timeCouplingMatrix d‖ ≤ 2 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (timeCouplingMatrix d) v‖ ^ 2 =
      2 * (v.ofLp ⟨true, none⟩ - v.ofLp ⟨false, none⟩) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [show ∀ i, (Matrix.toEuclideanCLM (𝕜 := ℝ) (timeCouplingMatrix d) v) i =
      (timeCouplingMatrix d *ᵥ v.ofLp) i from fun i ↦ Matrix.toEuclideanCLM_apply_apply _ _ i]
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_option, Fintype.sum_bool, timeCouplingMatrix_mulVec, Real.norm_eq_abs,
      sq_abs, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero, Bool.not_true,
      Bool.not_false]
    ring
  have hv_sq : (v.ofLp ⟨true, none⟩) ^ 2 + (v.ofLp ⟨false, none⟩) ^ 2 ≤ ‖v‖ ^ 2 := by
    have h1 := EuclideanSpace.norm_sq_eq v
    simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_sigma, Fintype.sum_option,
      Fintype.sum_bool] at h1
    linarith [Fintype.sum_nonneg fun j : Fin d ↦ sq_nonneg (v.ofLp ⟨true, some j⟩),
      Fintype.sum_nonneg fun j : Fin d ↦ sq_nonneg (v.ofLp ⟨false, some j⟩)]
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (norm_nonneg v))
  rw [hsq, mul_pow]; nlinarith [sq_nonneg (v.ofLp ⟨true, none⟩ + v.ofLp ⟨false, none⟩)]

private lemma timeCouplingMatrix_mulVec_of_zero_time {d : ℕ}
    {w : EuclideanSpace ℝ (Σ _ : Bool, Option (Fin d))} (hw : ∀ b, w.ofLp ⟨b, none⟩ = 0) :
    timeCouplingMatrix d *ᵥ w.ofLp = 0 := by
  ext ⟨b, o⟩; cases o <;> simp [timeCouplingMatrix_mulVec, hw]

end Bridges

/-! ### Section 3: Smooth Regularization, Single-Step Lemma, and `δ`-Step -/

section DeltaStep

private lemma smooth_abs_props_loc (t₀ : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    δ * Real.sqrt ((t₀ - t₀) ^ 2 + η ^ 2) = δ * η ∧
      (∀ t, δ * |t - t₀| ≤ δ * Real.sqrt ((t - t₀) ^ 2 + η ^ 2)) ∧
      (∀ t, HasDerivAt (fun s ↦ δ * Real.sqrt ((s - t₀) ^ 2 + η ^ 2))
        (δ * (t - t₀) / Real.sqrt ((t - t₀) ^ 2 + η ^ 2)) t) ∧
      Continuous (fun t ↦ δ * (t - t₀) / Real.sqrt ((t - t₀) ^ 2 + η ^ 2)) ∧
      ∀ t, |δ * (t - t₀) / Real.sqrt ((t - t₀) ^ 2 + η ^ 2)| ≤ δ := by
  have hpos : ∀ t, 0 < (t - t₀) ^ 2 + η ^ 2 := fun t ↦ by positivity
  have hsq : ∀ t, 0 < Real.sqrt ((t - t₀) ^ 2 + η ^ 2) := fun t ↦ Real.sqrt_pos.mpr (hpos t)
  have habs : ∀ t, |t - t₀| ≤ Real.sqrt ((t - t₀) ^ 2 + η ^ 2) := fun t ↦ by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
  refine ⟨by simp [Real.sqrt_sq hη.le], fun t ↦ mul_le_mul_of_nonneg_left (habs t) hδ.le,
    fun t ↦ ?_, Continuous.div (by fun_prop) (by fun_prop) fun t ↦ (hsq t).ne', fun t ↦ ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ 2 + η ^ 2) (2 * (t - t₀)) t := by
      simpa using
        ((hasDerivAt_pow 2 (t - t₀)).comp t ((hasDerivAt_id t).sub_const t₀)).add_const (η ^ 2)
    convert (h1.sqrt (hpos t).ne').const_mul δ using 1; field_simp [(hsq t).ne']
  · rw [abs_div, abs_mul, abs_of_pos hδ, abs_of_pos (hsq t), div_le_iff₀ (hsq t)]
    exact mul_le_mul_of_nonneg_left (habs t) hδ.le

private lemma contDiff_and_grad_hess_quartic_loc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x₀ : H) :
    ContDiff ℝ 2 (fun z : H ↦ ‖z - x₀‖ ^ 4) ∧ ∇ (fun z : H ↦ ‖z - x₀‖ ^ 4) x₀ = 0 ∧
      hessianOperator (fun z : H ↦ ‖z - x₀‖ ^ 4) x₀ = 0 := by
  set g : H → ℝ := fun z ↦ ‖z - x₀‖ ^ 4
  have hg : ContDiff ℝ 2 g := by
    rw [show g = fun z ↦ (‖z - x₀‖ ^ 2) ^ 2 from funext fun _ ↦ by simp [g]; ring]
    exact ((contDiff_id.sub contDiff_const).norm_sq ℝ).pow 2
  have hgrad : ∀ z : H, ∇ g z = (4 * ‖z - x₀‖ ^ 2) • (z - x₀) := fun z ↦ by
    have hp := ((by simpa [ContinuousLinearMap.comp_id] using
      ((hasFDerivAt_id z).sub_const x₀).norm_sq :
      HasFDerivAt (fun w : H ↦ ‖w - x₀‖ ^ 2) ((2 : ℕ) • innerSL ℝ (z - x₀)) z)).pow 2
    rw [show (fun w : H ↦ (‖w - x₀‖ ^ 2) ^ 2) = g from funext fun _ ↦ by simp [g]; ring] at hp
    have h4 : HasFDerivAt g ((4 * ‖z - x₀‖ ^ 2) • innerSL ℝ (z - x₀)) z := by
      convert hp using 1; ext v; simp [smul_eq_mul]; ring
    apply (InnerProductSpace.toDual ℝ H).injective
    rw [toDual_gradient, h4.fderiv]; ext v; simp [innerSL_apply_apply]
  refine ⟨hg, by simp [hgrad], ?_⟩
  rw [← TauCeti.fderiv_gradient]
  refine HasFDerivAt.fderiv (hasFDerivAt_iff_isLittleO_nhds_zero.mpr <|
    Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_)
  filter_upwards [Metric.ball_mem_nhds (0 : H)
    (Real.sqrt_pos.mpr (div_pos hε (by norm_num : (0 : ℝ) < 4)))] with h hh
  simp only [hgrad (x₀ + h), hgrad x₀, add_sub_cancel_left, sub_self, norm_zero, zero_apply,
    sub_zero, smul_zero, zero_pow two_ne_zero, mul_zero, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * ‖h‖ ^ 2)]
  have hlt : ‖h‖ < Real.sqrt (ε / 4) := by simpa [mem_ball, dist_zero_right] using hh
  have hsq : 4 * ‖h‖ ^ 2 ≤ ε := by
    have := sq_le_sq' (by linarith [norm_nonneg h, Real.sqrt_nonneg (ε / 4)]) hlt.le
    rw [Real.sq_sqrt (by positivity)] at this; linarith
  exact mul_le_mul_of_nonneg_right hsq (norm_nonneg h)

private lemma spaceTimeBall_sub {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x₀ xk : EuclideanSpace ℝ (Fin d)} {t₀ tk lk r : ℝ} (hlk : 0 < lk) (hlk1 : lk ≤ 1)
    (hxk : ‖xk - x₀‖ < r / 2) (htk : |tk - t₀| < r / 2)
    {z : EuclideanSpace ℝ (Option (Fin d))}
    (hz : z ∈ {z | spaceTimeSpatial z ∈ Ω} ∩ closedBall (spaceTimePack xk 0) (r / 2)) :
    spaceTimeSpatial z ∈ Ω ∩ closedBall x₀ r ∧ tk + lk * spaceTimeTime z ∈ closedBall t₀ r := by
  have hn : ‖z - spaceTimePack xk 0‖ ≤ r / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz.2
  have hdx : ‖spaceTimeSpatial z - xk‖ ≤ r / 2 := by
    simpa [spaceTimeSpatial_sub] using (norm_spaceTimeSpatial_le (z - spaceTimePack xk 0)).trans hn
  have hdt : |spaceTimeTime z| ≤ r / 2 := by
    simpa [spaceTimeTime_sub] using (abs_spaceTimeTime_le (z - spaceTimePack xk 0)).trans hn
  refine ⟨⟨hz.1, mem_closedBall.mpr <| by
      rw [dist_eq_norm]; exact (norm_sub_le_norm_sub_add_norm_sub _ xk _).trans (by linarith)⟩,
    mem_closedBall.mpr <| by
      rw [Real.dist_eq, show tk + lk * spaceTimeTime z - t₀ = (tk - t₀) + lk * spaceTimeTime z
        by ring]
      have hmul := mul_le_mul hlk1 hdt (abs_nonneg _) zero_le_one
      rw [← abs_of_pos hlk, ← abs_mul] at hmul
      linarith [abs_add_le (tk - t₀) (lk * spaceTimeTime z)]⟩

private lemma isCompact_spaceTimeBall_inter {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {x₀ xk : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hK_comp : IsCompact (Ω ∩ closedBall x₀ r)) (hxk : ‖xk - x₀‖ < r / 2) :
    IsCompact ({z : EuclideanSpace ℝ (Option (Fin d)) | spaceTimeSpatial z ∈ Ω} ∩
      closedBall (spaceTimePack xk 0) (r / 2)) := by
  have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ spaceTimePack q.1 q.2) :=
    (stEquiv (Fin d)).continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm.continuous
  have hr2 : |0 - (0 : ℝ)| < r / 2 := by
    simpa using half_pos (by linarith [norm_nonneg (xk - x₀)] : 0 < r)
  rw [show {z : EuclideanSpace ℝ (Option (Fin d)) | spaceTimeSpatial z ∈ Ω} ∩
        closedBall (spaceTimePack xk 0) (r / 2) =
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ spaceTimePack q.1 q.2) ''
        ((Ω ∩ closedBall x₀ r) ×ˢ closedBall (0 : ℝ) r) ∩
        closedBall (spaceTimePack xk 0) (r / 2) by
    ext z; refine ⟨fun hz ↦ ?_, fun ⟨⟨_, ⟨⟨hyΩ, _⟩, _⟩, h⟩, hzcb⟩ ↦
      ⟨by rw [← h]; simpa [spaceTimeSpatial_spaceTimePack] using hyΩ, hzcb⟩⟩
    have hs := spaceTimeBall_sub zero_lt_one le_rfl hxk hr2 hz
    exact ⟨⟨(spaceTimeSpatial z, spaceTimeTime z),
      ⟨hs.1, by simpa using hs.2⟩, spaceTimePack_spatial_time z⟩, hz.2⟩]
  exact ((hK_comp.prod (isCompact_closedBall (0 : ℝ) r)).image hcont).inter_right
    isClosed_closedBall

private lemma quad_blockDiagonal'_bool {d : ℕ} (B : Bool → Matrix (Fin d) (Fin d) ℝ)
    (ξ η : EuclideanSpace ℝ (Fin d)) :
    (sigmaPack fun b ↦ cond b ξ η).ofLp ⬝ᵥ
        (Matrix.blockDiagonal' B *ᵥ (sigmaPack fun b ↦ cond b ξ η).ofLp) =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (B true) ξ, ξ⟫_ℝ +
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (B false) η, η⟫_ℝ := by
  rw [real_inner_comm ξ _, real_inner_comm η _, Matrix.inner_toEuclideanCLM,
    Matrix.inner_toEuclideanCLM]
  simp [dotProduct, Matrix.mulVec, Fintype.sum_sigma, Matrix.blockDiagonal'_apply]

private lemma tendsto_of_usc_lsc_squeeze {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {U : α → ℝ} {V : β → ℝ} {F : Set α} {G : Set β} {x₀ : α} {y₀ : β}
    {xs : ℕ → α} {ys : ℕ → β} {err : ℕ → ℝ}
    (hU : UpperSemicontinuousOn U F) (hV : LowerSemicontinuousOn V G) (hx₀ : x₀ ∈ F) (hy₀ : y₀ ∈ G)
    (hxF : ∀ j, xs j ∈ F) (hyG : ∀ j, ys j ∈ G) (hxs : Tendsto xs atTop (𝓝 x₀))
    (hys : Tendsto ys atTop (𝓝 y₀)) (herr : Tendsto err atTop (𝓝 0))
    (hle : ∀ j, U x₀ - V y₀ - err j ≤ U (xs j) - V (ys j)) :
    Tendsto (fun j ↦ U (xs j)) atTop (𝓝 (U x₀)) ∧ Tendsto (fun j ↦ V (ys j)) atTop (𝓝 (V y₀)) := by
  have hxw := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxs (.of_forall hxF)
  have hyw := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hys (.of_forall hyG)
  constructor <;> rw [Metric.tendsto_nhds] <;> intro ε hε <;>
    filter_upwards [hxw.eventually (hU x₀ hx₀ (U x₀ + ε / 4) (by linarith)),
      hyw.eventually (hV y₀ hy₀ (V y₀ - ε / 4) (by linarith)),
      herr.eventually (Iio_mem_nhds (by positivity : 0 < ε / 4))] with j hUj hVj hej <;>
    have hm := hle j <;> rw [Real.dist_eq, abs_lt] <;> constructor <;> linarith

private lemma opNorm_pair_le_of_quad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : WithLp 2 (E × E) →L[ℝ] WithLp 2 (E × E)} {X Y : E →L[ℝ] E} (hX : X.IsSymmetric)
    (hY : Y.IsSymmetric) {τ ε M : ℝ} (hτ : 0 < τ) (hmax_le : τ + ‖A‖ + 2 * ε ≤ M)
    (hM_rhs : ‖A‖ + τ⁻¹ * ‖A‖ ^ 2 ≤ M)
    (hquad : ∀ ξ η : E,
      -(τ + ‖A‖ + 2 * ε) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤ ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ∧
      ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ≤
        ⟪A (WithLp.toLp 2 (ξ, η)), WithLp.toLp 2 (ξ, η)⟫_ℝ +
          τ⁻¹ * ‖A (WithLp.toLp 2 (ξ, η))‖ ^ 2) : ‖X‖ ≤ M ∧ ‖Y‖ ≤ M := by
  have hM_nn : 0 ≤ M := le_trans (by positivity) hM_rhs
  have hA_le : ∀ v : WithLp 2 (E × E), ⟪A v, v⟫_ℝ + τ⁻¹ * ‖A v‖ ^ 2 ≤ M * ‖v‖ ^ 2 := fun v ↦ by
    have h1 : ⟪A v, v⟫_ℝ ≤ ‖A‖ * ‖v‖ ^ 2 := (abs_le.mp <| (abs_real_inner_le_norm (A v) v).trans <|
      (mul_le_mul_of_nonneg_right (A.le_opNorm v) (norm_nonneg v)).trans_eq
        (by rw [mul_assoc, ← sq])).2
    have hsq : ‖A v‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖v‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm v) 2
    have h2 : τ⁻¹ * ‖A v‖ ^ 2 ≤ (τ⁻¹ * ‖A‖ ^ 2) * ‖v‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hτ.le)).trans_eq (by ring)
    linarith only [h1, h2, mul_le_mul_of_nonneg_right hM_rhs (sq_nonneg ‖v‖)]
  refine ⟨opNorm_le_of_isSymmetric_quad hX hM_nn fun v ↦ ?_,
    opNorm_le_of_isSymmetric_quad hY hM_nn fun w ↦ ?_⟩
  · have hq := hquad v 0; have hup := hA_le (WithLp.toLp 2 (v, (0 : E)))
    have hnorm0 : ‖WithLp.toLp 2 (v, (0 : E))‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp
    rw [hnorm0] at hup
    simp only [WithLp.prod_inner_apply, inner_zero_right, add_zero, map_zero, sub_zero,
      norm_zero, zero_pow two_ne_zero] at hup hq
    exact abs_le.mpr ⟨(by nlinarith only [hmax_le, sq_nonneg ‖v‖] :
      -(M * ‖v‖ ^ 2) ≤ -(τ + ‖A‖ + 2 * ε) * ‖v‖ ^ 2).trans hq.1, hq.2.trans hup⟩
  · have hq := hquad 0 w; have hup := hA_le (WithLp.toLp 2 ((0 : E), w))
    have hnorm0 : ‖WithLp.toLp 2 ((0 : E), w)‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp
    rw [hnorm0] at hup
    simp only [WithLp.prod_inner_apply, inner_zero_right, zero_add, map_zero, zero_sub,
      norm_zero, zero_pow two_ne_zero] at hup hq
    exact abs_le.mpr ⟨by linarith only [hq.2, hup],
      by linarith only [hq.1, (by nlinarith only [hmax_le, sq_nonneg ‖w‖] :
        -(M * ‖w‖ ^ 2) ≤ -(τ + ‖A‖ + 2 * ε) * ‖w‖ ^ 2)]⟩

private def boolSpatialMat {d : ℕ}
    (A : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    Matrix (Σ _ : Bool, Fin d) (Σ _ : Bool, Fin d) ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
    ((prodL2BoolEquiv d).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (A.comp (prodL2BoolEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap))

private lemma boolSpatialMat_props {d : ℕ}
    {A : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} (hA : A.IsSymmetric) :
    (boolSpatialMat A).IsSymm ∧ ‖boolSpatialMat A‖ ≤ ‖A‖ ∧
      (∀ v, (prodL2BoolEquiv d v).ofLp ⬝ᵥ (boolSpatialMat A *ᵥ (prodL2BoolEquiv d v).ofLp) =
        ⟪A v, v⟫_ℝ) ∧
      (∀ v, (prodL2BoolEquiv d v).ofLp ⬝ᵥ
        ((boolSpatialMat A ^ 2) *ᵥ (prodL2BoolEquiv d v).ofLp) = ‖A v‖ ^ 2) := by
  have hbm : ∀ v, Matrix.toEuclideanCLM (𝕜 := ℝ) (boolSpatialMat A) v =
      (prodL2BoolEquiv d) (A ((prodL2BoolEquiv d).symm v)) := fun v ↦ by simp [boolSpatialMat]
  refine ⟨?_, ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [← Matrix.isHermitian_iff_isSymm, ← Matrix.isSymmetric_toEuclideanLin_iff]
    intro v w; change ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (boolSpatialMat A) v, w⟫_ℝ =
      ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (boolSpatialMat A) w⟫_ℝ
    simp only [hbm]
    rw [← (prodL2BoolEquiv d).symm.inner_map_map _ w, (prodL2BoolEquiv d).symm_apply_apply,
      ← (prodL2BoolEquiv d).symm.inner_map_map v _, (prodL2BoolEquiv d).symm_apply_apply]
    exact hA _ _
  · rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_
    rw [hbm, (prodL2BoolEquiv d).norm_map, ← (prodL2BoolEquiv d).symm.norm_map v]
    exact A.le_opNorm _
  · rw [← Matrix.inner_toEuclideanCLM, hbm, (prodL2BoolEquiv d).symm_apply_apply,
      (prodL2BoolEquiv d).inner_map_map, real_inner_comm]
  · rw [← Matrix.inner_toEuclideanCLM, sq, map_mul, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, hbm, hbm, (prodL2BoolEquiv d).symm_apply_apply,
      (prodL2BoolEquiv d).symm_apply_apply, (prodL2BoolEquiv d).inner_map_map]
    exact (hA v (A v)).symm.trans (real_inner_self_eq_norm_sq (A v))

private lemma parabolic_local_quad_bound {d : ℕ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))} {Uk Vk : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {A : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hA : A.IsSymmetric) {r : ℝ} {x₀ y₀ xk yk : EuclideanSpace ℝ (Fin d)}
    {t₀ tk sk γk lk εk : ℝ} (hεk_eq : γk * lk ^ 2 = εk)
    (hmax_k : ∀ x ∈ Ω₁ ∩ closedBall x₀ r, ∀ t ∈ closedBall t₀ r,
      ∀ y ∈ Ω₂ ∩ closedBall y₀ r, ∀ s ∈ closedBall t₀ r,
      Uk x t - Vk y s - (1 / 2 : ℝ) *
          ⟪A (WithLp.toLp 2 (x - x₀, y - y₀)), WithLp.toLp 2 (x - x₀, y - y₀)⟫_ℝ -
          (γk / 2) * (t - s) ^ 2 ≤
        Uk xk tk - Vk yk sk - (1 / 2 : ℝ) *
          ⟪A (WithLp.toLp 2 (xk - x₀, yk - y₀)), WithLp.toLp 2 (xk - x₀, yk - y₀)⟫_ℝ -
          (γk / 2) * (tk - sk) ^ 2)
    {z : Bool → EuclideanSpace ℝ (Option (Fin d))}
    (hz1 : spaceTimeSpatial (z true) ∈ Ω₁ ∩ closedBall x₀ r ∧
      tk + lk * spaceTimeTime (z true) ∈ closedBall t₀ r)
    (hz2 : spaceTimeSpatial (z false) ∈ Ω₂ ∩ closedBall y₀ r ∧
      sk + lk * spaceTimeTime (z false) ∈ closedBall t₀ r) :
    let bk := γk * (tk - sk)
    let p1k := (WithLp.ofLp (A (WithLp.toLp 2 (xk - x₀, yk - y₀)))).1
    let p2k := (WithLp.ofLp (A (WithLp.toLp 2 (xk - x₀, yk - y₀)))).2
    let A_st := liftSpatialMatrix (boolSpatialMat A) + εk • timeCouplingMatrix d
    let z₀_ell : Bool → EuclideanSpace ℝ (Option (Fin d)) :=
      fun b ↦ cond b (spaceTimePack xk 0) (spaceTimePack yk 0)
    (Uk (spaceTimeSpatial (z true)) (tk + lk * spaceTimeTime (z true)) - Uk xk tk -
        ⟪p1k, spaceTimeSpatial (z true) - xk⟫_ℝ - (lk * bk) * spaceTimeTime (z true)) +
      -(Vk (spaceTimeSpatial (z false)) (sk + lk * spaceTimeTime (z false)) - Vk yk sk +
        ⟪p2k, spaceTimeSpatial (z false) - yk⟫_ℝ - (lk * bk) * spaceTimeTime (z false)) ≤
      (1 / 2 : ℝ) * ((sigmaPack z - sigmaPack z₀_ell).ofLp ⬝ᵥ
        (A_st *ᵥ (sigmaPack z - sigmaPack z₀_ell).ofLp)) := by
  intro bk p1k p2k A_st z₀_ell
  let x := spaceTimeSpatial (z true); let t' := spaceTimeTime (z true)
  let y := spaceTimeSpatial (z false); let s' := spaceTimeTime (z false)
  have hm := hmax_k x hz1.1 (tk + lk * t') hz1.2 y hz2.1 (sk + lk * s') hz2.2
  let d₀ := WithLp.toLp 2 (xk - x₀, yk - y₀); let d₁ := WithLp.toLp 2 (x - xk, y - yk)
  have hsym : ⟪A d₁, d₀⟫_ℝ = ⟪A d₀, d₁⟫_ℝ := (hA d₁ d₀).trans (real_inner_comm _ _)
  have hA_exp : ⟪A (d₀ + d₁), d₀ + d₁⟫_ℝ =
      ⟪A d₀, d₀⟫_ℝ + 2 * (⟪p1k, x - xk⟫_ℝ + ⟪p2k, y - yk⟫_ℝ) + ⟪A d₁, d₁⟫_ℝ := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsym,
      WithLp.prod_inner_apply (A d₀) d₁]; ring
  have hd_eq : WithLp.toLp 2 (x - x₀, y - y₀) = d₀ + d₁ :=
    WithLp.ofLp_injective 2 (Prod.ext (by simp [d₀, d₁]) (by simp [d₀, d₁]))
  have ht_exp : γk * ((tk + lk * t') - (sk + lk * s')) ^ 2 =
      γk * (tk - sk) ^ 2 + 2 * (lk * bk) * (t' - s') + εk * (t' - s') ^ 2 := by
    rw [show ((tk + lk * t') - (sk + lk * s')) ^ 2 =
        (tk - sk) ^ 2 + 2 * lk * (tk - sk) * (t' - s') + lk ^ 2 * (t' - s') ^ 2 by ring,
      mul_add, mul_add, ← mul_assoc γk (lk ^ 2), hεk_eq]; simp only [bk]; ring
  have hquad_st : (sigmaPack z - sigmaPack z₀_ell).ofLp ⬝ᵥ
        (A_st *ᵥ (sigmaPack z - sigmaPack z₀_ell).ofLp) = ⟪A d₁, d₁⟫_ℝ + εk * (t' - s') ^ 2 := by
    let diff := sigmaPack z - sigmaPack z₀_ell
    rw [show A_st = liftSpatialMatrix (boolSpatialMat A) + εk • timeCouplingMatrix d from rfl,
      Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      quad_liftSpatialMatrix, quad_timeCouplingMatrix]
    have hsp_eq : (sigmaPack fun b : Bool ↦ spaceTimeSpatial (sigmaUnpack diff b)) =
        prodL2BoolEquiv d d₁ := by ext ⟨b, j⟩; cases b <;> simp [diff, d₁, z₀_ell, x, y]
    have ht_eq : diff.ofLp ⟨true, none⟩ - diff.ofLp ⟨false, none⟩ = t' - s' := by
      simp [diff, z₀_ell, t', s', spaceTimeTime_def]
    rw [hsp_eq, (boolSpatialMat_props hA).2.2.1, ht_eq]
  rw [hquad_st]; rw [hd_eq, hA_exp] at hm
  rw [show (γk / 2) * ((tk + lk * t') - (sk + lk * s')) ^ 2 =
    (1 / 2 : ℝ) * (γk * ((tk + lk * t') - (sk + lk * s')) ^ 2) by ring, ht_exp] at hm
  linarith only [hm]

private lemma parabolic_local_elliptic_quad {d : ℕ}
    {A : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hA : A.IsSymmetric) {τ ε : ℝ} (hε : 0 ≤ ε)
    {M_ell : Bool → Matrix (Option (Fin d)) (Option (Fin d)) ℝ}
    (hM_lo : -((τ + ‖liftSpatialMatrix (boolSpatialMat A) + ε • timeCouplingMatrix d‖) • 1) ≤
      Matrix.blockDiagonal' M_ell)
    (hM_hi : Matrix.blockDiagonal' M_ell ≤
      (liftSpatialMatrix (boolSpatialMat A) + ε • timeCouplingMatrix d) +
        τ⁻¹ • ((liftSpatialMatrix (boolSpatialMat A) + ε • timeCouplingMatrix d) ^ 2)) :
    let E := EuclideanSpace ℝ (Fin d)
    let Xk : E →L[ℝ] E := Matrix.toEuclideanCLM (𝕜 := ℝ) (projSpatialMatrix (M_ell true))
    let Yk : E →L[ℝ] E := Matrix.toEuclideanCLM (𝕜 := ℝ) (-projSpatialMatrix (M_ell false))
    ∀ ξ η : E, -(τ + ‖A‖ + 2 * ε) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤ ⟪Xk ξ, ξ⟫_ℝ - ⟪Yk η, η⟫_ℝ ∧
      ⟪Xk ξ, ξ⟫_ℝ - ⟪Yk η, η⟫_ℝ ≤
        ⟪A (WithLp.toLp 2 (ξ, η)), WithLp.toLp 2 (ξ, η)⟫_ℝ +
          τ⁻¹ * ‖A (WithLp.toLp 2 (ξ, η))‖ ^ 2 := by
  intro E Xk Yk ξ η
  let A_st := liftSpatialMatrix (boolSpatialMat A) + ε • timeCouplingMatrix d
  have hA_st_norm : ‖A_st‖ ≤ ‖A‖ + 2 * ε := (norm_add_le _ _).trans <| by
    rw [l2_opNorm_liftSpatialMatrix, norm_smul, Real.norm_of_nonneg hε]
    nlinarith [(boolSpatialMat_props hA).2.1, l2_opNorm_timeCouplingMatrix_le d]
  let w : EuclideanSpace ℝ (Σ _ : Bool, Option (Fin d)) :=
    sigmaPack fun b ↦ spaceTimePack (cond b ξ η) 0
  have hw_zero : ∀ b, w.ofLp ⟨b, none⟩ = 0 := fun b ↦ by cases b <;> simp [w]
  have hw_norm : w.ofLp ⬝ᵥ w.ofLp = ‖ξ‖ ^ 2 + ‖η‖ ^ 2 := by
    have h1 : ‖w‖ ^ 2 = ‖ξ‖ ^ 2 + ‖η‖ ^ 2 := by
      rw [norm_sq_sigmaPack, Fintype.sum_bool, norm_sq_spaceTimePack, norm_sq_spaceTimePack]; simp
    simpa only [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial] using h1
  have hM_quad : w.ofLp ⬝ᵥ (Matrix.blockDiagonal' M_ell *ᵥ w.ofLp) =
      ⟪Xk ξ, ξ⟫_ℝ - ⟪Yk η, η⟫_ℝ := by
    let v : EuclideanSpace ℝ (Σ _ : Bool, Fin d) := sigmaPack fun b ↦ cond b ξ η
    have hw_eq : w = sigmaPack fun b ↦ spaceTimePack (sigmaUnpack v b) 0 := by
      ext ⟨b, o⟩; cases b <;> cases o <;> simp [w, v]
    have hYk : Yk = -Matrix.toEuclideanCLM (𝕜 := ℝ) (projSpatialMatrix (M_ell false)) := by
      dsimp only [Yk]; rw [map_neg]
    rw [hw_eq, quad_blockDiagonal'_projSpatialMatrix M_ell v, quad_blockDiagonal'_bool, hYk,
      _root_.neg_apply, inner_neg_left]; ring
  have hsp_w : (sigmaPack fun b ↦ spaceTimeSpatial (sigmaUnpack w b)) =
      prodL2BoolEquiv d (WithLp.toLp 2 (ξ, η)) := by ext ⟨b, j⟩; cases b <;> simp [w]
  have hAst_w : A_st *ᵥ w.ofLp = liftSpatialMatrix (boolSpatialMat A) *ᵥ w.ofLp := by
    simp only [A_st, Matrix.add_mulVec, Matrix.smul_mulVec,
      timeCouplingMatrix_mulVec_of_zero_time hw_zero, smul_zero, add_zero]
  have hAst_quad : w.ofLp ⬝ᵥ (A_st *ᵥ w.ofLp) =
      ⟪A (WithLp.toLp 2 (ξ, η)), WithLp.toLp 2 (ξ, η)⟫_ℝ := by
    rw [hAst_w, quad_liftSpatialMatrix, hsp_w, (boolSpatialMat_props hA).2.2.1]
  have hAst2_quad : w.ofLp ⬝ᵥ ((A_st ^ 2) *ᵥ w.ofLp) = ‖A (WithLp.toLp 2 (ξ, η))‖ ^ 2 := by
    have hzero_lift : ∀ b, (liftSpatialMatrix (boolSpatialMat A) *ᵥ w.ofLp) ⟨b, none⟩ = 0 :=
      fun b ↦ by simp [Matrix.mulVec, dotProduct]
    have hmul2 : (A_st ^ 2) *ᵥ w.ofLp = liftSpatialMatrix (boolSpatialMat A ^ 2) *ᵥ w.ofLp := by
      rw [sq, ← Matrix.mulVec_mulVec, hAst_w]
      have h2 : A_st *ᵥ (liftSpatialMatrix (boolSpatialMat A) *ᵥ w.ofLp) =
          liftSpatialMatrix (boolSpatialMat A) *ᵥ
            (liftSpatialMatrix (boolSpatialMat A) *ᵥ w.ofLp) := by
        simp only [A_st, Matrix.add_mulVec, Matrix.smul_mulVec,
          timeCouplingMatrix_mulVec_of_zero_time
            (w := WithLp.toLp 2 (liftSpatialMatrix (boolSpatialMat A) *ᵥ w.ofLp)) hzero_lift,
          smul_zero, add_zero]
      rw [h2, Matrix.mulVec_mulVec, liftSpatialMatrix_mul, sq]
    rw [hmul2, quad_liftSpatialMatrix, hsp_w, (boolSpatialMat_props hA).2.2.2]
  have hlo_w := (Matrix.le_iff.mp hM_lo).dotProduct_mulVec_nonneg w.ofLp
  rw [sub_neg_eq_add, star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, hM_quad, hw_norm] at hlo_w
  have hhi_w := (Matrix.le_iff.mp hM_hi).dotProduct_mulVec_nonneg w.ofLp
  rw [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, smul_eq_mul, hM_quad, hAst_quad, hAst2_quad] at hhi_w
  exact ⟨by nlinarith [hA_st_norm, show 0 ≤ ‖ξ‖ ^ 2 + ‖η‖ ^ 2 by positivity], by linarith⟩

private lemma closedParabolicUpperSemijet_of_rescaled_elliptic {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {I : Set ℝ} {U : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x₀ x p : EuclideanSpace ℝ (Fin d)} {t₀ t r b l : ℝ}
    {M : Matrix (Option (Fin d)) (Option (Fin d)) ℝ}
    (hr : 0 < r) (hl : 0 < l) (hl1 : l ≤ 1) (hxΩ : x ∈ Ω) (hxb : ‖x - x₀‖ < r / 2)
    (htb : |t - t₀| < r / 2) (hI : closedBall t₀ r ⊆ I)
    (hM : (0, M) ∈ ellipticSuperjetClosure
      ({z | spaceTimeSpatial z ∈ Ω} ∩ closedBall (spaceTimePack x 0) (r / 2))
      (fun z ↦ U (spaceTimeSpatial z) (t + l * spaceTimeTime z) - U x t -
        ⟪p, spaceTimeSpatial z - x⟫_ℝ - (l * b) * spaceTimeTime z)
      (spaceTimePack x 0)) :
    (b, p, Matrix.toEuclideanCLM (𝕜 := ℝ) (projSpatialMatrix M)) ∈
      closedParabolicUpperSemijet Ω I U x t := by
  let Ik : Set ℝ := (fun s ↦ t + l * s) ⁻¹' I
  have htI : t ∈ I := hI (mem_closedBall.mpr <| by
    rw [Real.dist_eq]; exact htb.le.trans (half_le_self hr.le))
  have hloc : ({z | spaceTimeSpatial z ∈ Ω} ∩ closedBall (spaceTimePack x 0) (r / 2)) ∩
        ball (spaceTimePack x 0) (r / 2) =
      {z | spaceTimeSpatial z ∈ Ω ∧ spaceTimeTime z ∈ Ik} ∩ ball (spaceTimePack x 0) (r / 2) := by
    ext z; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1.1, hI (spaceTimeBall_sub hl hl1 hxb htb h1).2⟩, h2⟩,
      fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨⟨h1, ball_subset_closedBall h2⟩, h2⟩⟩
  have hjet1 : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin d)),
      Matrix.toEuclideanCLM (𝕜 := ℝ) (projSpatialMatrix M)) ∈
      closedParabolicUpperSemijet Ω Ik
        (fun y s ↦ U y (t + l * s) - U x t - ⟪p, y - x⟫_ℝ - (l * b) * s) x 0 := by
    simpa only [spaceTimeTime_zero, spaceTimeSpatial_zero] using
      mem_closedParabolicUpperSemijet_of_mem_ellipticSuperjetClosure
        (u := fun y s ↦ U y (t + l * s) - U x t - ⟪p, y - x⟫_ℝ - (l * b) * s)
        hxΩ (by simp [Ik, htI]) (half_pos hr) hloc hM
  have h1 := (mem_closedParabolicUpperSemijet_add_affine_iff p x (l * b) 0).mpr
    ((mem_closedParabolicUpperSemijet_add_const_iff (U x t)).mpr hjet1)
  rw [zero_add, zero_add, show (fun y s ↦
      ((U y (t + l * s) - U x t - ⟪p, y - x⟫_ℝ - (l * b) * s) + U x t) +
        ⟪p, y - x⟫_ℝ + l * b * (s - 0)) = fun y s ↦ U y (t + l * s) by ext y s; ring] at h1
  simpa using mem_closedParabolicUpperSemijet_of_time_rescale hl h1

private lemma parabolic_local_step {d : ℕ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))} {I : Set ℝ} {U V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hU : UpperSemicontinuousOn (Function.uncurry U) (Ω₁ ×ˢ I))
    (hV : LowerSemicontinuousOn (Function.uncurry V) (Ω₂ ×ˢ I))
    {A : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hA : A.IsSymmetric) {τ δ r : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hr : 0 < r)
    {x₀ y₀ : EuclideanSpace ℝ (Fin d)} {t₀ : ℝ}
    (hK₁ : IsCompact (Ω₁ ∩ closedBall x₀ r)) (hK₂ : IsCompact (Ω₂ ∩ closedBall y₀ r))
    (hK_I : closedBall t₀ r ⊆ I) (k : ℕ) {xk yk : EuclideanSpace ℝ (Fin d)} {tk sk : ℝ}
    (hxkΩ : xk ∈ Ω₁) (hxk_b : ‖xk - x₀‖ < r / 2) (htk_b : |tk - t₀| < r / 2)
    (hykΩ : yk ∈ Ω₂) (hyk_b : ‖yk - y₀‖ < r / 2) (hsk_b : |sk - t₀| < r / 2)
    (hmax_k : ∀ x ∈ Ω₁ ∩ closedBall x₀ r, ∀ t ∈ closedBall t₀ r,
      ∀ y ∈ Ω₂ ∩ closedBall y₀ r, ∀ s ∈ closedBall t₀ r,
      let g : ℝ → ℝ := fun t ↦ δ * Real.sqrt ((t - t₀) ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)
      U x t - V y s - (1 / 2 : ℝ) *
          ⟪A (WithLp.toLp 2 (x - x₀, y - y₀)), WithLp.toLp 2 (x - x₀, y - y₀)⟫_ℝ -
          g t - (((k : ℝ) + 1) / 2) * (t - s) ^ 2 -
          ‖x - x₀‖ ^ 4 - ‖y - y₀‖ ^ 4 - (t - t₀) ^ 4 - (s - t₀) ^ 4 ≤
        U xk tk - V yk sk - (1 / 2 : ℝ) *
          ⟪A (WithLp.toLp 2 (xk - x₀, yk - y₀)), WithLp.toLp 2 (xk - x₀, yk - y₀)⟫_ℝ -
          g tk - (((k : ℝ) + 1) / 2) * (tk - sk) ^ 2 -
          ‖xk - x₀‖ ^ 4 - ‖yk - y₀‖ ^ 4 - (tk - t₀) ^ 4 - (sk - t₀) ^ 4) :
    let E := EuclideanSpace ℝ (Fin d); let εk : ℝ := 1 / ((k : ℝ) + 1)
    let M : ℝ := max (τ + ‖A‖ + 2) (‖A‖ + τ⁻¹ * ‖A‖ ^ 2)
    let g' : ℝ → ℝ := fun t ↦ δ * (t - t₀) / Real.sqrt ((t - t₀) ^ 2 + εk ^ 2)
    let qx : E → ℝ := fun x ↦ ‖x - x₀‖ ^ 4; let qy : E → ℝ := fun y ↦ ‖y - y₀‖ ^ 4
    ∃ (bk : ℝ) (Xk Yk : E →L[ℝ] E), ‖Xk‖ ≤ M ∧ ‖Yk‖ ≤ M ∧
      (bk + g' tk + 4 * (tk - t₀) ^ 3,
        (WithLp.ofLp (A (WithLp.toLp 2 (xk - x₀, yk - y₀)))).1 + ∇ qx xk,
        Xk + hessianOperator qx xk) ∈ closedParabolicUpperSemijet Ω₁ I U xk tk ∧
      (bk - 4 * (sk - t₀) ^ 3,
        -(WithLp.ofLp (A (WithLp.toLp 2 (xk - x₀, yk - y₀)))).2 - ∇ qy yk,
        Yk - hessianOperator qy yk) ∈ closedParabolicLowerSemijet Ω₂ I V yk sk ∧
      ∀ ξ η : E, -(τ + ‖A‖ + 2 * εk) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤ ⟪Xk ξ, ξ⟫_ℝ - ⟪Yk η, η⟫_ℝ ∧
        ⟪Xk ξ, ξ⟫_ℝ - ⟪Yk η, η⟫_ℝ ≤
          ⟪A (WithLp.toLp 2 (ξ, η)), WithLp.toLp 2 (ξ, η)⟫_ℝ +
            τ⁻¹ * ‖A (WithLp.toLp 2 (ξ, η))‖ ^ 2 := by
  intro E εk M g' qx qy
  let γk : ℝ := (k : ℝ) + 1; let lk : ℝ := εk
  have hγk : 0 < γk := by positivity
  have hlk : 0 < lk := by positivity
  have hlk_le : lk ≤ 1 := div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1) hγk.le
  have hεk_eq : γk * lk ^ 2 = εk := by simp only [γk, lk, εk]; field_simp [hγk.ne']
  let bk : ℝ := γk * (tk - sk)
  let p1k : E := (WithLp.ofLp (A (WithLp.toLp 2 (xk - x₀, yk - y₀)))).1
  let p2k : E := (WithLp.ofLp (A (WithLp.toLp 2 (xk - x₀, yk - y₀)))).2
  let g : ℝ → ℝ := fun t ↦ δ * Real.sqrt ((t - t₀) ^ 2 + εk ^ 2)
  let Uk : E → ℝ → ℝ := fun x t ↦ U x t - g t - qx x - (t - t₀) ^ 4
  let Vk : E → ℝ → ℝ := fun y s ↦ V y s + qy y + (s - t₀) ^ 4
  let Kz : Set (EuclideanSpace ℝ (Option (Fin d))) :=
    {z | spaceTimeSpatial z ∈ Ω₁} ∩ closedBall (spaceTimePack xk 0) (r / 2)
  let Kw : Set (EuclideanSpace ℝ (Option (Fin d))) :=
    {w | spaceTimeSpatial w ∈ Ω₂} ∩ closedBall (spaceTimePack yk 0) (r / 2)
  have hKz_sub := fun z (hz : z ∈ Kz) ↦ spaceTimeBall_sub hlk hlk_le hxk_b htk_b hz
  have hKw_sub := fun w (hw : w ∈ Kw) ↦ spaceTimeBall_sub hlk hlk_le hyk_b hsk_b hw
  let f_ell : Bool → EuclideanSpace ℝ (Option (Fin d)) → ℝ := fun b z ↦
    cond b (Uk (spaceTimeSpatial z) (tk + lk * spaceTimeTime z) - Uk xk tk -
        ⟪p1k, spaceTimeSpatial z - xk⟫_ℝ - (lk * bk) * spaceTimeTime z)
      (-(Vk (spaceTimeSpatial z) (sk + lk * spaceTimeTime z) - Vk yk sk +
        ⟪p2k, spaceTimeSpatial z - yk⟫_ℝ - (lk * bk) * spaceTimeTime z))
  let K_ell : Bool → Set (EuclideanSpace ℝ (Option (Fin d))) := fun b ↦ cond b Kz Kw
  let z₀_ell : Bool → EuclideanSpace ℝ (Option (Fin d)) :=
    fun b ↦ cond b (spaceTimePack xk 0) (spaceTimePack yk 0)
  have husc_res : ∀ {Ω : Set E} {F : E → ℝ → ℝ} {K : Set (EuclideanSpace ℝ (Option (Fin d)))}
      {t l : ℝ} (hF : UpperSemicontinuousOn (Function.uncurry F) (Ω ×ˢ I))
      (hsub : ∀ z ∈ K, spaceTimeSpatial z ∈ Ω ∧ t + l * spaceTimeTime z ∈ I),
      UpperSemicontinuousOn (fun z ↦ F (spaceTimeSpatial z) (t + l * spaceTimeTime z)) K := by
    intro Ω F K t l hF hsub z hz
    have := continuous_spaceTimeSpatial (β := Fin d)
    have := continuous_spaceTimeTime (β := Fin d)
    exact (hF _ (hsub z hz)).comp (g := fun w ↦ (spaceTimeSpatial w, t + l * spaceTimeTime w))
      ((continuous_spaceTimeSpatial.prodMk
        (continuous_const.add (continuous_const.mul continuous_spaceTimeTime))).continuousWithinAt)
      fun z' hz' ↦ hsub z' hz'
  have hf_ell_usc : ∀ b, UpperSemicontinuousOn (f_ell b) (K_ell b) := fun b ↦ by
    have := continuous_spaceTimeSpatial (β := Fin d)
    have := continuous_spaceTimeTime (β := Fin d)
    cases b
    · have := (contDiff_and_grad_hess_quartic_loc y₀).1.continuous
      rw [show f_ell false = fun w ↦ -V (spaceTimeSpatial w) (sk + lk * spaceTimeTime w) +
          -(qy (spaceTimeSpatial w) + (sk + lk * spaceTimeTime w - t₀) ^ 4 - Vk yk sk +
            ⟪p2k, spaceTimeSpatial w - yk⟫_ℝ - (lk * bk) * spaceTimeTime w) by
        ext w; dsimp only [f_ell, Vk, cond]; ring]
      have hV_neg : UpperSemicontinuousOn (Function.uncurry fun y s ↦ -V y s) (Ω₂ ×ˢ I) := hV.neg
      exact (husc_res hV_neg fun w hw ↦ ⟨(hKw_sub w hw).1.1, hK_I (hKw_sub w hw).2⟩).add
        ((show Continuous fun w ↦ -(qy (spaceTimeSpatial w) + (sk + lk * spaceTimeTime w - t₀) ^ 4
          - Vk yk sk + ⟪p2k, spaceTimeSpatial w - yk⟫_ℝ - (lk * bk) * spaceTimeTime w) by
          fun_prop).upperSemicontinuous.upperSemicontinuousOn Kw)
    · have := (contDiff_and_grad_hess_quartic_loc x₀).1.continuous
      have : Continuous g := by unfold g; fun_prop
      rw [show f_ell true = fun z ↦ U (spaceTimeSpatial z) (tk + lk * spaceTimeTime z) +
          -(g (tk + lk * spaceTimeTime z) + qx (spaceTimeSpatial z) +
            (tk + lk * spaceTimeTime z - t₀) ^ 4 + Uk xk tk +
            ⟪p1k, spaceTimeSpatial z - xk⟫_ℝ + (lk * bk) * spaceTimeTime z) by
        ext z; dsimp only [f_ell, Uk, cond]; ring]
      exact (husc_res hU fun z hz ↦ ⟨(hKz_sub z hz).1.1, hK_I (hKz_sub z hz).2⟩).add
        ((show Continuous fun z ↦ -(g (tk + lk * spaceTimeTime z) + qx (spaceTimeSpatial z) +
          (tk + lk * spaceTimeTime z - t₀) ^ 4 + Uk xk tk +
          ⟪p1k, spaceTimeSpatial z - xk⟫_ℝ + (lk * bk) * spaceTimeTime z) by
          fun_prop).upperSemicontinuous.upperSemicontinuousOn Kz)
  obtain ⟨M_ell, hM_cl, hM_lo, hM_hi⟩ := crandallIshii_elliptic_of_quad_bound
    (K := K_ell) (u := f_ell) (x₀ := z₀_ell)
    (Bool.rec (isCompact_spaceTimeBall_inter hK₂ hyk_b) (isCompact_spaceTimeBall_inter hK₁ hxk_b))
    (Bool.rec ⟨by simp [z₀_ell, hykΩ], mem_closedBall_self (half_pos hr).le⟩
      ⟨by simp [z₀_ell, hxkΩ], mem_closedBall_self (half_pos hr).le⟩)
    hf_ell_usc (fun b ↦ by cases b <;> simp [f_ell, z₀_ell])
    ((isSymm_liftSpatialMatrix (boolSpatialMat_props hA).1).add
      ((isSymm_timeCouplingMatrix d).smul εk))
    (inv_pos.mpr hτ)
    (fun z hzK ↦ by
      rw [Fintype.sum_bool]
      exact parabolic_local_quad_bound (Uk := Uk) (Vk := Vk) hA hεk_eq (fun x hx t ht y hy s hs ↦ by
          have hm := hmax_k x hx t ht y hy s hs; dsimp only [Uk, Vk, qx, qy, g] at hm ⊢; linarith)
        (hKz_sub _ (hzK true)) (hKw_sub _ (hzK false)))
  rw [inv_inv] at hM_lo
  let Xk : E →L[ℝ] E := Matrix.toEuclideanCLM (𝕜 := ℝ) (projSpatialMatrix (M_ell true))
  let Yk : E →L[ℝ] E := Matrix.toEuclideanCLM (𝕜 := ℝ) (-projSpatialMatrix (M_ell false))
  have hquad_k := parabolic_local_elliptic_quad hA hlk.le hM_lo hM_hi
  have hjet_Uk : (bk, p1k, Xk) ∈ closedParabolicUpperSemijet Ω₁ I Uk xk tk :=
    closedParabolicUpperSemijet_of_rescaled_elliptic hr hlk hlk_le hxkΩ hxk_b htk_b hK_I
      (hM_cl true)
  have hjet_Vk : (bk, -p2k, Yk) ∈ closedParabolicLowerSemijet Ω₂ I Vk yk sk := by
    have hneg := closedParabolicUpperSemijet_of_rescaled_elliptic
      (U := fun y s ↦ -Vk y s) (p := p2k) (b := -bk) hr hlk hlk_le hykΩ hyk_b hsk_b hK_I
      (by have h := hM_cl false; rwa [show f_ell false = fun w ↦ -Vk (spaceTimeSpatial w)
          (sk + lk * spaceTimeTime w) - (-Vk yk sk) - ⟪p2k, spaceTimeSpatial w - yk⟫_ℝ -
          (lk * -bk) * spaceTimeTime w by ext w; dsimp only [f_ell, cond]; ring] at h)
    rw [mem_closedParabolicLowerSemijet_iff_neg_mem_closedParabolicUpperSemijet, neg_neg,
      show -Yk = Matrix.toEuclideanCLM (𝕜 := ℝ) (projSpatialMatrix (M_ell false)) by
        dsimp only [Yk]; rw [map_neg, neg_neg]]
    exact hneg
  obtain ⟨hXk_op, hYk_op⟩ := opNorm_pair_le_of_quad
    (mem_closedParabolicUpperSemijet_iff.mp hjet_Uk).2.2.1
    (mem_closedParabolicLowerSemijet_iff.mp hjet_Vk).2.2.1 hτ
    ((by linarith : τ + ‖A‖ + 2 * εk ≤ τ + ‖A‖ + 2).trans (le_max_left _ _))
    (le_max_right _ _) hquad_k
  have hpow4 : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ (r - t₀) ^ 4) (4 * (s - t₀) ^ 3) s := fun s ↦ by
    convert (hasDerivAt_pow 4 (s - t₀)).comp s ((hasDerivAt_id s).sub_const t₀) using 1
    · rfl
    · norm_num
  have hjet_U : (bk + g' tk + 4 * (tk - t₀) ^ 3, p1k + ∇ qx xk, Xk + hessianOperator qx xk) ∈
      closedParabolicUpperSemijet Ω₁ I U xk tk := by
    have hg := smooth_abs_props_loc t₀ hδ hlk
    have h1 := mem_closedParabolicUpperSemijet_add_smooth hjet_Uk
      (contDiff_and_grad_hess_quartic_loc x₀).1 (fun s ↦ (hg.2.2.1 s).add (hpow4 s))
      (hg.2.2.2.1.add (by fun_prop))
    simp only [Pi.add_apply] at h1
    rwa [show (fun y s ↦ Uk y s + qx y + (g s + (s - t₀) ^ 4)) = U by
      ext y s; dsimp only [Uk]; ring, ← add_assoc] at h1
  have hjet_V : (bk - 4 * (sk - t₀) ^ 3, -p2k - ∇ qy yk, Yk - hessianOperator qy yk) ∈
      closedParabolicLowerSemijet Ω₂ I V yk sk := by
    have h1 := mem_closedParabolicLowerSemijet_add_smooth (g_x := -qy) hjet_Vk
      (contDiff_and_grad_hess_quartic_loc y₀).1.neg (fun s ↦ (hpow4 s).neg) (by fun_prop)
    have hgn : ∇ (-qy) yk = -∇ qy yk := TauCeti.gradient_neg
    have hhn : hessianOperator (-qy) yk = -hessianOperator qy yk := by
      rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
        show ∇ (-qy) = -(∇ qy) from funext fun _ ↦ TauCeti.gradient_neg, fderiv_neg]
    rwa [hgn, hhn, show (fun y s ↦ Vk y s + (-qy) y + (-fun r ↦ (r - t₀) ^ 4) s) = V by
        ext y s; simp only [Vk, Pi.neg_apply]; ring,
      show bk + -(4 * (sk - t₀) ^ 3) = bk - 4 * (sk - t₀) ^ 3 by ring,
      show -p2k + -∇ qy yk = -p2k - ∇ qy yk by abel,
      show Yk + -hessianOperator qy yk = Yk - hessianOperator qy yk by abel] at h1
  exact ⟨bk, Xk, Yk, hXk_op, hYk_op, hjet_U, hjet_V, hquad_k⟩

private lemma unshift_upper_semijet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Set E} {I : Set ℝ} {u : E → ℝ → ℝ} {x₀ x p px : E} {t₀ t b dψ δ : ℝ} {X : E →L[ℝ] E}
    (h : (b, p, X) ∈ closedParabolicUpperSemijet Ω I
      (fun z s ↦ u z s - ⟪px, z - x₀⟫_ℝ - dψ * (s - t₀) - (δ / 2) * ‖z - x₀‖ ^ 2) x t) :
    (b + dψ, p + px + δ • (x - x₀), X + δ • ContinuousLinearMap.id ℝ E) ∈
      closedParabolicUpperSemijet Ω I u x t := by
  have h2 := (mem_closedParabolicUpperSemijet_add_quad_iff δ x₀).mpr
    ((mem_closedParabolicUpperSemijet_add_affine_iff px x₀ dψ t₀).mpr h)
  rwa [show (fun z s ↦ ((u z s - ⟪px, z - x₀⟫_ℝ - dψ * (s - t₀) - (δ / 2) * ‖z - x₀‖ ^ 2) +
    ⟪px, z - x₀⟫_ℝ + dψ * (s - t₀)) + (δ / 2) * ‖z - x₀‖ ^ 2) = u by ext z s; ring] at h2

private lemma unshift_lower_semijet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Set E} {I : Set ℝ} {v : E → ℝ → ℝ} {y₀ y q py : E} {s b δ : ℝ} {Y : E →L[ℝ] E}
    (h : (b, q, Y) ∈ closedParabolicLowerSemijet Ω I
      (fun w r ↦ v w r + ⟪py, w - y₀⟫_ℝ + (δ / 2) * ‖w - y₀‖ ^ 2) y s) :
    (b, q - py - δ • (y - y₀), Y - δ • ContinuousLinearMap.id ℝ E) ∈
      closedParabolicLowerSemijet Ω I v y s := by
  have h1 := (mem_closedParabolicLowerSemijet_add_affine_iff (-py) y₀ 0 0).mpr h
  rw [add_zero] at h1
  have h2 := (mem_closedParabolicLowerSemijet_add_quad_iff (-δ) y₀).mpr h1
  rw [show (fun w r ↦ ((v w r + ⟪py, w - y₀⟫_ℝ + (δ / 2) * ‖w - y₀‖ ^ 2) +
    ⟪-py, w - y₀⟫_ℝ + 0 * (r - 0)) + (-δ / 2) * ‖w - y₀‖ ^ 2) = v by
      ext w r; simp only [inner_neg_left]; ring] at h2
  simpa only [neg_smul, ← sub_eq_add_neg] using h2

private lemma ev_ball_lt {α : Type*} [PseudoMetricSpace α] {f : ℕ → α} {a : α} {ε : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hε : 0 < ε) : ∀ᶠ j in atTop, dist (f j) a < ε :=
  (hf.eventually (ball_mem_nhds a hε)).mono fun _ ↦ mem_ball.mp

/-- Localized `δ`-step parabolic Crandall–Ishii theorem on sums over compact spatial cylinders
`Ω₁ ∩ closedBall x₀ r`, `Ω₂ ∩ closedBall y₀ r`, and `closedBall t₀ r ⊆ I` under Condition (8.5). -/
theorem parabolic_crandall_ishii_delta {d : ℕ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))} {I : Set ℝ} {u v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu : UpperSemicontinuousOn (Function.uncurry u) (Ω₁ ×ˢ I))
    (hv : LowerSemicontinuousOn (Function.uncurry v) (Ω₂ ×ˢ I))
    {A : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hA : A.IsSymmetric) {px py : EuclideanSpace ℝ (Fin d)} {dψ τ δ r r₁ r₂ C₁ C₂ : ℝ}
    (hτ : 0 < τ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 < r) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {x₀ y₀ : EuclideanSpace ℝ (Fin d)} {t₀ : ℝ} (hx₀ : x₀ ∈ Ω₁) (hy₀ : y₀ ∈ Ω₂)
    (hK₁ : IsCompact (Ω₁ ∩ closedBall x₀ r)) (hK₂ : IsCompact (Ω₂ ∩ closedBall y₀ r))
    (hK_I : closedBall t₀ r ⊆ I)
    (hbd_u : ParabolicTimeUpperJetBound Ω₁ I u x₀ t₀ px r₁
      (max (τ + ‖A‖ + 2) (‖A‖ + τ⁻¹ * ‖A‖ ^ 2) + 2) C₁)
    (hbd_v : ParabolicTimeLowerJetBound Ω₂ I v y₀ t₀ (-py) r₂
      (max (τ + ‖A‖ + 2) (‖A‖ + τ⁻¹ * ‖A‖ ^ 2) + 2) C₂)
    (hmax : ∀ x ∈ Ω₁ ∩ closedBall x₀ r, ∀ y ∈ Ω₂ ∩ closedBall y₀ r, ∀ t ∈ closedBall t₀ r,
      u x t - v y t - ⟪px, x - x₀⟫_ℝ - ⟪py, y - y₀⟫_ℝ - dψ * (t - t₀) -
          (1 / 2 : ℝ) * ⟪A (WithLp.toLp 2 (x - x₀, y - y₀)), WithLp.toLp 2 (x - x₀, y - y₀)⟫_ℝ -
          (δ / 2) * (‖x - x₀‖ ^ 2 + ‖y - y₀‖ ^ 2) - δ * |t - t₀| ≤ u x₀ t₀ - v y₀ t₀) :
    let E := EuclideanSpace ℝ (Fin d)
    let M : ℝ := max (τ + ‖A‖ + 2) (‖A‖ + τ⁻¹ * ‖A‖ ^ 2)
    let B_bd : ℝ := max (-(C₂ - 1)) (C₁ - dψ + 2)
    ∃ (b d_t : ℝ) (X Y : E →L[ℝ] E),
      |d_t| ≤ δ ∧ |b| ≤ B_bd ∧ ‖X‖ ≤ M ∧ ‖Y‖ ≤ M ∧
      (b + d_t + dψ, px, X + δ • ContinuousLinearMap.id ℝ E) ∈
        closedParabolicUpperSemijet Ω₁ I u x₀ t₀ ∧
      (b, -py, Y - δ • ContinuousLinearMap.id ℝ E) ∈
        closedParabolicLowerSemijet Ω₂ I v y₀ t₀ ∧
      ∀ ξ η : E, -(τ + ‖A‖) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤ ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ∧
        ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ≤ ⟪A (WithLp.toLp 2 (ξ, η)), WithLp.toLp 2 (ξ, η)⟫_ℝ +
          τ⁻¹ * ‖A (WithLp.toLp 2 (ξ, η))‖ ^ 2 := by
  intro E M B_bd
  let U : E → ℝ → ℝ := fun x t ↦ u x t - ⟪px, x - x₀⟫_ℝ - dψ * (t - t₀) - (δ / 2) * ‖x - x₀‖ ^ 2
  let V : E → ℝ → ℝ := fun y s ↦ v y s + ⟪py, y - y₀⟫_ℝ + (δ / 2) * ‖y - y₀‖ ^ 2
  have hU_usc : UpperSemicontinuousOn (Function.uncurry U) (Ω₁ ×ˢ I) := by
    rw [show Function.uncurry U = fun z : E × ℝ ↦ Function.uncurry u z +
        -(⟪px, z.1 - x₀⟫_ℝ + dψ * (z.2 - t₀) + (δ / 2) * ‖z.1 - x₀‖ ^ 2) by
      ext z; dsimp only [Function.uncurry, U]; ring]
    exact hu.add ((show Continuous fun z : E × ℝ ↦
      -(⟪px, z.1 - x₀⟫_ℝ + dψ * (z.2 - t₀) + (δ / 2) * ‖z.1 - x₀‖ ^ 2) by
        fun_prop).upperSemicontinuous.upperSemicontinuousOn _)
  have hV_lsc : LowerSemicontinuousOn (Function.uncurry V) (Ω₂ ×ˢ I) := by
    rw [show Function.uncurry V = fun z : E × ℝ ↦ Function.uncurry v z +
        (⟪py, z.1 - y₀⟫_ℝ + (δ / 2) * ‖z.1 - y₀‖ ^ 2) by
      ext z; dsimp only [Function.uncurry, V]; ring]
    exact hv.add ((show Continuous fun z : E × ℝ ↦
      ⟪py, z.1 - y₀⟫_ℝ + (δ / 2) * ‖z.1 - y₀‖ ^ 2 by
        fun_prop).lowerSemicontinuous.lowerSemicontinuousOn _)
  have hmax_UV : ∀ x ∈ Ω₁ ∩ closedBall x₀ r, ∀ y ∈ Ω₂ ∩ closedBall y₀ r, ∀ t ∈ closedBall t₀ r,
      U x t - V y t - (1 / 2 : ℝ) *
          ⟪A (WithLp.toLp 2 (x - x₀, y - y₀)), WithLp.toLp 2 (x - x₀, y - y₀)⟫_ℝ -
          δ * |t - t₀| ≤ U x₀ t₀ - V y₀ t₀ := fun x hx y hy t ht ↦ by
    have hm := hmax x hx y hy t ht
    simp only [U, V, sub_self, inner_zero_right, mul_zero, norm_zero, zero_pow two_ne_zero,
      sub_zero, add_zero] at hm ⊢; linarith only [hm]
  let K : Set ((E × ℝ) × (E × ℝ)) :=
    ((Ω₁ ∩ closedBall x₀ r) ×ˢ closedBall t₀ r) ×ˢ ((Ω₂ ∩ closedBall y₀ r) ×ˢ closedBall t₀ r)
  have h0mem : ((x₀, t₀), (y₀, t₀)) ∈ K :=
    ⟨⟨⟨hx₀, mem_closedBall_self hr.le⟩, mem_closedBall_self hr.le⟩,
     ⟨⟨hy₀, mem_closedBall_self hr.le⟩, mem_closedBall_self hr.le⟩⟩
  have hK_comp : IsCompact K :=
    (hK₁.prod (isCompact_closedBall t₀ r)).prod (hK₂.prod (isCompact_closedBall t₀ r))
  let g : ℕ → ℝ → ℝ := fun k t ↦ δ * Real.sqrt ((t - t₀) ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)
  let g' : ℕ → ℝ → ℝ := fun k t ↦ δ * (t - t₀) / Real.sqrt ((t - t₀) ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)
  let qx : E → ℝ := fun x ↦ ‖x - x₀‖ ^ 4; let qy : E → ℝ := fun y ↦ ‖y - y₀‖ ^ 4
  have hqx_p := contDiff_and_grad_hess_quartic_loc x₀
  have hqy_p := contDiff_and_grad_hess_quartic_loc y₀
  let Ψ₀ : ((E × ℝ) × (E × ℝ)) → ℝ := fun p ↦ U p.1.1 p.1.2 - V p.2.1 p.2.2 -
    (1 / 2 : ℝ) * ⟪A (WithLp.toLp 2 (p.1.1 - x₀, p.2.1 - y₀)),
      WithLp.toLp 2 (p.1.1 - x₀, p.2.1 - y₀)⟫_ℝ
  have hQ_c : Continuous (fun p : (E × ℝ) × (E × ℝ) ↦ (1 / 2 : ℝ) *
      ⟪A (WithLp.toLp 2 (p.1.1 - x₀, p.2.1 - y₀)),
        WithLp.toLp 2 (p.1.1 - x₀, p.2.1 - y₀)⟫_ℝ) := by fun_prop
  have hΨ₀_usc : UpperSemicontinuousOn Ψ₀ K := by
    rw [show Ψ₀ = fun p ↦ U p.1.1 p.1.2 + -V p.2.1 p.2.2 + -((1 / 2 : ℝ) *
        ⟪A (WithLp.toLp 2 (p.1.1 - x₀, p.2.1 - y₀)), WithLp.toLp 2 (p.1.1 - x₀, p.2.1 - y₀)⟫_ℝ) by
      ext p; dsimp only [Ψ₀]; ring]
    have h1 : UpperSemicontinuousOn (fun p : (E × ℝ) × (E × ℝ) ↦ U p.1.1 p.1.2) K :=
      fun p hp ↦ (hU_usc p.1 ⟨hp.1.1.1, hK_I hp.1.2⟩).comp continuous_fst.continuousWithinAt
        fun _ hq ↦ ⟨hq.1.1.1, hK_I hq.1.2⟩
    have h2 : UpperSemicontinuousOn (fun p : (E × ℝ) × (E × ℝ) ↦ -V p.2.1 p.2.2) K :=
      fun p hp ↦ (hV_lsc.neg p.2 ⟨hp.2.1.1, hK_I hp.2.2⟩).comp continuous_snd.continuousWithinAt
        fun _ hq ↦ ⟨hq.2.1.1, hK_I hq.2.2⟩
    exact (h1.add h2).add (hQ_c.neg.upperSemicontinuous.upperSemicontinuousOn K)
  let Ψ : ℕ → ((E × ℝ) × (E × ℝ)) → ℝ := fun k p ↦ Ψ₀ p - g k p.1.2 -
    (((k : ℝ) + 1) / 2) * (p.1.2 - p.2.2) ^ 2 - qx p.1.1 - qy p.2.1 -
    (p.1.2 - t₀) ^ 4 - (p.2.2 - t₀) ^ 4
  have hmax_ex : ∀ k : ℕ, ∃ p ∈ K, ∀ q ∈ K, Ψ k q ≤ Ψ k p := fun k ↦ by
    have := hqx_p.1.continuous; have := hqy_p.1.continuous
    have : Continuous (g k) := by dsimp only [g]; fun_prop
    have hΨ_usc : UpperSemicontinuousOn (Ψ k) K := by
      rw [show Ψ k = fun p ↦ Ψ₀ p + -(g k p.1.2 + (((k : ℝ) + 1) / 2) * (p.1.2 - p.2.2) ^ 2 +
          qx p.1.1 + qy p.2.1 + (p.1.2 - t₀) ^ 4 + (p.2.2 - t₀) ^ 4) by
        ext p; dsimp only [Ψ]; ring]
      exact hΨ₀_usc.add ((show Continuous fun p : (E × ℝ) × (E × ℝ) ↦
        -(g k p.1.2 + (((k : ℝ) + 1) / 2) * (p.1.2 - p.2.2) ^ 2 + qx p.1.1 + qy p.2.1 +
          (p.1.2 - t₀) ^ 4 + (p.2.2 - t₀) ^ 4) by
            fun_prop).upperSemicontinuous.upperSemicontinuousOn K)
    obtain ⟨p, hp, hpm⟩ := hΨ_usc.exists_isMaxOn ⟨((x₀, t₀), (y₀, t₀)), h0mem⟩ hK_comp
    exact ⟨p, hp, fun q hq ↦ hpm hq⟩
  choose ps hps_mem hps_max using hmax_ex
  obtain ⟨⟨⟨xb, tb⟩, ⟨yb, sb⟩⟩, hzw_mem, σ, hσ_mono, hσ_lim⟩ := hK_comp.tendsto_subseq hps_mem
  obtain ⟨p₀, -, hC₀⟩ := hΨ₀_usc.exists_isMaxOn ⟨((x₀, t₀), (y₀, t₀)), h0mem⟩ hK_comp
  have hΨ_at0 : ∀ k, Ψ k ((x₀, t₀), (y₀, t₀)) = U x₀ t₀ - V y₀ t₀ - δ * (1 / ((k : ℝ) + 1)) :=
    fun k ↦ by
      have hg0 := (smooth_abs_props_loc t₀ hδ (by positivity : 0 < 1 / ((k : ℝ) + 1))).1
      have h00 : WithLp.toLp 2 ((0 : E), (0 : E)) = 0 := WithLp.ofLp_injective 2 rfl
      simp only [Ψ, Ψ₀, qx, qy, g, sub_self, norm_zero, zero_pow (by norm_num : 4 ≠ 0),
        zero_pow two_ne_zero, h00, map_zero, inner_zero_left, mul_zero, sub_zero]
      rw [← zero_pow two_ne_zero, ← sub_self t₀, hg0]
  have hts0 : tb = sb := by
    have hts_sq : ∀ j, ((ps (σ j)).1.2 - (ps (σ j)).2.2) ^ 2 ≤
        2 * (Ψ₀ p₀ - (U x₀ t₀ - V y₀ t₀) + δ) / ((σ j : ℝ) + 1) := fun j ↦ by
      have hle := hps_max (σ j) ((x₀, t₀), (y₀, t₀)) h0mem; rw [hΨ_at0] at hle
      have hC : Ψ₀ (ps (σ j)) ≤ Ψ₀ p₀ := hC₀ (hps_mem (σ j))
      have hg_nn : 0 ≤ g (σ j) (ps (σ j)).1.2 := mul_nonneg hδ.le (Real.sqrt_nonneg _)
      have hδ_le : δ * (1 / ((σ j : ℝ) + 1)) ≤ δ :=
        mul_le_of_le_one_right hδ.le (div_le_one_of_le₀ (by linarith) (by positivity))
      simp only [Ψ, qx, qy] at hle
      have hmul : (((σ j : ℝ) + 1) / 2) * ((ps (σ j)).1.2 - (ps (σ j)).2.2) ^ 2 ≤
          Ψ₀ p₀ - (U x₀ t₀ - V y₀ t₀) + δ := by
        nlinarith [pow_nonneg (norm_nonneg ((ps (σ j)).1.1 - x₀)) 4,
          pow_nonneg (norm_nonneg ((ps (σ j)).2.1 - y₀)) 4,
          show 0 ≤ ((ps (σ j)).1.2 - t₀) ^ 4 by positivity,
          show 0 ≤ ((ps (σ j)).2.2 - t₀) ^ 4 by positivity]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (σ j : ℝ) + 1)]; linarith
    exact sub_eq_zero.mp <| sq_eq_zero_iff.mp <| le_antisymm
      (le_of_tendsto_of_tendsto ((((continuous_snd.comp continuous_fst).sub
        (continuous_snd.comp continuous_snd)).pow 2).tendsto _ |>.comp hσ_lim)
        (by simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.comp
          hσ_mono.tendsto_atTop).const_mul (2 * (Ψ₀ p₀ - (U x₀ t₀ - V y₀ t₀) + δ)))
        (.of_forall hts_sq)) (sq_nonneg _)
  have hpow0 : ∀ {a : ℝ}, a ^ 4 ≤ 0 → a = 0 := fun h ↦
    eq_zero_of_pow_eq_zero (n := 4) (le_antisymm h (by positivity))
  have hxb_eq : xb = x₀ ∧ yb = y₀ ∧ tb = t₀ ∧ sb = t₀ := by
    let fcont : (E × ℝ) × (E × ℝ) → ℝ := fun p ↦ (1 / 2 : ℝ) *
        ⟪A (WithLp.toLp 2 (p.1.1 - x₀, p.2.1 - y₀)), WithLp.toLp 2 (p.1.1 - x₀, p.2.1 - y₀)⟫_ℝ +
      δ * |p.1.2 - t₀| + qx p.1.1 + qy p.2.1 + (p.1.2 - t₀) ^ 4 + (p.2.2 - t₀) ^ 4
    have hcont_part : Continuous fcont := by
      have := hqx_p.1.continuous; have := hqy_p.1.continuous; fun_prop
    have hf1 : Tendsto (fun j ↦ (ps (σ j)).1) atTop (𝓝[Ω₁ ×ˢ I] (xb, tb)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_fst.tendsto _).comp hσ_lim)
        (.of_forall fun j ↦ ⟨(hps_mem (σ j)).1.1.1, hK_I (hps_mem (σ j)).1.2⟩)
    have hf2 : Tendsto (fun j ↦ (ps (σ j)).2) atTop (𝓝[Ω₂ ×ˢ I] (yb, sb)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_snd.tendsto _).comp hσ_lim)
        (.of_forall fun j ↦ ⟨(hps_mem (σ j)).2.1.1, hK_I (hps_mem (σ j)).2.2⟩)
    have hlim_ineq : U x₀ t₀ - V y₀ t₀ ≤ Ψ₀ ((xb, tb), (yb, sb)) - δ * |tb - t₀| -
        qx xb - qy yb - (tb - t₀) ^ 4 - (sb - t₀) ^ 4 := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hδ_t : Tendsto (fun j ↦ δ * (1 / ((σ j : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ_mono.tendsto_atTop).const_mul δ
      obtain ⟨j, hU_j, hV_j, hδ_j, hQ_j⟩ :=
        ((hf1.eventually (hU_usc (xb, tb) ⟨hzw_mem.1.1.1, hK_I hzw_mem.1.2⟩ (U xb tb + ε / 4)
            (by dsimp only [Function.uncurry]; linarith))).and
        ((hf2.eventually (hV_lsc (yb, sb) ⟨hzw_mem.2.1.1, hK_I hzw_mem.2.2⟩ (V yb sb - ε / 4)
            (by dsimp only [Function.uncurry]; linarith))).and
        ((hδ_t.eventually (Iio_mem_nhds (by positivity : 0 < ε / 4))).and
        (((hcont_part.tendsto ((xb, tb), (yb, sb))).comp hσ_lim).eventually
          (Ioi_mem_nhds (sub_lt_self (fcont ((xb, tb), (yb, sb)))
            (by positivity : 0 < ε / 4))))))).exists
      have hm := hps_max (σ j) ((x₀, t₀), (y₀, t₀)) h0mem; rw [hΨ_at0] at hm
      have hg_ge := (smooth_abs_props_loc t₀ hδ (by positivity : 0 < 1 / ((σ j : ℝ) + 1))).2.1
        (ps (σ j)).1.2
      dsimp only [Function.uncurry, Function.comp_apply, Ψ, Ψ₀, g, fcont] at hm hU_j hV_j hQ_j ⊢
      linarith [show 0 ≤ (((σ j : ℝ) + 1) / 2) * ((ps (σ j)).1.2 - (ps (σ j)).2.2) ^ 2 by
        positivity]
    have hmb := hmax_UV xb hzw_mem.1.1 yb hzw_mem.2.1 tb hzw_mem.1.2
    rw [hts0] at hmb hlim_ineq; dsimp only [Ψ₀] at hlim_ineq; simp only [qx, qy] at hlim_ineq
    have h4 : ‖xb - x₀‖ ^ 4 + ‖yb - y₀‖ ^ 4 + 2 * (sb - t₀) ^ 4 ≤ 0 := by linarith
    have : 0 ≤ ‖xb - x₀‖ ^ 4 := by positivity
    have : 0 ≤ ‖yb - y₀‖ ^ 4 := by positivity
    have : 0 ≤ (sb - t₀) ^ 4 := by positivity
    exact ⟨sub_eq_zero.mp <| norm_eq_zero.mp <| hpow0 (by linarith),
      sub_eq_zero.mp <| norm_eq_zero.mp <| hpow0 (by linarith),
      hts0.trans (sub_eq_zero.mp <| hpow0 (by linarith)), sub_eq_zero.mp <| hpow0 (by linarith)⟩
  rcases hxb_eq with ⟨hxb, hyb, htb, hsb⟩
  let xσ (j : ℕ) := (ps (σ j)).1.1; let tσ (j : ℕ) := (ps (σ j)).1.2
  let yσ (j : ℕ) := (ps (σ j)).2.1; let sσ (j : ℕ) := (ps (σ j)).2.2
  let dA (k : ℕ) := A (WithLp.toLp 2 ((ps k).1.1 - x₀, (ps k).2.1 - y₀))
  have hfst_lim : Tendsto (fun j ↦ (ps (σ j)).1) atTop (𝓝 (x₀, t₀)) :=
    hxb ▸ htb ▸ ((continuous_fst.tendsto _).comp hσ_lim)
  have hsnd_lim : Tendsto (fun j ↦ (ps (σ j)).2) atTop (𝓝 (y₀, t₀)) :=
    hyb ▸ hsb ▸ ((continuous_snd.tendsto _).comp hσ_lim)
  have herr_lim : Tendsto (fun j ↦ δ * (1 / ((σ j : ℝ) + 1)) -
      (1 / 2 : ℝ) * ⟪dA (σ j), WithLp.toLp 2 (xσ j - x₀, yσ j - y₀)⟫_ℝ) atTop (𝓝 0) := by
    have hQ0 : (1 / 2 : ℝ) * ⟪A (WithLp.toLp 2 (x₀ - x₀, y₀ - y₀)),
        WithLp.toLp 2 (x₀ - x₀, y₀ - y₀)⟫_ℝ = 0 := by
      rw [show WithLp.toLp 2 (x₀ - x₀, y₀ - y₀) = (0 : WithLp 2 (E × E)) from
        WithLp.ofLp_injective 2 (by simp), map_zero, inner_zero_left, mul_zero]
    simpa [dA, xσ, yσ, hQ0] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ_mono.tendsto_atTop).const_mul δ).sub
        ((hQ_c.tendsto ((x₀, t₀), (y₀, t₀))).comp (hfst_lim.prodMk_nhds hsnd_lim))
  obtain ⟨hU_tendsto, hV_tendsto⟩ := tendsto_of_usc_lsc_squeeze hU_usc hV_lsc
    ⟨hx₀, hK_I (mem_closedBall_self hr.le)⟩ ⟨hy₀, hK_I (mem_closedBall_self hr.le)⟩
    (fun j ↦ ⟨(hps_mem (σ j)).1.1.1, hK_I (hps_mem (σ j)).1.2⟩)
    (fun j ↦ ⟨(hps_mem (σ j)).2.1.1, hK_I (hps_mem (σ j)).2.2⟩)
    hfst_lim hsnd_lim herr_lim fun j ↦ by
      have hle := hps_max (σ j) ((x₀, t₀), (y₀, t₀)) h0mem; rw [hΨ_at0] at hle
      have : 0 ≤ g (σ j) (ps (σ j)).1.2 := mul_nonneg hδ.le (Real.sqrt_nonneg _)
      have : 0 ≤ g (σ j) (ps (σ j)).1.2 +
          (((σ j : ℝ) + 1) / 2) * ((ps (σ j)).1.2 - (ps (σ j)).2.2) ^ 2 + qx (ps (σ j)).1.1 +
          qy (ps (σ j)).2.1 + ((ps (σ j)).1.2 - t₀) ^ 4 + ((ps (σ j)).2.2 - t₀) ^ 4 := by
        positivity
      simp only [Ψ, Ψ₀] at hle; dsimp only [Function.uncurry]; linarith
  dsimp only [Function.uncurry] at hU_tendsto hV_tendsto
  have hx_tendsto : Tendsto xσ atTop (𝓝 x₀) := (continuous_fst.tendsto (x₀, t₀)).comp hfst_lim
  have ht_tendsto : Tendsto tσ atTop (𝓝 t₀) := (continuous_snd.tendsto (x₀, t₀)).comp hfst_lim
  have hy_tendsto : Tendsto yσ atTop (𝓝 y₀) := (continuous_fst.tendsto (y₀, t₀)).comp hsnd_lim
  have hs_tendsto : Tendsto sσ atTop (𝓝 t₀) := (continuous_snd.tendsto (y₀, t₀)).comp hsnd_lim
  have hu_tendsto : Tendsto (fun j ↦ u (xσ j) (tσ j)) atTop (𝓝 (u x₀ t₀)) := by
    simpa only [U, sub_self, inner_zero_right, mul_zero, norm_zero, zero_pow two_ne_zero,
      sub_zero, add_zero, sub_add_cancel] using (hU_tendsto.add
      (((show Continuous fun p : E × ℝ ↦ ⟪px, p.1 - x₀⟫_ℝ + dψ * (p.2 - t₀) +
        (δ / 2) * ‖p.1 - x₀‖ ^ 2 by fun_prop).tendsto (x₀, t₀)).comp hfst_lim)).congr fun j ↦ by
      dsimp only [Function.comp_apply, U, xσ, tσ]; ring
  have hv_tendsto : Tendsto (fun j ↦ v (yσ j) (sσ j)) atTop (𝓝 (v y₀ t₀)) := by
    simpa only [V, sub_self, inner_zero_right, mul_zero, norm_zero, zero_pow two_ne_zero,
      add_zero, sub_zero, add_sub_cancel_right] using (hV_tendsto.sub
      (((show Continuous fun p : E × ℝ ↦ ⟪py, p.1 - y₀⟫_ℝ + (δ / 2) * ‖p.1 - y₀‖ ^ 2 by
        fun_prop).tendsto (y₀, t₀)).comp hsnd_lim)).congr fun j ↦ by
      dsimp only [Function.comp_apply, V, yσ, sσ]; ring
  have hA_lim : Tendsto (fun j ↦ dA (σ j)) atTop (𝓝 0) := by
    have h0 : A (WithLp.toLp 2 (x₀ - x₀, y₀ - y₀)) = 0 := by
      rw [show WithLp.toLp 2 (x₀ - x₀, y₀ - y₀) = (0 : WithLp 2 (E × E)) from
        WithLp.ofLp_injective 2 (by simp), map_zero]
    rw [← h0]
    exact (A.continuous.tendsto _).comp
      (((WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.continuous.tendsto _).comp
        ((hx_tendsto.sub tendsto_const_nhds).prodMk_nhds (hy_tendsto.sub tendsto_const_nhds)))
  have hA1_lim : Tendsto (fun j ↦ (WithLp.ofLp (dA (σ j))).1) atTop (𝓝 0) :=
    ((continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E E).continuous).tendsto 0).comp
      hA_lim
  have hA2_lim : Tendsto (fun j ↦ (WithLp.ofLp (dA (σ j))).2) atTop (𝓝 0) :=
    ((continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E E).continuous).tendsto 0).comp
      hA_lim
  have hp1_tendsto : Tendsto (fun j ↦ (WithLp.ofLp (dA (σ j))).1 + ∇ qx (xσ j) +
      δ • (xσ j - x₀)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, smul_zero, add_zero, hqx_p.2.1] using
      (hA1_lim.add (((hqx_p.1.continuous_gradient (by norm_num)).tendsto x₀).comp
        hx_tendsto)).add
        ((tendsto_const_nhds (x := δ)).smul (hx_tendsto.sub (tendsto_const_nhds (x := x₀))))
  have hp2_tendsto : Tendsto (fun j ↦ -(WithLp.ofLp (dA (σ j))).2 - ∇ qy (yσ j) -
      δ • (yσ j - y₀)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, neg_zero, sub_self, smul_zero, sub_zero, hqy_p.2.1] using
      (hA2_lim.neg.sub (((hqy_p.1.continuous_gradient (by norm_num)).tendsto y₀).comp
        hy_tendsto)).sub
        ((tendsto_const_nhds (x := δ)).smul (hy_tendsto.sub (tendsto_const_nhds (x := y₀))))
  have hqx_h_tendsto : Tendsto (fun j ↦ hessianOperator qx (xσ j)) atTop (𝓝 0) :=
    hqx_p.2.2 ▸ ((hqx_p.1.contDiff_hessianOperator (m := 0) (by norm_num)).continuous.tendsto
      x₀).comp hx_tendsto
  have hqy_h_tendsto : Tendsto (fun j ↦ hessianOperator qy (yσ j)) atTop (𝓝 0) :=
    hqy_p.2.2 ▸ ((hqy_p.1.contDiff_hessianOperator (m := 0) (by norm_num)).continuous.tendsto
      y₀).comp hy_tendsto
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp
    ((ev_ball_lt hx_tendsto (by positivity : 0 < min (r / 2) (r₁ / 2))).and
    ((ev_ball_lt ht_tendsto (by positivity : 0 < min (r / 2) (min (r₁ / 2) (1 / 4)))).and
    ((ev_ball_lt hy_tendsto (by positivity : 0 < min (r / 2) (r₂ / 2))).and
    ((ev_ball_lt hs_tendsto (by positivity : 0 < min (r / 2) (min (r₂ / 2) (1 / 4)))).and
    ((ev_ball_lt hu_tendsto (half_pos hr₁)).and ((ev_ball_lt hv_tendsto (half_pos hr₂)).and
    ((ev_ball_lt hp1_tendsto (half_pos hr₁)).and ((ev_ball_lt hp2_tendsto (half_pos hr₂)).and
    ((ev_ball_lt hqx_h_tendsto (by norm_num : (0 : ℝ) < 1 / 2)).and
     (ev_ball_lt hqy_h_tendsto (by norm_num : (0 : ℝ) < 1 / 2)))))))))))
  have hid_n : ‖δ • ContinuousLinearMap.id ℝ E‖ ≤ 1 :=
    (norm_smul δ _).le.trans <| (mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp)).trans
      (by simpa [Real.norm_of_nonneg hδ.le] using hδ1)
  have hstep : ∀ m : ℕ,
      let j := m + J₀; let k := σ j
      ∃ (bk : ℝ) (Xk Yk : E →L[ℝ] E),
        |bk| ≤ B_bd ∧ ‖Xk‖ ≤ M ∧ ‖Yk‖ ≤ M ∧
        (bk + g' k (tσ j) + 4 * (tσ j - t₀) ^ 3,
          (WithLp.ofLp (dA k)).1 + ∇ qx (xσ j), Xk + hessianOperator qx (xσ j)) ∈
          closedParabolicUpperSemijet Ω₁ I U (xσ j) (tσ j) ∧
        (bk - 4 * (sσ j - t₀) ^ 3,
          -(WithLp.ofLp (dA k)).2 - ∇ qy (yσ j), Yk - hessianOperator qy (yσ j)) ∈
          closedParabolicLowerSemijet Ω₂ I V (yσ j) (sσ j) ∧
        ∀ ξ η : E, -(τ + ‖A‖ + 2 * (1 / ((k : ℝ) + 1))) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤
            ⟪Xk ξ, ξ⟫_ℝ - ⟪Yk η, η⟫_ℝ ∧
          ⟪Xk ξ, ξ⟫_ℝ - ⟪Yk η, η⟫_ℝ ≤
            ⟪A (WithLp.toLp 2 (ξ, η)), WithLp.toLp 2 (ξ, η)⟫_ℝ +
              τ⁻¹ * ‖A (WithLp.toLp 2 (ξ, η))‖ ^ 2 := fun m ↦ by
    let j := m + J₀; let k := σ j
    rcases hJ₀ j (Nat.le_add_left J₀ m) with
      ⟨hx_e, ht_e, hy_e, hs_e, hu_e, hv_e, hp1_e, hp2_e, hqx_e, hqy_e⟩
    rw [dist_eq_norm] at hx_e hy_e; rw [Real.dist_eq] at ht_e hs_e hu_e hv_e
    rw [dist_zero_right] at hp1_e hp2_e hqx_e hqy_e
    obtain ⟨bk, Xk, Yk, hXk_b, hYk_b, hjet_U, hjet_V, hquad_k⟩ :=
      parabolic_local_step hU_usc hV_lsc hA hτ hδ hr hK₁ hK₂ hK_I k
        (hps_mem k).1.1.1 (hx_e.trans_le (min_le_left _ _)) (ht_e.trans_le (min_le_left _ _))
        (hps_mem k).2.1.1 (hy_e.trans_le (min_le_left _ _)) (hs_e.trans_le (min_le_left _ _))
        fun x hx t ht y hy s hs ↦ hps_max k ((x, t), (y, s)) ⟨⟨hx, ht⟩, ⟨hy, hs⟩⟩
    have hX_norm : ‖Xk + hessianOperator qx (xσ j) + δ • ContinuousLinearMap.id ℝ E‖ < M + 2 := by
      linarith [norm_add_le (Xk + hessianOperator qx (xσ j)) (δ • ContinuousLinearMap.id ℝ E),
        norm_add_le Xk (hessianOperator qx (xσ j))]
    have hY_norm : ‖Yk - hessianOperator qy (yσ j) - δ • ContinuousLinearMap.id ℝ E‖ < M + 2 := by
      linarith [norm_sub_le (Yk - hessianOperator qy (yσ j)) (δ • ContinuousLinearMap.id ℝ E),
        norm_sub_le Yk (hessianOperator qy (yσ j))]
    have hb_up : (bk + g' k (tσ j) + 4 * (tσ j - t₀) ^ 3) + dψ ≤ C₁ := by
      refine slope_le_of_mem_closedParabolicUpperSemijet hbd_u
        (hx_e.trans_le (min_le_right _ _))
        (ht_e.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        hu_e ?_ hX_norm (unshift_upper_semijet hjet_U)
      rwa [show ((WithLp.ofLp (dA k)).1 + ∇ qx (xσ j) + px + δ • (xσ j - x₀)) - px =
        (WithLp.ofLp (dA k)).1 + ∇ qx (xσ j) + δ • (xσ j - x₀) by abel]
    have hb_lo : C₂ ≤ bk - 4 * (sσ j - t₀) ^ 3 := by
      refine le_slope_of_mem_closedParabolicLowerSemijet hbd_v
        (hy_e.trans_le (min_le_right _ _))
        (hs_e.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        hv_e ?_ hY_norm (unshift_lower_semijet hjet_V)
      rwa [show (-(WithLp.ofLp (dA k)).2 - ∇ qy (yσ j) - py - δ • (yσ j - y₀)) - (-py) =
        -(WithLp.ofLp (dA k)).2 - ∇ qy (yσ j) - δ • (yσ j - y₀) by abel]
    have hg_bd : |g' k (tσ j)| ≤ 1 :=
      ((smooth_abs_props_loc t₀ hδ (by positivity : 0 < 1 / ((k : ℝ) + 1))).2.2.2.2 _).trans hδ1
    have hcub : ∀ t : ℝ, |t - t₀| < 1 / 4 → |4 * (t - t₀) ^ 3| ≤ 1 := fun t ht ↦ by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
      linarith [pow_le_pow_left₀ (abs_nonneg (t - t₀)) ht.le 3]
    have ht_cub := hcub (tσ j) (ht_e.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hs_cub := hcub (sσ j) (hs_e.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hbk_abs : |bk| ≤ B_bd := by
      dsimp only [B_bd]
      exact abs_le.mpr
        ⟨by linarith [(abs_le.mp hs_cub).1, le_max_left (-(C₂ - 1)) (C₁ - dψ + 2)],
         by linarith [(abs_le.mp hg_bd).1, (abs_le.mp ht_cub).1,
           le_max_right (-(C₂ - 1)) (C₁ - dψ + 2)]⟩
    exact ⟨bk, Xk, Yk, hbk_abs, hXk_b, hYk_b, hjet_U, hjet_V, hquad_k⟩
  choose bs Xs Ys hbs_b hXs_b hYs_b hjet_Us hjet_Vs hquad_ms using hstep
  let ds : ℕ → ℝ := fun m ↦ g' (σ (m + J₀)) (tσ (m + J₀))
  have hds_b : ∀ m, |ds m| ≤ δ := fun m ↦
    (smooth_abs_props_loc t₀ hδ (by positivity : 0 < 1 / ((σ (m + J₀) : ℝ) + 1))).2.2.2.2 _
  obtain ⟨⟨⟨b, d_t⟩, ⟨X, Y⟩⟩, hbd_mem, φ, hφ_mono, hφ_lim⟩ :=
    (((isCompact_closedBall (0 : ℝ) B_bd).prod (isCompact_closedBall (0 : ℝ) δ)).prod
      ((isCompact_closedBall (0 : E →L[ℝ] E) M).prod
        (isCompact_closedBall (0 : E →L[ℝ] E) M))).tendsto_subseq
      (x := fun m ↦ ((bs m, ds m), (Xs m, Ys m))) fun m ↦
        ⟨⟨by simpa [mem_closedBall, dist_zero_right] using hbs_b m,
          by simpa [mem_closedBall, dist_zero_right] using hds_b m⟩,
         ⟨by simpa [mem_closedBall, dist_zero_right] using hXs_b m,
          by simpa [mem_closedBall, dist_zero_right] using hYs_b m⟩⟩
  have hb_lim := ((continuous_fst.comp continuous_fst).tendsto _).comp hφ_lim
  have hd_lim := ((continuous_snd.comp continuous_fst).tendsto _).comp hφ_lim
  have hX_lim := ((continuous_fst.comp continuous_snd).tendsto _).comp hφ_lim
  have hY_lim := ((continuous_snd.comp continuous_snd).tendsto _).comp hφ_lim
  have hsub_nat : Tendsto (fun m ↦ φ m + J₀) atTop atTop :=
    (tendsto_add_atTop_nat J₀).comp hφ_mono.tendsto_atTop
  have hb_u : Tendsto (fun m ↦ bs (φ m) + g' (σ (φ m + J₀)) (tσ (φ m + J₀)) +
      4 * (tσ (φ m + J₀) - t₀) ^ 3) atTop (𝓝 (b + d_t)) := by
    simpa [ds] using (hb_lim.add hd_lim).add
      ((((ht_tendsto.comp hsub_nat).sub (tendsto_const_nhds (x := t₀))).pow 3).const_mul 4)
  have hp_u : Tendsto (fun m ↦ (WithLp.ofLp (dA (σ (φ m + J₀)))).1 + ∇ qx (xσ (φ m + J₀)))
      atTop (𝓝 0) := by
    simpa only [hqx_p.2.1, add_zero, Function.comp_apply] using (hA1_lim.comp hsub_nat).add
      (((hqx_p.1.continuous_gradient (by norm_num)).tendsto x₀).comp (hx_tendsto.comp hsub_nat))
  have hb_v : Tendsto (fun m ↦ bs (φ m) - 4 * (sσ (φ m + J₀) - t₀) ^ 3) atTop (𝓝 b) := by
    simpa using hb_lim.sub
      ((((hs_tendsto.comp hsub_nat).sub (tendsto_const_nhds (x := t₀))).pow 3).const_mul 4)
  have hp_v : Tendsto (fun m ↦ -(WithLp.ofLp (dA (σ (φ m + J₀)))).2 - ∇ qy (yσ (φ m + J₀)))
      atTop (𝓝 0) := by
    simpa only [hqy_p.2.1, sub_zero, neg_zero, Function.comp_apply] using
      (hA2_lim.comp hsub_nat).neg.sub
        (((hqy_p.1.continuous_gradient (by norm_num)).tendsto y₀).comp (hy_tendsto.comp hsub_nat))
  have hjet_U0 : (b + d_t, (0 : E), X) ∈ closedParabolicUpperSemijet Ω₁ I U x₀ t₀ :=
    mem_closedParabolicUpperSemijet_of_tendsto hx₀ (hK_I (mem_closedBall_self hr.le))
      (fun m ↦ hjet_Us (φ m)) (hx_tendsto.comp hsub_nat) (ht_tendsto.comp hsub_nat)
      (hU_tendsto.comp hsub_nat) hb_u hp_u (by simpa using hX_lim.add (hqx_h_tendsto.comp hsub_nat))
  have hjet_V0 : (b, (0 : E), Y) ∈ closedParabolicLowerSemijet Ω₂ I V y₀ t₀ :=
    mem_closedParabolicLowerSemijet_of_tendsto hy₀ (hK_I (mem_closedBall_self hr.le))
      (fun m ↦ hjet_Vs (φ m)) (hy_tendsto.comp hsub_nat) (hs_tendsto.comp hsub_nat)
      (hV_tendsto.comp hsub_nat) hb_v hp_v (by simpa using hY_lim.sub (hqy_h_tendsto.comp hsub_nat))
  refine ⟨b, d_t, X, Y, by simpa [mem_closedBall, dist_zero_right] using hbd_mem.1.2,
    by simpa [mem_closedBall, dist_zero_right] using hbd_mem.1.1,
    by simpa [mem_closedBall, dist_zero_right] using hbd_mem.2.1,
    by simpa [mem_closedBall, dist_zero_right] using hbd_mem.2.2,
    by simpa only [zero_add, sub_self, smul_zero, add_zero] using unshift_upper_semijet hjet_U0,
    by simpa only [zero_sub, sub_self, smul_zero, sub_zero] using unshift_lower_semijet hjet_V0,
    fun ξ η ↦ ?_⟩
  have hlim_q : Tendsto (fun m ↦ ⟪Xs (φ m) ξ, ξ⟫_ℝ - ⟪Ys (φ m) η, η⟫_ℝ) atTop
      (𝓝 (⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ)) :=
    ((((ContinuousLinearMap.apply ℝ E ξ).continuous.tendsto X).comp hX_lim).inner
      tendsto_const_nhds).sub
      ((((ContinuousLinearMap.apply ℝ E η).continuous.tendsto Y).comp hY_lim).inner
        tendsto_const_nhds)
  have hlim_l : Tendsto (fun m ↦ -(τ + ‖A‖ + 2 * (1 / ((σ (φ m + J₀) : ℝ) + 1))) *
      (‖ξ‖ ^ 2 + ‖η‖ ^ 2)) atTop (𝓝 (-(τ + ‖A‖) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2))) := by
    have hε0 : Tendsto (fun m ↦ (2 : ℝ) * (1 / ((σ (φ m + J₀) : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (hσ_mono.tendsto_atTop.comp hsub_nat)).const_mul (2 : ℝ)
    simpa only [add_zero] using (((tendsto_const_nhds (x := τ + ‖A‖)).add hε0).neg).mul
      (tendsto_const_nhds (x := ‖ξ‖ ^ 2 + ‖η‖ ^ 2))
  exact ⟨le_of_tendsto_of_tendsto hlim_l hlim_q (.of_forall fun m ↦ (hquad_ms (φ m) ξ η).1),
    le_of_tendsto hlim_q (.of_forall fun m ↦ (hquad_ms (φ m) ξ η).2)⟩

end DeltaStep

end TauCeti.PDE
