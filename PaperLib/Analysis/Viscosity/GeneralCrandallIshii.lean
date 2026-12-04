/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Viscosity.Semijet
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import PaperLib.Analysis.Viscosity.SupConvolution
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient

/-!
# General Symmetric-Operator Elliptic Crandall–Ishii Lemma

The general symmetric-operator elliptic Crandall–Ishii lemma on finite-dimensional real inner
product spaces, producing limiting second-order semijets for continuous functions coupled by an
arbitrary symmetric quadratic form `A` on `WithLp 2 (H × H)`.

## Main declarations

* `TauCeti.PDE.opNorm_le_of_isSymmetric_quad`: polarization bound `‖T‖ ≤ M` for a symmetric
  continuous linear operator `T` with `|⟪T v, v⟫_ℝ| ≤ M * ‖v‖ ^ 2`.
* `TauCeti.PDE.crandall_ishii_general`: general symmetric-operator elliptic Crandall–Ishii lemma
  on any finite-dimensional real inner product space `H`.
* `TauCeti.PDE.witness_crandall_ishii_general_euclidean`: non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open Asymptotics Filter InnerProductSpace MeasureTheory MeasureTheory.Measure Metric Set Topology
open scoped Gradient

namespace TauCeti.PDE

/-! ### Section 1: General Symmetric-Operator Elliptic Crandall–Ishii Lemma -/

section GeneralEllipticCrandallIshii

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma abs_inner_le_opNorm_mul_sq (T : H →L[ℝ] H) (v : H) :
    |⟪T v, v⟫_ℝ| ≤ ‖T‖ * ‖v‖ ^ 2 :=
  (abs_real_inner_le_norm (T v) v).trans <| by
    have := mul_le_mul_of_nonneg_right (T.le_opNorm v) (norm_nonneg v)
    rwa [mul_assoc, ← sq] at this

/-- A symmetric continuous linear operator `T` on a real inner product space satisfying
`|⟪T v, v⟫_ℝ| ≤ M * ‖v‖ ^ 2` for all `v` has operator norm `‖T‖ ≤ M`. -/
lemma opNorm_le_of_isSymmetric_quad {T : H →L[ℝ] H} (hT : T.IsSymmetric)
    {M : ℝ} (hM : 0 ≤ M) (hquad : ∀ v : H, |⟪T v, v⟫_ℝ| ≤ M * ‖v‖ ^ 2) : ‖T‖ ≤ M := by
  have hbilin : ∀ u v : H, |⟪T u, v⟫_ℝ| ≤ (M / 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := fun u v ↦ by
    have hpol : 4 * ⟪T u, v⟫_ℝ = ⟪T (u + v), u + v⟫_ℝ - ⟪T (u - v), u - v⟫_ℝ := by
      have hsym : ⟪T v, u⟫_ℝ = ⟪T u, v⟫_ℝ := (hT v u).trans (real_inner_comm (T u) v)
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, hsym]; ring
    have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    have h1 : 4 * |⟪T u, v⟫_ℝ| ≤ |⟪T (u + v), u + v⟫_ℝ| + |⟪T (u - v), u - v⟫_ℝ| := by
      rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), ← abs_mul, hpol]; exact abs_sub _ _
    have h2 : |⟪T (u + v), u + v⟫_ℝ| + |⟪T (u - v), u - v⟫_ℝ| ≤ 2 * M * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      have := add_le_add (hquad (u + v)) (hquad (u - v)); rw [← mul_add, hpar] at this; linarith
    linarith
  refine ContinuousLinearMap.opNorm_le_bound T hM fun u ↦ ?_
  by_cases hTu : T u = 0
  · rw [hTu, norm_zero]; exact mul_nonneg hM (norm_nonneg u)
  · by_cases hu : u = 0
    · simp [hu]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hTu_pos : 0 < ‖T u‖ := norm_pos_iff.mpr hTu
      set v : H := (‖u‖ / ‖T u‖) • T u
      have hv_norm : ‖v‖ = ‖u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hu_pos hTu_pos),
          div_mul_cancel₀ _ hTu_pos.ne']
      have huv : ⟪T u, v⟫_ℝ = ‖u‖ * ‖T u‖ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hTu_pos.ne']
      have hle := hbilin u v
      rw [huv, hv_norm, abs_of_pos (mul_pos hu_pos hTu_pos)] at hle
      exact le_of_mul_le_mul_left (by linarith : ‖u‖ * ‖T u‖ ≤ ‖u‖ * (M * ‖u‖)) hu_pos

private lemma general_coupling_complete_square {A : H →L[ℝ] H} (hA : A.IsSymmetric)
    {τ : ℝ} (hτ : 0 < τ) (z z' : H) :
    ⟪A z', z'⟫_ℝ - (τ + ‖A‖) * ‖z - z'‖ ^ 2 ≤ ⟪A z, z⟫_ℝ + τ⁻¹ * ‖A z‖ ^ 2 := by
  set h : H := z' - z
  have hsym : ⟪A z, h⟫_ℝ = ⟪A h, z⟫_ℝ := (hA z h).trans (real_inner_comm _ _)
  have hA_exp : ⟪A z', z'⟫_ℝ = ⟪A z, z⟫_ℝ + 2 * ⟪A z, h⟫_ℝ + ⟪A h, h⟫_ℝ := by
    rw [show z' = z + h by simp [h], map_add, inner_add_left, inner_add_right, inner_add_right,
      ← hsym]; ring
  have hAh : ⟪A h, h⟫_ℝ ≤ ‖A‖ * ‖h‖ ^ 2 := (abs_le.mp (abs_inner_le_opNorm_mul_sq A h)).2
  have hcs : 2 * ⟪A z, h⟫_ℝ ≤ τ⁻¹ * ‖A z‖ ^ 2 + τ * ‖h‖ ^ 2 := by
    have hsq : 0 ≤ ‖τ⁻¹ • A z - h‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ),
      real_inner_smul_left] at hsq
    have hmul := mul_nonneg hτ.le hsq
    have h1 : τ * (τ⁻¹ * ‖A z‖) ^ 2 = τ⁻¹ * ‖A z‖ ^ 2 := by field_simp [hτ.ne']
    have h2 : τ * (2 * (τ⁻¹ * ⟪A z, h⟫_ℝ)) = 2 * ⟪A z, h⟫_ℝ := by field_simp [hτ.ne']
    linarith
  rw [norm_sub_rev z z']; linarith

private lemma convexOn_sub_symm_quad {B : H →L[ℝ] H} (hB : B.IsSymmetric) {C : ℝ} (hBC : ‖B‖ ≤ C)
    (z₀ : H) :
    ConvexOn ℝ univ (fun z : H ↦ (C / 2) * ‖z‖ ^ 2 - (1 / 2 : ℝ) * ⟪B (z - z₀), z - z₀⟫_ℝ) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  set w : H := a • z₁ + b • z₂; set u₁ : H := z₁ - z₀; set u₂ : H := z₂ - z₀
  set S : H →L[ℝ] H := C • ContinuousLinearMap.id ℝ H - B
  have hS : S.IsSymmetric := by
    simpa [S, ContinuousLinearMap.toLinearMap_sub] using
      (show (C • ContinuousLinearMap.id ℝ H).IsSymmetric from fun _ _ ↦ by
        simp [real_inner_smul_left, real_inner_smul_right]).sub hB
  have hSeval : ∀ v : H, ⟪S v, v⟫_ℝ = C * ‖v‖ ^ 2 - ⟪B v, v⟫_ℝ := fun v ↦ by
    rw [show S v = C • v - B v from rfl, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  have hSpos : ∀ v : H, 0 ≤ ⟪S v, v⟫_ℝ := fun v ↦ by
    rw [hSeval]; nlinarith [(abs_le.mp (abs_inner_le_opNorm_mul_sq B v)).2, sq_nonneg ‖v‖]
  have hw : w - z₀ = a • u₁ + b • u₂ := by
    have hz : a • z₀ + b • z₀ = z₀ := by rw [← add_smul, hab, one_smul]
    simp only [w, u₁, u₂, smul_sub]
    calc a • z₁ + b • z₂ - z₀ = a • z₁ + b • z₂ - (a • z₀ + b • z₀) := by rw [hz]
      _ = (a • z₁ - a • z₀) + (b • z₂ - b • z₀) := by abel
  have hmain : ⟪S (w - z₀), w - z₀⟫_ℝ ≤ a * ⟪S u₁, u₁⟫_ℝ + b * ⟪S u₂, u₂⟫_ℝ := by
    have hsym : ⟪S u₂, u₁⟫_ℝ = ⟪S u₁, u₂⟫_ℝ := (hS u₂ u₁).trans (real_inner_comm _ _)
    have hSdiff : ⟪S (u₁ - u₂), u₁ - u₂⟫_ℝ = ⟪S u₁, u₁⟫_ℝ - 2 * ⟪S u₁, u₂⟫_ℝ + ⟪S u₂, u₂⟫_ℝ := by
      simp only [map_sub, inner_sub_left, inner_sub_right, hsym]; ring
    rw [hw, map_add, map_smul, map_smul]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hsym]
    have hpos := mul_nonneg (mul_nonneg ha hb) (hSpos (u₁ - u₂))
    rw [hSdiff] at hpos
    have hid : a * ⟪S u₁, u₁⟫_ℝ + b * ⟪S u₂, u₂⟫_ℝ -
        (a * (a * ⟪S u₁, u₁⟫_ℝ) + a * (b * ⟪S u₁, u₂⟫_ℝ) +
          (b * (a * ⟪S u₁, u₂⟫_ℝ) + b * (b * ⟪S u₂, u₂⟫_ℝ))) =
        a * b * (⟪S u₁, u₁⟫_ℝ - 2 * ⟪S u₁, u₂⟫_ℝ + ⟪S u₂, u₂⟫_ℝ) := by
      have ha1 : a = 1 - b := by linarith
      rw [ha1]; ring
    linarith
  have hexp : ∀ z : H, (1 / 2 : ℝ) * ⟪S (z - z₀), z - z₀⟫_ℝ =
      ((C / 2) * ‖z‖ ^ 2 - (1 / 2 : ℝ) * ⟪B (z - z₀), z - z₀⟫_ℝ) -
        C * ⟪z₀, z⟫_ℝ + (C / 2) * ‖z₀‖ ^ 2 := fun z ↦ by
    rw [hSeval (z - z₀), norm_sub_sq_real, real_inner_comm z z₀]; ring
  have hlin : C * ⟪z₀, w⟫_ℝ = a * (C * ⟪z₀, z₁⟫_ℝ) + b * (C * ⟪z₀, z₂⟫_ℝ) := by
    simp only [w, inner_add_right, real_inner_smul_right]; ring
  simp only [smul_eq_mul]
  have hmul : (1 / 2 : ℝ) * ⟪S (w - z₀), w - z₀⟫_ℝ ≤
      a * ((1 / 2 : ℝ) * ⟪S u₁, u₁⟫_ℝ) + b * ((1 / 2 : ℝ) * ⟪S u₂, u₂⟫_ℝ) := by linarith
  dsimp only [u₁, u₂] at hmul; rw [hexp w, hexp z₁, hexp z₂] at hmul
  have hconst : (C / 2) * ‖z₀‖ ^ 2 = a * ((C / 2) * ‖z₀‖ ^ 2) + b * ((C / 2) * ‖z₀‖ ^ 2) := by
    rw [← add_mul, hab, one_mul]
  linarith

private lemma upperSemijet_of_alexandrov_gen [CompleteSpace H] {f : H → ℝ} {C : ℝ} {U : Set H}
    (hU : IsOpen U) {x : H} (hx : x ∈ U) {A : H →L[ℝ] H} (hApos : A.IsPositive)
    (hlittleO : (fun y ↦ (f y + (C / 2) * ‖y‖ ^ 2) - (f x + (C / 2) * ‖x‖ ^ 2) -
        ⟪∇ (fun z ↦ f z + (C / 2) * ‖z‖ ^ 2) x, y - x⟫_ℝ - ⟪A (y - x), y - x⟫_ℝ / 2)
      =o[𝓝 x] (fun y ↦ ‖y - x‖ ^ 2)) :
    let ξ : H := ∇ (fun z ↦ f z + (C / 2) * ‖z‖ ^ 2) x - C • x
    let X : H →L[ℝ] H := A - C • ContinuousLinearMap.id ℝ H
    X.IsSymmetric ∧ (∀ v : H, -C * ‖v‖ ^ 2 ≤ ⟪X v, v⟫_ℝ) ∧
      ((fun y ↦ f y - f x - ⟪ξ, y - x⟫_ℝ - (1 / 2 : ℝ) * ⟪X (y - x), y - x⟫_ℝ)
        =o[𝓝 x] (fun y ↦ ‖y - x‖ ^ 2)) ∧
      (ξ, X) ∈ upperSemijet U f x := by
  set w : H → ℝ := fun z ↦ f z + (C / 2) * ‖z‖ ^ 2
  set ξ : H := ∇ w x - C • x; set X : H →L[ℝ] H := A - C • ContinuousLinearMap.id ℝ H
  have hXsymm : X.IsSymmetric := by
    simpa [X, ContinuousLinearMap.toLinearMap_sub] using
      hApos.isSymmetric.sub (fun v₁ v₂ ↦ by simp [real_inner_smul_left, real_inner_smul_right])
  have hXeval : ∀ v : H, ⟪X v, v⟫_ℝ = ⟪A v, v⟫_ℝ - C * ‖v‖ ^ 2 := fun v ↦ by
    rw [show X v = A v - C • v from rfl, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  have hf_o : (fun y ↦ f y - f x - ⟪ξ, y - x⟫_ℝ - (1 / 2 : ℝ) * ⟪X (y - x), y - x⟫_ℝ)
      =o[𝓝 x] (fun y ↦ ‖y - x‖ ^ 2) := by
    convert hlittleO using 1; ext y
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
      conv_lhs => rw [show y = x + (y - x) by abel]
      exact norm_add_sq_real x (y - x)
    rw [hXeval (y - x), show ⟪ξ, y - x⟫_ℝ = ⟪∇ w x, y - x⟫_ℝ - C * ⟪x, y - x⟫_ℝ by
      simp [ξ, inner_sub_left, real_inner_smul_left], hsq]; ring
  refine ⟨hXsymm, fun v ↦ by linarith [hXeval v, hApos.inner_nonneg_left v], hf_o,
    mem_upperSemijet_iff.mpr ⟨hx, hXsymm, fun η hη ↦ ?_⟩⟩
  rw [hU.nhdsWithin_eq hx]
  filter_upwards [hf_o.bound hη] with y hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖y - x‖)] at hy
  linarith [(abs_le.mp hy).2]

private lemma tendsto_ray_nhdsGT_par {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (a v : E') : Tendsto (fun t : ℝ ↦ a + t • v) (𝓝[>] 0) (𝓝 a) := by
  simpa using ((show Continuous (fun t : ℝ ↦ a + t • v) by fun_prop).tendsto 0).mono_left
    nhdsWithin_le_nhds

private lemma first_and_second_order_general {uα vα : H → ℝ}
    {B : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)} (hB : B.IsSymmetric) {r₁ : ℝ}
    {x₀ y₀ x₁ y₁ p q ξ η : H} {X Y : H →L[ℝ] H}
    (hz₁ : WithLp.toLp 2 (x₁, y₁) ∈ ball (WithLp.toLp 2 (x₀, y₀)) r₁)
    (hmax : ∀ z ∈ closedBall (WithLp.toLp 2 (x₀, y₀)) r₁,
      uα (WithLp.ofLp z).1 - vα (WithLp.ofLp z).2 -
          (1 / 2 : ℝ) * ⟪B (z - WithLp.toLp 2 (x₀, y₀)), z - WithLp.toLp 2 (x₀, y₀)⟫_ℝ +
          ⟪p, (WithLp.ofLp z).1⟫_ℝ + ⟪q, (WithLp.ofLp z).2⟫_ℝ ≤
        uα x₁ - vα y₁ -
          (1 / 2 : ℝ) * ⟪B (WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₀, y₀)),
            WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₀, y₀)⟫_ℝ +
          ⟪p, x₁⟫_ℝ + ⟪q, y₁⟫_ℝ)
    (hu_o : (fun x ↦ uα x - uα x₁ - ⟪ξ, x - x₁⟫_ℝ - (1 / 2 : ℝ) * ⟪X (x - x₁), x - x₁⟫_ℝ)
      =o[𝓝 x₁] (fun x ↦ ‖x - x₁‖ ^ 2))
    (hv_o : (fun y ↦ -(vα y - vα y₁ - ⟪η, y - y₁⟫_ℝ - (1 / 2 : ℝ) * ⟪Y (y - y₁), y - y₁⟫_ℝ))
      =o[𝓝 y₁] (fun y ↦ ‖y - y₁‖ ^ 2)) :
    let d : WithLp 2 (H × H) := WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₀, y₀)
    ξ = (WithLp.ofLp (B d)).1 - p ∧ η = -(WithLp.ofLp (B d)).2 + q ∧
      ∀ v w : H, ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ≤
        ⟪B (WithLp.toLp 2 (v, w)), WithLp.toLp 2 (v, w)⟫_ℝ := by
  intro d
  set z₁ : WithLp 2 (H × H) := WithLp.toLp 2 (x₁, y₁)
  set z₀ : WithLp 2 (H × H) := WithLp.toLp 2 (x₀, y₀)
  set b₁ : H := (WithLp.ofLp (B d)).1; set b₂ : H := (WithLp.ofLp (B d)).2
  have hray_ineq : ∀ (v w : H) {ρ : ℝ}, 0 < ρ → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t * (⟪ξ - b₁ + p, v⟫_ℝ + ⟪-η - b₂ + q, w⟫_ℝ) +
        (t ^ 2 / 2) * (⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ -
          ⟪B (WithLp.toLp 2 (v, w)), WithLp.toLp 2 (v, w)⟫_ℝ -
          2 * ρ * (‖v‖ ^ 2 + ‖w‖ ^ 2)) ≤ 0 := fun v w {ρ} hρ ↦ by
    set vw : WithLp 2 (H × H) := WithLp.toLp 2 (v, w)
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_ray_nhdsGT_par z₁ vw).eventually (isOpen_ball.mem_nhds hz₁),
      (tendsto_ray_nhdsGT_par x₁ v).eventually (hu_o.bound hρ),
      (tendsto_ray_nhdsGT_par y₁ w).eventually (hv_o.bound hρ)] with t ht hzb hxu hyv
    have ht0 : 0 < t := ht
    have hm := hmax (z₁ + t • vw) (ball_subset_closedBall hzb)
    change uα (x₁ + t • v) - vα (y₁ + t • w) -
        (1 / 2 : ℝ) * ⟪B (z₁ + t • vw - z₀), z₁ + t • vw - z₀⟫_ℝ +
        ⟪p, x₁ + t • v⟫_ℝ + ⟪q, y₁ + t • w⟫_ℝ ≤
      uα x₁ - vα y₁ - (1 / 2 : ℝ) * ⟪B d, d⟫_ℝ + ⟪p, x₁⟫_ℝ + ⟪q, y₁⟫_ℝ at hm
    simp only [Real.norm_eq_abs] at hxu hyv
    have hxu_lb := (abs_le.mp hxu).1; have hyv_lb := (abs_le.mp hyv).1
    simp only [add_sub_cancel_left, map_smul, real_inner_smul_left, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht0, mul_pow,
      abs_of_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg _))] at hxu_lb hyv_lb
    have hB_exp : ⟪B (z₁ + t • vw - z₀), z₁ + t • vw - z₀⟫_ℝ - ⟪B d, d⟫_ℝ =
        2 * t * (⟪b₁, v⟫_ℝ + ⟪b₂, w⟫_ℝ) + t ^ 2 * ⟪B vw, vw⟫_ℝ := by
      have hsym : ⟪B vw, d⟫_ℝ = ⟪B d, vw⟫_ℝ := (hB vw d).trans (real_inner_comm _ _)
      rw [show z₁ + t • vw - z₀ = d + t • vw by simp only [d, z₁, z₀]; abel, map_add, map_smul]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hsym]
      rw [show ⟪B d, vw⟫_ℝ = ⟪b₁, v⟫_ℝ + ⟪b₂, w⟫_ℝ from WithLp.prod_inner_apply (B d) vw]; ring
    have hp_diff : ⟪p, x₁ + t • v⟫_ℝ - ⟪p, x₁⟫_ℝ = t * ⟪p, v⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right]; ring
    have hq_diff : ⟪q, y₁ + t • w⟫_ℝ - ⟪q, y₁⟫_ℝ = t * ⟪q, w⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right]; ring
    rw [inner_add_left, inner_sub_left, inner_add_left, inner_sub_left, inner_neg_left]
    have h1 : t * (t * ⟪X v, v⟫_ℝ) = t ^ 2 * ⟪X v, v⟫_ℝ := by ring
    have h2 : t * (t * ⟪Y w, w⟫_ℝ) = t ^ 2 * ⟪Y w, w⟫_ℝ := by ring
    linarith [hm, hxu_lb, hyv_lb, hB_exp, hp_diff, hq_diff, h1, h2]
  have hvec0 : ∀ (a : H), (∀ v : H, ∃ c : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t * ⟪a, v⟫_ℝ + (t ^ 2 / 2) * c ≤ 0) → a = 0 := fun a ha ↦ by
    obtain ⟨c, hev⟩ := ha a
    have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪a, a⟫_ℝ + (c / 2) * t ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin, hev] with t ht hta
      exact nonpos_of_mul_nonpos_right (by linarith : t * (⟪a, a⟫_ℝ + (c / 2) * t) ≤ 0) ht
    have hlim : Tendsto (fun t : ℝ ↦ ⟪a, a⟫_ℝ + (c / 2) * t) (𝓝[>] 0) (𝓝 ⟪a, a⟫_ℝ) := by
      simpa using ((show Continuous (fun t : ℝ ↦ ⟪a, a⟫_ℝ + (c / 2) * t) by fun_prop).tendsto
        0).mono_left nhdsWithin_le_nhds
    have hsq : ‖a‖ ^ 2 ≤ 0 := by rw [← real_inner_self_eq_norm_sq]; exact le_of_tendsto hlim hle
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg a])
  have h1 : ξ - b₁ + p = 0 := hvec0 _ fun v ↦
    ⟨⟪X v, v⟫_ℝ - ⟪B (WithLp.toLp 2 (v, 0)), WithLp.toLp 2 (v, 0)⟫_ℝ - 2 * ‖v‖ ^ 2, by
      filter_upwards [hray_ineq v 0 one_pos] with t ht
      simpa [inner_zero_right, map_zero, norm_zero, zero_pow two_ne_zero] using ht⟩
  have h2 : -η - b₂ + q = 0 := hvec0 _ fun w ↦
    ⟨-⟪Y w, w⟫_ℝ - ⟪B (WithLp.toLp 2 (0, w)), WithLp.toLp 2 (0, w)⟫_ℝ - 2 * ‖w‖ ^ 2, by
      filter_upwards [hray_ineq 0 w one_pos] with t ht
      simpa [inner_zero_right, map_zero, norm_zero, zero_pow two_ne_zero] using ht⟩
  refine ⟨by calc ξ = (ξ - b₁ + p) + (b₁ - p) := by abel
        _ = b₁ - p := by rw [h1, zero_add],
    by calc η = -(-η - b₂ + q) + (-b₂ + q) := by abel
        _ = -b₂ + q := by rw [h2, neg_zero, zero_add],
    fun v w ↦ ?_⟩
  by_contra hgt; push Not at hgt
  by_cases hvw : ‖v‖ ^ 2 + ‖w‖ ^ 2 = 0
  · have hv0 : v = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg v, norm_nonneg w])
    have hw0 : w = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg v, norm_nonneg w])
    have h0 : WithLp.toLp 2 (v, w) = 0 := WithLp.ofLp_injective 2 (by simp [hv0, hw0])
    rw [h0, hv0, hw0] at hgt; simp at hgt
  · have hvw_pos : 0 < ‖v‖ ^ 2 + ‖w‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hvw)
    set gap : ℝ := ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ - ⟪B (WithLp.toLp 2 (v, w)), WithLp.toLp 2 (v, w)⟫_ℝ
    set ρ : ℝ := gap / (4 * (‖v‖ ^ 2 + ‖w‖ ^ 2))
    have hρ : 0 < ρ := div_pos (sub_pos.mpr hgt) (mul_pos (by norm_num) hvw_pos)
    have hex : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧
        t * (⟪ξ - b₁ + p, v⟫_ℝ + ⟪-η - b₂ + q, w⟫_ℝ) +
          (t ^ 2 / 2) * (⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ -
            ⟪B (WithLp.toLp 2 (v, w)), WithLp.toLp 2 (v, w)⟫_ℝ -
            2 * ρ * (‖v‖ ^ 2 + ‖w‖ ^ 2)) ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin, hray_ineq v w hρ] with t ht htw; exact ⟨ht, htw⟩
    obtain ⟨t, ht0, htw⟩ := hex.exists
    rw [h1, h2, inner_zero_left, inner_zero_left, add_zero, mul_zero, zero_add] at htw
    have hnonpos := nonpos_of_mul_nonpos_right htw (by positivity : 0 < t ^ 2 / 2)
    have hmul : 2 * ρ * (‖v‖ ^ 2 + ‖w‖ ^ 2) = gap / 2 := by
      simp only [ρ]; field_simp [hvw_pos.ne']; ring
    linarith [sub_pos.mpr hgt]

private lemma mem_upperSemijet_add_contDiffAt [CompleteSpace H] {Ω : Set H} {u g : H → ℝ}
    {x p : H} {X : H →L[ℝ] H} (hu : (p, X) ∈ upperSemijet Ω u x) (hg : ContDiffAt ℝ 2 g x) :
    (p + ∇ g x, X + hessianOperator g x) ∈ upperSemijet Ω (fun z ↦ u z + g z) x := by
  obtain ⟨hx, hX, hbu⟩ := mem_upperSemijet_iff.mp hu
  have hgt : (∇ g x, hessianOperator g x) ∈ upperSemijet univ g x :=
    mem_upperSemijet_of_touchesFromAboveOn hg
      (touchesFromAboveOn_iff.mpr ⟨mem_univ x, rfl, .of_forall fun _ ↦ le_rfl⟩)
  obtain ⟨-, hHg, hbg⟩ := mem_upperSemijet_iff.mp hgt
  refine mem_upperSemijet_iff.mpr ⟨hx,
    by simpa [ContinuousLinearMap.toLinearMap_add] using hX.add hHg, fun ε hε ↦ ?_⟩
  have hbg' : ∀ᶠ y in 𝓝[Ω] x, g y ≤ g x + ⟪∇ g x, y - x⟫_ℝ +
      (1 / 2 : ℝ) * ⟪hessianOperator g x (y - x), y - x⟫_ℝ + (ε / 2) * ‖y - x‖ ^ 2 := by
    have h := hbg (ε / 2) (half_pos hε); rw [nhdsWithin_univ] at h
    exact h.filter_mono nhdsWithin_le_nhds
  filter_upwards [hbu (ε / 2) (half_pos hε), hbg'] with y hyu hyg
  simp only [inner_add_left, FunLike.coe_add, Pi.add_apply]; linarith

private lemma mem_closedUpperSemijet_add_contDiff [CompleteSpace H] {Ω : Set H} {u g : H → ℝ}
    {x₀ p : H} {X : H →L[ℝ] H} (hu : (p, X) ∈ closedUpperSemijet Ω u x₀) (hg : ContDiff ℝ 2 g) :
    (p + ∇ g x₀, X + hessianOperator g x₀) ∈ closedUpperSemijet Ω (fun z ↦ u z + g z) x₀ := by
  obtain ⟨hx₀, hX, xs, ps, Xs, hmem, hxs, hus, hps, hXs⟩ := mem_closedUpperSemijet_iff.mp hu
  exact mem_closedUpperSemijet_iff.mpr ⟨hx₀,
    by simpa [ContinuousLinearMap.toLinearMap_add] using
      hX.add hg.contDiffAt.isSelfAdjoint_hessianOperator.isSymmetric,
    xs, fun k ↦ ps k + ∇ g (xs k), fun k ↦ Xs k + hessianOperator g (xs k),
    fun k ↦ mem_upperSemijet_add_contDiffAt (hmem k) hg.contDiffAt, hxs,
    hus.add ((hg.continuous.tendsto x₀).comp hxs),
    hps.add ((hg.continuous_gradient (by norm_num)).tendsto x₀ |>.comp hxs),
    hXs.add (((hg.contDiff_hessianOperator (m := 0) (by norm_num)).continuous.tendsto x₀).comp
      hxs)⟩

private lemma contDiff_and_grad_hess_quartic [CompleteSpace H] (c : ℝ) (x₀ : H) :
    ContDiff ℝ 2 (fun z : H ↦ c + ‖z - x₀‖ ^ 4) ∧
      ∇ (fun z : H ↦ c + ‖z - x₀‖ ^ 4) x₀ = 0 ∧
      hessianOperator (fun z : H ↦ c + ‖z - x₀‖ ^ 4) x₀ = 0 := by
  set g : H → ℝ := fun z ↦ c + ‖z - x₀‖ ^ 4
  have hg : ContDiff ℝ 2 g := contDiff_const.add <| by
    rw [show (fun z : H ↦ ‖z - x₀‖ ^ 4) = fun z ↦ (‖z - x₀‖ ^ 2) ^ 2 from funext fun _ ↦ by ring]
    exact ((contDiff_id.sub contDiff_const).norm_sq ℝ).pow 2
  have hgrad : ∀ z : H, ∇ g z = (4 * ‖z - x₀‖ ^ 2) • (z - x₀) := fun z ↦ by
    have hsq : HasFDerivAt (fun w : H ↦ ‖w - x₀‖ ^ 2) ((2 : ℕ) • innerSL ℝ (z - x₀)) z := by
      simpa [ContinuousLinearMap.comp_id] using ((hasFDerivAt_id z).sub_const x₀).norm_sq
    have h4 : HasFDerivAt g ((4 * ‖z - x₀‖ ^ 2) • innerSL ℝ (z - x₀)) z := by
      have hp := (hsq.pow 2).const_add c
      rw [show (fun w : H ↦ c + (‖w - x₀‖ ^ 2) ^ 2) = g from
        funext fun _ ↦ by simp [g]; ring] at hp
      convert hp using 1; ext v; simp [smul_eq_mul]; ring
    apply (InnerProductSpace.toDual ℝ H).injective
    rw [toDual_gradient, h4.fderiv]; ext v; simp [innerSL_apply_apply]
  refine ⟨hg, by simp [hgrad], ?_⟩
  rw [← TauCeti.fderiv_gradient]
  have hfg : HasFDerivAt (∇ g) (0 : H →L[ℝ] H) x₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : H)
      (Real.sqrt_pos.mpr (div_pos hε (by norm_num : (0 : ℝ) < 4)))] with h hh
    rw [hgrad (x₀ + h), hgrad x₀, add_sub_cancel_left, sub_self, norm_zero]
    norm_num
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ) * ‖h‖ ^ 2)]
    have hlt : ‖h‖ < Real.sqrt (ε / 4) := by simpa [mem_ball, dist_zero_right] using hh
    have hsq : 4 * ‖h‖ ^ 2 ≤ ε := by
      have := sq_le_sq' (by linarith [norm_nonneg h, Real.sqrt_nonneg (ε / 4)]) hlt.le
      rw [Real.sq_sqrt (by positivity)] at this; linarith
    exact mul_le_mul_of_nonneg_right hsq (norm_nonneg h)
  exact hfg.fderiv

private lemma mem_closedUpperSemijet_of_sub_quartic_gen [CompleteSpace H] {Ω : Set H} {u : H → ℝ}
    {x₀ q : H} {X : H →L[ℝ] H}
    (hjet : (q, X) ∈ closedUpperSemijet Ω (fun z ↦ u z - u x₀ - ‖z - x₀‖ ^ 4) x₀) :
    (q, X) ∈ closedUpperSemijet Ω u x₀ := by
  obtain ⟨hg, hg_grad, hg_hess⟩ := contDiff_and_grad_hess_quartic (u x₀) x₀
  have hres := mem_closedUpperSemijet_add_contDiff hjet hg
  rw [hg_grad, hg_hess, add_zero, add_zero] at hres
  rwa [show (fun z : H ↦ (u z - u x₀ - ‖z - x₀‖ ^ 4) + (u x₀ + ‖z - x₀‖ ^ 4)) = u from
    funext fun _ ↦ by ring] at hres

private lemma mem_closedLowerSemijet_of_add_quartic_gen [CompleteSpace H] {Ω : Set H} {v : H → ℝ}
    {y₀ q : H} {Y : H →L[ℝ] H}
    (hjet : (q, Y) ∈ closedLowerSemijet Ω (fun z ↦ v z - v y₀ + ‖z - y₀‖ ^ 4) y₀) :
    (q, Y) ∈ closedLowerSemijet Ω v y₀ := by
  rw [mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet] at hjet ⊢
  rw [show -(fun z ↦ v z - v y₀ + ‖z - y₀‖ ^ 4) = fun z ↦ (-v) z - (-v) y₀ - ‖z - y₀‖ ^ 4 by
    ext z; simp only [Pi.neg_apply]; ring] at hjet
  exact mem_closedUpperSemijet_of_sub_quartic_gen hjet

/-- **General Symmetric-Operator Elliptic Crandall–Ishii Lemma**: on a finite-dimensional real
inner product space `H`, if `Ω₁, Ω₂ ⊆ H` are open, `u, v : H → ℝ` are continuous on `Ω₁, Ω₂`,
`A : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)` is symmetric, `τ > 0`, and
`(x, y) ↦ u x - v y - (1 / 2) ⟪A (x - x₀, y - y₀), (x - x₀, y - y₀)⟫` is maximized on
`closedBall x₀ r ×ˢ closedBall y₀ r` at `(x₀, y₀)`, then there exist symmetric `X, Y : H →L[ℝ] H`
with `(0, X) ∈ closedUpperSemijet Ω₁ u x₀`, `(0, Y) ∈ closedLowerSemijet Ω₂ v y₀`, and
`-(τ + ‖A‖) (‖ξ‖² + ‖η‖²) ≤ ⟪X ξ, ξ⟫ - ⟪Y η, η⟫ ≤ ⟪A (ξ, η), (ξ, η)⟫ + τ⁻¹ ‖A (ξ, η)‖²`. -/
theorem crandall_ishii_general [FiniteDimensional ℝ H]
    {Ω₁ Ω₂ : Set H} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    {u v : H → ℝ} (hu : ContinuousOn u Ω₁) (hv : ContinuousOn v Ω₂)
    {A : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)} (hA : A.IsSymmetric)
    {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r) {x₀ y₀ : H}
    (hK₁ : closedBall x₀ r ⊆ Ω₁) (hK₂ : closedBall y₀ r ⊆ Ω₂)
    (hmax : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall y₀ r,
      u x - v y - (1 / 2 : ℝ) *
          ⟪A (WithLp.toLp 2 (x - x₀, y - y₀)), WithLp.toLp 2 (x - x₀, y - y₀)⟫_ℝ ≤
        u x₀ - v y₀) :
    ∃ X Y : H →L[ℝ] H,
      ((0 : H), X) ∈ closedUpperSemijet Ω₁ u x₀ ∧
      ((0 : H), Y) ∈ closedLowerSemijet Ω₂ v y₀ ∧
      ∀ ξ η : H,
        -(τ + ‖A‖) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤ ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ∧
          ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ≤
            ⟪A (WithLp.toLp 2 (ξ, η)), WithLp.toLp 2 (ξ, η)⟫_ℝ +
              τ⁻¹ * ‖A (WithLp.toLp 2 (ξ, η))‖ ^ 2 := by
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  set K₁ : Set H := closedBall x₀ r; set K₂ : Set H := closedBall y₀ r
  set z₀ : WithLp 2 (H × H) := WithLp.toLp 2 (x₀, y₀)
  set μ : ℝ := τ + ‖A‖; have hμ : 0 < μ := by positivity
  set α : ℝ := μ⁻¹; have hα : 0 < α := inv_pos.mpr hμ
  set uT : H → ℝ := fun x ↦ u x - u x₀ - ‖x - x₀‖ ^ 4
  set vT : H → ℝ := fun y ↦ v y - v y₀ + ‖y - y₀‖ ^ 4
  have huT_c : ContinuousOn uT Ω₁ :=
    (hu.sub continuousOn_const).sub ((continuous_id.sub continuous_const).norm.pow 4).continuousOn
  have hvT_c : ContinuousOn vT Ω₂ :=
    (hv.sub continuousOn_const).add ((continuous_id.sub continuous_const).norm.pow 4).continuousOn
  have hx₀K₁ : x₀ ∈ K₁ := mem_closedBall_self hr.le
  have hy₀K₂ : y₀ ∈ K₂ := mem_closedBall_self hr.le
  have hmaxT : ∀ x ∈ K₁, ∀ y ∈ K₂,
      uT x - vT y ≤ (1 / 2 : ℝ) *
        ⟪A (WithLp.toLp 2 (x - x₀, y - y₀)), WithLp.toLp 2 (x - x₀, y - y₀)⟫_ℝ -
        ‖x - x₀‖ ^ 4 - ‖y - y₀‖ ^ 4 := fun x hx y hy ↦ by
    have := hmax x hx y hy; simp only [uT, vT]; linarith
  have huT_le : ∀ x ∈ K₁, uT x ≤ (‖A‖ / 2) * ‖x - x₀‖ ^ 2 := fun x hx ↦ by
    have hm := hmaxT x hx y₀ hy₀K₂
    have hq := (abs_le.mp (abs_inner_le_opNorm_mul_sq A (WithLp.toLp 2 (x - x₀, (0 : H))))).2
    rw [WithLp.prod_norm_sq_eq_of_L2] at hq
    change _ ≤ ‖A‖ * (‖x - x₀‖ ^ 2 + ‖(0 : H)‖ ^ 2) at hq
    simp only [vT, sub_self, norm_zero, zero_pow (by norm_num : 4 ≠ 0),
      zero_pow two_ne_zero, add_zero, sub_zero] at hm hq
    linarith [pow_nonneg (norm_nonneg (x - x₀)) 4]
  have hvT_ge : ∀ y ∈ K₂, -((‖A‖ / 2) * ‖y - y₀‖ ^ 2) ≤ vT y := fun y hy ↦ by
    have hm := hmaxT x₀ hx₀K₁ y hy
    have hq := (abs_le.mp (abs_inner_le_opNorm_mul_sq A (WithLp.toLp 2 ((0 : H), y - y₀)))).2
    rw [WithLp.prod_norm_sq_eq_of_L2] at hq
    change _ ≤ ‖A‖ * (‖(0 : H)‖ ^ 2 + ‖y - y₀‖ ^ 2) at hq
    simp only [uT, sub_self, norm_zero, zero_pow (by norm_num : 4 ≠ 0),
      zero_pow two_ne_zero, zero_sub, zero_add] at hm hq
    linarith [pow_nonneg (norm_nonneg (y - y₀)) 4]
  have hM₁ : ∀ x ∈ K₁, uT x ≤ (‖A‖ / 2) * r ^ 2 := fun x hx ↦
    (huT_le x hx).trans <| mul_le_mul_of_nonneg_left
      (by have : ‖x - x₀‖ ≤ r := by simpa [K₁, mem_closedBall, dist_eq_norm] using hx
          nlinarith [norm_nonneg (x - x₀)]) (by positivity)
  have hM₂ : ∀ y ∈ K₂, -((‖A‖ / 2) * r ^ 2) ≤ vT y := fun y hy ↦ by
    have : ‖y - y₀‖ ≤ r := by simpa [K₂, mem_closedBall, dist_eq_norm] using hy
    have hsq : ‖y - y₀‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (y - y₀)]
    have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ ‖A‖ / 2 by positivity)
    linarith [hvT_ge y hy]
  set B : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) := A + τ⁻¹ • (A.comp A)
  have hB_quad : ∀ w : WithLp 2 (H × H), ⟪B w, w⟫_ℝ = ⟪A w, w⟫_ℝ + τ⁻¹ * ‖A w‖ ^ 2 := fun w ↦ by
    rw [show B w = A w + τ⁻¹ • A (A w) from rfl, inner_add_left, real_inner_smul_left,
      ← real_inner_self_eq_norm_sq, show ⟪A (A w), w⟫_ℝ = ⟪A w, A w⟫_ℝ from hA (A w) w]
  have hB_symm : B.IsSymmetric := fun w₁ w₂ ↦ by
    change ⟪A w₁ + τ⁻¹ • A (A w₁), w₂⟫_ℝ = ⟪w₁, A w₂ + τ⁻¹ • A (A w₂)⟫_ℝ
    rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      show ⟪A w₁, w₂⟫_ℝ = ⟪w₁, A w₂⟫_ℝ from hA w₁ w₂,
      show ⟪A (A w₁), w₂⟫_ℝ = ⟪w₁, A (A w₂)⟫_ℝ from (hA (A w₁) w₂).trans (hA w₁ (A w₂))]
  set uα : H → ℝ := supConvOn K₁ uT α; set vα : H → ℝ := infConvOn K₂ vT α
  set Φ : WithLp 2 (H × H) → ℝ := fun z ↦
    uα (WithLp.ofLp z).1 - vα (WithLp.ofLp z).2 - (1 / 2 : ℝ) * ⟪B (z - z₀), z - z₀⟫_ℝ
  have h2α : ∀ s : ℝ, s / (2 * α) = (μ / 2) * s := fun s ↦ by simp only [α]; field_simp [hμ.ne']
  have hΦ_strict : ∀ z : WithLp 2 (H × H), z ≠ z₀ → Φ z < Φ z₀ := by
    have hΦ_le : ∀ z : WithLp 2 (H × H), Φ z ≤ 0 ∧ (Φ z = 0 → z = z₀) := fun z ↦ by
      obtain ⟨x', hx', hux'⟩ := exists_mem_eq_supConvOn (isCompact_closedBall x₀ r) ⟨x₀, hx₀K₁⟩
        (huT_c.mono hK₁) α (WithLp.ofLp z).1
      obtain ⟨y', hy', hvy'⟩ := exists_mem_eq_infConvOn (isCompact_closedBall y₀ r) ⟨y₀, hy₀K₂⟩
        (hvT_c.mono hK₂) α (WithLp.ofLp z).2
      set w : WithLp 2 (H × H) := z - z₀
      set w' : WithLp 2 (H × H) := WithLp.toLp 2 (x' - x₀, y' - y₀)
      have hww' : ‖w - w'‖ ^ 2 = ‖(WithLp.ofLp z).1 - x'‖ ^ 2 + ‖(WithLp.ofLp z).2 - y'‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        have h1 : (w - w').fst = (WithLp.ofLp z).1 - x' := by
          change (WithLp.ofLp z).1 - x₀ - (x' - x₀) = _; abel
        have h2 : (w - w').snd = (WithLp.ofLp z).2 - y' := by
          change (WithLp.ofLp z).2 - y₀ - (y' - y₀) = _; abel
        rw [h1, h2]
      have hcs := general_coupling_complete_square hA hτ w w'
      have hΦ_eq : Φ z = uT x' - vT y' - (μ / 2) * ‖w - w'‖ ^ 2 - (1 / 2 : ℝ) * ⟪B w, w⟫_ℝ := by
        change supConvOn K₁ uT α (WithLp.ofLp z).1 - infConvOn K₂ vT α (WithLp.ofLp z).2 -
          (1 / 2 : ℝ) * ⟪B w, w⟫_ℝ = _
        rw [show K₁ = closedBall x₀ r from rfl, show K₂ = closedBall y₀ r from rfl,
          hux', hvy', h2α, h2α, hww']; ring
      have hle0 : Φ z ≤ -‖x' - x₀‖ ^ 4 - ‖y' - y₀‖ ^ 4 := by
        have hm := hmaxT x' hx' y' hy'; rw [hB_quad] at hΦ_eq; linarith
      refine ⟨by linarith [pow_nonneg (norm_nonneg (x' - x₀)) 4,
          pow_nonneg (norm_nonneg (y' - y₀)) 4], fun h0 ↦ ?_⟩
      have hx'0 : x' = x₀ := sub_eq_zero.mp <| norm_eq_zero.mp <| eq_zero_of_pow_eq_zero (n := 4)
        (by linarith [pow_nonneg (norm_nonneg (x' - x₀)) 4, pow_nonneg (norm_nonneg (y' - y₀)) 4])
      have hy'0 : y' = y₀ := sub_eq_zero.mp <| norm_eq_zero.mp <| eq_zero_of_pow_eq_zero (n := 4)
        (by linarith [pow_nonneg (norm_nonneg (x' - x₀)) 4, pow_nonneg (norm_nonneg (y' - y₀)) 4])
      have hw'0 : w' = 0 := WithLp.ofLp_injective 2 (by simp [w', hx'0, hy'0])
      rw [hx'0, hy'0, hw'0, sub_zero, show uT x₀ = 0 by simp [uT], show vT y₀ = 0 by simp [vT],
        hB_quad] at hΦ_eq
      have hAw_low : -(‖A‖ * ‖w‖ ^ 2) ≤ ⟪A w, w⟫_ℝ := (abs_le.mp (abs_inner_le_opNorm_mul_sq A w)).1
      have hw_sq0 : ‖w‖ ^ 2 = 0 := le_antisymm
        (nonpos_of_mul_nonpos_right
          (by nlinarith [mul_nonneg (inv_nonneg.mpr hτ.le) (sq_nonneg ‖A w‖)] : τ * ‖w‖ ^ 2 ≤ 0) hτ)
        (sq_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw_sq0))
    have hΦ_z₀ : Φ z₀ = 0 := by
      have hu0 : 0 ≤ uα x₀ := (by simp [uT] : uT x₀ = 0) ▸ le_supConvOn hα hM₁ hx₀K₁
      have hv0 : vα y₀ ≤ 0 := (by simp [vT] : vT y₀ = 0) ▸ infConvOn_le hα hM₂ hy₀K₂
      exact le_antisymm (hΦ_le z₀).1
        (by simp only [Φ, z₀, sub_self, map_zero, inner_zero_left]; linarith)
    intro z hne; rw [hΦ_z₀]; exact lt_of_le_of_ne (hΦ_le z).1 fun h0 ↦ hne ((hΦ_le z).2 h0)
  have hconv_u : ConvexOn ℝ univ (fun x ↦ uα x + (μ / 2) * ‖x‖ ^ 2) := by
    convert convexOn_supConvOn_add_sq ⟨x₀, hx₀K₁⟩ hα hM₁ using 1; ext x; rw [h2α]
  have hconv_v : ConvexOn ℝ univ (fun y ↦ (-vα y) + (μ / 2) * ‖y‖ ^ 2) := by
    convert (concaveOn_infConvOn_sub_sq ⟨y₀, hy₀K₂⟩ hα hM₂).neg using 1
    ext y; simp only [Pi.neg_apply]; rw [h2α]; ring
  set C_Φ : ℝ := μ + ‖B‖; have hC_Φ : 0 ≤ C_Φ := by positivity
  have hconv_Φ : ConvexOn ℝ univ (fun z : WithLp 2 (H × H) ↦ Φ z + (C_Φ / 2) * ‖z‖ ^ 2) := by
    have h1 : ConvexOn ℝ univ (fun z : WithLp 2 (H × H) ↦
        uα (WithLp.ofLp z).1 + (μ / 2) * ‖(WithLp.ofLp z).1‖ ^ 2) :=
      ⟨convex_univ, fun _ _ _ _ _ _ ha hb hab ↦ hconv_u.2 (mem_univ _) (mem_univ _) ha hb hab⟩
    have h2 : ConvexOn ℝ univ (fun z : WithLp 2 (H × H) ↦
        (-vα (WithLp.ofLp z).2) + (μ / 2) * ‖(WithLp.ofLp z).2‖ ^ 2) :=
      ⟨convex_univ, fun _ _ _ _ _ _ ha hb hab ↦ hconv_v.2 (mem_univ _) (mem_univ _) ha hb hab⟩
    convert (h1.add h2).add (convexOn_sub_symm_quad hB_symm le_rfl z₀) using 1
    ext z; dsimp only [Pi.add_apply, Φ, C_Φ]
    rw [show ‖z‖ ^ 2 = ‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2 from
      WithLp.prod_norm_sq_eq_of_L2 z]; ring
  set c_disp : ℝ := 2 * μ / τ + 1; have hc_disp : 0 < c_disp := by positivity
  have hdisp_gen : ∀ {K : Set H} {f : H → ℝ} {a₀ x x' : H} {M : ℝ},
      a₀ ∈ K → x' ∈ K → (∀ w ∈ K, f w ≤ M) → f a₀ = 0 →
      (∀ w ∈ K, f w ≤ (‖A‖ / 2) * ‖w - a₀‖ ^ 2) →
      supConvOn K f α x = f x' - ‖x - x'‖ ^ 2 / (2 * α) →
      ‖x' - a₀‖ ≤ c_disp * ‖x - a₀‖ := fun {K f a₀ x x' M} ha₀ hx' hM hf₀ hf_le heq ↦ by
    have hlow : -(μ / 2) * ‖x - a₀‖ ^ 2 ≤ f x' - (μ / 2) * ‖x - x'‖ ^ 2 := by
      have h := sub_sq_le_supConvOn hα hM (x := x) ha₀
      rw [hf₀, zero_sub, heq, h2α, h2α] at h; linarith
    have htri : ‖x' - a₀‖ ≤ ‖x - x'‖ + ‖x - a₀‖ := by
      rw [norm_sub_rev x x']; simpa [sub_add_sub_cancel] using norm_add_le (x' - x) (x - a₀)
    have hup := hf_le x' hx'
    have hA_tri :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htri 2) (norm_nonneg A)
    have hmain : τ * ‖x - x'‖ ^ 2 ≤
        2 * ‖A‖ * ‖x - x'‖ * ‖x - a₀‖ + (‖A‖ + μ) * ‖x - a₀‖ ^ 2 := by
      have hμeq : μ = τ + ‖A‖ := rfl; linarith
    have hcs : 2 * ‖A‖ * ‖x - x'‖ * ‖x - a₀‖ ≤
        (τ / 2) * ‖x - x'‖ ^ 2 + (2 * ‖A‖ ^ 2 / τ) * ‖x - a₀‖ ^ 2 := by
      have hdiv := div_nonneg (sq_nonneg (τ * ‖x - x'‖ - 2 * ‖A‖ * ‖x - a₀‖))
        (show (0 : ℝ) ≤ 2 * τ by positivity)
      have hexp : (τ * ‖x - x'‖ - 2 * ‖A‖ * ‖x - a₀‖) ^ 2 / (2 * τ) =
          (τ / 2) * ‖x - x'‖ ^ 2 - 2 * ‖A‖ * ‖x - x'‖ * ‖x - a₀‖ +
            (2 * ‖A‖ ^ 2 / τ) * ‖x - a₀‖ ^ 2 := by field_simp [hτ.ne']; ring
      linarith
    have hsq : ‖x - x'‖ ^ 2 ≤ ((2 * μ / τ) * ‖x - a₀‖) ^ 2 := by
      have h2 : 2 * ‖A‖ ^ 2 / τ + ‖A‖ + μ ≤ (τ / 2) * (2 * μ / τ) ^ 2 := by
        have hEq : (τ / 2) * (2 * μ / τ) ^ 2 - (2 * ‖A‖ ^ 2 / τ + ‖A‖ + μ) =
            (2 * ‖A‖ * τ + τ ^ 2) / τ := by simp only [μ]; field_simp [hτ.ne']; ring
        linarith [show (0 : ℝ) ≤ (2 * ‖A‖ * τ + τ ^ 2) / τ by positivity]
      have h3 : (τ / 2) * ‖x - x'‖ ^ 2 ≤ (τ / 2) * ((2 * μ / τ) * ‖x - a₀‖) ^ 2 := by
        rw [mul_pow, ← mul_assoc]
        exact (by linarith : (τ / 2) * ‖x - x'‖ ^ 2 ≤ _).trans
          (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
      exact le_of_mul_le_mul_left h3 (half_pos hτ)
    have hxx' := le_of_sq_le_sq hsq (mul_nonneg (by positivity) (norm_nonneg _))
    simp only [c_disp]; linarith
  set wu : H → ℝ := fun x ↦ uα x + (μ / 2) * ‖x‖ ^ 2
  set wv : H → ℝ := fun y ↦ (-vα y) + (μ / 2) * ‖y‖ ^ 2
  set Su : Set H := {x | DifferentiableAt ℝ wu x ∧ ∃! P : H →L[ℝ] H, P.IsPositive ∧
    (fun y ↦ wu y - wu x - ⟪∇ wu x, y - x⟫_ℝ - ⟪P (y - x), y - x⟫_ℝ / 2)
      =o[𝓝 x] (fun y ↦ ‖y - x‖ ^ 2)}
  set Sv : Set H := {y | DifferentiableAt ℝ wv y ∧ ∃! Q : H →L[ℝ] H, Q.IsPositive ∧
    (fun z ↦ wv z - wv y - ⟪∇ wv y, z - y⟫_ℝ - ⟪Q (z - y), z - y⟫_ℝ / 2)
      =o[𝓝 y] (fun z ↦ ‖z - y‖ ^ 2)}
  have hS_null : (volume : Measure (WithLp 2 (H × H)))
      ({z : WithLp 2 (H × H) | (WithLp.ofLp z).1 ∈ Su ∧ (WithLp.ofLp z).2 ∈ Sv})ᶜ = 0 := by
    have hSu : (volume : Measure H) Suᶜ = 0 := ae_iff.mp <| by
      filter_upwards [hconv_u.ae_existsUnique_isPositive_isLittleO (μ := volume)] with x hx
      exact hx (mem_univ x)
    have hSv : (volume : Measure H) Svᶜ = 0 := ae_iff.mp <| by
      filter_upwards [hconv_v.ae_existsUnique_isPositive_isLittleO (μ := volume)] with y hy
      exact hy (mem_univ y)
    set T : Set (H × H) := (toMeasurable (volume : Measure H) Suᶜ ×ˢ univ) ∪
      (univ ×ˢ toMeasurable (volume : Measure H) Svᶜ)
    have hTm : MeasurableSet T :=
      ((measurableSet_toMeasurable _ _).prod MeasurableSet.univ).union
        (MeasurableSet.univ.prod (measurableSet_toMeasurable _ _))
    have hT0 : (volume : Measure (H × H)) T = 0 := le_antisymm
      ((measure_union_le _ _).trans <| by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
          measure_toMeasurable, measure_toMeasurable, hSu, hSv, zero_mul, mul_zero, add_zero])
      bot_le
    refine measure_mono_null (fun z hz ↦ ?_) <| by
      rw [(WithLp.volume_preserving_ofLp H H).measure_preimage hTm.nullMeasurableSet, hT0]
    simp only [mem_compl_iff, mem_ofPred_eq, not_and_or] at hz
    exact hz.elim (fun h1 ↦ Or.inl ⟨subset_toMeasurable _ _ h1, mem_univ _⟩)
      (fun h2 ↦ Or.inr ⟨mem_univ _, subset_toMeasurable _ _ h2⟩)
  set M_op : ℝ := max μ ‖B‖; have hM_op : 0 ≤ M_op := le_trans hμ.le (le_max_left _ _)
  have hstep : ∀ k : ℕ, ∃ (x' y' ξ η : H) (X Y : H →L[ℝ] H),
      ‖x' - x₀‖ ≤ c_disp / ((k : ℝ) + 1) ∧ ‖y' - y₀‖ ≤ c_disp / ((k : ℝ) + 1) ∧
      ‖ξ‖ ≤ (‖B‖ + 1) / ((k : ℝ) + 1) ∧ ‖η‖ ≤ (‖B‖ + 1) / ((k : ℝ) + 1) ∧
      (ξ, X) ∈ upperSemijet Ω₁ uT x' ∧ (η, Y) ∈ lowerSemijet Ω₂ vT y' ∧
      ‖X‖ ≤ M_op ∧ ‖Y‖ ≤ M_op ∧
      ∀ v w : H, -μ * (‖v‖ ^ 2 + ‖w‖ ^ 2) ≤ ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ∧
        ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ≤ ⟪B (WithLp.toLp 2 (v, w)), WithLp.toLp 2 (v, w)⟫_ℝ := fun k ↦ by
    set rk : ℝ := min (r / (2 * c_disp)) (1 / ((k : ℝ) + 1))
    set δk : ℝ := 1 / ((k : ℝ) + 1)
    have hrk : 0 < rk := lt_min (by positivity) (by positivity)
    have hpos := jensen_lemma_inter_measure_pos (μ := volume) hC_Φ hconv_Φ hrk
      (by positivity : 0 < δk) (fun z _ hne ↦ hΦ_strict z hne) hS_null
    obtain ⟨zk, ⟨hzk_pm, hxk_Su, hyk_Sv⟩⟩ := nonempty_of_measure_ne_zero hpos.ne'
    obtain ⟨hzk_ball, wk, hwk_ball, hzk_max⟩ := mem_perturbedMaximizers_iff.mp hzk_pm
    set xk : H := (WithLp.ofLp zk).1; set yk : H := (WithLp.ofLp zk).2
    set pk : H := (WithLp.ofLp wk).1; set qk : H := (WithLp.ofLp wk).2
    have hcoord : ∀ z : WithLp 2 (H × H), ‖(WithLp.ofLp z).1‖ ≤ ‖z‖ ∧ ‖(WithLp.ofLp z).2‖ ≤ ‖z‖ :=
      fun z ↦ by
        have hsq : ‖z‖ ^ 2 = ‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2 :=
          WithLp.prod_norm_sq_eq_of_L2 z
        exact ⟨le_of_sq_le_sq (by linarith [sq_nonneg ‖(WithLp.ofLp z).2‖]) (norm_nonneg _),
          le_of_sq_le_sq (by linarith [sq_nonneg ‖(WithLp.ofLp z).1‖]) (norm_nonneg _)⟩
    have hzk_norm : ‖zk - z₀‖ < rk := by rwa [mem_ball, dist_eq_norm] at hzk_ball
    have hxk_dist : ‖xk - x₀‖ < rk := (hcoord (zk - z₀)).1.trans_lt hzk_norm
    have hyk_dist : ‖yk - y₀‖ < rk := (hcoord (zk - z₀)).2.trans_lt hzk_norm
    have hwk_norm : ‖wk‖ ≤ δk := by simpa [mem_closedBall, dist_zero_right] using hwk_ball
    have hrk_r : rk < r := (min_le_left _ _).trans_lt <| by
      rw [div_lt_iff₀ (by positivity)]
      have hc1 : 1 ≤ c_disp := by
        simp only [c_disp]; linarith [div_nonneg (mul_nonneg two_pos.le hμ.le) hτ.le]
      nlinarith
    have hxk_ball : xk ∈ ball x₀ r := by rw [mem_ball, dist_eq_norm]; exact hxk_dist.trans hrk_r
    have hyk_ball : yk ∈ ball y₀ r := by rw [mem_ball, dist_eq_norm]; exact hyk_dist.trans hrk_r
    obtain ⟨-, P, ⟨hPpos, hPo⟩, -⟩ := hxk_Su; obtain ⟨-, Q, ⟨hQpos, hQo⟩, -⟩ := hyk_Sv
    obtain ⟨hXsymm, hXlow, hu_o, hjet_uα⟩ :=
      upperSemijet_of_alexandrov_gen (f := uα) (C := μ) isOpen_ball hxk_ball hPpos hPo
    obtain ⟨hYneg_symm, hYneg_low, hvneg_o, hjet_vα_neg⟩ :=
      upperSemijet_of_alexandrov_gen (f := -vα) (C := μ) isOpen_ball hyk_ball hQpos hQo
    set ξk : H := ∇ wu xk - μ • xk; set Xk : H →L[ℝ] H := P - μ • ContinuousLinearMap.id ℝ H
    set ηk : H := -(∇ wv yk - μ • yk); set Yk : H →L[ℝ] H := -(Q - μ • ContinuousLinearMap.id ℝ H)
    have hYsymm : Yk.IsSymmetric := fun v w ↦ by
      have h := hYneg_symm v w
      simp only [Yk, ContinuousLinearMap.coe_coe, _root_.neg_apply, inner_neg_left,
        inner_neg_right] at h ⊢; exact congrArg Neg.neg h
    have hYhigh : ∀ w : H, ⟪Yk w, w⟫_ℝ ≤ μ * ‖w‖ ^ 2 := fun w ↦ by
      have := hYneg_low w; simp only [Yk, _root_.neg_apply, inner_neg_left]; linarith
    have hjet_vα : (ηk, Yk) ∈ lowerSemijet (ball y₀ r) vα yk := by
      rw [mem_lowerSemijet_iff_neg_mem_upperSemijet]; simpa [ηk, Yk] using hjet_vα_neg
    have hv_o : (fun y ↦ -(vα y - vα yk - ⟪ηk, y - yk⟫_ℝ -
        (1 / 2 : ℝ) * ⟪Yk (y - yk), y - yk⟫_ℝ)) =o[𝓝 yk] (fun y ↦ ‖y - yk‖ ^ 2) := by
      convert hvneg_o using 1; ext y
      simp only [Pi.neg_apply, ηk, Yk, wv, inner_neg_left, _root_.neg_apply]; ring
    have hzk_max' : ∀ z ∈ closedBall z₀ rk,
        uα (WithLp.ofLp z).1 - vα (WithLp.ofLp z).2 - (1 / 2 : ℝ) * ⟪B (z - z₀), z - z₀⟫_ℝ +
            ⟪pk, (WithLp.ofLp z).1⟫_ℝ + ⟪qk, (WithLp.ofLp z).2⟫_ℝ ≤
          uα xk - vα yk - (1 / 2 : ℝ) * ⟪B (zk - z₀), zk - z₀⟫_ℝ +
            ⟪pk, xk⟫_ℝ + ⟪qk, yk⟫_ℝ := fun z hz ↦ by
      have h := hzk_max z hz; simp only [Φ] at h
      rw [WithLp.prod_inner_apply wk z, WithLp.prod_inner_apply wk zk] at h; linarith
    obtain ⟨hξ_eq, hη_eq, hquad_up⟩ :=
      first_and_second_order_general hB_symm hzk_ball hzk_max' hu_o hv_o
    have hB_dk : ‖B (zk - z₀)‖ ≤ ‖B‖ / ((k : ℝ) + 1) :=
      (B.le_opNorm (zk - z₀)).trans <| by
        simpa [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_left (hzk_norm.le.trans (min_le_right _ _)) (norm_nonneg B)
    have hsum_k : ‖B‖ / ((k : ℝ) + 1) + δk = (‖B‖ + 1) / ((k : ℝ) + 1) := by simp [δk]; ring
    have hξ_norm : ‖ξk‖ ≤ (‖B‖ + 1) / ((k : ℝ) + 1) := by
      rw [hξ_eq]
      exact (norm_sub_le _ _).trans <|
        (add_le_add ((hcoord _).1.trans hB_dk) ((hcoord wk).1.trans hwk_norm)).trans hsum_k.le
    have hη_norm : ‖ηk‖ ≤ (‖B‖ + 1) / ((k : ℝ) + 1) := by
      rw [hη_eq]
      exact (norm_add_le _ _).trans <| by
        rw [norm_neg]
        exact (add_le_add ((hcoord _).2.trans hB_dk) ((hcoord wk).2.trans hwk_norm)).trans hsum_k.le
    have hB_le_M : ∀ w : WithLp 2 (H × H), ⟪B w, w⟫_ℝ ≤ M_op * ‖w‖ ^ 2 := fun w ↦
      (abs_le.mp (abs_inner_le_opNorm_mul_sq B w)).2.trans <|
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    have hX_op : ‖Xk‖ ≤ M_op := opNorm_le_of_isSymmetric_quad hXsymm hM_op fun v ↦
      abs_le.mpr ⟨by
          have hμM := mul_le_mul_of_nonneg_right (le_max_left μ ‖B‖) (sq_nonneg ‖v‖)
          linarith [hXlow v],
        (by simpa using hquad_up v 0 : ⟪Xk v, v⟫_ℝ ≤ _).trans <| by
          simpa [WithLp.prod_norm_sq_eq_of_L2] using hB_le_M (WithLp.toLp 2 (v, (0 : H)))⟩
    have hY_op : ‖Yk‖ ≤ M_op := opNorm_le_of_isSymmetric_quad hYsymm hM_op fun w ↦
      abs_le.mpr ⟨by
          have h1 := hquad_up 0 w; simp only [map_zero, inner_zero_left, zero_sub] at h1
          have h2 := hB_le_M (WithLp.toLp 2 ((0 : H), w))
          rw [WithLp.prod_norm_sq_eq_of_L2] at h2
          change _ ≤ M_op * (‖(0 : H)‖ ^ 2 + ‖w‖ ^ 2) at h2
          simp only [norm_zero, zero_pow two_ne_zero, zero_add] at h2; linarith,
        (hYhigh w).trans (mul_le_mul_of_nonneg_right (le_max_left μ ‖B‖) (sq_nonneg ‖w‖))⟩
    obtain ⟨x'k, hx'k_K₁, hux'k⟩ := exists_mem_eq_supConvOn (isCompact_closedBall x₀ r) ⟨x₀, hx₀K₁⟩
      (huT_c.mono hK₁) α xk
    obtain ⟨y'k, hy'k_K₂, hvy'k⟩ := exists_mem_eq_infConvOn (isCompact_closedBall y₀ r) ⟨y₀, hy₀K₂⟩
      (hvT_c.mono hK₂) α yk
    have hx'k_disp : ‖x'k - x₀‖ ≤ c_disp * ‖xk - x₀‖ :=
      hdisp_gen hx₀K₁ hx'k_K₁ hM₁ (by simp [uT]) huT_le hux'k
    have hy'k_disp : ‖y'k - y₀‖ ≤ c_disp * ‖yk - y₀‖ :=
      hdisp_gen (f := -vT) (M := (‖A‖ / 2) * r ^ 2) hy₀K₂ hy'k_K₂
        (fun y hy ↦ by simp only [Pi.neg_apply]; linarith [hM₂ y hy]) (by simp [vT])
        (fun y hy ↦ by simp only [Pi.neg_apply]; linarith [hvT_ge y hy])
        (by rw [infConvOn_def] at hvy'k; simp only [Pi.neg_apply]; linarith)
    have hcrk : c_disp * rk < r :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hc_disp.le).trans_lt <| by
        rw [show c_disp * (r / (2 * c_disp)) = r / 2 by field_simp [hc_disp.ne']]
        exact half_lt_self hr
    have hx'k_ball : x'k ∈ ball x₀ r := by
      rw [mem_ball, dist_eq_norm]
      exact hx'k_disp.trans_lt ((mul_lt_mul_of_pos_left hxk_dist hc_disp).trans hcrk)
    have hy'k_ball : y'k ∈ ball y₀ r := by
      rw [mem_ball, dist_eq_norm]
      exact hy'k_disp.trans_lt ((mul_lt_mul_of_pos_left hyk_dist hc_disp).trans hcrk)
    have hjet_uT_b := (mem_upperSemijet_of_supConvOn isOpen_ball ball_subset_closedBall hα hM₁
      hx'k_ball hux'k hjet_uα).2.1
    have hjet_vT_b := (mem_lowerSemijet_of_infConvOn isOpen_ball ball_subset_closedBall hα hM₂
      hy'k_ball hvy'k hjet_vα).2.1
    have hjet_uT : (ξk, Xk) ∈ upperSemijet Ω₁ uT x'k := by
      rw [mem_upperSemijet_iff] at hjet_uT_b ⊢
      have hx'Ω : x'k ∈ Ω₁ := hK₁ (ball_subset_closedBall hx'k_ball)
      refine ⟨hx'Ω, hjet_uT_b.2.1, fun ρ hρ ↦ ?_⟩
      have h := hjet_uT_b.2.2 ρ hρ
      rwa [isOpen_ball.nhdsWithin_eq hx'k_ball, ← hΩ₁.nhdsWithin_eq hx'Ω] at h
    have hjet_vT : (ηk, Yk) ∈ lowerSemijet Ω₂ vT y'k := by
      rw [mem_lowerSemijet_iff] at hjet_vT_b ⊢
      have hy'Ω : y'k ∈ Ω₂ := hK₂ (ball_subset_closedBall hy'k_ball)
      refine ⟨hy'Ω, hjet_vT_b.2.1, fun ρ hρ ↦ ?_⟩
      have h := hjet_vT_b.2.2 ρ hρ
      rwa [isOpen_ball.nhdsWithin_eq hy'k_ball, ← hΩ₂.nhdsWithin_eq hy'Ω] at h
    have hck : c_disp * (1 / ((k : ℝ) + 1)) = c_disp / ((k : ℝ) + 1) := by ring
    exact ⟨x'k, y'k, ξk, ηk, Xk, Yk,
      hx'k_disp.trans <| by
        rw [← hck]
        exact mul_le_mul_of_nonneg_left (hxk_dist.le.trans (min_le_right _ _)) hc_disp.le,
      hy'k_disp.trans <| by
        rw [← hck]
        exact mul_le_mul_of_nonneg_left (hyk_dist.le.trans (min_le_right _ _)) hc_disp.le,
      hξ_norm, hη_norm, hjet_uT, hjet_vT, hX_op, hY_op,
      fun v w ↦ ⟨by linarith [hXlow v, hYhigh w], hquad_up v w⟩⟩
  choose xs ys ξs ηs Xs Ys hxs_b hys_b hξs_b hηs_b hjet_u hjet_v hXs_b hYs_b hquad_s using hstep
  obtain ⟨⟨X, Y⟩, -, φ, hφ_mono, hφ_lim⟩ :=
    ((isCompact_closedBall (0 : H →L[ℝ] H) M_op).prod
      (isCompact_closedBall (0 : H →L[ℝ] H) M_op)).tendsto_subseq
      (x := fun k ↦ (Xs k, Ys k)) fun k ↦
        ⟨by simpa [mem_closedBall, dist_zero_right] using hXs_b k,
         by simpa [mem_closedBall, dist_zero_right] using hYs_b k⟩
  have hX_lim : Tendsto (fun j ↦ Xs (φ j)) atTop (𝓝 X) := (continuous_fst.tendsto _).comp hφ_lim
  have hY_lim : Tendsto (fun j ↦ Ys (φ j)) atTop (𝓝 Y) := (continuous_snd.tendsto _).comp hφ_lim
  have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hxsφ : Tendsto (fun j ↦ xs (φ j)) atTop (𝓝 x₀) :=
    (tendsto_sub_nhds_zero_iff.mp <| squeeze_zero_norm hxs_b
      (by simpa [div_eq_mul_inv] using hinv.const_mul c_disp)).comp hφ_mono.tendsto_atTop
  have hysφ : Tendsto (fun j ↦ ys (φ j)) atTop (𝓝 y₀) :=
    (tendsto_sub_nhds_zero_iff.mp <| squeeze_zero_norm hys_b
      (by simpa [div_eq_mul_inv] using hinv.const_mul c_disp)).comp hφ_mono.tendsto_atTop
  have hξsφ : Tendsto (fun j ↦ ξs (φ j)) atTop (𝓝 0) :=
    (squeeze_zero_norm hξs_b
      (by simpa [div_eq_mul_inv] using hinv.const_mul (‖B‖ + 1))).comp hφ_mono.tendsto_atTop
  have hηsφ : Tendsto (fun j ↦ ηs (φ j)) atTop (𝓝 0) :=
    (squeeze_zero_norm hηs_b
      (by simpa [div_eq_mul_inv] using hinv.const_mul (‖B‖ + 1))).comp hφ_mono.tendsto_atTop
  refine ⟨X, Y,
    mem_closedUpperSemijet_of_sub_quartic_gen <| mem_closedUpperSemijet_iff.mpr
      ⟨hK₁ hx₀K₁,
        isSymmetric_of_tendsto (fun j ↦ (mem_upperSemijet_iff.mp (hjet_u (φ j))).2.1) hX_lim,
        fun j ↦ xs (φ j), fun j ↦ ξs (φ j), fun j ↦ Xs (φ j), fun j ↦ hjet_u (φ j), hxsφ,
        (huT_c.continuousAt (hΩ₁.mem_nhds (hK₁ hx₀K₁))).tendsto.comp hxsφ, hξsφ, hX_lim⟩,
    mem_closedLowerSemijet_of_add_quartic_gen <| mem_closedLowerSemijet_iff.mpr
      ⟨hK₂ hy₀K₂,
        isSymmetric_of_tendsto (fun j ↦ (mem_lowerSemijet_iff.mp (hjet_v (φ j))).2.1) hY_lim,
        fun j ↦ ys (φ j), fun j ↦ ηs (φ j), fun j ↦ Ys (φ j), fun j ↦ hjet_v (φ j), hysφ,
        (hvT_c.continuousAt (hΩ₂.mem_nhds (hK₂ hy₀K₂))).tendsto.comp hysφ, hηsφ, hY_lim⟩,
    fun ξ η ↦ ?_⟩
  have hlim_q : Tendsto (fun j ↦ ⟪Xs (φ j) ξ, ξ⟫_ℝ - ⟪Ys (φ j) η, η⟫_ℝ) atTop
      (𝓝 (⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ)) :=
    ((((ContinuousLinearMap.apply ℝ H ξ).continuous.tendsto X).comp hX_lim).inner
      tendsto_const_nhds).sub
      ((((ContinuousLinearMap.apply ℝ H η).continuous.tendsto Y).comp hY_lim).inner
        tendsto_const_nhds)
  rw [← hB_quad (WithLp.toLp 2 (ξ, η))]
  exact ⟨ge_of_tendsto hlim_q (.of_forall fun j ↦ (hquad_s (φ j) ξ η).1),
    le_of_tendsto hlim_q (.of_forall fun j ↦ (hquad_s (φ j) ξ η).2)⟩

end GeneralEllipticCrandallIshii

/-! ### Section 2: Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` exercising `crandall_ishii_general` on
`u(x) = -‖x‖²`, `v(y) = ‖y‖²`, and `A = 0` at `(0, 0)`. -/
theorem witness_crandall_ishii_general_euclidean :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let u : E₂ → ℝ := fun x ↦ -‖x‖ ^ 2
    let v : E₂ → ℝ := fun y ↦ ‖y‖ ^ 2
    ∃ X Y : E₂ →L[ℝ] E₂,
      ((0 : E₂), X) ∈ closedUpperSemijet univ u 0 ∧
      ((0 : E₂), Y) ∈ closedLowerSemijet univ v 0 ∧
      ∀ ξ η : E₂, -(‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤ ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ∧
        ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ≤ 0 := by
  intro E₂ u v
  have h0symm : (0 : WithLp 2 (E₂ × E₂) →L[ℝ] WithLp 2 (E₂ × E₂)).IsSymmetric := fun _ _ ↦ by simp
  obtain ⟨X, Y, hX, hY, hq⟩ := crandall_ishii_general (H := E₂) (x₀ := 0) (y₀ := 0)
    isOpen_univ isOpen_univ
    (show Continuous u by fun_prop).continuousOn (show Continuous v by fun_prop).continuousOn
    h0symm one_pos one_pos (subset_univ _) (subset_univ _) fun x _ y _ ↦ by
      simp only [u, v, zero_apply, inner_zero_left, mul_zero, sub_zero, norm_zero,
        zero_pow two_ne_zero, neg_zero]
      linarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  refine ⟨X, Y, hX, hY, fun ξ η ↦ ?_⟩
  simpa using hq ξ η

end Witnesses

end TauCeti.PDE
