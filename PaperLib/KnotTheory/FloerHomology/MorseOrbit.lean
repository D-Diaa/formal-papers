/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.Lemma
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
import PaperLib.KnotTheory.FloerHomology.MorseShear
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Local.Derivative
import TauCeti.Geometry.Manifold.VectorField.ModelChart

/-!
# Chart Alignment and Orbit-Gluing Helpers for 2D Morse Cancellation

This module provides the local chart and flow primitives used by `MorseArc` to build a smooth
connecting arc between a cancelling index-`0` / index-`1` pair on a compact 2-manifold:

1. Rotating a minimum Morse chart and aligning a saddle Morse chart along connecting orbits.
2. Reparameterizing and gluing integral curves of complete vector fields (`globalFlow`) along
   coordinate axes and regular orbit segments.
3. Constructing compactly supported radial-cutoff axis vector fields inside a Morse chart,
   together with quadratic-sublevel and axis-evaluation helpers.
-/

noncomputable section

open Filter Function MeasureTheory Metric Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Coordinate helpers, 2D rotations, and chart alignment -/

private lemma finrank_E2 : finrank ℝ E2 = 2 := by
  simp [E2]

private lemma weight_eq_one_of_index_zero {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {f : S → ℝ} {m : S} (φ : MorseChart E2 f m)
    (h0 : manifoldMorseIndex (𝓡 2) f m = 0) (i : Fin (finrank ℝ E2)) :
    φ.weight i = 1 := by
  rcases φ.weight_eq_neg_one_or_eq_one i with hneg | hpos
  · exfalso
    have hmem : i ∈ {j | φ.weight j < 0} := by simp [hneg]
    have hcard : {j | φ.weight j < 0}.ncard = 0 := φ.ncard_weight_neg.trans h0
    have hempty : {j | φ.weight j < 0} = ∅ :=
      (Set.ncard_eq_zero (s := {j | φ.weight j < 0}) (Set.toFinite _)).1 hcard
    rw [hempty] at hmem
    exact hmem
  · exact hpos

private lemma exists_two_indices :
    ∃ j0 j1 : Fin (finrank ℝ E2), j0 ≠ j1 ∧ ∀ i, i = j0 ∨ i = j1 := by
  have hdim : finrank ℝ E2 = 2 := finrank_E2
  let j0 : Fin (finrank ℝ E2) := ⟨0, by omega⟩
  let j1 : Fin (finrank ℝ E2) := ⟨1, by omega⟩
  have hj_ne : j0 ≠ j1 := fun h => by
    have hv := congrArg Fin.val h
    dsimp only [j0, j1] at hv
    omega
  have hj_all : ∀ i : Fin (finrank ℝ E2), i = j0 ∨ i = j1 := fun i => by
    have hlt := i.isLt
    by_cases h0 : i.val = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by dsimp only [j1]; omega))
  exact ⟨j0, j1, hj_ne, hj_all⟩

private lemma exists_saddle_indices {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {f : S → ℝ} {q : S} (φ : MorseChart E2 f q)
    (hq1 : manifoldMorseIndex (𝓡 2) f q = 1) :
    ∃ i_u i_s : Fin (finrank ℝ E2),
      i_u ≠ i_s ∧ φ.weight i_u = -1 ∧ φ.weight i_s = 1 ∧
      ∀ i, i = i_u ∨ i = i_s := by
  have hcard : {j | φ.weight j < 0}.ncard = 1 := φ.ncard_weight_neg.trans hq1
  obtain ⟨i_u, hi_u_eq⟩ := Set.ncard_eq_one.1 hcard
  have hwu : φ.weight i_u = -1 := by
    have hmem : i_u ∈ {j | φ.weight j < 0} := by rw [hi_u_eq]; exact mem_singleton i_u
    rcases φ.weight_eq_neg_one_or_eq_one i_u with h | h
    · exact h
    · exfalso; linarith [show φ.weight i_u < 0 from hmem]
  obtain ⟨j0, j1, hj_ne, hj_all⟩ := exists_two_indices
  let i_s : Fin (finrank ℝ E2) := if i_u = j0 then j1 else j0
  have hi_ne : i_u ≠ i_s := by
    dsimp only [i_s]; split_ifs with h
    · rw [h]; exact hj_ne
    · exact h
  have hall : ∀ i, i = i_u ∨ i = i_s := fun i => by
    rcases hj_all i_u with hu | hu <;> rcases hj_all i with hi | hi
    · left; exact hi.trans hu.symm
    · right; simp [i_s, hu, hi]
    · right; simp [i_s, hu, hi, hj_ne.symm]
    · left; exact hi.trans hu.symm
  have hws : φ.weight i_s = 1 := by
    rcases φ.weight_eq_neg_one_or_eq_one i_s with hneg | hpos
    · exfalso
      have hmem : i_s ∈ {j | φ.weight j < 0} := by simp [hneg]
      rw [hi_u_eq, mem_singleton_iff] at hmem
      exact hi_ne hmem.symm
    · exact hpos
  exact ⟨i_u, i_s, hi_ne, hwu, hws, hall⟩

private def axisVec (i₀ i₁ : Fin (finrank ℝ E2)) (u s : ℝ) : Fin (finrank ℝ E2) → ℝ :=
  u • Pi.single i₀ 1 + s • Pi.single i₁ 1

private lemma axisVec_fst {i₀ i₁ : Fin (finrank ℝ E2)} (hne : i₀ ≠ i₁) (u s : ℝ) :
    axisVec i₀ i₁ u s i₀ = u := by
  simp [axisVec, Pi.single_eq_same, Pi.single_eq_of_ne hne]

private lemma axisVec_snd {i₀ i₁ : Fin (finrank ℝ E2)} (hne : i₀ ≠ i₁) (u s : ℝ) :
    axisVec i₀ i₁ u s i₁ = s := by
  simp [axisVec, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm]

private def rotEquiv (i₀ i₁ : Fin (finrank ℝ E2)) (hne : i₀ ≠ i₁)
    (hall : ∀ i, i = i₀ ∨ i = i₁) (a b R : ℝ) (hR : a ^ 2 + b ^ 2 = R ^ 2) (hRpos : 0 < R) :
    (Fin (finrank ℝ E2) → ℝ) ≃ₗ[ℝ] (Fin (finrank ℝ E2) → ℝ) where
  toFun z := axisVec i₀ i₁ ((a * z i₀ + b * z i₁) / R) ((-b * z i₀ + a * z i₁) / R)
  invFun w := axisVec i₀ i₁ ((a * w i₀ - b * w i₁) / R) ((b * w i₀ + a * w i₁) / R)
  map_add' z w := by
    ext i
    rcases hall i with rfl | rfl
    · simp only [axisVec_fst hne, Pi.add_apply]; ring
    · simp only [axisVec_snd hne, Pi.add_apply]; ring
  map_smul' c z := by
    ext i
    rcases hall i with rfl | rfl
    · simp only [axisVec_fst hne, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
    · simp only [axisVec_snd hne, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv z := by
    have hRne : R ≠ 0 := hRpos.ne'
    ext i
    rcases hall i with rfl | rfl
    · simp only [axisVec_fst hne, axisVec_snd hne]
      calc (a * ((a * z i + b * z i₁) / R) - b * ((-b * z i + a * z i₁) / R)) / R
          = (a ^ 2 + b ^ 2) * z i / R ^ 2 := by ring
        _ = R ^ 2 * z i / R ^ 2 := by rw [hR]
        _ = z i := by field_simp
    · simp only [axisVec_fst hne, axisVec_snd hne]
      calc (b * ((a * z i₀ + b * z i) / R) + a * ((-b * z i₀ + a * z i) / R)) / R
          = (a ^ 2 + b ^ 2) * z i / R ^ 2 := by ring
        _ = R ^ 2 * z i / R ^ 2 := by rw [hR]
        _ = z i := by field_simp
  right_inv w := by
    have hRne : R ≠ 0 := hRpos.ne'
    ext i
    rcases hall i with rfl | rfl
    · simp only [axisVec_fst hne, axisVec_snd hne]
      calc (a * ((a * w i - b * w i₁) / R) + b * ((b * w i + a * w i₁) / R)) / R
          = (a ^ 2 + b ^ 2) * w i / R ^ 2 := by ring
        _ = R ^ 2 * w i / R ^ 2 := by rw [hR]
        _ = w i := by field_simp
    · simp only [axisVec_fst hne, axisVec_snd hne]
      calc (-b * ((a * w i₀ - b * w i) / R) + a * ((b * w i₀ + a * w i) / R)) / R
          = (a ^ 2 + b ^ 2) * w i / R ^ 2 := by ring
        _ = R ^ 2 * w i / R ^ 2 := by rw [hR]
        _ = w i := by field_simp

private lemma sum_sq_rotEquiv {i₀ i₁ : Fin (finrank ℝ E2)} (hne : i₀ ≠ i₁)
    (hall : ∀ i, i = i₀ ∨ i = i₁) {a b R : ℝ} (hR : a ^ 2 + b ^ 2 = R ^ 2) (hRpos : 0 < R)
    (z : Fin (finrank ℝ E2) → ℝ) :
    ∑ i, (rotEquiv i₀ i₁ hne hall a b R hR hRpos z i) ^ 2 = ∑ i, (z i) ^ 2 := by
  have huniv : (Finset.univ : Finset (Fin (finrank ℝ E2))) = {i₀, i₁} := by
    ext i; simp [hall i]
  rw [huniv, Finset.sum_pair hne, Finset.sum_pair hne]
  dsimp only [rotEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [axisVec_fst hne, axisVec_snd hne]
  have hRne : R ≠ 0 := hRpos.ne'
  calc ((a * z i₀ + b * z i₁) / R) ^ 2 + ((-b * z i₀ + a * z i₁) / R) ^ 2
      = (a ^ 2 + b ^ 2) * (z i₀ ^ 2 + z i₁ ^ 2) / R ^ 2 := by ring
    _ = R ^ 2 * (z i₀ ^ 2 + z i₁ ^ 2) / R ^ 2 := by rw [hR]
    _ = z i₀ ^ 2 + z i₁ ^ 2 := by field_simp

private def flipEquiv (i_u : Fin (finrank ℝ E2)) :
    (Fin (finrank ℝ E2) → ℝ) ≃ₗ[ℝ] (Fin (finrank ℝ E2) → ℝ) where
  toFun z i := if i = i_u then -z i else z i
  invFun z i := if i = i_u then -z i else z i
  map_add' z w := by ext i; dsimp; split_ifs <;> ring
  map_smul' c z := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
  left_inv z := by ext i; dsimp; split_ifs <;> simp
  right_inv z := by ext i; dsimp; split_ifs <;> simp

/-- Rotate an index-`0` Morse chart at `m₁` by an orthogonal `2 × 2` linear equivalence so that a
given nonzero coordinate vector `z₁` lies on the positive `i₀`-axis, preserving the adapted
pseudo-gradient normal form. -/
public theorem rotate_min_chart
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    {f : S → ℝ} {X : (x : S) → TangentSpace (𝓡 2) x} {m₁ : S}
    (φ : MorseChart (EuclideanSpace ℝ (Fin 2)) f m₁) (hm₁_0 : manifoldMorseIndex (𝓡 2) f m₁ = 0)
    (hφ : ∀ y ∈ φ.toChart.source,
      φ.coord (mfderiv (𝓡 2) (𝓡 2) φ.toChart y (X y)) =
        fun i => -(φ.weight i * φ.coord (φ.toChart y) i))
    {z₁ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ} (hz₁ : z₁ ≠ 0) :
    ∃ (φ' : MorseChart (EuclideanSpace ℝ (Fin 2)) f m₁)
      (i₀ i₁ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) (R : ℝ),
      i₀ ≠ i₁ ∧ (∀ i, i = i₀ ∨ i = i₁) ∧ (∀ i, φ'.weight i = 1) ∧
      0 < R ∧ φ'.toChart = φ.toChart ∧
      φ'.coord (φ.coord.symm z₁) = R • Pi.single i₀ 1 ∧
      ∀ y ∈ φ'.toChart.source,
        φ'.coord (mfderiv (𝓡 2) (𝓡 2) φ'.toChart y (X y)) =
          fun i => -(φ'.weight i * φ'.coord (φ'.toChart y) i) := by
  obtain ⟨i₀, i₁, hne, hall⟩ := exists_two_indices
  set a := z₁ i₀
  set b := z₁ i₁
  have hab_pos : 0 < a ^ 2 + b ^ 2 := by
    by_contra hle
    have h0 : a ^ 2 + b ^ 2 = 0 := le_antisymm (not_lt.1 hle) (by positivity)
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact hz₁ (by ext i; rcases hall i with rfl | rfl <;> assumption)
  set R := Real.sqrt (a ^ 2 + b ^ 2)
  have hRpos : 0 < R := Real.sqrt_pos.2 hab_pos
  have hRsq : a ^ 2 + b ^ 2 = R ^ 2 := (Real.sq_sqrt hab_pos.le).symm
  let O := rotEquiv i₀ i₁ hne hall a b R hRsq hRpos
  let φ' : MorseChart E2 f m₁ :=
    { toChart := φ.toChart
      mem_maximalAtlas := φ.mem_maximalAtlas
      mem_source := φ.mem_source
      apply_self := φ.apply_self
      coord := φ.coord.trans O
      weight := φ.weight
      weight_eq_neg_one_or_eq_one := φ.weight_eq_neg_one_or_eq_one
      ncard_weight_neg := φ.ncard_weight_neg
      eq_quadratic := fun y hy => by
        rw [φ.eq_quadratic y hy]
        congr 1; congr 1
        have h1 : ∀ i, φ.weight i = 1 := weight_eq_one_of_index_zero φ hm₁_0
        simp only [LinearEquiv.trans_apply, h1, one_mul]
        exact (sum_sq_rotEquiv hne hall hRsq hRpos _).symm }
  refine ⟨φ', i₀, i₁, R, hne, hall, weight_eq_one_of_index_zero φ' hm₁_0, hRpos, rfl, ?_, ?_⟩
  · change O (φ.coord (φ.coord.symm z₁)) = R • Pi.single i₀ 1
    rw [LinearEquiv.apply_symm_apply]
    ext i
    have hRne : R ≠ 0 := hRpos.ne'
    rcases hall i with rfl | rfl
    · simp only [O, rotEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        axisVec_fst hne, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      calc (a * a + b * b) / R = (a ^ 2 + b ^ 2) / R := by ring
        _ = R ^ 2 / R := by rw [hRsq]
        _ = R := by field_simp
    · simp only [O, rotEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        axisVec_snd hne, Pi.smul_apply, Pi.single_eq_of_ne hne.symm, smul_eq_mul, mul_zero]
      ring
  · intro y hy
    change O (φ.coord (mfderiv (𝓡 2) (𝓡 2) φ.toChart y (X y))) =
      fun i => -(φ.weight i * O (φ.coord (φ.toChart y)) i)
    rw [hφ y hy]
    have h1 : ∀ i, φ.weight i = 1 := weight_eq_one_of_index_zero φ hm₁_0
    have hneg : (fun i => -(φ.weight i * φ.coord (φ.toChart y) i)) = -(φ.coord (φ.toChart y)) := by
      ext i; simp [h1 i]
    rw [hneg, map_neg]
    ext i; simp [h1 i]

private lemma flip_saddle_chart {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {f : S → ℝ} {X : (x : S) → TangentSpace (𝓡 2) x} {q : S}
    (φ : MorseChart E2 f q) {i_u i_s : Fin (finrank ℝ E2)}
    (hφ : ∀ y ∈ φ.toChart.source,
      φ.coord (mfderiv (𝓡 2) (𝓡 2) φ.toChart y (X y)) =
        fun i => -(φ.weight i * φ.coord (φ.toChart y) i)) :
    ∃ φ' : MorseChart E2 f q,
      φ'.toChart = φ.toChart ∧ φ'.weight = φ.weight ∧
      (∀ v, φ'.coord v i_u = -φ.coord v i_u) ∧
      (∀ v, i_s ≠ i_u → φ'.coord v i_s = φ.coord v i_s) ∧
      ∀ y ∈ φ'.toChart.source,
        φ'.coord (mfderiv (𝓡 2) (𝓡 2) φ'.toChart y (X y)) =
          fun i => -(φ'.weight i * φ'.coord (φ'.toChart y) i) := by
  let F := flipEquiv i_u
  let φ' : MorseChart E2 f q :=
    { toChart := φ.toChart
      mem_maximalAtlas := φ.mem_maximalAtlas
      mem_source := φ.mem_source
      apply_self := φ.apply_self
      coord := φ.coord.trans F
      weight := φ.weight
      weight_eq_neg_one_or_eq_one := φ.weight_eq_neg_one_or_eq_one
      ncard_weight_neg := φ.ncard_weight_neg
      eq_quadratic := fun y hy => by
        rw [φ.eq_quadratic y hy]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [LinearEquiv.trans_apply, F, flipEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk]
        split_ifs <;> ring }
  refine ⟨φ', rfl, rfl, fun v => by simp [φ', F, flipEquiv],
    fun v hne => by simp [φ', F, flipEquiv, hne], fun y hy => ?_⟩
  change F (φ.coord (mfderiv (𝓡 2) (𝓡 2) φ.toChart y (X y))) =
    fun i => -(φ.weight i * F (φ.coord (φ.toChart y)) i)
  rw [hφ y hy]
  ext i
  simp only [F, flipEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> ring

/-! ### Section 2: Axis integral curves, 1D ODE reparameterization, and flow gluing -/

private lemma hasMFDerivAt_chart_axis {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {f : S → ℝ} {p : S} (φ : MorseChart E2 f p)
    {i₀ : Fin (finrank ℝ E2)} {ξ : ℝ → ℝ} {t v : ℝ}
    (hξ : HasDerivAt ξ v t)
    (htgt : φ.coord.symm (ξ t • Pi.single i₀ (1 : ℝ)) ∈ φ.toChart.target)
    {V : (x : S) → TangentSpace (𝓡 2) x}
    (hV_eq : φ.coord (mfderiv (𝓡 2) (𝓡 2) φ.toChart
        (φ.toChart.symm (φ.coord.symm (ξ t • Pi.single i₀ (1 : ℝ))))
        (V (φ.toChart.symm (φ.coord.symm (ξ t • Pi.single i₀ (1 : ℝ)))))) =
      v • Pi.single i₀ (1 : ℝ)) :
    HasMFDerivAt 𝓘(ℝ) (𝓡 2)
      (fun s => φ.toChart.symm (φ.coord.symm (ξ s • Pi.single i₀ (1 : ℝ)))) t
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (V (φ.toChart.symm (φ.coord.symm (ξ t • Pi.single i₀ (1 : ℝ)))))) := by
  let γ : ℝ → S := fun s => φ.toChart.symm (φ.coord.symm (ξ s • Pi.single i₀ (1 : ℝ)))
  have hsrc : γ t ∈ φ.toChart.source := φ.toChart.map_target htgt
  have hinv_ch : (mfderiv (𝓡 2) (𝓡 2) φ.toChart (γ t)).IsInvertible :=
    (φ.toChart.isLocalDiffeomorphAt_of_mem_maximalAtlas φ.mem_maximalAtlas_one
      hsrc).isInvertible_mfderiv one_ne_zero
  have hmd_symm : MDifferentiableAt (𝓡 2) (𝓡 2) φ.toChart.symm
      (φ.coord.symm (ξ t • Pi.single i₀ (1 : ℝ))) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas φ.mem_maximalAtlas).mdifferentiableOn
      (by simp)).mdifferentiableAt (φ.toChart.open_target.mem_nhds htgt)
  let Lsymm : (Fin (finrank ℝ E2) → ℝ) →L[ℝ] E2 :=
    ContinuousLinearMap.mk φ.coord.symm.toLinearMap
      φ.coord.symm.toLinearMap.continuous_of_finiteDimensional
  have hz_d : HasDerivAt (fun s => ξ s • Pi.single i₀ (1 : ℝ)) (v • Pi.single i₀ (1 : ℝ)) t :=
    hξ.smul_const (Pi.single i₀ (1 : ℝ) : Fin (finrank ℝ E2) → ℝ)
  let v_E : E2 := φ.coord.symm (v • Pi.single i₀ (1 : ℝ))
  have hE_d : HasDerivAt (fun s => φ.coord.symm (ξ s • Pi.single i₀ (1 : ℝ))) v_E t :=
    Lsymm.hasFDerivAt.comp_hasDerivAt t hz_d
  have hE_mf : HasMFDerivAt 𝓘(ℝ) (𝓡 2) (fun s => φ.coord.symm (ξ s • Pi.single i₀ (1 : ℝ))) t
      (ContinuousLinearMap.toSpanSingleton ℝ v_E) :=
    hasMFDerivAt_iff_hasFDerivAt.2 hE_d.hasFDerivAt
  have hγ_mf := hmd_symm.hasMFDerivAt.comp t hE_mf
  have hderiv_vec : mfderiv (𝓡 2) (𝓡 2) φ.toChart (γ t)
      (mfderiv (𝓡 2) (𝓡 2) φ.toChart.symm (φ.coord.symm (ξ t • Pi.single i₀ (1 : ℝ))) v_E) =
      v_E := by
    let y0 : E2 := φ.coord.symm (ξ t • Pi.single i₀ (1 : ℝ))
    have hev : (φ.toChart ∘ φ.toChart.symm) =ᶠ[𝓝 y0] id :=
      Filter.eventuallyEq_of_mem (φ.toChart.open_target.mem_nhds htgt)
        fun w hw => φ.toChart.right_inv hw
    have hmd_ch : MDifferentiableAt (𝓡 2) (𝓡 2) φ.toChart (φ.toChart.symm y0) :=
      ((contMDiffOn_of_mem_maximalAtlas φ.mem_maximalAtlas).mdifferentiableOn
        (by simp)).mdifferentiableAt (φ.toChart.open_source.mem_nhds hsrc)
    have h1 := hmd_ch.hasMFDerivAt.comp y0 hmd_symm.hasMFDerivAt
    have h2 : HasMFDerivAt (𝓡 2) (𝓡 2) (φ.toChart ∘ φ.toChart.symm) y0
        (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) y0)) :=
      (hasMFDerivAt_id (I := 𝓡 2) y0).congr_of_eventuallyEq hev
    exact DFunLike.congr_fun (h1.mfderiv.symm.trans h2.mfderiv) v_E
  have hV_eq_v : mfderiv (𝓡 2) (𝓡 2) φ.toChart (γ t) (V (γ t)) = v_E := by
    apply φ.coord.injective
    rw [hV_eq]
    exact (LinearEquiv.apply_symm_apply _ _).symm
  have hvec_eq : mfderiv (𝓡 2) (𝓡 2) φ.toChart.symm (φ.coord.symm (ξ t • Pi.single i₀ (1 : ℝ)))
      v_E = V (γ t) :=
    hinv_ch.injective (hderiv_vec.trans hV_eq_v.symm)
  exact hγ_mf.congr_mfderiv (ContinuousLinearMap.ext fun (a : ℝ) => by
    let w : TangentSpace (𝓡 2) (φ.coord.symm (ξ t • Pi.single i₀ (1 : ℝ))) := v_E
    change mfderiv (𝓡 2) (𝓡 2) φ.toChart.symm
      (φ.coord.symm (ξ t • Pi.single i₀ (1 : ℝ))) (a • w) = a • V (γ t)
    rw [ContinuousLinearMap.map_smul]
    exact congrArg (a • ·) hvec_eq)

private lemma eqOn_Icc_of_eqOn_Ioo {S : Type} [TopologicalSpace S] [T2Space S]
    {a b : ℝ} (hab : a < b) {g₁ g₂ : ℝ → S}
    (hg₁ : ContinuousOn g₁ (Icc a b)) (hg₂ : ContinuousOn g₂ (Icc a b))
    (heq : EqOn g₁ g₂ (Ioo a b)) : EqOn g₁ g₂ (Icc a b) := by
  intro t ht
  have hmem : t ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact ht
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.1 hmem
  have h1 : Tendsto (fun n => g₁ (u n)) atTop (𝓝 (g₁ t)) :=
    (hg₁ t ht).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
      (Filter.Eventually.of_forall fun n => Ioo_subset_Icc_self (hu_mem n)))
  have h2 : Tendsto (fun n => g₂ (u n)) atTop (𝓝 (g₂ t)) :=
    (hg₂ t ht).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
      (Filter.Eventually.of_forall fun n => Ioo_subset_Icc_self (hu_mem n)))
  have h12 : Tendsto (fun n => g₁ (u n)) atTop (𝓝 (g₂ t)) :=
    h2.congr fun n => (heq (hu_mem n)).symm
  exact tendsto_nhds_unique h1 h12

/-- Unit-speed integral curve along the `i₀`-axis inside a Morse chart: if `V` pushes forward to
`e_{i₀}` on `(-r, r)`, then the global flow starting at `p` matches `t ↦ φ⁻¹(t • e_{i₀})` on
`[-r, r]`. -/
public theorem globalFlow_axis_unit_speed
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    {f : S → ℝ} {p : S} (φ : MorseChart (EuclideanSpace ℝ (Fin 2)) f p)
    {i₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))} {r : ℝ} (hr : 0 < r)
    (htgt : ∀ x ∈ Icc (-r) r, φ.coord.symm (x • Pi.single i₀ (1 : ℝ)) ∈ φ.toChart.target)
    {V : (x : S) → TangentSpace (𝓡 2) x}
    (hV : ContMDiff (𝓡 2) (𝓡 2).tangent 1 (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 2) S)))
    (hV_axis : ∀ x ∈ Ioo (-r) r,
      φ.coord (mfderiv (𝓡 2) (𝓡 2) φ.toChart
          (φ.toChart.symm (φ.coord.symm (x • Pi.single i₀ (1 : ℝ))))
          (V (φ.toChart.symm (φ.coord.symm (x • Pi.single i₀ (1 : ℝ)))))) =
        Pi.single i₀ (1 : ℝ)) :
    ∀ t ∈ Icc (-r) r,
      globalFlow V hV (isCompleteVectorField_of_compactSpace hV) t p =
        φ.toChart.symm (φ.coord.symm (t • Pi.single i₀ (1 : ℝ))) := by
  let γ : ℝ → S := fun t => φ.toChart.symm (φ.coord.symm (t • Pi.single i₀ (1 : ℝ)))
  have hcurve : IsMIntegralCurveOn γ V (Ioo (-r) r) := fun t ht =>
    (hasMFDerivAt_chart_axis φ (hasDerivAt_id t) (htgt t (Ioo_subset_Icc_self ht))
      (by rw [one_smul]; exact hV_axis t ht)).hasMFDerivWithinAt
  have hγ0 : γ 0 = p := by
    dsimp only [γ]; rw [zero_smul, map_zero, ← φ.apply_self, φ.toChart.left_inv φ.mem_source]
  set cV := isCompleteVectorField_of_compactSpace hV
  have hIoo : EqOn (fun t => globalFlow V hV cV t p) γ (Ioo (-r) r) := fun t ht => by
    dsimp only; rw [globalFlow_apply]
    exact hcurve.eqOn_maximalIntegralCurve hV ⟨by linarith, hr⟩ hγ0 ht
  have hγ_c : ContinuousOn γ (Icc (-r) r) :=
    φ.toChart.continuousOn_symm.comp
      (φ.coord.symm.toLinearMap.continuous_of_finiteDimensional.comp
        (continuous_id.smul continuous_const)).continuousOn htgt
  exact eqOn_Icc_of_eqOn_Ioo (by linarith)
    ((globalFlow V hV cV).continuous continuous_id continuous_const).continuousOn hγ_c hIoo

private lemma eqOn_globalFlow_of_isMIntegralCurveOn_Ioo {S : Type} [TopologicalSpace S]
    [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    {V : (x : S) → TangentSpace (𝓡 2) x}
    (hV : ContMDiff (𝓡 2) (𝓡 2).tangent 1 (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 2) S)))
    {γ : ℝ → S} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hγ_cont : ContinuousOn γ (Icc t₀ t₁))
    (hγ_curve : IsMIntegralCurveOn γ V (Ioo t₀ t₁)) :
    ∀ t ∈ Icc t₀ t₁,
      globalFlow V hV (isCompleteVectorField_of_compactSpace hV) (t - t₀) (γ t₀) = γ t := by
  set cV := isCompleteVectorField_of_compactSpace hV
  set tmid := (t₀ + t₁) / 2
  have hshift : IsMIntegralCurveOn (fun s => γ (s + tmid)) V (Ioo (t₀ - tmid) (t₁ - tmid)) := by
    intro s hs
    have hs' : s + tmid ∈ Ioo t₀ t₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 := hγ_curve (s + tmid) hs'
    have hadd_mf := hasMFDerivAt_iff_hasFDerivAt.2 (((hasDerivAt_id s).add_const tmid).hasFDerivAt)
    have hmaps : MapsTo (fun u : ℝ => u + tmid) (Ioo (t₀ - tmid) (t₁ - tmid)) (Ioo t₀ t₁) :=
      fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine (h1.comp s hadd_mf.hasMFDerivWithinAt hmaps).congr_mfderiv ?_
    exact ContinuousLinearMap.ext_ring (by
      change ((1 : ℝ) * (1 : ℝ)) • V (γ (s + tmid)) = (1 : ℝ) • V (γ (s + tmid))
      simp)
  have heq_Ioo : EqOn (fun s => globalFlow V hV cV s (γ tmid)) (fun s => γ (s + tmid))
      (Ioo (t₀ - tmid) (t₁ - tmid)) := fun s hs => by
    dsimp only; rw [globalFlow_apply]
    exact hshift.eqOn_maximalIntegralCurve hV
      ⟨by dsimp [tmid]; linarith, by dsimp [tmid]; linarith⟩ (by simp) hs
  have heq_Icc : EqOn (fun s => globalFlow V hV cV s (γ tmid)) (fun s => γ (s + tmid))
      (Icc (t₀ - tmid) (t₁ - tmid)) :=
    eqOn_Icc_of_eqOn_Ioo (by linarith)
      ((globalFlow V hV cV).continuous continuous_id continuous_const).continuousOn
      (hγ_cont.comp (continuous_id.add continuous_const).continuousOn fun s hs =>
        ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      heq_Ioo
  have hstart : globalFlow V hV cV (t₀ - tmid) (γ tmid) = γ t₀ := by
    have h := heq_Icc (x := t₀ - tmid) ⟨le_rfl, by linarith⟩
    dsimp only at h; rwa [sub_add_cancel] at h
  have hmid : globalFlow V hV cV (tmid - t₀) (γ t₀) = γ tmid := by
    rw [← hstart, ← (globalFlow V hV cV).map_add,
      show (tmid - t₀) + (t₀ - tmid) = 0 by ring, (globalFlow V hV cV).map_zero_apply]
  intro t ht
  rw [show t - t₀ = (t - tmid) + (tmid - t₀) by ring, (globalFlow V hV cV).map_add, hmid]
  have h := heq_Icc (x := t - tmid) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  dsimp only at h; rwa [sub_add_cancel] at h

/-- Reparameterized integral curve along a positive-speed `i₀`-axis segment `[c, d]` inside a Morse
chart. -/
public theorem globalFlow_axis_reparam
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    {f : S → ℝ} {p : S} (φ : MorseChart (EuclideanSpace ℝ (Fin 2)) f p)
    {i₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))} {c d : ℝ} (hcd : c < d)
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Icc c d)) (hv_pos : ∀ x ∈ Icc c d, 0 < v x)
    (htgt : ∀ x ∈ Icc c d, φ.coord.symm (x • Pi.single i₀ (1 : ℝ)) ∈ φ.toChart.target)
    {V : (x : S) → TangentSpace (𝓡 2) x}
    (hV : ContMDiff (𝓡 2) (𝓡 2).tangent 1 (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 2) S)))
    (hV_axis : ∀ x ∈ Icc c d,
      φ.coord (mfderiv (𝓡 2) (𝓡 2) φ.toChart
          (φ.toChart.symm (φ.coord.symm (x • Pi.single i₀ (1 : ℝ))))
          (V (φ.toChart.symm (φ.coord.symm (x • Pi.single i₀ (1 : ℝ)))))) =
        v x • Pi.single i₀ (1 : ℝ)) :
    ∃ (L : ℝ) (ξ : ℝ → ℝ), 0 < L ∧ Continuous ξ ∧ StrictMono ξ ∧
      ξ 0 = c ∧ ξ L = d ∧
      (∀ t ∈ Icc 0 L, ξ t ∈ Icc c d) ∧
      ∀ t ∈ Icc 0 L,
        globalFlow V hV (isCompleteVectorField_of_compactSpace hV) t
            (φ.toChart.symm (φ.coord.symm (c • Pi.single i₀ (1 : ℝ)))) =
          φ.toChart.symm (φ.coord.symm (ξ t • Pi.single i₀ (1 : ℝ))) := by
  let clamp : ℝ → ℝ := fun x => max c (min d x)
  have hclamp_mem : ∀ x, clamp x ∈ Icc c d := fun x =>
    ⟨le_max_left _ _, max_le hcd.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ x ∈ Icc c d, clamp x = x := fun x hx => by
    simp only [clamp, min_eq_right hx.2, max_eq_right hx.1]
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  let v_ext : ℝ → ℝ := v ∘ clamp
  have hv_ext_cont : Continuous v_ext := hv_cont.comp_continuous hclamp_cont hclamp_mem
  have hv_ext_pos : ∀ x, 0 < v_ext x := fun x => hv_pos _ (hclamp_mem x)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := c) (b := d)).exists_bound_of_continuousOn hv_cont
  have hM_pos : 0 < max M 1 := by positivity
  have hv_le : ∀ x, v_ext x ≤ max M 1 := fun x =>
    ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM _ (hclamp_mem x))).trans (le_max_left _ _)
  let inv_v : ℝ → ℝ := fun x => (v_ext x)⁻¹
  have hinv_cont : Continuous inv_v := hv_ext_cont.inv₀ fun x => (hv_ext_pos x).ne'
  have hinv_lb : ∀ x, (max M 1)⁻¹ ≤ inv_v x := fun x => inv_anti₀ (hv_ext_pos x) (hv_le x)
  let T : ℝ → ℝ := fun x => ∫ s in c..x, inv_v s
  have hT_deriv : ∀ x, HasDerivAt T (inv_v x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hinv_cont.intervalIntegrable c x)
      hinv_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hinv_cont.continuousAt
  have hT_cont : Continuous T := continuous_iff_continuousAt.2 fun x => (hT_deriv x).continuousAt
  have hT_strict : StrictMono T := strictMono_of_deriv_pos fun x => by
    rw [(hT_deriv x).deriv]; exact inv_pos.2 (hv_ext_pos x)
  have hT_c : T c = 0 := intervalIntegral.integral_same
  set L := T d
  have hL_pos : 0 < L := by rw [← hT_c]; exact hT_strict hcd
  have hT_ge : ∀ x, c ≤ x → (max M 1)⁻¹ * (x - c) ≤ T x := fun x hx => by
    have h1 := intervalIntegral.integral_mono_on hx
      (intervalIntegrable_const (μ := volume) (c := (max M 1)⁻¹)) (hinv_cont.intervalIntegrable c x)
      (fun s _ => hinv_lb s)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hT_le : ∀ x, x ≤ c → T x ≤ (max M 1)⁻¹ * (x - c) := fun x hx => by
    have h1 := intervalIntegral.integral_mono_on hx
      (intervalIntegrable_const (μ := volume) (c := (max M 1)⁻¹)) (hinv_cont.intervalIntegrable x c)
      (fun s _ => hinv_lb s)
    have h2 : T x = -(∫ s in x..c, inv_v s) := by
      dsimp only [T]; rw [intervalIntegral.integral_symm]
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hT_top : Tendsto T atTop atTop :=
    tendsto_atTop_mono' atTop (Filter.eventually_atTop.2 ⟨c, hT_ge⟩)
      ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop (inv_pos.2 hM_pos))
  have hT_bot : Tendsto T atBot atBot :=
    tendsto_atBot_mono' atBot (Filter.eventually_atBot.2 ⟨c, hT_le⟩)
      ((tendsto_id.atBot_add tendsto_const_nhds).const_mul_atBot (inv_pos.2 hM_pos))
  have hT_surj : Function.Surjective T := fun y => by
    obtain ⟨x₁, hx₁⟩ := (hT_bot.eventually (eventually_le_atBot y)).exists
    obtain ⟨x₂, hx₂⟩ := (hT_top.eventually (eventually_ge_atTop y)).exists
    rcases le_total x₁ x₂ with h12 | h21
    · obtain ⟨x, _, hx⟩ := intermediate_value_Icc h12 hT_cont.continuousOn ⟨hx₁, hx₂⟩
      exact ⟨x, hx⟩
    · have : T x₂ ≤ T x₁ := hT_strict.monotone h21
      exact ⟨x₁, by linarith⟩
  let eT : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective T hT_strict hT_surj
  let ξ : ℝ → ℝ := eT.symm
  have hξ_cont : Continuous ξ := eT.symm.continuous
  have hξ_strict : StrictMono ξ := eT.symm.strictMono
  have hT_ξ : ∀ y, T (ξ y) = y := fun y => eT.apply_symm_apply y
  have hξ_0 : ξ 0 = c := hT_strict.injective (by rw [hT_ξ 0, hT_c])
  have hξ_L : ξ L = d := hT_strict.injective (hT_ξ L)
  have hξ_mem : ∀ t ∈ Icc 0 L, ξ t ∈ Icc c d := fun t ht =>
    ⟨hξ_0 ▸ hξ_strict.monotone ht.1, hξ_L ▸ hξ_strict.monotone ht.2⟩
  have hξ_deriv : ∀ t ∈ Icc 0 L, HasDerivAt ξ (v (ξ t)) t := fun t ht => by
    have hinv_ne : inv_v (ξ t) ≠ 0 := (inv_pos.2 (hv_ext_pos _)).ne'
    have hd := (hT_deriv (ξ t)).of_local_left_inverse hξ_cont.continuousAt hinv_ne
      (Filter.Eventually.of_forall hT_ξ)
    have heq : v_ext (ξ t) = v (ξ t) := by
      dsimp only [v_ext, comp_apply]; rw [hclamp_eq _ (hξ_mem t ht)]
    simpa only [inv_v, inv_inv, heq] using hd
  let γ : ℝ → S := fun t => φ.toChart.symm (φ.coord.symm (ξ t • Pi.single i₀ (1 : ℝ)))
  have hγ_cont : ContinuousOn γ (Icc 0 L) :=
    φ.toChart.continuousOn_symm.comp
      (φ.coord.symm.toLinearMap.continuous_of_finiteDimensional.comp
        (hξ_cont.smul continuous_const)).continuousOn fun t ht => htgt _ (hξ_mem t ht)
  have hγ_curve : IsMIntegralCurveOn γ V (Ioo 0 L) := fun t ht => by
    have htIcc := Ioo_subset_Icc_self ht
    have hξm := hξ_mem t htIcc
    exact (hasMFDerivAt_chart_axis φ (hξ_deriv t htIcc) (htgt _ hξm)
      (hV_axis _ hξm)).hasMFDerivWithinAt
  have heq := eqOn_globalFlow_of_isMIntegralCurveOn_Ioo hV hL_pos hγ_cont hγ_curve
  refine ⟨L, ξ, hL_pos, hξ_cont, hξ_strict, hξ_0, hξ_L, hξ_mem, fun t ht => ?_⟩
  have h := heq t ht
  simpa only [sub_zero, γ, hξ_0] using h

/-- If two smooth vector fields agree along the open segment `γ((t₀, t₁))` of an integral curve of
`W₁`, then their global flows agree on the closed interval `[t₀, t₁]`. -/
public theorem globalFlow_eq_of_eqOn_Ioo
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    {W₁ W₂ : (x : S) → TangentSpace (𝓡 2) x}
    (hW₁ : ContMDiff (𝓡 2) (𝓡 2).tangent 1 (fun x => (⟨x, W₁ x⟩ : TangentBundle (𝓡 2) S)))
    (hW₂ : ContMDiff (𝓡 2) (𝓡 2).tangent 1 (fun x => (⟨x, W₂ x⟩ : TangentBundle (𝓡 2) S)))
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (p : S)
    (heq : ∀ t ∈ Ioo t₀ t₁,
      W₂ (globalFlow W₁ hW₁ (isCompleteVectorField_of_compactSpace hW₁) t p) =
        W₁ (globalFlow W₁ hW₁ (isCompleteVectorField_of_compactSpace hW₁) t p)) :
    ∀ t ∈ Icc t₀ t₁,
      globalFlow W₂ hW₂ (isCompleteVectorField_of_compactSpace hW₂) (t - t₀)
          (globalFlow W₁ hW₁ (isCompleteVectorField_of_compactSpace hW₁) t₀ p) =
        globalFlow W₁ hW₁ (isCompleteVectorField_of_compactSpace hW₁) t p := by
  set c₁ := isCompleteVectorField_of_compactSpace hW₁
  refine eqOn_globalFlow_of_isMIntegralCurveOn_Ioo hW₂ ht
    ((globalFlow W₁ hW₁ c₁).continuous continuous_id continuous_const).continuousOn
    fun t ht' => ?_
  have h1 := isMIntegralCurve_globalFlow hW₁ c₁ p t
  rw [← heq t ht'] at h1
  exact h1.hasMFDerivWithinAt

/-- Time-reversed version of `globalFlow_eq_of_eqOn_Ioo`: if `W₂ = -W₁` along `t ↦ flow (-t) p` on
`(t₀, t₁)`, then the global flow of `W₂` reverses that segment on `[t₀, t₁]`. -/
public theorem globalFlow_eq_neg_of_eqOn_Ioo
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    {W₁ W₂ : (x : S) → TangentSpace (𝓡 2) x}
    (hW₁ : ContMDiff (𝓡 2) (𝓡 2).tangent 1 (fun x => (⟨x, W₁ x⟩ : TangentBundle (𝓡 2) S)))
    (hW₂ : ContMDiff (𝓡 2) (𝓡 2).tangent 1 (fun x => (⟨x, W₂ x⟩ : TangentBundle (𝓡 2) S)))
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (p : S)
    (heq : ∀ t ∈ Ioo t₀ t₁,
      W₂ (globalFlow W₁ hW₁ (isCompleteVectorField_of_compactSpace hW₁) (-t) p) =
        -(W₁ (globalFlow W₁ hW₁ (isCompleteVectorField_of_compactSpace hW₁) (-t) p))) :
    ∀ t ∈ Icc t₀ t₁,
      globalFlow W₂ hW₂ (isCompleteVectorField_of_compactSpace hW₂) (t - t₀)
          (globalFlow W₁ hW₁ (isCompleteVectorField_of_compactSpace hW₁) (-t₀) p) =
        globalFlow W₁ hW₁ (isCompleteVectorField_of_compactSpace hW₁) (-t) p := by
  set c₁ := isCompleteVectorField_of_compactSpace hW₁
  refine eqOn_globalFlow_of_isMIntegralCurveOn_Ioo hW₂ ht
    ((globalFlow W₁ hW₁ c₁).continuous continuous_neg continuous_const).continuousOn
    fun t ht' => ?_
  have h1 := isMIntegralCurve_globalFlow hW₁ c₁ p (-t)
  have hneg_mf := hasMFDerivAt_iff_hasFDerivAt.2 ((hasDerivAt_id t).neg.hasFDerivAt)
  refine ((h1.comp t hneg_mf).congr_mfderiv ?_).hasMFDerivWithinAt
  exact ContinuousLinearMap.ext_ring (by
    change ((1 : ℝ) * (-1 : ℝ)) • W₁ (globalFlow W₁ hW₁ c₁ (-t) p) =
      (1 : ℝ) • W₂ (globalFlow W₁ hW₁ c₁ (-t) p)
    rw [heq t ht']
    simp)

/-! ### Section 3: Radial cutoff chart vector fields and quadratic-sublevel helpers -/

private def radialBump (r s : ℝ) : ℝ :=
  1 - Real.smoothTransition (16 * s / (5 * r ^ 2) - 4 / 5)

private lemma contDiff_radialBump (r : ℝ) : ContDiff ℝ ∞ (radialBump r) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const))

private lemma radialBump_mem_Icc (r s : ℝ) : radialBump r s ∈ Icc 0 1 := by
  refine ⟨?_, ?_⟩
  · dsimp only [radialBump]; linarith [Real.smoothTransition.le_one (16 * s / (5 * r ^ 2) - 4 / 5)]
  · dsimp only [radialBump]; linarith [Real.smoothTransition.nonneg (16 * s / (5 * r ^ 2) - 4 / 5)]

private lemma radialBump_one_of_le {r s : ℝ} (hr : 0 < r) (hs : s ≤ r ^ 2 / 4) :
    radialBump r s = 1 := by
  have hle : 16 * s / (5 * r ^ 2) - 4 / 5 ≤ 0 := by
    have hden : 0 < 5 * r ^ 2 := by positivity
    rw [sub_nonpos, div_le_iff₀ hden]; linarith
  simp [radialBump, Real.smoothTransition.zero_of_nonpos hle]

private lemma radialBump_zero_of_ge {r s : ℝ} (hr : 0 < r) (hs : 9 * r ^ 2 / 16 ≤ s) :
    radialBump r s = 0 := by
  have hge : 1 ≤ 16 * s / (5 * r ^ 2) - 4 / 5 := by
    have hden : 0 < 5 * r ^ 2 := by positivity
    rw [le_sub_iff_add_le, show (1 : ℝ) + 4 / 5 = 9 / 5 by norm_num, le_div_iff₀ hden]
    linarith
  simp [radialBump, Real.smoothTransition.one_of_one_le hge]

/-- Construct a smooth global vector field `W` supported inside the ball `∑ z_i² ≤ 9 r² / 16` of
a Morse chart `φ`, equal to `ρ(∑ z_i²) • e_{i₀}` in chart coordinates for a smooth radial bump
`ρ : ℝ → [0, 1]` that is `1` on `s ≤ r² / 4` and `0` on `s ≥ 9 r² / 16`. -/
public theorem exists_chart_axis_field
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S]
    {f : S → ℝ} {p : S} (φ : MorseChart (EuclideanSpace ℝ (Fin 2)) f p)
    (i₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) {r : ℝ} (hr : 0 < r)
    (hrT : ∀ z, ‖z‖ < 2 * r → φ.coord.symm z ∈ φ.toChart.target) :
    ∃ (W : (x : S) → TangentSpace (𝓡 2) x) (ρ : ℝ → ℝ),
      ContDiff ℝ ∞ ρ ∧ (∀ s, ρ s ∈ Icc 0 1) ∧
      (∀ s, s ≤ r ^ 2 / 4 → ρ s = 1) ∧ (∀ s, 9 * r ^ 2 / 16 ≤ s → ρ s = 0) ∧
      ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 2) S)) ∧
      (∀ x ∈ φ.toChart.source,
        φ.coord (mfderiv (𝓡 2) (𝓡 2) φ.toChart x (W x)) =
          ρ (∑ i, (φ.coord (φ.toChart x) i) ^ 2) • Pi.single i₀ 1) ∧
      (∀ x, (x ∉ φ.toChart.source ∨ 9 * r ^ 2 / 16 ≤ ∑ i, (φ.coord (φ.toChart x) i) ^ 2) →
        W x = 0) := by
  classical
  let Q : (Fin (finrank ℝ E2) → ℝ) → ℝ := fun z => ∑ i, (z i) ^ 2
  have hQ_cd : ContDiff ℝ ∞ Q :=
    ContDiff.sum fun i _ =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).contDiff).pow 2
  let Lc : E2 →L[ℝ] (Fin (finrank ℝ E2) → ℝ) :=
    ContinuousLinearMap.mk φ.coord.toLinearMap
      φ.coord.toLinearMap.continuous_of_finiteDimensional
  let v₀ : E2 := φ.coord.symm (Pi.single i₀ 1)
  let W_E : E2 → E2 := fun v => radialBump r (Q (φ.coord v)) • v₀
  have hW_E_cd : ContDiff ℝ ∞ W_E :=
    ((contDiff_radialBump r).comp (hQ_cd.comp Lc.contDiff)).smul contDiff_const
  let K_box : Set (Fin (finrank ℝ E2) → ℝ) := {z | Q z ≤ 9 * r ^ 2 / 16}
  have hK_sub : K_box ⊆ closedBall 0 (3 * r / 4) := by
    intro z hz
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hi : (z i) ^ 2 ≤ Q z :=
      Finset.single_le_sum (f := fun j => (z j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hq : Q z ≤ 9 * r ^ 2 / 16 := hz
    rw [Real.norm_eq_abs]; nlinarith [sq_abs (z i), abs_nonneg (z i)]
  have hK_comp : IsCompact K_box :=
    (isCompact_closedBall _ _).of_isClosed_subset
      (isClosed_Iic.preimage hQ_cd.continuous) hK_sub
  have hK_tgt : φ.coord.symm '' K_box ⊆ φ.toChart.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact hrT z ((mem_closedBall_zero_iff.1 (hK_sub hz)).trans_lt (by linarith))
  let K_S : Set S := φ.toChart.symm '' (φ.coord.symm '' K_box)
  have hK_S_closed : IsClosed K_S :=
    ((hK_comp.image φ.coord.symm.toLinearMap.continuous_of_finiteDimensional).image_of_continuousOn
      (φ.toChart.continuousOn_symm.mono hK_tgt)).isClosed
  have hK_S_sub : K_S ⊆ φ.toChart.source := by
    rintro _ ⟨v, hv, rfl⟩; exact φ.toChart.map_target (hK_tgt hv)
  let W_vf : (v : E2) → TangentSpace (𝓡 2) v := fun v => W_E v
  let W : (x : S) → TangentSpace (𝓡 2) x := fun x =>
    if x ∈ φ.toChart.source then VectorField.mpullback (𝓡 2) (𝓡 2) φ.toChart W_vf x else 0
  have hW_zero : ∀ x,
      (x ∉ φ.toChart.source ∨ 9 * r ^ 2 / 16 ≤ Q (φ.coord (φ.toChart x))) → W x = 0 := by
    intro x hx
    dsimp only [W]
    split_ifs with hsrc
    · have hge : 9 * r ^ 2 / 16 ≤ Q (φ.coord (φ.toChart x)) := hx.resolve_left (not_not.2 hsrc)
      have hW0 : W_vf (φ.toChart x) = 0 := by
        dsimp only [W_vf, W_E]; rw [radialBump_zero_of_ge hr hge, zero_smul]; rfl
      rw [VectorField.mpullback_apply, hW0, map_zero]
    · rfl
  have hW_zero_off : ∀ x, x ∉ K_S → W x = 0 := fun x hx => by
    refine hW_zero x ?_
    by_cases hsrc : x ∈ φ.toChart.source
    · right
      have hz_not : φ.coord (φ.toChart x) ∉ K_box := fun hz =>
        hx ⟨φ.toChart x,
          ⟨φ.coord (φ.toChart x), hz, LinearEquiv.symm_apply_apply _ _⟩,
          φ.toChart.left_inv hsrc⟩
      exact (not_le.1 hz_not).le
    · exact Or.inl hsrc
  have hW_cd : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 2) S)) := by
    intro x
    by_cases hx : x ∈ φ.toChart.source
    · have hpb :=
        (contMDiffOn_mpullback φ.mem_maximalAtlas hW_E_cd.contDiffOn x hx).contMDiffAt
          (φ.toChart.open_source.mem_nhds hx)
      refine hpb.congr_of_eventuallyEq ?_
      filter_upwards [φ.toChart.open_source.mem_nhds hx] with y hy
      simp [W, W_vf, hy]
    · have hxK : x ∉ K_S := fun h => hx (hK_S_sub h)
      have h0 : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
          (fun y => (⟨y, (0 : TangentSpace (𝓡 2) y)⟩ : TangentBundle (𝓡 2) S)) x :=
        (Bundle.contMDiff_zeroSection
          (IB := 𝓡 2) (F := E2) (E := TangentSpace (𝓡 2))).contMDiffAt
      refine h0.congr_of_eventuallyEq ?_
      filter_upwards [hK_S_closed.isOpen_compl.mem_nhds hxK] with y hy
      simp [hW_zero_off y hy]
  refine ⟨W, radialBump r, contDiff_radialBump r, radialBump_mem_Icc r,
    fun s hs => radialBump_one_of_le hr hs, fun s hs => radialBump_zero_of_ge hr hs,
    hW_cd, fun x hx => ?_, hW_zero⟩
  have hmf : mfderiv (𝓡 2) (𝓡 2) φ.toChart x (W x) = W_E (φ.toChart x) := by
    simp only [W, hx, ↓reduceIte]
    exact mfderiv_mpullback_apply φ.mem_maximalAtlas_one W_vf hx
  rw [hmf]
  dsimp only [W_E, v₀]
  rw [map_smul, LinearEquiv.apply_symm_apply]

/-- A Euclidean sublevel `{z | ∑ (z i)² ≤ c}` with `c ≤ r²` embeds as a closed subset of `S`
inside a Morse chart whose target contains the ball of radius `2 r`. -/
public theorem isClosed_chart_quad_sublevel
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [T2Space S] {f : S → ℝ} {p : S} (φ : MorseChart (EuclideanSpace ℝ (Fin 2)) f p)
    {r c : ℝ} (hr : 0 < r) (hc : c ≤ r ^ 2)
    (hrT : ∀ z, ‖z‖ < 2 * r → φ.coord.symm z ∈ φ.toChart.target) :
    IsClosed (φ.toChart.symm '' (φ.coord.symm '' {z | ∑ i, (z i) ^ 2 ≤ c})) := by
  have hQ_cont : Continuous (fun z : Fin (finrank ℝ E2) → ℝ => ∑ i, (z i) ^ 2) :=
    (ContDiff.sum fun i _ =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).contDiff (n := 1)).pow 2).continuous
  have hsub : {z : Fin (finrank ℝ E2) → ℝ | ∑ i, (z i) ^ 2 ≤ c} ⊆ closedBall 0 r := by
    intro z hz
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr.le]
    intro i
    have hi : (z i) ^ 2 ≤ ∑ j, (z j) ^ 2 :=
      Finset.single_le_sum (f := fun j => (z j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hz' : ∑ j, (z j) ^ 2 ≤ c := hz
    rw [Real.norm_eq_abs]; nlinarith [sq_abs (z i), abs_nonneg (z i)]
  have hcomp : IsCompact {z : Fin (finrank ℝ E2) → ℝ | ∑ i, (z i) ^ 2 ≤ c} :=
    (isCompact_closedBall 0 r).of_isClosed_subset (isClosed_Iic.preimage hQ_cont) hsub
  have himg := hcomp.image φ.coord.symm.toLinearMap.continuous_of_finiteDimensional
  exact (himg.image_of_continuousOn (φ.toChart.continuousOn_symm.mono fun _ ⟨z, hz, h⟩ =>
    h ▸ hrT z ((mem_closedBall_zero_iff.1 (hsub hz)).trans_lt (by linarith)))).isClosed

/-- Value of `f` along the `i₀`-axis inside a Morse chart `φ`. -/
public theorem chart_axis_eval_eq
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    {f : S → ℝ} {p : S} (φ : MorseChart (EuclideanSpace ℝ (Fin 2)) f p)
    (i₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) {x : ℝ}
    (htgt : φ.coord.symm (x • Pi.single i₀ (1 : ℝ)) ∈ φ.toChart.target) :
    f (φ.toChart.symm (φ.coord.symm (x • Pi.single i₀ (1 : ℝ)))) =
      f p + (2 : ℝ)⁻¹ * (φ.weight i₀ * x ^ 2) := by
  rw [φ.eq_quadratic _ (φ.toChart.map_target htgt), φ.toChart.right_inv htgt,
    LinearEquiv.apply_symm_apply]
  congr 2
  rw [Finset.sum_eq_single i₀]
  · simp [Pi.single_eq_same]
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ i₀) h

/-- Directional derivative `df(V)` along the `i₀`-axis inside a Morse chart `φ`. -/
public theorem mvfderiv_chart_axis_eq
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    {f : S → ℝ} {p : S} (φ : MorseChart (EuclideanSpace ℝ (Fin 2)) f p)
    (i₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) {x v : ℝ}
    (htgt : φ.coord.symm (x • Pi.single i₀ (1 : ℝ)) ∈ φ.toChart.target)
    {V : (y : S) → TangentSpace (𝓡 2) y}
    (hV_eq : φ.coord (mfderiv (𝓡 2) (𝓡 2) φ.toChart
        (φ.toChart.symm (φ.coord.symm (x • Pi.single i₀ (1 : ℝ))))
        (V (φ.toChart.symm (φ.coord.symm (x • Pi.single i₀ (1 : ℝ)))))) =
      v • Pi.single i₀ (1 : ℝ)) :
    mvfderiv (𝓡 2) f (φ.toChart.symm (φ.coord.symm (x • Pi.single i₀ (1 : ℝ))))
        (V (φ.toChart.symm (φ.coord.symm (x • Pi.single i₀ (1 : ℝ))))) =
      φ.weight i₀ * x * v := by
  have hsrc := φ.toChart.map_target htgt
  have h1 := mfderiv_eq_fderiv_comp_of_eqOn φ.mem_maximalAtlas_one φ.eqOn_quadratic hsrc
  let pt : S := φ.toChart.symm (φ.coord.symm (x • Pi.single i₀ (1 : ℝ)))
  let w : E2 := mfderiv (𝓡 2) (𝓡 2) φ.toChart pt (V pt)
  have hval : mvfderiv (𝓡 2) f pt (V pt) = fderiv ℝ φ.quadratic (φ.toChart pt) w :=
    congrArg (fun L => (L (V pt) : ℝ)) h1
  rw [hval, φ.fderiv_quadratic_apply]
  have hw_eq : φ.coord w = v • Pi.single i₀ (1 : ℝ) := hV_eq
  rw [hw_eq, show φ.toChart pt = φ.coord.symm (x • Pi.single i₀ (1 : ℝ)) from
    φ.toChart.right_inv htgt, LinearEquiv.apply_symm_apply]
  rw [Finset.sum_eq_single i₀]
  · simp [Pi.single_eq_same, mul_assoc]
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ i₀) h

/-! ### Section 4: Unstable axis characterization and saddle chart alignment -/

private lemma saddle_unstable_on_axis {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    {f : S → ℝ} {X : (x : S) → TangentSpace (𝓡 2) x} (hX : IsAdaptedPseudoGradient f X)
    {q y : S} (φ : MorseChart E2 f q) {i_u i_s : Fin (finrank ℝ E2)}
    (hwu : φ.weight i_u = -1) (hws : φ.weight i_s = 1)
    (hall : ∀ i, i = i_u ∨ i = i_s)
    (hφ : ∀ x ∈ φ.toChart.source,
      φ.coord (mfderiv (𝓡 2) (𝓡 2) φ.toChart x (X x)) =
        fun i => -(φ.weight i * φ.coord (φ.toChart x) i))
    {R : ℝ} (hR : 0 < R) (hRT : ∀ z, ‖z‖ < 2 * R → φ.coord.symm z ∈ φ.toChart.target)
    (hy_ust : y ∈ hX.flow.unstableSet q) (hy_ne : y ≠ q) :
    ∃ T₀ : ℝ, ∀ t ≤ T₀,
      hX.flow t y ∈ φ.toChart.source ∧
      ‖φ.coord (φ.toChart (hX.flow t y))‖ < R ∧
      φ.coord (φ.toChart (hX.flow t y)) i_s = 0 ∧
      φ.coord (φ.toChart (hX.flow t y)) i_u ≠ 0 ∧
      ∀ s ≤ T₀,
        φ.coord (φ.toChart (hX.flow s y)) i_u =
          Real.exp (s - t) * φ.coord (φ.toChart (hX.flow t y)) i_u := by
  let U_R : Set S := {x ∈ φ.toChart.source | ‖φ.coord (φ.toChart x)‖ < R}
  have hU_open : IsOpen U_R :=
    ((continuous_norm.comp φ.continuous_coord).comp_continuousOn
      φ.toChart.continuousOn).isOpen_inter_preimage φ.toChart.open_source isOpen_Iio
  have hqU : q ∈ U_R := ⟨φ.mem_source, by simp [φ.apply_self, hR]⟩
  have hev := (Flow.mem_unstableSet.1 hy_ust).eventually (hU_open.mem_nhds hqU)
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.1 hev
  -- First prove the stable coordinate vanishes for every `u ≤ T₀`.
  have hstable_zero : ∀ u ≤ T₀, φ.coord (φ.toChart (hX.flow u y)) i_s = 0 := by
    intro u hu
    have huU := hT₀ u hu
    set w := φ.coord (φ.toChart (hX.flow u y))
    by_contra hne
    have habs : 0 < |w i_s| := abs_pos.2 hne
    have h1 : |w i_s| < R := (Real.norm_eq_abs _ ▸ norm_le_pi_norm w i_s).trans_lt huU.2
    set δ := Real.log (3 * R / (2 * |w i_s|))
    have hδ : 0 < δ := Real.log_pos (by rw [one_lt_div (by positivity)]; linarith)
    have hstay : ∀ τ ∈ uIcc 0 (-δ), φ.coord.symm (φ.linearFlow τ w) ∈ φ.toChart.target := by
      intro τ hτ
      rw [uIcc_of_ge (by linarith)] at hτ
      refine hRT _ ?_
      rw [pi_norm_lt_iff (by positivity)]
      intro i
      rcases hall i with hi | hi
      · rw [hi, φ.linearFlow_of_weight_eq_neg_one hwu, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.exp_pos τ)]
        have hexp : Real.exp τ ≤ 1 := Real.exp_le_one_iff.2 hτ.2
        have hwu' : |w i_u| < R := (Real.norm_eq_abs _ ▸ norm_le_pi_norm w i_u).trans_lt huU.2
        nlinarith [abs_nonneg (w i_u)]
      · rw [hi, φ.linearFlow_of_weight_eq_one hws, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.exp_pos (-τ))]
        have hle_exp : Real.exp (-τ) ≤ Real.exp δ := Real.exp_le_exp.2 (by linarith [hτ.1])
        rw [Real.exp_log (by positivity)] at hle_exp
        have hmul : Real.exp (-τ) * |w i_s| ≤ 3 * R / 2 := by
          calc Real.exp (-τ) * |w i_s| ≤ (3 * R / (2 * |w i_s|)) * |w i_s| := by gcongr
            _ = 3 * R / 2 := by field_simp
        linarith
    have hf := hX.flow_toChart_symm_of_forall_mem_uIcc φ hφ hstay
    rw [φ.toChart_symm_coord_symm_coord huU.1, ← hX.flow.map_add] at hf
    have hmem := (hT₀ (-δ + u) (by linarith)).2
    rw [hf, φ.toChart.right_inv (hstay (-δ) right_mem_uIcc), LinearEquiv.apply_symm_apply] at hmem
    have hnorm := (Real.norm_eq_abs _ ▸ norm_le_pi_norm (φ.linearFlow (-δ) w) i_s).trans_lt hmem
    rw [φ.linearFlow_of_weight_eq_one hws, neg_neg, abs_mul, abs_of_pos (Real.exp_pos δ),
      Real.exp_log (by positivity)] at hnorm
    have hval : 3 * R / (2 * |w i_s|) * |w i_s| = 3 * R / 2 := by field_simp
    linarith
  have hlin_formula : ∀ u₁ u₂ : ℝ, u₁ ≤ T₀ → u₂ ≤ u₁ →
      φ.coord (φ.toChart (hX.flow u₂ y)) i_u =
        Real.exp (u₂ - u₁) * φ.coord (φ.toChart (hX.flow u₁ y)) i_u := by
    intro u₁ u₂ hu₁ h21
    have hu₁U := hT₀ u₁ hu₁
    set w := φ.coord (φ.toChart (hX.flow u₁ y))
    have hws0 : w i_s = 0 := hstable_zero u₁ hu₁
    have hstay : ∀ τ ∈ uIcc 0 (u₂ - u₁), φ.coord.symm (φ.linearFlow τ w) ∈ φ.toChart.target := by
      intro τ hτ
      rw [uIcc_of_ge (by linarith)] at hτ
      refine hRT _ ?_
      rw [pi_norm_lt_iff (by positivity)]
      intro i
      rcases hall i with hi | hi
      · rw [hi, φ.linearFlow_of_weight_eq_neg_one hwu, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.exp_pos τ)]
        have hexp : Real.exp τ ≤ 1 := Real.exp_le_one_iff.2 hτ.2
        have hwu' : |w i_u| < R := (Real.norm_eq_abs _ ▸ norm_le_pi_norm w i_u).trans_lt hu₁U.2
        nlinarith [abs_nonneg (w i_u)]
      · rw [hi, φ.linearFlow_of_weight_eq_one hws, hws0, mul_zero, norm_zero]; positivity
    have hf := hX.flow_toChart_symm_of_forall_mem_uIcc φ hφ hstay
    rw [φ.toChart_symm_coord_symm_coord hu₁U.1, ← hX.flow.map_add, sub_add_cancel] at hf
    rw [hf, φ.toChart.right_inv (hstay (u₂ - u₁) right_mem_uIcc), LinearEquiv.apply_symm_apply,
      φ.linearFlow_of_weight_eq_neg_one hwu]
  refine ⟨T₀, fun t ht => ?_⟩
  have htU := hT₀ t ht
  have hzs := hstable_zero t ht
  have hzu_ne : φ.coord (φ.toChart (hX.flow t y)) i_u ≠ 0 := by
    intro h0
    have hz0 : φ.coord (φ.toChart (hX.flow t y)) = 0 := by
      ext i; rcases hall i with rfl | rfl <;> assumption
    have hftq : hX.flow t y = q := by
      have hch0 : φ.toChart (hX.flow t y) = 0 := by
        rw [← LinearEquiv.symm_apply_apply φ.coord (φ.toChart (hX.flow t y)), hz0, map_zero]
      exact φ.toChart.injOn htU.1 φ.mem_source (hch0.trans φ.apply_self.symm)
    have hq_crit : mfderiv (𝓡 2) 𝓘(ℝ) f q = 0 := (φ.mfderiv_eq_zero_iff φ.mem_source).2 rfl
    have hyq : y = q := by
      calc y = hX.flow (-t) (hX.flow t y) := by
            rw [← hX.flow.map_add, neg_add_cancel, hX.flow.map_zero_apply]
        _ = hX.flow (-t) q := by rw [hftq]
        _ = q := hX.flow_apply_of_mfderiv_eq_zero hq_crit (-t)
    exact hy_ne hyq
  refine ⟨htU.1, htU.2, hzs, hzu_ne, fun s hs => ?_⟩
  rcases le_total s t with hst | hts
  · exact hlin_formula t s ht hst
  · have h := hlin_formula s t hs hts
    rw [h, ← mul_assoc, ← Real.exp_add, show s - t + (t - s) = 0 by ring, Real.exp_zero, one_mul]

/-- Extract and orient a Morse chart `φq` at an index-`1` saddle `q` so that the unstable orbit
`y₁` heading to `m₁` enters along the negative `i_u`-axis and the unstable orbit `y₂` heading to
a distinct minimum `m₂` exits along the positive `i_u`-axis. -/
public theorem align_saddle_chart
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    {f : S → ℝ} {X : (x : S) → TangentSpace (𝓡 2) x} (hX : IsAdaptedPseudoGradient f X)
    {q m₁ m₂ y₁ y₂ : S} (hq_crit : mfderiv (𝓡 2) 𝓘(ℝ) f q = 0)
    (hq1 : manifoldMorseIndex (𝓡 2) f q = 1) (hm_ne : m₁ ≠ m₂)
    (hy₁ : y₁ ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet m₁)
    (hy₂ : y₂ ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet m₂)
    (hy₁_ne : y₁ ≠ q) (hy₂_ne : y₂ ≠ q) :
    ∃ (φq : MorseChart (EuclideanSpace ℝ (Fin 2)) f q)
      (i_u i_s : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) (Tq₁ Tq₂ : ℝ),
      i_u ≠ i_s ∧ (∀ i, i = i_u ∨ i = i_s) ∧ φq.weight i_u = -1 ∧ φq.weight i_s = 1 ∧
      (∀ x ∈ φq.toChart.source,
        φq.coord (mfderiv (𝓡 2) (𝓡 2) φq.toChart x (X x)) =
          fun i => -(φq.weight i * φq.coord (φq.toChart x) i)) ∧
      (∀ t ≤ Tq₁, hX.flow t y₁ ∈ φq.toChart.source ∧
        φq.coord (φq.toChart (hX.flow t y₁)) i_s = 0 ∧
        φq.coord (φq.toChart (hX.flow t y₁)) i_u < 0 ∧
        ∀ s ≤ Tq₁, φq.coord (φq.toChart (hX.flow s y₁)) i_u =
          Real.exp (s - t) * φq.coord (φq.toChart (hX.flow t y₁)) i_u) ∧
      (∀ t ≤ Tq₂, hX.flow t y₂ ∈ φq.toChart.source ∧
        φq.coord (φq.toChart (hX.flow t y₂)) i_s = 0 ∧
        0 < φq.coord (φq.toChart (hX.flow t y₂)) i_u ∧
        ∀ s ≤ Tq₂, φq.coord (φq.toChart (hX.flow s y₂)) i_u =
          Real.exp (s - t) * φq.coord (φq.toChart (hX.flow t y₂)) i_u) := by
  obtain ⟨φq_raw, hφq_raw⟩ := hX.exists_morseChart q hq_crit
  obtain ⟨i_u, i_s, hiq_ne, hwu_raw, hws_raw, hiq_all⟩ := exists_saddle_indices φq_raw hq1
  obtain ⟨Rq_0, hRq_0, hRq_0T⟩ := φq_raw.exists_pos_forall_norm_lt_mem_target
  obtain ⟨Tq₁_raw, hTq₁_raw⟩ := saddle_unstable_on_axis hX φq_raw hwu_raw hws_raw hiq_all
    hφq_raw (by positivity : 0 < Rq_0 / 2) (fun z hz => hRq_0T z (by linarith)) hy₁.1 hy₁_ne
  obtain ⟨Tq₂_raw, hTq₂_raw⟩ := saddle_unstable_on_axis hX φq_raw hwu_raw hws_raw hiq_all
    hφq_raw (by positivity : 0 < Rq_0 / 2) (fun z hz => hRq_0T z (by linarith)) hy₂.1 hy₂_ne
  set u₁ := φq_raw.coord (φq_raw.toChart (hX.flow Tq₁_raw y₁)) i_u
  set u₂ := φq_raw.coord (φq_raw.toChart (hX.flow Tq₂_raw y₂)) i_u
  have hu₁_ne : u₁ ≠ 0 := (hTq₁_raw Tq₁_raw le_rfl).2.2.2.1
  have hu₂_ne : u₂ ≠ 0 := (hTq₂_raw Tq₂_raw le_rfl).2.2.2.1
  have hopp : u₁ * u₂ < 0 := by
    by_contra hnn
    have hpos : 0 < u₁ * u₂ := (not_lt.1 hnn).lt_of_ne' (mul_ne_zero hu₁_ne hu₂_ne)
    have hdiv_pos : 0 < u₁ / u₂ := by
      rcases lt_or_gt_of_ne hu₁_ne with h1 | h1
      · exact div_pos_of_neg_of_neg h1 (by nlinarith)
      · exact div_pos h1 (by nlinarith)
    have hsame_pt : ∃ Δ : ℝ, hX.flow Δ y₁ = y₂ := by
      rcases le_or_gt (|u₁|) (|u₂|) with hle | hgt
      · set s₂ := Tq₂_raw + Real.log (u₁ / u₂)
        have hs₂_le : s₂ ≤ Tq₂_raw := by
          have hle1 : u₁ / u₂ ≤ 1 := by
            have : |u₁ / u₂| ≤ 1 := by rw [abs_div, div_le_one (abs_pos.2 hu₂_ne)]; exact hle
            rwa [abs_of_pos hdiv_pos] at this
          linarith [Real.log_nonpos hdiv_pos.le hle1]
        have hcoord_eq : φq_raw.coord (φq_raw.toChart (hX.flow s₂ y₂)) =
            φq_raw.coord (φq_raw.toChart (hX.flow Tq₁_raw y₁)) := by
          ext i
          rcases hiq_all i with rfl | rfl
          · rw [(hTq₂_raw Tq₂_raw le_rfl).2.2.2.2 s₂ hs₂_le]
            simp only [s₂, add_sub_cancel_left, Real.exp_log hdiv_pos]
            exact div_mul_cancel₀ u₁ hu₂_ne
          · rw [(hTq₂_raw s₂ hs₂_le).2.2.1, (hTq₁_raw Tq₁_raw le_rfl).2.2.1]
        have hpt_eq : hX.flow s₂ y₂ = hX.flow Tq₁_raw y₁ :=
          φq_raw.toChart.injOn (hTq₂_raw s₂ hs₂_le).1 (hTq₁_raw Tq₁_raw le_rfl).1
            (φq_raw.coord.injective hcoord_eq)
        refine ⟨Tq₁_raw - s₂, ?_⟩
        rw [sub_eq_add_neg, add_comm, hX.flow.map_add, ← hpt_eq,
          ← hX.flow.map_add, neg_add_cancel, hX.flow.map_zero_apply]
      · set s₁ := Tq₁_raw + Real.log (u₂ / u₁)
        have hdiv2_pos : 0 < u₂ / u₁ := by rw [← inv_div]; exact inv_pos.2 hdiv_pos
        have hs₁_le : s₁ ≤ Tq₁_raw := by
          have hle1 : u₂ / u₁ ≤ 1 := by
            have : |u₂ / u₁| ≤ 1 := by rw [abs_div, div_le_one (abs_pos.2 hu₁_ne)]; exact hgt.le
            rwa [abs_of_pos hdiv2_pos] at this
          linarith [Real.log_nonpos hdiv2_pos.le hle1]
        have hcoord_eq : φq_raw.coord (φq_raw.toChart (hX.flow s₁ y₁)) =
            φq_raw.coord (φq_raw.toChart (hX.flow Tq₂_raw y₂)) := by
          ext i
          rcases hiq_all i with rfl | rfl
          · rw [(hTq₁_raw Tq₁_raw le_rfl).2.2.2.2 s₁ hs₁_le]
            simp only [s₁, add_sub_cancel_left, Real.exp_log hdiv2_pos]
            exact div_mul_cancel₀ u₂ hu₁_ne
          · rw [(hTq₁_raw s₁ hs₁_le).2.2.1, (hTq₂_raw Tq₂_raw le_rfl).2.2.1]
        have hpt_eq : hX.flow s₁ y₁ = hX.flow Tq₂_raw y₂ :=
          φq_raw.toChart.injOn (hTq₁_raw s₁ hs₁_le).1 (hTq₂_raw Tq₂_raw le_rfl).1
            (φq_raw.coord.injective hcoord_eq)
        refine ⟨s₁ - Tq₂_raw, ?_⟩
        rw [sub_eq_add_neg, add_comm, hX.flow.map_add, hpt_eq,
          ← hX.flow.map_add, neg_add_cancel, hX.flow.map_zero_apply]
    obtain ⟨Δ, hΔ⟩ := hsame_pt
    have hy₂_m₁ : y₂ ∈ hX.flow.stableSet m₁ := hΔ ▸ Flow.isInvariant_stableSet hX.flow m₁ Δ hy₁.2
    exact hm_ne (tendsto_nhds_unique (Flow.mem_stableSet.1 hy₂_m₁) (Flow.mem_stableSet.1 hy₂.2))
  rcases lt_or_gt_of_ne hu₁_ne with hu₁_neg | hu₁_pos
  · have hu₂_pos : 0 < u₂ := by nlinarith
    refine ⟨φq_raw, i_u, i_s, Tq₁_raw, Tq₂_raw, hiq_ne, hiq_all, hwu_raw, hws_raw, hφq_raw,
      fun t ht => ⟨(hTq₁_raw t ht).1, (hTq₁_raw t ht).2.2.1, ?_, (hTq₁_raw t ht).2.2.2.2⟩,
      fun t ht => ⟨(hTq₂_raw t ht).1, (hTq₂_raw t ht).2.2.1, ?_, (hTq₂_raw t ht).2.2.2.2⟩⟩
    · rw [(hTq₁_raw Tq₁_raw le_rfl).2.2.2.2 t ht]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) hu₁_neg
    · rw [(hTq₂_raw Tq₂_raw le_rfl).2.2.2.2 t ht]
      exact mul_pos (Real.exp_pos _) hu₂_pos
  · have hu₂_neg : u₂ < 0 := by nlinarith
    obtain ⟨φq', hch', hw', hfu, hfs, hφq'⟩ :=
      flip_saddle_chart φq_raw (i_u := i_u) (i_s := i_s) hφq_raw
    refine ⟨φq', i_u, i_s, Tq₁_raw, Tq₂_raw, hiq_ne, hiq_all, hw' ▸ hwu_raw, hw' ▸ hws_raw, hφq',
      fun t ht => ⟨hch' ▸ (hTq₁_raw t ht).1, ?_, ?_, fun s hs => ?_⟩,
      fun t ht => ⟨hch' ▸ (hTq₂_raw t ht).1, ?_, ?_, fun s hs => ?_⟩⟩
    · rw [hch', hfs _ hiq_ne.symm, (hTq₁_raw t ht).2.2.1]
    · rw [hch', hfu, (hTq₁_raw Tq₁_raw le_rfl).2.2.2.2 t ht]
      linarith [mul_pos (Real.exp_pos (t - Tq₁_raw)) hu₁_pos]
    · rw [hch', hfu, hfu, (hTq₁_raw t ht).2.2.2.2 s hs]; ring
    · rw [hch', hfs _ hiq_ne.symm, (hTq₂_raw t ht).2.2.1]
    · rw [hch', hfu, (hTq₂_raw Tq₂_raw le_rfl).2.2.2.2 t ht]
      linarith [mul_neg_of_pos_of_neg (Real.exp_pos (t - Tq₂_raw)) hu₂_neg]
    · rw [hch', hfu, hfu, (hTq₂_raw t ht).2.2.2.2 s hs]; ring

public lemma reg_of_mem_unstable_inter_stable {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    {f₁ : S → ℝ} {X : (x : S) → TangentSpace (𝓡 2) x}
    (hX : IsAdaptedPseudoGradient f₁ X) {q m y : S}
    (hq1 : manifoldMorseIndex (𝓡 2) f₁ q = 1)
    (hy : y ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet m)
    (hm0 : manifoldMorseIndex (𝓡 2) f₁ m = 0) (t : ℝ) :
    mfderiv (𝓡 2) 𝓘(ℝ) f₁ (hX.flow t y) ≠ 0 := by
  intro h0
  have hfix := hX.flow_apply_of_mfderiv_eq_zero h0
  have heqm : hX.flow t y = m := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun τ => (hfix τ).symm)
    (Flow.mem_stableSet.1 (Flow.isInvariant_stableSet hX.flow m t hy.2))
  have heqq : hX.flow t y = q := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun τ => (hfix τ).symm)
    (Flow.mem_unstableSet.1 (Flow.isInvariant_unstableSet hX.flow q t hy.1))
  have : q = m := heqq.symm.trans heqm
  rw [this] at hq1; omega

public theorem exists_aligned_arc_charts
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {f : S → ℝ} (hf : IsMorse (𝓡 2) f)
    (h2 : 2 ≤ (criticalCount (𝓡 2) f 0).toNat) :
    ∃ (f₁ : S → ℝ) (X : (x : S) → TangentSpace (𝓡 2) x) (hX : IsAdaptedPseudoGradient f₁ X)
      (q m₁ m₂ y₁ y₂ : S)
      (φ₁ : MorseChart (EuclideanSpace ℝ (Fin 2)) f₁ m₁)
      (i₁₀ i₁₁ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) (r₁ R_hit T₁_in : ℝ)
      (φq : MorseChart (EuclideanSpace ℝ (Fin 2)) f₁ q)
      (i_u i_s : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) (r_q Tq₁ Tq₁' Tq₂ t_R : ℝ),
      IsMorse (𝓡 2) f₁ ∧ (∀ j, criticalCount (𝓡 2) f₁ j = criticalCount (𝓡 2) f j) ∧
      mfderiv (𝓡 2) 𝓘(ℝ) f₁ q = 0 ∧ manifoldMorseIndex (𝓡 2) f₁ q = 1 ∧
      mfderiv (𝓡 2) 𝓘(ℝ) f₁ m₁ = 0 ∧ manifoldMorseIndex (𝓡 2) f₁ m₁ = 0 ∧
      mfderiv (𝓡 2) 𝓘(ℝ) f₁ m₂ = 0 ∧ manifoldMorseIndex (𝓡 2) f₁ m₂ = 0 ∧
      m₁ ≠ m₂ ∧ m₁ ≠ q ∧
      y₁ ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet m₁ ∧
      y₂ ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet m₂ ∧
      i₁₀ ≠ i₁₁ ∧ (∀ i, i = i₁₀ ∨ i = i₁₁) ∧ (∀ i, φ₁.weight i = 1) ∧
      (∀ y ∈ φ₁.toChart.source,
        φ₁.coord (mfderiv (𝓡 2) (𝓡 2) φ₁.toChart y (X y)) =
          fun i => -(φ₁.weight i * φ₁.coord (φ₁.toChart y) i)) ∧
      0 < r₁ ∧ r₁ < R_hit ∧
      (∀ z, ‖z‖ < 2 * r₁ → φ₁.coord.symm z ∈ φ₁.toChart.target) ∧
      (∀ x : ℝ, 0 < x → x ≤ R_hit →
        hX.flow (T₁_in + Real.log (R_hit / x)) y₁ =
          φ₁.toChart.symm (φ₁.coord.symm (x • Pi.single i₁₀ (1 : ℝ)))) ∧
      i_u ≠ i_s ∧ (∀ i, i = i_u ∨ i = i_s) ∧ φq.weight i_u = -1 ∧ φq.weight i_s = 1 ∧
      (∀ x ∈ φq.toChart.source,
        φq.coord (mfderiv (𝓡 2) (𝓡 2) φq.toChart x (X x)) =
          fun i => -(φq.weight i * φq.coord (φq.toChart x) i)) ∧
      0 < r_q ∧ (∀ z, ‖z‖ < 2 * r_q → φq.coord.symm z ∈ φq.toChart.target) ∧
      Tq₁' ≤ Tq₁ ∧ Tq₁' < T₁_in + Real.log (R_hit / (3 * r₁ / 4)) ∧ Tq₂ < t_R ∧
      f₁ (hX.flow t_R y₂) < f₁ m₁ ∧
      (∀ t ≤ Tq₁,
        hX.flow t y₁ ∈ φq.toChart.source ∧
        φq.coord (φq.toChart (hX.flow t y₁)) i_s = 0 ∧
        φq.coord (φq.toChart (hX.flow t y₁)) i_u < 0 ∧
        ∀ s ≤ Tq₁, φq.coord (φq.toChart (hX.flow s y₁)) i_u =
          Real.exp (s - t) * φq.coord (φq.toChart (hX.flow t y₁)) i_u) ∧
      (∀ t ≤ Tq₂,
        hX.flow t y₂ ∈ φq.toChart.source ∧
        φq.coord (φq.toChart (hX.flow t y₂)) i_s = 0 ∧
        0 < φq.coord (φq.toChart (hX.flow t y₂)) i_u ∧
        ∀ s ≤ Tq₂, φq.coord (φq.toChart (hX.flow s y₂)) i_u =
          Real.exp (s - t) * φq.coord (φq.toChart (hX.flow t y₂)) i_u) ∧
      r_q < -(φq.coord (φq.toChart (hX.flow Tq₁' y₁)) i_u) ∧
      r_q < φq.coord (φq.toChart (hX.flow Tq₂ y₂)) i_u ∧
      Disjoint (φq.toChart.symm '' (φq.coord.symm '' closedBall 0 r_q))
        ((φ₁.toChart.symm '' (φ₁.coord.symm '' closedBall 0 r₁)) ∪
          ((fun t => hX.flow t y₁) '' Icc Tq₁' (T₁_in + Real.log (R_hit / (r₁ / 2)))) ∪
          ((fun t => hX.flow t y₂) '' Icc Tq₂ t_R)) := by
  classical
  obtain ⟨f₁, X, hX, q, m₁, m₂, y₁, y₂, hf₁, hcnt, hq_crit, hq1, hm₁_crit, hm₁_0, hm₂_crit,
    hm₂_0, hm_ne, hfm₂_lt, hfm₁_lt, hy₁, hy₂⟩ := exists_cancelling_saddle hf h2
  have hmq : m₁ ≠ q := fun h => by rw [h] at hm₁_0; omega
  have hreg_orbit : ∀ {y m : S}, y ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet m →
      manifoldMorseIndex (𝓡 2) f₁ m = 0 →
      ∀ t : ℝ, mfderiv (𝓡 2) 𝓘(ℝ) f₁ (hX.flow.toFun t y) ≠ 0 :=
    fun hy hm0 => reg_of_mem_unstable_inter_stable hX hq1 hy hm0
  have hy₁_ne_q : y₁ ≠ q := fun h => by
    have := hreg_orbit hy₁ hm₁_0 0; rw [hX.flow.map_zero_apply, h] at this; exact this hq_crit
  have hy₂_ne_q : y₂ ≠ q := fun h => by
    have := hreg_orbit hy₂ hm₂_0 0; rw [hX.flow.map_zero_apply, h] at this; exact this hq_crit
  obtain ⟨φ₁_raw, hφ₁_raw⟩ := hX.exists_morseChart m₁ hm₁_crit
  obtain ⟨R₁_raw, hR₁_raw, hR₁_rawT⟩ := φ₁_raw.exists_pos_forall_norm_lt_mem_target
  obtain ⟨T₁_in, hT₁_src, hT₁_norm⟩ : ∃ T : ℝ, hX.flow T y₁ ∈ φ₁_raw.toChart.source ∧
      ‖φ₁_raw.coord (φ₁_raw.toChart (hX.flow T y₁))‖ < R₁_raw / 4 := by
    let U : Set S := {x ∈ φ₁_raw.toChart.source | ‖φ₁_raw.coord (φ₁_raw.toChart x)‖ < R₁_raw / 4}
    have hUo : IsOpen U :=
      ((continuous_norm.comp φ₁_raw.continuous_coord).comp_continuousOn
        φ₁_raw.toChart.continuousOn).isOpen_inter_preimage φ₁_raw.toChart.open_source isOpen_Iio
    have hmU : m₁ ∈ U := ⟨φ₁_raw.mem_source, by
      simp only [MorseChart.apply_self, map_zero, norm_zero]; positivity⟩
    obtain ⟨T, hT⟩ := ((Flow.mem_stableSet.1 hy₁.2).eventually (hUo.mem_nhds hmU)).exists
    exact ⟨T, hT.1, hT.2⟩
  have hz₁_ne : φ₁_raw.coord (φ₁_raw.toChart (hX.flow T₁_in y₁)) ≠ 0 := by
    intro h0
    have hft : hX.flow T₁_in y₁ = m₁ := by
      have hch : φ₁_raw.toChart (hX.flow T₁_in y₁) = 0 := by
        rw [← LinearEquiv.symm_apply_apply φ₁_raw.coord (φ₁_raw.toChart (hX.flow T₁_in y₁)),
          h0, map_zero]
      exact φ₁_raw.toChart.injOn hT₁_src φ₁_raw.mem_source (hch.trans φ₁_raw.apply_self.symm)
    exact hreg_orbit hy₁ hm₁_0 T₁_in (hft.symm ▸ hm₁_crit)
  obtain ⟨φ₁, i₁₀, i₁₁, R_hit, hi₁_ne, hi₁_all, hφ₁_w, hR_hit_pos, hφ₁_ch, hφ₁_hit, hφ₁⟩ :=
    rotate_min_chart φ₁_raw hm₁_0 hφ₁_raw hz₁_ne
  obtain ⟨R₁_0, hR₁_0, hR₁_0T⟩ := φ₁.exists_pos_forall_norm_lt_mem_target
  obtain ⟨φq, i_u, i_s, Tq₁, Tq₂, hiq_ne, hiq_all, hwu, hws, hφq, hTq₁, hTq₂⟩ :=
    align_saddle_chart hX hq_crit hq1 hm_ne hy₁ hy₂ hy₁_ne_q hy₂_ne_q
  obtain ⟨Rq_1, hRq_1, hRq_1T⟩ := φq.exists_pos_forall_norm_lt_mem_target
  obtain ⟨t_R, ht_R_gt, hf_tR⟩ : ∃ t_R : ℝ, Tq₂ < t_R ∧ f₁ (hX.flow t_R y₂) < f₁ m₁ := by
    have hcont : ContinuousAt f₁ m₂ := hf₁.contMDiff.continuous.continuousAt
    have hev := (hcont.tendsto.comp (Flow.mem_stableSet.1 hy₂.2)).eventually
      (Iio_mem_nhds hfm₂_lt)
    obtain ⟨t, ht⟩ := (hev.and (eventually_gt_atTop Tq₂)).exists
    exact ⟨t, ht.2, ht.1⟩
  have hT₁_hit_φ₁ : φ₁.coord (φ₁.toChart (hX.flow T₁_in y₁)) = R_hit • Pi.single i₁₀ 1 := by
    rw [hφ₁_ch, ← hφ₁_hit, LinearEquiv.symm_apply_apply]
  obtain ⟨r₁, hr₁_pos, hr₁_T, hr₁_lt_hit, hq_not_K₁⟩ : ∃ r₁ : ℝ, 0 < r₁ ∧
      (∀ z, ‖z‖ < 2 * r₁ → φ₁.coord.symm z ∈ φ₁.toChart.target) ∧
      r₁ < R_hit ∧
      q ∉ φ₁.toChart.symm '' (φ₁.coord.symm '' closedBall 0 r₁) := by
    obtain ⟨U₁, Uq, hU₁o, _, hmU₁, hqUq, hdisj⟩ := t2_separation hmq
    have h0 : φ₁.coord.symm 0 ∈ φ₁.toChart.target := by
      rw [map_zero, ← φ₁.apply_self]; exact φ₁.toChart.map_source φ₁.mem_source
    have hcont : ContinuousAt (fun z : Fin (finrank ℝ E2) → ℝ =>
        φ₁.toChart.symm (φ₁.coord.symm z)) 0 :=
      (φ₁.toChart.continuousOn_symm.continuousAt (φ₁.toChart.open_target.mem_nhds h0)).comp
        φ₁.coord.symm.toLinearMap.continuous_of_finiteDimensional.continuousAt
    have h0_eq : φ₁.toChart.symm (φ₁.coord.symm 0) = m₁ := by
      rw [map_zero, ← φ₁.apply_self, φ₁.toChart.left_inv φ₁.mem_source]
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.1
      (hcont.preimage_mem_nhds (h0_eq.symm ▸ hU₁o.mem_nhds hmU₁))
    set r₁ := min (R₁_0 / 4) (min (R_hit / 2) (δ / 2))
    have hr1_le_R : r₁ ≤ R₁_0 / 4 := min_le_left _ _
    have hr1_le_hit : r₁ ≤ R_hit / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hr1_le_δ : r₁ ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨r₁, by positivity, fun z hz => hR₁_0T z (by linarith), by linarith, ?_⟩
    rintro ⟨v, ⟨z, hz, rfl⟩, hqv⟩
    have hz_ball : z ∈ Metric.ball 0 δ :=
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt (by linarith))
    exact hdisj.le_bot ⟨hqv ▸ hδ_sub hz_ball, hqUq⟩
  have hy₁_in_φ₁ : ∀ s : ℝ, 0 ≤ s →
      hX.flow (T₁_in + s) y₁ =
        φ₁.toChart.symm (φ₁.coord.symm ((R_hit * Real.exp (-s)) • Pi.single i₁₀ (1 : ℝ))) := by
    intro s hs
    have hstay : ∀ τ ∈ uIcc 0 s,
        φ₁.coord.symm (φ₁.linearFlow τ (R_hit • Pi.single i₁₀ (1 : ℝ))) ∈ φ₁.toChart.target := by
      intro τ hτ
      rw [uIcc_of_le hs] at hτ
      have hlin_eq : φ₁.linearFlow τ (R_hit • Pi.single i₁₀ (1 : ℝ)) =
          Real.exp (-τ) • (R_hit • Pi.single i₁₀ (1 : ℝ)) := by
        ext i; simp only [φ₁.linearFlow_of_weight_eq_one (hφ₁_w i), Pi.smul_apply, smul_eq_mul]
      have hlt_raw : ‖φ₁_raw.coord (φ₁.coord.symm
          (φ₁.linearFlow τ (R_hit • Pi.single i₁₀ (1 : ℝ))))‖ < R₁_raw := by
        rw [hlin_eq, map_smul, map_smul, norm_smul, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos (-τ))]
        have hsymm_eq : φ₁.coord.symm (R_hit • Pi.single i₁₀ (1 : ℝ)) =
            φ₁_raw.toChart (hX.flow T₁_in y₁) := by
          rw [← hφ₁_ch, ← hT₁_hit_φ₁, LinearEquiv.symm_apply_apply]
        rw [hsymm_eq]
        have hexp : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hτ.1])
        nlinarith [norm_nonneg (φ₁_raw.coord (φ₁_raw.toChart (hX.flow T₁_in y₁))), hT₁_norm]
      rw [hφ₁_ch]
      have htgt := hR₁_rawT _ hlt_raw
      rwa [LinearEquiv.symm_apply_apply] at htgt
    have hf := hX.flow_toChart_symm_of_forall_mem_uIcc φ₁ hφ₁ hstay
    have hpt0 : φ₁.toChart.symm (φ₁.coord.symm (R_hit • Pi.single i₁₀ (1 : ℝ))) =
        hX.flow T₁_in y₁ := by
      rw [← hT₁_hit_φ₁, LinearEquiv.symm_apply_apply, φ₁.toChart.left_inv (hφ₁_ch ▸ hT₁_src)]
    rw [hpt0, ← hX.flow.map_add, add_comm] at hf
    have hlin : φ₁.linearFlow s (R_hit • Pi.single i₁₀ (1 : ℝ)) =
        (R_hit * Real.exp (-s)) • Pi.single i₁₀ (1 : ℝ) := by
      ext i
      rw [φ₁.linearFlow_of_weight_eq_one (hφ₁_w i), Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul]
      ring
    rw [← hlin]; exact hf
  have hy₁_at_x : ∀ x : ℝ, 0 < x → x ≤ R_hit →
      hX.flow (T₁_in + Real.log (R_hit / x)) y₁ =
        φ₁.toChart.symm (φ₁.coord.symm (x • Pi.single i₁₀ (1 : ℝ))) := fun x hx hle => by
    have hnn : 0 ≤ Real.log (R_hit / x) := Real.log_nonneg (by rw [one_le_div hx]; exact hle)
    rw [hy₁_in_φ₁ _ hnn, Real.exp_neg, Real.exp_log (div_pos hR_hit_pos hx)]
    congr 3; field_simp
  set t₁_half := T₁_in + Real.log (R_hit / (r₁ / 2))
  set t₁_34 := T₁_in + Real.log (R_hit / (3 * r₁ / 4))
  set Tq₁' := min Tq₁ (t₁_34 - 1)
  have hTq₁'_le : Tq₁' ≤ Tq₁ := min_le_left _ _
  have hTq₁'_lt : Tq₁' < t₁_34 := by linarith [min_le_right Tq₁ (t₁_34 - 1)]
  let K₁ : Set S := φ₁.toChart.symm '' (φ₁.coord.symm '' closedBall 0 r₁)
  have hK₁_comp : IsCompact K₁ :=
    ((isCompact_closedBall 0 r₁).image
      φ₁.coord.symm.toLinearMap.continuous_of_finiteDimensional).image_of_continuousOn
      (φ₁.toChart.continuousOn_symm.mono fun _ ⟨z, hz, h⟩ =>
        h ▸ hr₁_T z ((mem_closedBall_zero_iff.1 hz).trans_lt (by linarith)))
  let C₁ : Set S := (fun t => hX.flow t y₁) '' Icc Tq₁' t₁_half
  let C₂ : Set S := (fun t => hX.flow t y₂) '' Icc Tq₂ t_R
  have hC₁_comp : IsCompact C₁ :=
    isCompact_Icc.image (hX.flow.continuous continuous_id continuous_const)
  have hC₂_comp : IsCompact C₂ :=
    isCompact_Icc.image (hX.flow.continuous continuous_id continuous_const)
  have hq_not_bad : q ∉ K₁ ∪ C₁ ∪ C₂ := by
    rintro ((h | ⟨t, _, ht⟩) | ⟨t, _, ht⟩)
    · exact hq_not_K₁ h
    · dsimp only at ht; exact hreg_orbit hy₁ hm₁_0 t (by rw [ht]; exact hq_crit)
    · dsimp only at ht; exact hreg_orbit hy₂ hm₂_0 t (by rw [ht]; exact hq_crit)
  have hbad_closed : IsClosed (K₁ ∪ C₁ ∪ C₂) :=
    (hK₁_comp.isClosed.union hC₁_comp.isClosed).union hC₂_comp.isClosed
  set u₁_base := -(φq.coord (φq.toChart (hX.flow Tq₁' y₁)) i_u)
  set u₂_base := φq.coord (φq.toChart (hX.flow Tq₂ y₂)) i_u
  have hu₁_base_pos : 0 < u₁_base := by linarith [(hTq₁ Tq₁' hTq₁'_le).2.2.1]
  have hu₂_base_pos : 0 < u₂_base := (hTq₂ Tq₂ le_rfl).2.2.1
  obtain ⟨r_q, hr_q_pos, hr_q_T, hr_q_lt₁, hr_q_lt₂, hKq_disj⟩ : ∃ r_q : ℝ, 0 < r_q ∧
      (∀ z, ‖z‖ < 2 * r_q → φq.coord.symm z ∈ φq.toChart.target) ∧
      r_q < u₁_base ∧ r_q < u₂_base ∧
      Disjoint (φq.toChart.symm '' (φq.coord.symm '' closedBall 0 r_q)) (K₁ ∪ C₁ ∪ C₂) := by
    have h0 : φq.coord.symm 0 ∈ φq.toChart.target := by
      rw [map_zero, ← φq.apply_self]; exact φq.toChart.map_source φq.mem_source
    have hcont : ContinuousAt (fun z : Fin (finrank ℝ E2) → ℝ =>
        φq.toChart.symm (φq.coord.symm z)) 0 :=
      (φq.toChart.continuousOn_symm.continuousAt (φq.toChart.open_target.mem_nhds h0)).comp
        φq.coord.symm.toLinearMap.continuous_of_finiteDimensional.continuousAt
    have h0_eq : φq.toChart.symm (φq.coord.symm 0) = q := by
      rw [map_zero, ← φq.apply_self, φq.toChart.left_inv φq.mem_source]
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.1
      (hcont.preimage_mem_nhds (h0_eq.symm ▸ hbad_closed.isOpen_compl.mem_nhds hq_not_bad))
    set r_q := min (Rq_1 / 4) (min (min (u₁_base / 2) (u₂_base / 2)) (δ / 2))
    have hrq_R : r_q ≤ Rq_1 / 4 := min_le_left _ _
    have hrq_1 : r_q ≤ u₁_base / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans
      (min_le_left _ _))
    have hrq_2 : r_q ≤ u₂_base / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans
      (min_le_right _ _))
    have hrq_δ : r_q ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨r_q, by positivity, fun z hz => hRq_1T z (by linarith), by linarith, by linarith,
      Set.disjoint_left.2 ?_⟩
    rintro _ ⟨v, ⟨z, hz, rfl⟩, rfl⟩ hbad
    exact hδ_sub (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt (by linarith))) hbad
  exact ⟨f₁, X, hX, q, m₁, m₂, y₁, y₂, φ₁, i₁₀, i₁₁, r₁, R_hit, T₁_in, φq, i_u, i_s, r_q,
    Tq₁, Tq₁', Tq₂, t_R, hf₁, hcnt, hq_crit, hq1, hm₁_crit, hm₁_0, hm₂_crit, hm₂_0, hm_ne, hmq,
    hy₁, hy₂, hi₁_ne, hi₁_all, hφ₁_w, hφ₁, hr₁_pos, hr₁_lt_hit, hr₁_T, hy₁_at_x, hiq_ne, hiq_all,
    hwu, hws, hφq, hr_q_pos, hr_q_T, hTq₁'_le, hTq₁'_lt, ht_R_gt, hf_tR, hTq₁, hTq₂, hr_q_lt₁,
    hr_q_lt₂, hKq_disj⟩

end TauCeti
