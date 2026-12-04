/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Hadamard Factorization and Malgrange Jet Extraction

This module supplies local and compact-parameter smooth Hadamard factorization along a scalar
coordinate together with remainder and quotient Taylor-jet extraction lemmas for Malgrange
division identities:

1. `ContDiffOn.exists_contDiff_eqOn_of_isCompact`: smooth compactly supported global extension
   agreeing with a `ContDiffOn ℝ ∞` map on an open neighborhood of a compact set.
2. `MalgrangeDivision.hadamard_factor_fst` and `MalgrangeDivision.hadamard_factor_compact`:
   local and compact-parameter Hadamard factorizations `f(t, x) - f(0, x) = t • g(t, x)` and
   `f(p, u) - f(p, 0) = u • g(p, u)` preserving `ContDiffAt ℝ ∞` at every basepoint without
   requiring a uniform `C^∞` domain.
3. `MalgrangeDivision.malgrange_remainder_eq_taylor`,
   `MalgrangeDivision.malgrange_quotient_iteratedDeriv_eq`,
   `MalgrangeDivision.malgrange_quotient_value_eq`, and
   `MalgrangeDivision.malgrange_remainder_fderiv_param`: extraction of remainder coefficients,
   higher quotient derivatives, and parameter Fr\'echet derivatives from a degree-`k` division
   identity.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `ContDiffOn.exists_contDiff_eqOn_of_isCompact`: compactly supported smooth cutoff extension.
* `MalgrangeDivision.hadamard_factor_fst`: local Hadamard factorization in the first coordinate.
* `MalgrangeDivision.hadamard_factor_compact`: compact-parameter Hadamard factorization in the
  second coordinate.
* `MalgrangeDivision.malgrange_remainder_eq_taylor`,
  `MalgrangeDivision.malgrange_quotient_iteratedDeriv_eq`,
  `MalgrangeDivision.malgrange_quotient_value_eq`,
  `MalgrangeDivision.malgrange_remainder_fderiv_param`: Malgrange division jet-extraction lemmas.
* `MalgrangeDivision.hadamard_factor_witness`: concrete non-vacuity witness.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Real unitInterval

/-! ### 1. Compactly Supported Smooth Cutoff Extension -/

/-- A map `f : E → F` of class `C^∞` on an open set `U` containing a compact set `K` admits a
globally `C^∞`, compactly supported map `g : E → F` with `tsupport g ⊆ U` that agrees with `f`
on an open neighborhood `V` of `K` contained in `U`. -/
theorem ContDiffOn.exists_contDiff_eqOn_of_isCompact {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {U K : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ Set.EqOn g f V := by
  obtain ⟨ψ, hψ_cd, _hψ_rg, hψ_one, hψ_cs, hψ_ts⟩ :=
    hK.exists_contDiff_cutoff hU hKU
  let g : E → F := fun x ↦ ψ x • f x
  have hg_cd : ContDiff ℝ ∞ g :=
    ContDiffOn.contDiff_smul_of_tsupport_subset hf hU hψ_cd.contDiffOn hψ_ts
  have hts_sub : tsupport g ⊆ tsupport ψ := by
    refine closure_minimal ?_ isClosed_closure
    intro x hx
    rw [Function.mem_support] at hx
    have hψx : ψ x ≠ 0 := by
      intro h0
      exact hx (by simp [g, h0])
    exact subset_closure (Function.mem_support.mpr hψx)
  have hg_cs : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact hψ_cs <| by
    intro x hx
    exact hts_sub (subset_closure hx)
  refine ⟨g, hg_cd, hg_cs, hts_sub.trans hψ_ts, interior (ψ ⁻¹' {1}) ∩ U,
    isOpen_interior.inter hU, subset_inter hψ_one hKU, inter_subset_right, fun x hx ↦ ?_⟩
  have hψ1 : ψ x = 1 := interior_subset hx.1
  simp [g, hψ1]

namespace MalgrangeDivision

/-! ### 2. Hadamard Factorization in First and Compact-Parameterized Second Coordinates -/

private lemma integral_const_unitInterval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (v : F) :
    (∫ _ : I, v) = v := by
  rw [← TauCeti.intervalIntegral_eq_integral_unitInterval (fun _ : ℝ ↦ v)]
  simp

private lemma hasDerivAt_scale_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × E → F} {r : ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f (Metric.ball 0 r ×ˢ U))
    {t : ℝ} (ht : |t| < r) {x : E} (hx : x ∈ U) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun τ : ℝ ↦ f (τ * t, x)) (t • fderiv ℝ f (s * t, x) (1, 0)) s := by
  have hst : (s * t, x) ∈ Metric.ball 0 r ×ˢ U := by
    refine ⟨?_, hx⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul]
    have hs1 : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
    calc |s| * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right hs1 (abs_nonneg t)
      _ = |t| := one_mul _
      _ < r := ht
  have hf_diff : HasFDerivAt f (fderiv ℝ f (s * t, x)) (s * t, x) :=
    ((hf.differentiableOn (by norm_num) _ hst).differentiableAt
      ((Metric.isOpen_ball.prod hU).mem_nhds hst)).hasFDerivAt
  have hpath : HasDerivAt (fun τ : ℝ ↦ (τ * t, x)) (t, 0) s := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ τ * t) (1 * t) s := (hasDerivAt_id s).mul_const t
    rw [one_mul] at h1
    exact h1.prodMk (hasDerivAt_const s x)
  have hcomp := hf_diff.comp_hasDerivAt s hpath
  have hvec : (t, (0 : E)) = t • (1, (0 : E)) := by ext <;> simp
  rwa [hvec, map_smul] at hcomp

private lemma hasDerivAt_scale_snd {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P × ℝ → F} {U : Set P} {r : ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f (U ×ˢ Metric.ball 0 r))
    {p : P} (hp : p ∈ U) {u : ℝ} (hu : |u| < r) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun τ : ℝ ↦ f (p, τ * u)) (u • fderiv ℝ f (p, s * u) (0, 1)) s := by
  have hsu : (p, s * u) ∈ U ×ˢ Metric.ball 0 r := by
    refine ⟨hp, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul]
    have hs1 : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
    calc |s| * |u| ≤ 1 * |u| := mul_le_mul_of_nonneg_right hs1 (abs_nonneg u)
      _ = |u| := one_mul _
      _ < r := hu
  have hf_diff : HasFDerivAt f (fderiv ℝ f (p, s * u)) (p, s * u) :=
    ((hf.differentiableOn (by norm_num) _ hsu).differentiableAt
      ((hU.prod Metric.isOpen_ball).mem_nhds hsu)).hasFDerivAt
  have hpath : HasDerivAt (fun τ : ℝ ↦ (p, τ * u)) (0, u) s := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ τ * u) (1 * u) s := (hasDerivAt_id s).mul_const u
    rw [one_mul] at h1
    exact (hasDerivAt_const s p).prodMk h1
  have hcomp := hf_diff.comp_hasDerivAt s hpath
  have hvec : ((0 : P), u) = u • ((0 : P), 1) := by ext <;> simp
  rwa [hvec, map_smul] at hcomp

/-- **Local Hadamard factorization in the first coordinate**: if `f : ℝ × E → F` is `C^∞` at
`(0, x₀)`, then there exists `g : ℝ × E → F` that is `C^∞` at `(0, x₀)` and satisfies
`f (t, x) - f (0, x) = t • g (t, x)` on a neighborhood of `(0, x₀)`, with
`g (0, x₀) = fderiv ℝ f (0, x₀) (1, 0)`. -/
theorem hadamard_factor_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℝ × E → F} {x₀ : E} (hf : ContDiffAt ℝ ∞ f (0, x₀)) :
    ∃ g : ℝ × E → F,
      ContDiffAt ℝ ∞ g (0, x₀) ∧
      (∀ᶠ q : ℝ × E in 𝓝 (0, x₀), f q - f (0, q.2) = q.1 • g q) ∧
      g (0, x₀) = fderiv ℝ f (0, x₀) (1, 0) := by
  let g : ℝ × E → F := fun q ↦ ∫ s : I, fderiv ℝ f (s.1 * q.1, q.2) (1, 0)
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [contDiffAt_infty]
    intro N
    obtain ⟨U, hU_nhds, hU_cd⟩ :=
      (hf.of_le (by simp : ((N + 1 : ℕ) : ℕ∞ω) ≤ ∞)).contDiffOn le_rfl (by simp)
    rw [Metric.mem_nhds_iff] at hU_nhds
    obtain ⟨r, hr0, hr_sub⟩ := hU_nhds
    let B₀ : Set (ℝ × E) := Metric.ball (0, x₀) r
    have hB_cd : ContDiffOn ℝ ((N + 1 : ℕ) : ℕ∞ω) f B₀ := hU_cd.mono hr_sub
    have hfd_cd : ContDiffOn ℝ ((N : ℕ∞) : ℕ∞ω) (fun q : ℝ × E ↦ fderiv ℝ f q (1, 0)) B₀ :=
      (hB_cd.fderiv_of_isOpen Metric.isOpen_ball (by norm_cast)).clm_apply contDiffOn_const
    let V : Set (ℝ × E) := Metric.ball (0 : ℝ) (r / 2) ×ˢ Metric.ball x₀ (r / 2)
    let W : Set ((ℝ × E) × ℝ) := V ×ˢ Set.Ioo (-1 / 2 : ℝ) (3 / 2)
    have hV_open : IsOpen V := Metric.isOpen_ball.prod Metric.isOpen_ball
    have hW_open : IsOpen W := hV_open.prod isOpen_Ioo
    have hmap : MapsTo (fun p : (ℝ × E) × ℝ ↦ (p.2 * p.1.1, p.1.2)) W B₀ := by
      rintro ⟨⟨t, x⟩, s⟩ ⟨⟨ht, hx⟩, hs⟩
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
      have ht' : |t| < r / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have hs' : |s| < 3 / 2 := abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩
      have hx' : dist x x₀ < r / 2 := hx
      refine ⟨?_, hx'.trans (half_lt_self hr0)⟩
      calc |s * t| = |s| * |t| := abs_mul s t
        _ ≤ (3 / 2) * |t| := mul_le_mul_of_nonneg_right hs'.le (abs_nonneg t)
        _ < (3 / 2) * (r / 2) := mul_lt_mul_of_pos_left ht' (by norm_num)
        _ < r := by linarith
    have hpath_cd : ContDiff ℝ ∞ (fun p : (ℝ × E) × ℝ ↦ (p.2 * p.1.1, p.1.2)) :=
      ((contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk
        (contDiff_snd.comp contDiff_fst))
    have hF_cd : ContDiffOn ℝ ((N : ℕ∞) : ℕ∞ω)
        (fun p : (ℝ × E) × ℝ ↦ fderiv ℝ f (p.2 * p.1.1, p.1.2) (1, 0)) W :=
      hfd_cd.comp (hpath_cd.of_le (by simp)).contDiffOn hmap
    have hg_on : ContDiffOn ℝ (N : ℕ∞) g V := by
      simpa only [g, one_smul] using TauCeti.contDiffOn_integral_smul_of_contDiffOn
        (integrable_const (1 : ℝ)) continuous_subtype_val hW_open hF_cd
        (fun q hq s ↦ ⟨hq, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩)
    have hmem : ((0 : ℝ), x₀) ∈ V := ⟨Metric.mem_ball_self (half_pos hr0),
      Metric.mem_ball_self (half_pos hr0)⟩
    exact hg_on.contDiffAt (hV_open.mem_nhds hmem)
  · obtain ⟨U, hU_nhds, hU_cd⟩ :=
      (hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn le_rfl (by simp)
    rw [Metric.mem_nhds_iff] at hU_nhds
    obtain ⟨r, hr0, hr_sub⟩ := hU_nhds
    have hB_cd : ContDiffOn ℝ 1 f (Metric.ball (0 : ℝ) r ×ˢ Metric.ball x₀ r) := by
      refine hU_cd.mono fun q hq ↦ hr_sub ?_
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact hq
    have hV_mem : Metric.ball (0 : ℝ) r ×ˢ Metric.ball x₀ r ∈ 𝓝 ((0 : ℝ), x₀) :=
      (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        ⟨Metric.mem_ball_self hr0, Metric.mem_ball_self hr0⟩
    filter_upwards [hV_mem] with q hq
    rcases q with ⟨t, x⟩
    have ht : |t| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hq.1
    have hx : x ∈ Metric.ball x₀ r := hq.2
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ ↦ f (τ * t, x)) (t • fderiv ℝ f (s * t, x) (1, 0)) s := by
      intro s hs
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
      exact hasDerivAt_scale_fst Metric.isOpen_ball hB_cd ht hx hs
    have hint : IntervalIntegrable (fun s : ℝ ↦ t • fderiv ℝ f (s * t, x) (1, 0)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      have hfd_cont : ContinuousOn (fun z : ℝ × E ↦ fderiv ℝ f z (1, 0))
          (Metric.ball (0 : ℝ) r ×ˢ Metric.ball x₀ r) :=
        ((hB_cd.fderiv_of_isOpen (Metric.isOpen_ball.prod Metric.isOpen_ball)
          (by simp : (0 : ℕ∞ω) + 1 ≤ 1)).clm_apply contDiffOn_const).continuousOn
      have hpath_cont : ContinuousOn (fun τ : ℝ ↦ (τ * t, x)) (Set.Icc (0 : ℝ) 1) :=
        (continuous_id.mul continuous_const).prodMk continuous_const |>.continuousOn
      have hpath_map : MapsTo (fun τ : ℝ ↦ (τ * t, x)) (Set.Icc (0 : ℝ) 1)
          (Metric.ball (0 : ℝ) r ×ˢ Metric.ball x₀ r) := fun τ hτ ↦ by
        refine ⟨?_, hx⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul]
        have hτ1 : |τ| ≤ 1 := abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩
        calc |τ| * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right hτ1 (abs_nonneg t)
          _ = |t| := one_mul _
          _ < r := ht
      exact continuousOn_const.smul (hfd_cont.comp hpath_cont hpath_map)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [one_mul, zero_mul] at hftc
    rw [← hftc, intervalIntegral.integral_smul, TauCeti.intervalIntegral_eq_integral_unitInterval]
  · dsimp [g]
    simp_rw [mul_zero]
    exact integral_const_unitInterval _

/-- **Compact-parameter Hadamard factorization in the second coordinate**: if `K : Set P` is
compact and `f : P × ℝ → F` is `C^∞` at `(p, 0)` for every `p ∈ K`, then there exist
`g : P × ℝ → F`, an open neighborhood `U` of `K`, and `δ > 0` such that `g` is `C^∞` at
`(p, 0)` for every `p ∈ K`, `f (p, u) - f (p, 0) = u • g (p, u)` for all `p ∈ U` and
`|u| < δ`, and `g (p, 0) = fderiv ℝ f (p, 0) (0, 1)` for all `p ∈ U`. -/
theorem hadamard_factor_compact {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {K : Set P} (hK : IsCompact K) {f : P × ℝ → F} (hf : ∀ p ∈ K, ContDiffAt ℝ ∞ f (p, 0)) :
    ∃ (g : P × ℝ → F) (U : Set P) (δ : ℝ),
      IsOpen U ∧ K ⊆ U ∧ 0 < δ ∧
      (∀ p ∈ K, ContDiffAt ℝ ∞ g (p, 0)) ∧
      (∀ p ∈ U, ∀ u ∈ Metric.ball (0 : ℝ) δ, f (p, u) - f (p, 0) = u • g (p, u)) ∧
      (∀ p ∈ U, g (p, 0) = fderiv ℝ f (p, 0) (0, 1)) := by
  let g : P × ℝ → F := fun q ↦ ∫ s : I, fderiv ℝ f (q.1, s.1 * q.2) (0, 1)
  have hg_cd : ∀ p ∈ K, ContDiffAt ℝ ∞ g (p, 0) := by
    intro p hp
    rw [contDiffAt_infty]
    intro N
    obtain ⟨U, hU_nhds, hU_cd⟩ :=
      ((hf p hp).of_le (by simp : ((N + 1 : ℕ) : ℕ∞ω) ≤ ∞)).contDiffOn le_rfl (by simp)
    rw [Metric.mem_nhds_iff] at hU_nhds
    obtain ⟨r, hr0, hr_sub⟩ := hU_nhds
    let B₀ : Set (P × ℝ) := Metric.ball (p, (0 : ℝ)) r
    have hB_cd : ContDiffOn ℝ ((N + 1 : ℕ) : ℕ∞ω) f B₀ := hU_cd.mono hr_sub
    have hfd_cd : ContDiffOn ℝ ((N : ℕ∞) : ℕ∞ω) (fun q : P × ℝ ↦ fderiv ℝ f q (0, 1)) B₀ :=
      (hB_cd.fderiv_of_isOpen Metric.isOpen_ball (by norm_cast)).clm_apply contDiffOn_const
    let V : Set (P × ℝ) := Metric.ball p (r / 2) ×ˢ Metric.ball (0 : ℝ) (r / 2)
    let W : Set ((P × ℝ) × ℝ) := V ×ˢ Set.Ioo (-1 / 2 : ℝ) (3 / 2)
    have hV_open : IsOpen V := Metric.isOpen_ball.prod Metric.isOpen_ball
    have hW_open : IsOpen W := hV_open.prod isOpen_Ioo
    have hmap : MapsTo (fun z : (P × ℝ) × ℝ ↦ (z.1.1, z.2 * z.1.2)) W B₀ := by
      rintro ⟨⟨p', u⟩, s⟩ ⟨⟨hp', hu⟩, hs⟩
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
      have hp'' : dist p' p < r / 2 := hp'
      have hu' : |u| < r / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
      have hs' : |s| < 3 / 2 := abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩
      refine ⟨hp''.trans (half_lt_self hr0), ?_⟩
      calc |s * u| = |s| * |u| := abs_mul s u
        _ ≤ (3 / 2) * |u| := mul_le_mul_of_nonneg_right hs'.le (abs_nonneg u)
        _ < (3 / 2) * (r / 2) := mul_lt_mul_of_pos_left hu' (by norm_num)
        _ < r := by linarith
    have hpath_cd : ContDiff ℝ ∞ (fun z : (P × ℝ) × ℝ ↦ (z.1.1, z.2 * z.1.2)) :=
      ((contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.mul (contDiff_snd.comp contDiff_fst)))
    have hF_cd : ContDiffOn ℝ ((N : ℕ∞) : ℕ∞ω)
        (fun z : (P × ℝ) × ℝ ↦ fderiv ℝ f (z.1.1, z.2 * z.1.2) (0, 1)) W :=
      hfd_cd.comp (hpath_cd.of_le (by simp)).contDiffOn hmap
    have hg_on : ContDiffOn ℝ (N : ℕ∞) g V := by
      simpa only [g, one_smul] using TauCeti.contDiffOn_integral_smul_of_contDiffOn
        (integrable_const (1 : ℝ)) continuous_subtype_val hW_open hF_cd
        (fun q hq s ↦ ⟨hq, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩)
    have hmem : (p, (0 : ℝ)) ∈ V := ⟨Metric.mem_ball_self (half_pos hr0),
      Metric.mem_ball_self (half_pos hr0)⟩
    exact hg_on.contDiffAt (hV_open.mem_nhds hmem)
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨g, ∅, 1, isOpen_empty, Subset.rfl, zero_lt_one,
      fun _ h ↦ False.elim h, fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩
  · have hlocal : ∀ p : K, ∃ r : ℝ, 0 < r ∧
        ContDiffOn ℝ 1 f (Metric.ball p.1 r ×ˢ Metric.ball (0 : ℝ) r) := by
      intro p
      obtain ⟨U, hU_nhds, hU_cd⟩ :=
        ((hf p.1 p.2).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn le_rfl (by simp)
      rw [Metric.mem_nhds_iff] at hU_nhds
      obtain ⟨r, hr0, hr_sub⟩ := hU_nhds
      refine ⟨r, hr0, hU_cd.mono fun q hq ↦ hr_sub ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact hq
    choose r hr0 hrcd using hlocal
    obtain ⟨t, hKt⟩ :=
      hK.elim_finite_subcover (fun p : K ↦ Metric.ball p.1 (r p)) (fun _ ↦ Metric.isOpen_ball)
        (fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hr0 ⟨p, hp⟩)⟩)
    have ht_ne : t.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hKne
      have hp₀' := hKt hp₀
      simp only [Set.mem_iUnion, exists_prop] at hp₀'
      obtain ⟨p₁, hp₁, _⟩ := hp₀'
      exact ⟨p₁, hp₁⟩
    let U : Set P := ⋃ p ∈ t, Metric.ball p.1 (r p)
    let δ : ℝ := t.inf' ht_ne r
    have hδ0 : 0 < δ := (Finset.lt_inf'_iff ht_ne).mpr fun p _ ↦ hr0 p
    refine ⟨g, U, δ, isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball, hKt, hδ0, hg_cd, ?_, ?_⟩
    · intro p hp u hu
      simp only [U, Set.mem_iUnion, exists_prop] at hp
      obtain ⟨p₀, hp₀t, hp₀⟩ := hp
      have hδ_le : δ ≤ r p₀ := Finset.inf'_le r hp₀t
      have hu' : |u| < r p₀ := by
        have h0 : |u| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hu
        exact h0.trans_le hδ_le
      have hcd1 : ContDiffOn ℝ 1 f (Metric.ball p₀.1 (r p₀) ×ˢ Metric.ball (0 : ℝ) (r p₀)) :=
        hrcd p₀
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun τ : ℝ ↦ f (p, τ * u)) (u • fderiv ℝ f (p, s * u) (0, 1)) s := by
        intro s hs
        rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
        exact hasDerivAt_scale_snd Metric.isOpen_ball hcd1 hp₀ hu' hs
      have hint : IntervalIntegrable (fun s : ℝ ↦ u • fderiv ℝ f (p, s * u) (0, 1))
          volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        have hfd_cont : ContinuousOn (fun z : P × ℝ ↦ fderiv ℝ f z (0, 1))
            (Metric.ball p₀.1 (r p₀) ×ˢ Metric.ball (0 : ℝ) (r p₀)) :=
          ((hcd1.fderiv_of_isOpen (Metric.isOpen_ball.prod Metric.isOpen_ball)
            (by simp : (0 : ℕ∞ω) + 1 ≤ 1)).clm_apply contDiffOn_const).continuousOn
        have hpath_cont : ContinuousOn (fun τ : ℝ ↦ (p, τ * u)) (Set.Icc (0 : ℝ) 1) :=
          continuous_const.prodMk (continuous_id.mul continuous_const) |>.continuousOn
        have hpath_map : MapsTo (fun τ : ℝ ↦ (p, τ * u)) (Set.Icc (0 : ℝ) 1)
            (Metric.ball p₀.1 (r p₀) ×ˢ Metric.ball (0 : ℝ) (r p₀)) := fun τ hτ ↦ by
          refine ⟨hp₀, ?_⟩
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul]
          have hτ1 : |τ| ≤ 1 := abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩
          calc |τ| * |u| ≤ 1 * |u| := mul_le_mul_of_nonneg_right hτ1 (abs_nonneg u)
            _ = |u| := one_mul _
            _ < r p₀ := hu'
        rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
        exact continuousOn_const.smul (hfd_cont.comp hpath_cont hpath_map)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      simp only [one_mul, zero_mul] at hftc
      rw [← hftc, intervalIntegral.integral_smul, TauCeti.intervalIntegral_eq_integral_unitInterval]
    · intro p _
      dsimp [g]
      simp_rw [mul_zero]
      exact integral_const_unitInterval _

/-! ### 3. Remainder and Quotient Taylor-Jet Extraction -/

private lemma iteratedDeriv_poly_sum_at_zero {k n : ℕ} (c : Fin k → ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ ∑ j : Fin k, c j * t ^ (j : ℕ)) 0 =
      if hn : n < k then (n.factorial : ℝ) * c ⟨n, hn⟩ else 0 := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      ContDiffAt ℝ (n : ℕ∞ω) (fun t : ℝ ↦ c j * t ^ (j : ℕ)) 0 :=
    fun j _ ↦ (contDiffAt_const.mul (contDiffAt_id.pow (j : ℕ)))
  rw [iteratedDeriv_fun_sum hterm]
  have hpow : ∀ j : Fin k,
      iteratedDeriv n (fun t : ℝ ↦ c j * t ^ (j : ℕ)) 0 =
        c j * (if n = (j : ℕ) then ((j : ℕ).factorial : ℝ) else 0) := fun j ↦ by
    have hm := iteratedDeriv_const_mul (n := n) (x := (0 : ℝ)) (f := fun t : ℝ ↦ t ^ (j : ℕ))
      (c j) (contDiffAt_id.pow (j : ℕ))
    rw [hm]
    congr 1
    rw [iteratedDeriv_fun_pow_zero (𝕜 := ℝ) (n := n) (m := (j : ℕ))]
    split_ifs <;> simp
  simp_rw [hpow]
  split_ifs with hn
  · rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin k)]
    · simp [mul_comm]
    · intro j _ hj
      have hne : n ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : n ≠ (j : ℕ) := fun h ↦ hn (h ▸ j.isLt)
    simp [hne]

private lemma iteratedDeriv_mul_eq_Icc {k n : ℕ} {P₁ q₁ : ℝ → ℝ}
    (hP : ContDiffAt ℝ (n : ℕ∞ω) P₁ 0) (hq : ContDiffAt ℝ (n : ℕ∞ω) q₁ 0)
    (hP0 : ∀ i : ℕ, i < k → iteratedDeriv i P₁ 0 = 0) :
    iteratedDeriv n (fun t ↦ P₁ t * q₁ t) 0 =
      ∑ l ∈ Finset.Icc k n,
        ((n.choose l : ℝ)) * iteratedDeriv l P₁ 0 * iteratedDeriv (n - l) q₁ 0 := by
  change iteratedDeriv n (P₁ * q₁) 0 = _
  rw [iteratedDeriv_mul hP hq]
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun l ↦ k ≤ l)]
  have hzero : ∑ l ∈ (Finset.range (n + 1)).filter (fun l ↦ ¬ k ≤ l),
      ((n.choose l : ℝ)) * iteratedDeriv l P₁ 0 * iteratedDeriv (n - l) q₁ 0 = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hlt : l < k := Nat.lt_of_not_le (Finset.mem_filter.mp hl).2
    simp [hP0 l hlt]
  have hfilt : (Finset.range (n + 1)).filter (fun l ↦ k ≤ l) = Finset.Icc k n := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.lt_succ_iff]
    tauto
  rw [hzero, add_zero, hfilt]

/-- **Remainder Taylor-jet extraction**: from a degree-`k` local division identity
`f₁ t = P₁ t * q₁ t + ∑ j : Fin k, c j * t ^ j` near `t = 0` where `P₁` vanishes to order `k`
at `0`, every remainder coefficient equals the normalized Taylor coefficient
`c j = (j.factorial)⁻¹ * iteratedDeriv j f₁ 0`. -/
theorem malgrange_remainder_eq_taylor {k : ℕ} {f₁ P₁ q₁ : ℝ → ℝ} {c : Fin k → ℝ}
    (hP : ContDiffAt ℝ (k : ℕ∞ω) P₁ 0) (hq : ContDiffAt ℝ (k : ℕ∞ω) q₁ 0)
    (hP0 : ∀ i : ℕ, i < k → iteratedDeriv i P₁ 0 = 0)
    (heq : ∀ᶠ t in 𝓝 (0 : ℝ), f₁ t = P₁ t * q₁ t + ∑ j : Fin k, c j * t ^ (j : ℕ))
    (j : Fin k) :
    c j = ((j : ℕ).factorial : ℝ)⁻¹ * iteratedDeriv j f₁ 0 := by
  have hj_le : ((j : ℕ) : ℕ∞ω) ≤ (k : ℕ∞ω) := by
    exact_mod_cast j.isLt.le
  have hP_j : ContDiffAt ℝ ((j : ℕ) : ℕ∞ω) P₁ 0 := hP.of_le hj_le
  have hq_j : ContDiffAt ℝ ((j : ℕ) : ℕ∞ω) q₁ 0 := hq.of_le hj_le
  have hmul_cd : ContDiffAt ℝ ((j : ℕ) : ℕ∞ω) (fun t : ℝ ↦ P₁ t * q₁ t) 0 := hP_j.mul hq_j
  have hpoly_cd : ContDiffAt ℝ ((j : ℕ) : ℕ∞ω) (fun t : ℝ ↦ ∑ m : Fin k, c m * t ^ (m : ℕ)) 0 :=
    ContDiffAt.sum fun m _ ↦ contDiffAt_const.mul (contDiffAt_id.pow (m : ℕ))
  have hderiv_eq : iteratedDeriv (j : ℕ) f₁ 0 =
      iteratedDeriv (j : ℕ) (fun t ↦ P₁ t * q₁ t + ∑ m : Fin k, c m * t ^ (m : ℕ)) 0 :=
    EventuallyEq.iteratedDeriv_eq (j : ℕ) heq
  rw [iteratedDeriv_fun_add hmul_cd hpoly_cd,
    iteratedDeriv_mul_eq_Icc hP_j hq_j hP0,
    iteratedDeriv_poly_sum_at_zero (n := (j : ℕ)) c] at hderiv_eq
  have hIcc : Finset.Icc k (j : ℕ) = ∅ := Finset.Icc_eq_empty_of_lt j.isLt
  rw [hIcc, Finset.sum_empty, zero_add] at hderiv_eq
  simp only [j.isLt, ↓reduceDIte, Fin.eta] at hderiv_eq
  have hfac : ((j : ℕ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hderiv_eq, inv_mul_cancel_left₀ hfac]

/-- **Quotient higher-order derivative formula**: from a degree-`k` local division identity
`f₁ t = P₁ t * q₁ t + ∑ j : Fin k, c j * t ^ j` near `t = 0` where `P₁` vanishes to order `k`,
for every `n ≥ k` the `n`-th derivative at `0` satisfies
`iteratedDeriv n f₁ 0 =`
`∑ l ∈ Icc k n, n.choose l * iteratedDeriv l P₁ 0 * iteratedDeriv (n-l) q₁ 0`. -/
theorem malgrange_quotient_iteratedDeriv_eq {k n : ℕ} (hkn : k ≤ n) {f₁ P₁ q₁ : ℝ → ℝ}
    {c : Fin k → ℝ} (hP : ContDiffAt ℝ (n : ℕ∞ω) P₁ 0) (hq : ContDiffAt ℝ (n : ℕ∞ω) q₁ 0)
    (hP0 : ∀ i : ℕ, i < k → iteratedDeriv i P₁ 0 = 0)
    (heq : ∀ᶠ t in 𝓝 (0 : ℝ), f₁ t = P₁ t * q₁ t + ∑ j : Fin k, c j * t ^ (j : ℕ)) :
    iteratedDeriv n f₁ 0 =
      ∑ l ∈ Finset.Icc k n,
        ((n.choose l : ℝ)) * iteratedDeriv l P₁ 0 * iteratedDeriv (n - l) q₁ 0 := by
  have hmul_cd : ContDiffAt ℝ (n : ℕ∞ω) (fun t : ℝ ↦ P₁ t * q₁ t) 0 := hP.mul hq
  have hpoly_cd : ContDiffAt ℝ (n : ℕ∞ω) (fun t : ℝ ↦ ∑ m : Fin k, c m * t ^ (m : ℕ)) 0 :=
    ContDiffAt.sum fun m _ ↦ contDiffAt_const.mul (contDiffAt_id.pow (m : ℕ))
  have hderiv_eq : iteratedDeriv n f₁ 0 =
      iteratedDeriv n (fun t ↦ P₁ t * q₁ t + ∑ m : Fin k, c m * t ^ (m : ℕ)) 0 :=
    EventuallyEq.iteratedDeriv_eq n heq
  rw [iteratedDeriv_fun_add hmul_cd hpoly_cd,
    iteratedDeriv_mul_eq_Icc hP hq hP0,
    iteratedDeriv_poly_sum_at_zero (n := n) c] at hderiv_eq
  simpa [not_lt.mpr hkn] using hderiv_eq

/-- **Quotient value formula at order `k`**: specializing
`malgrange_quotient_iteratedDeriv_eq` to `n = k` yields
`iteratedDeriv k f₁ 0 = iteratedDeriv k P₁ 0 * q₁ 0`. -/
theorem malgrange_quotient_value_eq {k : ℕ} {f₁ P₁ q₁ : ℝ → ℝ} {c : Fin k → ℝ}
    (hP : ContDiffAt ℝ (k : ℕ∞ω) P₁ 0) (hq : ContDiffAt ℝ (k : ℕ∞ω) q₁ 0)
    (hP0 : ∀ i : ℕ, i < k → iteratedDeriv i P₁ 0 = 0)
    (heq : ∀ᶠ t in 𝓝 (0 : ℝ), f₁ t = P₁ t * q₁ t + ∑ j : Fin k, c j * t ^ (j : ℕ)) :
    iteratedDeriv k f₁ 0 = iteratedDeriv k P₁ 0 * q₁ 0 := by
  have h := malgrange_quotient_iteratedDeriv_eq le_rfl hP hq hP0 heq
  simpa using h

/-- **Parameter Fr\'echet differentiation of a division identity**: differentiating
`f (t, x) = F (t, x) * q (t, x) + ∑ j : Fin k, r j x * t ^ j` with respect to the parameter
`x` at `x₀` in direction `v` yields the differentiated division identity for `t` near `0`. -/
theorem malgrange_remainder_fderiv_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {f F q : ℝ × E → ℝ} {r : Fin k → E → ℝ} {x₀ : E}
    (hF : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun x ↦ F (t, x)) x₀)
    (hq : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun x ↦ q (t, x)) x₀)
    (hr : ∀ j : Fin k, DifferentiableAt ℝ (r j) x₀)
    (heq : ∀ᶠ p : ℝ × E in 𝓝 (0, x₀),
      f p = F p * q p + ∑ j : Fin k, r j p.2 * p.1 ^ (j : ℕ))
    (v : E) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      fderiv ℝ (fun x ↦ f (t, x)) x₀ v =
        fderiv ℝ (fun x ↦ F (t, x)) x₀ v * q (t, x₀) +
          F (t, x₀) * fderiv ℝ (fun x ↦ q (t, x)) x₀ v +
          ∑ j : Fin k, fderiv ℝ (r j) x₀ v * t ^ (j : ℕ) := by
  rw [nhds_prod_eq] at heq
  obtain ⟨S, hS, U, hU, hSU⟩ := Filter.mem_prod_iff.mp heq
  have hev_t : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ S := hS
  filter_upwards [hev_t, hF, hq] with t ht hFt hqt
  have hslice_eq : (fun x ↦ f (t, x)) =ᶠ[𝓝 x₀]
      fun x ↦ F (t, x) * q (t, x) + ∑ j : Fin k, r j x * t ^ (j : ℕ) :=
    Filter.eventually_of_mem hU fun x hx ↦ hSU (Set.mk_mem_prod ht hx)
  have hmul_diff : DifferentiableAt ℝ (fun x ↦ F (t, x) * q (t, x)) x₀ := hFt.mul hqt
  have hsum_diff : DifferentiableAt ℝ (fun x ↦ ∑ j : Fin k, r j x * t ^ (j : ℕ)) x₀ :=
    DifferentiableAt.fun_sum fun j _ ↦ (hr j).mul_const (t ^ (j : ℕ))
  have hf_fd : fderiv ℝ (fun x ↦ f (t, x)) x₀ =
      fderiv ℝ (fun x ↦ F (t, x) * q (t, x) + ∑ j : Fin k, r j x * t ^ (j : ℕ)) x₀ :=
    hslice_eq.fderiv_eq
  rw [hf_fd, fderiv_fun_add hmul_diff hsum_diff, add_apply,
    fderiv_fun_mul hFt hqt, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul,
    fderiv_fun_sum fun j _ ↦ (hr j).mul_const (t ^ (j : ℕ)), sum_apply]
  have hsum_term : ∀ j : Fin k,
      fderiv ℝ (fun x ↦ r j x * t ^ (j : ℕ)) x₀ v = fderiv ℝ (r j) x₀ v * t ^ (j : ℕ) :=
    fun j ↦ by
      have hm := (hr j).hasFDerivAt.mul_const (t ^ (j : ℕ))
      rw [hm.fderiv, smul_apply, smul_eq_mul, mul_comm]
  simp_rw [hsum_term]
  ring

/-! ### 4. Non-Vacuity Witness -/

/-- **Non-vacuity witness** exercising compact-parameter Hadamard factorization, remainder Taylor
extraction, and quotient value extraction on `(t, u) ↦ (t + 1) * u + u ^ 2` and
`v ^ 3 + v ^ 4 = v ^ 2 * (v + v ^ 2) + 0`. -/
theorem hadamard_factor_witness :
    ∃ (g : ℝ × ℝ → ℝ) (U : Set ℝ) (δ : ℝ) (q₁ : ℝ → ℝ) (c : Fin 2 → ℝ),
      IsOpen U ∧ Set.Icc (0 : ℝ) 1 ⊆ U ∧ 0 < δ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ g (t, 0)) ∧
      (∀ t ∈ U, ∀ u ∈ Metric.ball (0 : ℝ) δ, (t + 1) * u + u ^ 2 = u * g (t, u)) ∧
      (∀ t ∈ U, g (t, 0) = t + 1) ∧
      ContDiffAt ℝ 2 q₁ 0 ∧
      (∀ᶠ v in 𝓝 (0 : ℝ),
        v ^ 3 + v ^ 4 = v ^ 2 * q₁ v + ∑ j : Fin 2, c j * v ^ (j : ℕ)) ∧
      c 1 = (Nat.factorial 1 : ℝ)⁻¹ * iteratedDeriv 1 (fun v : ℝ ↦ v ^ 3 + v ^ 4) 0 ∧
      c 1 = 0 ∧
      iteratedDeriv 2 (fun v : ℝ ↦ v ^ 3 + v ^ 4) 0 =
        iteratedDeriv 2 (fun v : ℝ ↦ v ^ 2) 0 * q₁ 0 ∧
      q₁ 0 = 0 := by
  let f : ℝ × ℝ → ℝ := fun q ↦ (q.1 + 1) * q.2 + q.2 ^ 2
  have hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ f (t, 0) := fun t _ ↦
    (((contDiff_fst.add contDiff_const).mul contDiff_snd).add (contDiff_snd.pow 2)).contDiffAt
  obtain ⟨g, U, δ, hU, hKU, hδ, hg_cd, hfac, hg0⟩ :=
    hadamard_factor_compact isCompact_Icc hf
  let q₁ : ℝ → ℝ := fun v ↦ v + v ^ 2
  let c : Fin 2 → ℝ := fun _ ↦ 0
  have hq₁_cd : ContDiffAt ℝ 2 q₁ 0 := (contDiff_id.add (contDiff_id.pow 2)).contDiffAt
  have hP_cd : ContDiffAt ℝ 2 (fun v : ℝ ↦ v ^ 2) 0 := (contDiff_id.pow 2).contDiffAt
  have hP_jet : ∀ i < 2, iteratedDeriv i (fun v : ℝ ↦ v ^ 2) 0 = 0 := fun i hi ↦ by
    interval_cases i <;> simp
  have hdiv : ∀ᶠ v in 𝓝 (0 : ℝ),
      v ^ 3 + v ^ 4 = v ^ 2 * q₁ v + ∑ j : Fin 2, c j * v ^ (j : ℕ) :=
    Eventually.of_forall fun v ↦ by simp [q₁, c]; ring
  refine ⟨g, U, δ, q₁, c, hU, hKU, hδ, hg_cd, ?_, ?_, hq₁_cd, hdiv, ?_, rfl, ?_, by simp [q₁]⟩
  · intro t ht u hu
    simpa [f] using hfac t ht u hu
  · intro t ht
    have hf_fd : HasFDerivAt f
        ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (t + 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (t, 0) := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 + 1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (t, 0) := by
        simpa using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t, (0 : ℝ)))).fun_add
          (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (t, (0 : ℝ)))
      have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (t, 0) :=
        hasFDerivAt_snd
      have h3 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2)
          ((0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, 0) := by
        simpa [pow_two] using h2.fun_mul h2
      simpa [f] using (h1.fun_mul h2).fun_add h3
    rw [hg0 t ht, hf_fd.fderiv]
    simp
  · exact malgrange_remainder_eq_taylor (k := 2) hP_cd hq₁_cd hP_jet hdiv 1
  · exact malgrange_quotient_value_eq (k := 2) hP_cd hq₁_cd hP_jet hdiv

end MalgrangeDivision

