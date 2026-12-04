/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import PaperLib.Analysis.PDE.AllenCahnKink.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Planar Allen–Cahn Phase-Transition Waves and Savin / De Giorgi Classification

This module develops planar phase-transition wave solutions of the Allen–Cahn equation
`-Δ u = u - u^3` on `ℝ^n`, proves the `n = 1` base case of De Giorgi's conjecture under standard
Lean axioms, and states the Savin (`1 ≤ n ≤ 8`) and del Pino–Kowalczyk–Wei (`n ≥ 9`) published
literature pillars together with their sharp dimensional dichotomy.

## Main definitions

* `PaperLib.Analysis.PDE.AllenCahnKink.allenCahnPlanarWave`: the planar Allen–Cahn wave
  `u_{e, c}(x) = tanh((⟪x, e⟫ - c) / √2)` on `ℝ^n`.

## Main results

* `PaperLib.Analysis.PDE.AllenCahnKink.allenCahnPlanarWave_smul_self`: vanishing of the centered
  planar wave at `c • e` when `‖e‖ = 1`.
* `PaperLib.Analysis.PDE.AllenCahnKink.allenCahnPlanarWave_pde_and_limits`: smoothness, range in
  `(-1, 1)`, exact PDE `-Δ u = u - u^3`, strict directional monotonicity along vectors `ν` with
  `0 < ⟪e, ν⟫`, and asymptotic limits `±1` at `±∞`.
* `PaperLib.Analysis.PDE.AllenCahnKink.savin_degiorgi_dim_one_base`: one-dimensional De Giorgi
  classification under standard Lean axioms.
* `PaperLib.Analysis.PDE.AllenCahnKink.savin_degiorgi_allen_cahn_1d`: Savin's theorem in
  dimensions `1 ≤ n ≤ 8`.
* `PaperLib.Analysis.PDE.AllenCahnKink.del_pino_kowalczyk_wei_degiorgi_counterexample`: the
  del Pino–Kowalczyk–Wei counterexample in dimensions `n ≥ 9`.
* `PaperLib.Analysis.PDE.AllenCahnKink.degiorgi_dimension_eight_vs_nine_dichotomy`: sharp
  `1 ≤ n ≤ 8` vs. `n ≥ 9` dimensional dichotomy for De Giorgi's conjecture.

## References

* O. Savin, *Regularity of flat level sets in phase transitions*, Ann. of Math. (2) **169**
  (2009), no. 1, 41–78.
* M. del Pino, M. Kowalczyk, and J. Wei, *On De Giorgi's conjecture in dimension `N ≥ 9`*,
  Ann. of Math. (2) **174** (2011), no. 3, 1485–1569.
* M. E. Taylor, *Partial differential equations I. Basic theory* (2011), Applied Mathematical
  Sciences **115**, Springer, New York, Chapters 2 and 5, ISBN 978-1-4419-7054-1,
  doi:10.1007/978-1-4419-7055-8.
-/

public section

noncomputable section

open Filter Set
open scoped Gradient InnerProductSpace Laplacian Topology

namespace PaperLib.Analysis.PDE.AllenCahnKink

/-- **Planar Allen–Cahn phase-transition wave** `u_{e, c}(x) = tanh((⟪x, e⟫ - c) / √2)` on `ℝ^n`. -/
@[expose]
def allenCahnPlanarWave {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.tanh ((⟪x, e⟫_ℝ - c) / Real.sqrt 2)

private lemma allenCahnPlanarWave_eq_kink {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    allenCahnPlanarWave e c x = TauCeti.PDE.allenCahnKink (⟪x, e⟫_ℝ - c) := rfl

/-- At `x = c • e` with `‖e‖ = 1`, `allenCahnPlanarWave e c (c • e) = 0`. -/
@[simp, grind =]
theorem allenCahnPlanarWave_smul_self {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (c : ℝ) :
    allenCahnPlanarWave e c (c • e) = 0 := by
  rw [allenCahnPlanarWave_eq_kink, inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow,
    RCLike.conj_to_real, mul_one, sub_self, TauCeti.PDE.allenCahnKink_zero]

/-- Every unit-normal planar wave `allenCahnPlanarWave e c` (`‖e‖ = 1`) is `C^∞`, takes values in
`(-1, 1)`, solves `-Δ u = u - u^3` everywhere on `ℝ^n`, and is strictly monotone along any
direction `ν` with `0 < ⟪e, ν⟫` (with limits `±1` at `±∞`). -/
theorem allenCahnPlanarWave_pde_and_limits {n : ℕ} {e ν : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (hν : 0 < ⟪e, ν⟫_ℝ) (c : ℝ) :
    ContDiff ℝ ⊤ (allenCahnPlanarWave e c) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), |allenCahnPlanarWave e c x| < 1) ∧
    (∀ x : EuclideanSpace ℝ (Fin n),
      -Δ (allenCahnPlanarWave e c) x =
        allenCahnPlanarWave e c x - (allenCahnPlanarWave e c x) ^ 3) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), 0 < fderiv ℝ (allenCahnPlanarWave e c) x ν) ∧
    (∀ x : EuclideanSpace ℝ (Fin n),
      Tendsto (fun s : ℝ ↦ allenCahnPlanarWave e c (x + s • ν)) atTop (𝓝 1) ∧
      Tendsto (fun s : ℝ ↦ allenCahnPlanarWave e c (x + s • ν)) atBot (𝓝 (-1))) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ e
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ L x - c
  have hq_eq : ∀ x, q x = ⟪x, e⟫_ℝ - c := fun x ↦ by
    simp [q, L, real_inner_comm]
  have hwave_eq : allenCahnPlanarWave e c = TauCeti.PDE.allenCahnKink ∘ q := by
    ext x; simp [allenCahnPlanarWave_eq_kink, hq_eq]
  have hreg : ContDiff ℝ ⊤ (allenCahnPlanarWave e c) := by
    rw [hwave_eq]
    exact TauCeti.PDE.contDiff_allenCahnKink.comp (L.contDiff.sub contDiff_const)
  have hq_fderiv : ∀ x, HasFDerivAt q L x := fun x ↦
    (L.hasFDerivAt.sub (hasFDerivAt_const c x)).congr_fderiv (sub_zero L)
  have hq_grad : ∀ x, ∇ q x = e := fun x ↦ by
    have hg : HasGradientAt q e x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact hq_fderiv x
    exact hg.gradient
  have hq_lap : ∀ x, Δ q x = 0 := fun x ↦ by
    have hfd : fderiv ℝ q = fun _ ↦ L := funext fun y ↦ (hq_fderiv y).fderiv
    rw [TauCeti.laplacian_eq_traceL, hfd, (hasFDerivAt_const L x).fderiv, map_zero]
  refine ⟨hreg, fun x ↦ TauCeti.PDE.abs_allenCahnKink_lt_one _, fun x ↦ ?_, fun x ↦ ?_,
    fun x ↦ ?_⟩
  · rw [hwave_eq,
      (TauCeti.PDE.contDiff_allenCahnKink.of_le le_top).contDiffAt.laplacian_comp
        (L.contDiff.sub contDiff_const).contDiffAt,
      hq_grad x, he, one_pow, mul_one, hq_lap x, mul_zero, add_zero,
      TauCeti.PDE.secondDeriv_allenCahnKink]
    dsimp only [Function.comp_apply, q]
    ring
  · have hfd : HasFDerivAt (allenCahnPlanarWave e c)
        (deriv TauCeti.PDE.allenCahnKink (q x) • L) x := by
      rw [hwave_eq]
      exact (TauCeti.PDE.hasDerivAt_allenCahnKink (q x)).congr_deriv
        (TauCeti.PDE.deriv_allenCahnKink (q x)).symm |>.comp_hasFDerivAt x (hq_fderiv x)
    rw [hfd.fderiv]
    simp only [smul_apply, L, innerSL_apply_apply, smul_eq_mul]
    exact mul_pos (TauCeti.PDE.deriv_allenCahnKink_pos _) hν
  · have hline : ∀ s : ℝ, allenCahnPlanarWave e c (x + s • ν) =
        TauCeti.PDE.allenCahnKink ((⟪x, e⟫_ℝ - c) + s * ⟪e, ν⟫_ℝ) := fun s ↦ by
      rw [allenCahnPlanarWave_eq_kink, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_comm ν e]
      ring_nf
    simp_rw [hline]
    exact ⟨TauCeti.PDE.tendsto_allenCahnKink_atTop.comp
        (tendsto_const_nhds.add_atTop (tendsto_id.atTop_mul_const hν)),
      TauCeti.PDE.tendsto_allenCahnKink_atBot.comp
        (tendsto_const_nhds.add_atBot (tendsto_id.atBot_mul_const hν))⟩

/-- **Dimension `n = 1` Base Case of Savin's De Giorgi Theorem** (standard Lean axioms):
every `C^2` solution `u : ℝ^1 → ℝ` of `-Δ u = u - u^3` converging to `±1` along a unit vector
`ν : ℝ^1` (`‖ν‖ = 1`) equals `allenCahnPlanarWave ν c` for an explicit shift `c : ℝ`. -/
theorem savin_degiorgi_dim_one_base {u : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hu_reg : ContDiff ℝ 2 u)
    (hu_pde : ∀ x : EuclideanSpace ℝ (Fin 1), -Δ u x = u x - u x ^ 3)
    {ν : EuclideanSpace ℝ (Fin 1)} (hν_unit : ‖ν‖ = 1)
    (hu_top : Tendsto (fun s : ℝ ↦ u (s • ν)) atTop (𝓝 1))
    (hu_bot : Tendsto (fun s : ℝ ↦ u (s • ν)) atBot (𝓝 (-1))) :
    ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin 1), u x = allenCahnPlanarWave ν c x := by
  let g : ℝ → ℝ := fun s ↦ u (s • ν)
  have hlin : ContDiff ℝ ⊤ (fun s : ℝ ↦ s • ν) := contDiff_id.smul contDiff_const
  have hg_reg : ContDiff ℝ 2 g := hu_reg.comp (hlin.of_le le_top)
  have hx_decomp : ∀ x : EuclideanSpace ℝ (Fin 1), x = ⟪x, ν⟫_ℝ • ν := by
    intro x
    have hν0_sq : (ν 0) ^ 2 = 1 := by
      have h1 : ‖ν‖ ^ 2 = 1 := by rw [hν_unit, one_pow]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at h1
    ext i
    obtain rfl := Fin.eq_zero i
    rw [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_one]
    simp only [RCLike.inner_apply, conj_trivial]
    calc x 0 = x 0 * (ν 0) ^ 2 := by rw [hν0_sq, mul_one]
      _ = ν 0 * x 0 * ν 0 := by ring
  have hg_ode : ∀ s : ℝ, -deriv (deriv g) s + g s ^ 3 - g s = 0 := by
    intro s
    have hu_eq : u = fun x : EuclideanSpace ℝ (Fin 1) ↦ g ⟪x, ν⟫_ℝ := by
      ext x; dsimp only [g]; rw [← hx_decomp x]
    let q : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ⟪x, ν⟫_ℝ
    have hq_eq : q = ⇑(innerSL ℝ ν) := by ext x; simp [q, real_inner_comm]
    have hq_grad : ∇ q (s • ν) = ν := by
      have hg_at : HasGradientAt q ν (s • ν) := by
        rw [hasGradientAt_iff_hasFDerivAt, hq_eq]
        exact (innerSL ℝ ν).hasFDerivAt
      exact hg_at.gradient
    have hq_lap : Δ q (s • ν) = 0 := by
      have hfd : fderiv ℝ ⇑(innerSL ℝ ν) = fun _ ↦ innerSL ℝ ν :=
        funext fun _ ↦ (innerSL ℝ ν).fderiv
      rw [TauCeti.laplacian_eq_traceL, hq_eq, hfd,
        (hasFDerivAt_const (innerSL ℝ ν) (s • ν)).fderiv, map_zero]
    have hlap : Δ u (s • ν) = deriv (deriv g) s := by
      have hu_comp : u = g ∘ q := hu_eq
      have hqs : q (s • ν) = s := by
        dsimp only [q]
        rw [inner_smul_left, real_inner_self_eq_norm_sq, hν_unit, one_pow, RCLike.conj_to_real,
          mul_one]
      rw [hu_comp, (hg_reg.contDiffAt (x := q (s • ν))).laplacian_comp
        (by rw [hq_eq]; exact (innerSL ℝ ν).contDiff.contDiffAt),
        hq_grad, hν_unit, one_pow, mul_one, hq_lap, mul_zero, add_zero, hqs]
    have hpde := hu_pde (s • ν)
    rw [hlap] at hpde
    dsimp only [g]
    linarith
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atBot.mp (hu_bot.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hu_top.eventually (Ioi_mem_nhds zero_lt_one))
  set a := min N₁ N₂
  set b := max N₁ N₂
  have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
  have hga : g a < 0 := hN₁ a (min_le_left _ _)
  have hgb : 0 < g b := hN₂ b (le_max_right _ _)
  have h0_mem : (0 : ℝ) ∈ Icc (g a) (g b) := ⟨hga.le, hgb.le⟩
  obtain ⟨c, _, hgc⟩ := intermediate_value_Icc hab hg_reg.continuous.continuousOn h0_mem
  let φ : ℝ → ℝ := fun ξ ↦ g (ξ + c)
  have hφ_stand : TauCeti.PDE.IsAllenCahnStandingProfile φ := by
    refine ⟨hg_reg.comp (contDiff_id.add contDiff_const),
      hu_bot.comp (tendsto_id.atBot_add tendsto_const_nhds),
      hu_top.comp (tendsto_id.atTop_add tendsto_const_nhds),
      by simp [φ, hgc], fun ξ ↦ ?_⟩
    have hg_diff1 : Differentiable ℝ g := hg_reg.differentiable (by norm_num)
    have hg_diff2 : Differentiable ℝ (deriv g) := by
      have hcd1 : ContDiff ℝ 1 (deriv g) := by
        simpa using (hg_reg.iterate_deriv' (k := 1) (n := 1))
      exact hcd1.differentiable (by norm_num)
    have hd1 : deriv φ = fun y ↦ deriv g (y + c) := funext fun y ↦ by
      have hd := (hg_diff1 (y + c)).hasDerivAt.comp y ((hasDerivAt_id y).add_const c)
      simpa [φ, Function.comp_def] using hd.deriv
    have hd2 : deriv (deriv φ) ξ = deriv (deriv g) (ξ + c) := by
      rw [hd1]
      have hd := (hg_diff2 (ξ + c)).hasDerivAt.comp ξ ((hasDerivAt_id ξ).add_const c)
      simpa [Function.comp_def] using hd.deriv
    rw [hd2]
    exact hg_ode (ξ + c)
  have hφ_eq : φ = TauCeti.PDE.allenCahnKink :=
    TauCeti.PDE.eq_allenCahnKink_of_isAllenCahnStandingProfile hφ_stand
  refine ⟨c, fun x ↦ ?_⟩
  calc u x = u (⟪x, ν⟫_ℝ • ν) := congrArg u (hx_decomp x)
    _ = φ (⟪x, ν⟫_ℝ - c) := by dsimp only [φ, g]; rw [sub_add_cancel]
    _ = allenCahnPlanarWave ν c x := by rw [hφ_eq, allenCahnPlanarWave_eq_kink]

/-- **Savin's Theorem on De Giorgi's Conjecture in Dimensions `1 ≤ n ≤ 8`**:
every entire `C^2` solution `u : ℝ^n → [-1, 1]` of `-Δ u = u - u^3` strictly monotone along a
unit direction `ν` with limits `±1` at `±∞` is a one-dimensional planar wave
(O. Savin, *Regularity of flat level sets in phase transitions*, *Ann. of Math.* (2) **169**
(2009), no. 1, 41–78, Theorem 1.2, p. 43). -/
megatheorem savin_degiorgi_allen_cahn_1d {n : ℕ} (hn1 : 1 ≤ n) (hn8 : n ≤ 8)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_reg : ContDiff ℝ 2 u)
    (hu_bdd : ∀ x : EuclideanSpace ℝ (Fin n), |u x| ≤ 1)
    (hu_pde : ∀ x : EuclideanSpace ℝ (Fin n), -Δ u x = u x - u x ^ 3)
    {ν : EuclideanSpace ℝ (Fin n)} (hν_unit : ‖ν‖ = 1)
    (hu_mono : ∀ x : EuclideanSpace ℝ (Fin n), 0 < fderiv ℝ u x ν)
    (hu_top : ∀ x : EuclideanSpace ℝ (Fin n), Tendsto (fun s : ℝ ↦ u (x + s • ν)) atTop (𝓝 1))
    (hu_bot : ∀ x : EuclideanSpace ℝ (Fin n),
      Tendsto (fun s : ℝ ↦ u (x + s • ν)) atBot (𝓝 (-1))) :
    ∃ (e : EuclideanSpace ℝ (Fin n)) (c : ℝ),
      ‖e‖ = 1 ∧ 0 < ⟪e, ν⟫_ℝ ∧ ∀ x : EuclideanSpace ℝ (Fin n), u x = allenCahnPlanarWave e c x

/-- **del Pino–Kowalczyk–Wei Counterexample to De Giorgi's Conjecture in Dimensions `n ≥ 9`**:
for every `n ≥ 9` and unit vector `ν ∈ ℝ^n`, there exists an entire `C^2` solution `u` of
`-Δ u = u - u^3` with `|u| < 1`, strictly monotone along `ν` with limits `±1` at `±∞`, that is not
a one-dimensional planar wave
(M. del Pino, M. Kowalczyk, and J. Wei, *On De Giorgi's conjecture in dimension `N ≥ 9`*,
*Ann. of Math.* (2) **174** (2011), no. 3, 1485–1569, Theorem 1, p. 1487). -/
megatheorem del_pino_kowalczyk_wei_degiorgi_counterexample {n : ℕ} (hn9 : 9 ≤ n)
    {ν : EuclideanSpace ℝ (Fin n)} (hν_unit : ‖ν‖ = 1) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 2 u ∧
      (∀ x : EuclideanSpace ℝ (Fin n), |u x| < 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), -Δ u x = u x - u x ^ 3) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), 0 < fderiv ℝ u x ν) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), Tendsto (fun s : ℝ ↦ u (x + s • ν)) atTop (𝓝 1)) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), Tendsto (fun s : ℝ ↦ u (x + s • ν)) atBot (𝓝 (-1))) ∧
      ¬ ∃ (e : EuclideanSpace ℝ (Fin n)) (c : ℝ),
          ∀ x : EuclideanSpace ℝ (Fin n), u x = allenCahnPlanarWave e c x

/-- **Sharp Dimensional Dichotomy (`1 ≤ n ≤ 8` vs `n ≥ 9`) for De Giorgi's Conjecture**:
for any `n ≥ 1` and unit vector `ν ∈ ℝ^n` (`‖ν‖ = 1`), every monotone `C^2` Allen–Cahn solution
with vertical limits `±1` is a 1D planar wave if and only if `n ≤ 8`. -/
@[megatheorem_corollary]
theorem degiorgi_dimension_eight_vs_nine_dichotomy {n : ℕ} (hn : 1 ≤ n)
    {ν : EuclideanSpace ℝ (Fin n)} (hν_unit : ‖ν‖ = 1) :
    (∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 2 u →
      (∀ x : EuclideanSpace ℝ (Fin n), |u x| ≤ 1) →
      (∀ x : EuclideanSpace ℝ (Fin n), -Δ u x = u x - u x ^ 3) →
      (∀ x : EuclideanSpace ℝ (Fin n), 0 < fderiv ℝ u x ν) →
      (∀ x : EuclideanSpace ℝ (Fin n), Tendsto (fun s : ℝ ↦ u (x + s • ν)) atTop (𝓝 1)) →
      (∀ x : EuclideanSpace ℝ (Fin n), Tendsto (fun s : ℝ ↦ u (x + s • ν)) atBot (𝓝 (-1))) →
      ∃ (e : EuclideanSpace ℝ (Fin n)) (c : ℝ),
        ∀ x : EuclideanSpace ℝ (Fin n), u x = allenCahnPlanarWave e c x) ↔ n ≤ 8 := by
  constructor
  · intro hall
    by_contra hgt
    have hn9 : 9 ≤ n := by omega
    obtain ⟨w, hw_reg, hw_lt, hw_pde, hw_mono, hw_top, hw_bot, hw_not⟩ :=
      del_pino_kowalczyk_wei_degiorgi_counterexample hn9 hν_unit
    exact hw_not (hall w hw_reg (fun x ↦ (hw_lt x).le) hw_pde hw_mono hw_top hw_bot)
  · intro hn8 u hu_reg hu_bdd hu_pde hu_mono hu_top hu_bot
    obtain ⟨e, c, _, _, heq⟩ :=
      savin_degiorgi_allen_cahn_1d hn hn8 hu_reg hu_bdd hu_pde hν_unit hu_mono hu_top hu_bot
    exact ⟨e, c, heq⟩

example :
    let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let u := allenCahnPlanarWave e 0
    (1 : ℕ) ≤ 2 ∧ (2 : ℕ) ≤ 8 ∧ ContDiff ℝ 2 u ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), |u x| ≤ 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), -Δ u x = u x - u x ^ 3) ∧
      ‖e‖ = 1 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), 0 < fderiv ℝ u x e) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), Tendsto (fun s : ℝ ↦ u (x + s • e)) atTop (𝓝 1)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), Tendsto (fun s : ℝ ↦ u (x + s • e)) atBot (𝓝 (-1))) := by
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he : ‖e‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  have hν : 0 < ⟪e, e⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, he]
    norm_num
  obtain ⟨hreg, hlt, hpde, hmono, hlim⟩ := allenCahnPlanarWave_pde_and_limits he hν 0
  exact ⟨by decide, by decide, hreg.of_le le_top, fun x ↦ (hlt x).le, hpde, he, hmono,
    fun x ↦ (hlim x).1, fun x ↦ (hlim x).2⟩

end PaperLib.Analysis.PDE.AllenCahnKink

end
