/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.SeparableNetwork
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Optimization.MonotoneOperator.Halpern
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus

import PaperLib.Analysis.Convex.ConjugateSmoothness
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Reflected Proximal Contraction and Separable Product Resolvents

Hilbert-space contraction theory for the reflected proximal (Cayley) operator
`2 • prox_{s f} - id` of an `m`-strongly convex, `L`-smooth potential `f : H → ℝ` (`0 < m`,
`0 < L`, `s > 0`), following the Giselsson–Boyd spectral/interpolation contraction framework,
together with block-separable product resolvents for `Optimization.networkCost`.

## Main declarations

* `Optimization.reflectedProxRate`: explicit reflected proximal contraction modulus
  `max |1 - 2 / (1 + s * L)| |1 - 2 / (1 + s * m)|`, with nonnegativity, strict sub-unit
  bound `< 1`, two-branch characterization, and optimal stepsize identity
  `1 - 2 / (√(L / m) + 1)` at `s = 1 / √(m * L)`.
* `Optimization.proximalMap_eq_proximalOp`,
  `Optimization.eq_proximalOp_iff_add_smul_eq`,
  `Optimization.proximalOp_add_smul_eq`,
  `Optimization.reflectedOp_proximalOp_eq_sub_smul`:
  first-order gradient characterizations for Hilbert proximal and reflected operators of
  convex differentiable potentials.
* `Optimization.norm_reflectedOp_proximalOp_sub_le`,
  `Optimization.lipschitzWith_reflectedOp_proximalOp`,
  `Optimization.contractingWith_reflectedOp_proximalOp`,
  `Optimization.norm_reflectedOp_proximalOp_sub_le_optimal`,
  `Optimization.norm_reflectedOp_proximalOp_sub_le_optimal_of_nontrivial`,
  `Optimization.contractingWith_reflectedOp_proximalOp_optimal`,
  `Optimization.contractingWith_reflectedOp_proximalOp_optimal_of_nontrivial`:
  Giselsson–Boyd contraction bounds for arbitrary `s > 0` and optimal `s = 1 / √(m * L)`
  (with `HasGradientAt`, `TauCeti.proximalMap`, and `MonotoneOperator.resolvent` bridges).
* `Optimization.hasLipschitzGrad_networkCost`, `Optimization.proximalOp_networkCost_apply`,
  `Optimization.reflectedOp_proximalOp_networkCost_apply`:
  aggregate `L`-smoothness and coordinatewise decoupling of proximal and reflected proximal
  operators for `Optimization.networkCost` on `PiLp 2`.
* `Optimization.reflectedOp_proximalOp_half_mul_norm_sq`,
  `Optimization.exists_nontrivial_reflectedOp_proximalOp_eq`,
  `Optimization.exists_two_dim_reflectedOp_optimal_tight`,
  `Optimization.not_contractingWith_reflectedOp_proximalOp_zero`:
  non-vacuity and sharpness witnesses across nontrivial Hilbert spaces and `Fin 2`.
-/

public section

open Filter Set Topology
open PaperLib.Optimization
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace NNReal

namespace Optimization

/-! ### Contraction modulus for reflected proximal operators -/

section RateModulus

/-- Reflected proximal contraction modulus `max |1 - 2 / (1 + s * L)| |1 - 2 / (1 + s * m)|` for
an `m`-strongly convex, `L`-smooth potential with stepsize `s`. -/
@[expose] noncomputable def reflectedProxRate (m L s : ℝ) : ℝ :=
  max |1 - 2 / (1 + s * L)| |1 - 2 / (1 + s * m)|

/-- Definitional formula for `Optimization.reflectedProxRate`. -/
theorem reflectedProxRate_def (m L s : ℝ) :
    reflectedProxRate m L s = max |1 - 2 / (1 + s * L)| |1 - 2 / (1 + s * m)| :=
  rfl

/-- `Optimization.reflectedProxRate` is always nonnegative. -/
theorem reflectedProxRate_nonneg (m L s : ℝ) : 0 ≤ reflectedProxRate m L s :=
  le_max_of_le_left (abs_nonneg _)

/-- For `0 < m`, `0 < L`, and `0 < s`, `Optimization.reflectedProxRate m L s` is strictly less
than `1`. -/
theorem reflectedProxRate_lt_one {m L s : ℝ} (hm : 0 < m) (hL : 0 < L) (hs : 0 < s) :
    reflectedProxRate m L s < 1 := by
  have h1 : ∀ a : ℝ, 0 < a → |1 - 2 / (1 + a)| < 1 := fun a ha ↦ by
    rw [abs_lt]
    have hden : 0 < 1 + a := by linarith
    have hdiv : 2 / (1 + a) < 2 := (div_lt_iff₀ hden).2 (by linarith)
    refine ⟨by linarith, ?_⟩
    rw [sub_lt_self_iff]
    positivity
  exact max_lt (h1 (s * L) (mul_pos hs hL)) (h1 (s * m) (mul_pos hs hm))

/-- When `m = L`, `Optimization.reflectedProxRate m m s = |1 - 2 / (1 + s * m)|`. -/
@[simp]
theorem reflectedProxRate_self (m s : ℝ) :
    reflectedProxRate m m s = |1 - 2 / (1 + s * m)| := by
  rw [reflectedProxRate_def, max_self]

/-- In the small-stepsize regime `s ≤ 1 / √(m * L)` (with `0 < m ≤ L`, `0 < s`),
`Optimization.reflectedProxRate m L s = 2 / (1 + s * m) - 1`. -/
theorem reflectedProxRate_eq_of_le {m L s : ℝ} (hm : 0 < m) (hmL : m ≤ L) (hs : 0 < s)
    (hs_le : s ≤ 1 / Real.sqrt (m * L)) :
    reflectedProxRate m L s = 2 / (1 + s * m) - 1 := by
  have hL : 0 < L := hm.trans_le hmL
  have hmL_pos : 0 < m * L := mul_pos hm hL
  have hsq_pos : 0 < Real.sqrt (m * L) := Real.sqrt_pos.mpr hmL_pos
  have hs_mul : s * Real.sqrt (m * L) ≤ 1 := (le_div_iff₀ hsq_pos).1 hs_le
  have hs2 : s ^ 2 * (m * L) ≤ 1 := by
    have h1 : (s * Real.sqrt (m * L)) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (by positivity) hs_mul 2
    rwa [mul_pow, Real.sq_sqrt hmL_pos.le, one_pow] at h1
  have hden_m : 0 < 1 + s * m := by nlinarith
  have hden_L : 0 < 1 + s * L := by nlinarith
  have hsm_le : s * m ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hmL hm.le, sq_nonneg (s * m)]
  have h_m_neg : 1 - 2 / (1 + s * m) ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hden_m]
    linarith
  have h_m_abs : |1 - 2 / (1 + s * m)| = 2 / (1 + s * m) - 1 := by
    rw [abs_of_nonpos h_m_neg]
    ring
  have h_L_le : |1 - 2 / (1 + s * L)| ≤ 2 / (1 + s * m) - 1 := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hdiv : 2 / (1 + s * L) ≤ 2 / (1 + s * m) :=
        div_le_div_of_nonneg_left zero_le_two hden_m (by gcongr)
      linarith
    · rw [sub_le_sub_iff, show (1 : ℝ) + 1 = 2 by norm_num]
      have hdiv : 2 / (1 + s * m) + 2 / (1 + s * L) =
          2 * (2 + s * (m + L)) / ((1 + s * L) * (1 + s * m)) := by
        field_simp
        ring
      rw [hdiv, le_div_iff₀ (mul_pos hden_L hden_m)]
      nlinarith
  rw [reflectedProxRate_def, h_m_abs, max_eq_right h_L_le]

/-- In the large-stepsize regime `1 / √(m * L) ≤ s` (with `0 < m ≤ L`),
`Optimization.reflectedProxRate m L s = 1 - 2 / (1 + s * L)`. -/
theorem reflectedProxRate_eq_of_ge {m L s : ℝ} (hm : 0 < m) (hmL : m ≤ L)
    (hs_ge : 1 / Real.sqrt (m * L) ≤ s) :
    reflectedProxRate m L s = 1 - 2 / (1 + s * L) := by
  have hL : 0 < L := hm.trans_le hmL
  have hmL_pos : 0 < m * L := mul_pos hm hL
  have hsq_pos : 0 < Real.sqrt (m * L) := Real.sqrt_pos.mpr hmL_pos
  have hs_pos : 0 < s := (div_pos zero_lt_one hsq_pos).trans_le hs_ge
  have hs_mul : 1 ≤ s * Real.sqrt (m * L) := (div_le_iff₀ hsq_pos).1 hs_ge
  have hs2 : 1 ≤ s ^ 2 * (m * L) := by
    have h1 : 1 ^ 2 ≤ (s * Real.sqrt (m * L)) ^ 2 := pow_le_pow_left₀ zero_le_one hs_mul 2
    rwa [mul_pow, Real.sq_sqrt hmL_pos.le, one_pow] at h1
  have hden_m : 0 < 1 + s * m := by nlinarith
  have hden_L : 0 < 1 + s * L := by nlinarith
  have hsL_ge : 1 ≤ s * L := by
    nlinarith [mul_le_mul_of_nonneg_right hmL hL.le, sq_nonneg (s * L)]
  have h_L_nonneg : 0 ≤ 1 - 2 / (1 + s * L) := by
    rw [sub_nonneg, div_le_iff₀ hden_L]
    linarith
  have h_L_abs : |1 - 2 / (1 + s * L)| = 1 - 2 / (1 + s * L) := abs_of_nonneg h_L_nonneg
  have h_m_le : |1 - 2 / (1 + s * m)| ≤ 1 - 2 / (1 + s * L) := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · rw [neg_sub, sub_le_sub_iff, show (1 : ℝ) + 1 = 2 by norm_num]
      have hdiv : 2 / (1 + s * L) + 2 / (1 + s * m) =
          2 * (2 + s * (m + L)) / ((1 + s * L) * (1 + s * m)) := by
        field_simp
        ring
      rw [hdiv, div_le_iff₀ (mul_pos hden_L hden_m)]
      nlinarith
    · have hdiv : 2 / (1 + s * L) ≤ 2 / (1 + s * m) :=
        div_le_div_of_nonneg_left zero_le_two hden_m (by gcongr)
      linarith
  rw [reflectedProxRate_def, h_L_abs, max_eq_left h_m_le]

/-- At the optimal stepsize `s = 1 / √(m * L)` (with `0 < m ≤ L`),
`Optimization.reflectedProxRate m L s = 1 - 2 / (√(L / m) + 1)`. -/
theorem reflectedProxRate_optimal_stepsize {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L) :
    reflectedProxRate m L (1 / Real.sqrt (m * L)) = 1 - 2 / (Real.sqrt (L / m) + 1) := by
  rw [reflectedProxRate_eq_of_ge hm hmL le_rfl]
  have hL : 0 < L := hm.trans_le hmL
  have hsm : Real.sqrt m ≠ 0 := Real.sqrt_ne_zero'.mpr hm
  have hsL : Real.sqrt L ≠ 0 := Real.sqrt_ne_zero'.mpr hL
  have hsq : (1 / Real.sqrt (m * L)) * L = Real.sqrt (L / m) := by
    rw [one_div, Real.sqrt_mul hm.le, Real.sqrt_div hL.le, mul_inv]
    field_simp [hsm, hsL]
    rw [Real.sq_sqrt hL.le]
  rw [hsq, add_comm 1 (Real.sqrt (L / m))]

/-- Ratio identity `1 - 2 / (√κ + 1) = (√κ - 1) / (√κ + 1)`. -/
theorem one_sub_two_div_sqrt_add_one (κ : ℝ) :
    1 - 2 / (Real.sqrt κ + 1) = (Real.sqrt κ - 1) / (Real.sqrt κ + 1) := by
  have hpos : Real.sqrt κ + 1 ≠ 0 := by linarith [Real.sqrt_nonneg κ]
  field_simp
  ring

end RateModulus

/-! ### Convex differentiable proximal and subdifferential characterizations -/

section SmoothProximalChar

private lemma isProperPotential_coe {H : Type*} (f : H → ℝ) [Zero H] :
    VariationalAnalysis.IsProperPotential (fun z ↦ (f z : EReal)) :=
  ⟨fun z ↦ EReal.coe_ne_bot (f z), ⟨0, EReal.coe_ne_top (f 0)⟩⟩

private lemma convex_epigraph_coe {H : Type*} [AddCommMonoid H] [Module ℝ H] {f : H → ℝ}
    (hf : ConvexOn ℝ univ f) :
    Convex ℝ {q : H × ℝ | (f q.1 : EReal) ≤ q.2} := by
  convert hf.convex_epigraph using 1
  ext ⟨z, r⟩
  simp [EReal.coe_le_coe_iff]

private lemma lowerSemicontinuous_coe {H : Type*} [TopologicalSpace H] {f : H → ℝ}
    (hcont : Continuous f) : LowerSemicontinuous (fun z ↦ (f z : EReal)) :=
  (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On a real Hilbert space, `TauCeti.proximalMap` and `VariationalAnalysis.proximalOp` coincide
for any proper, epigraph-convex, lower semicontinuous extended-real functional (`0 < τ`). -/
theorem proximalMap_eq_proximalOp {φ : H → EReal} {τ : ℝ≥0}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) (x : H) :
    TauCeti.proximalMap φ τ x = VariationalAnalysis.proximalOp φ τ x := by
  have hφ' : TauCeti.IsProper φ := TauCeti.isProper_iff.2 ⟨hφ.1, hφ.2⟩
  have hmem := VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent hφ hconv hlsc hτ x
  exact ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ' hconv hlsc hτ).2 hmem).symm

/-- First-order characterization of `VariationalAnalysis.proximalOp` for convex differentiable
functions: `p = prox_{s f}(x)` iff `p + s • g p = x`. -/
theorem eq_proximalOp_iff_add_smul_eq {f : H → ℝ} {g : H → H} (hf : ConvexOn ℝ univ f)
    (hd : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z) {s : ℝ} (hs : 0 < s) (x p : H) :
    p = VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨s, hs.le⟩ x ↔
      p + s • g p = x := by
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun z ↦ (hd z).continuousAt
  have hτ : (0 : ℝ≥0) < ⟨s, hs.le⟩ := hs
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential (isProperPotential_coe f)
    (convex_epigraph_coe hf) (lowerSemicontinuous_coe hcont) hτ]
  rw [TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hf (hd p)]
  change s⁻¹ • (x - p) = g p ↔ p + s • g p = x
  constructor
  · intro h
    have hm : s • s⁻¹ • (x - p) = s • g p := congrArg (s • ·) h
    rw [smul_inv_smul₀ hs.ne'] at hm
    rw [← hm]
    abel
  · intro h
    rw [← h, add_sub_cancel_left, inv_smul_smul₀ hs.ne']

/-- First-order equation `p + s • g p = x` for `p = prox_{s f}(x)`. -/
theorem proximalOp_add_smul_eq {f : H → ℝ} {g : H → H} (hf : ConvexOn ℝ univ f)
    (hd : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z) {s : ℝ} (hs : 0 < s) (x : H) :
    VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨s, hs.le⟩ x +
        s • g (VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨s, hs.le⟩ x) =
      x :=
  (eq_proximalOp_iff_add_smul_eq hf hd hs x _).1 rfl

/-- Gradient representation of the reflected proximal operator:
`(2 • prox_{s f} - id)(x) = prox_{s f}(x) - s • g (prox_{s f}(x))`. -/
theorem reflectedOp_proximalOp_eq_sub_smul {f : H → ℝ} {g : H → H} (hf : ConvexOn ℝ univ f)
    (hd : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z) {s : ℝ} (hs : 0 < s) (x : H) :
    MonotoneOperator.reflectedOp
        (VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨s, hs.le⟩) x =
      VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨s, hs.le⟩ x -
        s • g (VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨s, hs.le⟩ x) := by
  set p := VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨s, hs.le⟩ x
  have hpx : p + s • g p = x := proximalOp_add_smul_eq hf hd hs x
  rw [MonotoneOperator.reflectedOp_apply]
  change (2 : ℝ) • p - x = p - s • g p
  rw [← hpx, two_smul]
  abel

/-- `HasGradientAt` characterization of `VariationalAnalysis.proximalOp`. -/
theorem eq_proximalOp_iff_add_smul_gradient_eq {f : H → ℝ} {g : H → H} (hf : ConvexOn ℝ univ f)
    (hg : ∀ z : H, HasGradientAt f (g z) z) {s : ℝ} (hs : 0 < s) (x p : H) :
    p = VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨s, hs.le⟩ x ↔
      p + s • g p = x :=
  eq_proximalOp_iff_add_smul_eq hf
    (fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.1 (hg z)) hs x p

/-- First-order gradient equation `p + s • g p = x` in `HasGradientAt` form. -/
theorem proximalOp_add_smul_gradient_eq {f : H → ℝ} {g : H → H} (hf : ConvexOn ℝ univ f)
    (hg : ∀ z : H, HasGradientAt f (g z) z) {s : ℝ} (hs : 0 < s) (x : H) :
    VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨s, hs.le⟩ x +
        s • g (VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨s, hs.le⟩ x) =
      x :=
  (eq_proximalOp_iff_add_smul_gradient_eq hf hg hs x _).1 rfl

/-- Reflected proximal gradient representation in `HasGradientAt` form. -/
theorem reflectedOp_proximalOp_eq_sub_smul_gradient {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hg : ∀ z : H, HasGradientAt f (g z) z) {s : ℝ} (hs : 0 < s)
    (x : H) :
    MonotoneOperator.reflectedOp
        (VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨s, hs.le⟩) x =
      VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨s, hs.le⟩ x -
        s • g (VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨s, hs.le⟩ x) :=
  reflectedOp_proximalOp_eq_sub_smul hf
    (fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.1 (hg z)) hs x

end SmoothProximalChar

/-! ### Giselsson–Boyd reflected proximal contraction -/

section ReflectedContraction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma reflected_pair_sq_le {m L s : ℝ} {f : H → ℝ} {g : H → H}
    (hm : 0 < m) (hL : 0 < L) (hs : 0 < s) (hf : StrongConvexOn univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (px py : H) :
    ‖(px - s • g px) - (py - s • g py)‖ ^ 2 ≤
      reflectedProxRate m L s ^ 2 * ‖(px + s • g px) - (py + s • g py)‖ ^ 2 := by
  by_cases hsub : Subsingleton H
  · rw [Subsingleton.elim px py]
    simp
  · have hnt : Nontrivial H := not_subsingleton_iff_nontrivial.1 hsub
    have hmL : m ≤ L := hf.le_of_hasLipschitzGrad hsmooth
    set dp : H := px - py
    set dg : H := g px - g py
    have hadd : (px + s • g px) - (py + s • g py) = dp + s • dg := by
      dsimp only [dp, dg]
      rw [smul_sub]
      abel
    have hsub_eq : (px - s • g px) - (py - s • g py) = dp - s • dg := by
      dsimp only [dp, dg]
      rw [smul_sub]
      abel
    have hnorm_add : ‖dp + s • dg‖ ^ 2 =
        ‖dp‖ ^ 2 + 2 * s * ⟪dg, dp⟫_ℝ + s ^ 2 * ‖dg‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm dp dg, norm_smul,
        Real.norm_of_nonneg hs.le, mul_pow]
      ring
    have hnorm_sub : ‖dp - s • dg‖ ^ 2 =
        ‖dp‖ ^ 2 - 2 * s * ⟪dg, dp⟫_ℝ + s ^ 2 * ‖dg‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm dp dg, norm_smul,
        Real.norm_of_nonneg hs.le, mul_pow]
      ring
    rw [hadd, hsub_eq, hnorm_add, hnorm_sub]
    have hnest := TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad
      hm hL hf hsmooth px py
    have hsum_pos : 0 < m + L := add_pos hm hL
    have hnest_mul : m * L * ‖dp‖ ^ 2 + ‖dg‖ ^ 2 ≤ (m + L) * ⟪dg, dp⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left hnest hsum_pos.le
      have hlhs : (m + L) * (m * L / (m + L) * ‖dp‖ ^ 2 + 1 / (m + L) * ‖dg‖ ^ 2) =
          m * L * ‖dp‖ ^ 2 + ‖dg‖ ^ 2 := by
        have hne : m + L ≠ 0 := hsum_pos.ne'
        field_simp
      rwa [hlhs] at hmul
    rcases le_total s (1 / Real.sqrt (m * L)) with hs_le | hs_ge
    · rw [reflectedProxRate_eq_of_le hm hmL hs hs_le]
      have hmono := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn
        hf hsmooth.hasFDerivAt px py
      have hsmL : s ^ 2 * (m * L) ≤ 1 := by
        have hsq_pos : 0 < Real.sqrt (m * L) := Real.sqrt_pos.mpr (mul_pos hm hL)
        have h1 : (s * Real.sqrt (m * L)) ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hsq_pos).1 hs_le) 2
        rwa [mul_pow, Real.sq_sqrt (mul_pos hm hL).le, one_pow] at h1
      have hc1 : 0 ≤ 1 - s ^ 2 * m * L := by linarith
      have hc2 : 0 ≤ s ^ 2 * m := by positivity
      have hcomb : m * ‖dp‖ ^ 2 + s ^ 2 * m * ‖dg‖ ^ 2 ≤ (1 + s ^ 2 * m ^ 2) * ⟪dg, dp⟫_ℝ := by
        nlinarith
      have hden : 1 + s * m ≠ 0 := by nlinarith
      have hrate : (2 / (1 + s * m) - 1) ^ 2 = (1 - s * m) ^ 2 / (1 + s * m) ^ 2 := by
        field_simp
        ring
      rw [hrate, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_ne_zero hden)]
      have hdiff : (1 - s * m) ^ 2 * (‖dp‖ ^ 2 + 2 * s * ⟪dg, dp⟫_ℝ + s ^ 2 * ‖dg‖ ^ 2) -
          (1 + s * m) ^ 2 * (‖dp‖ ^ 2 - 2 * s * ⟪dg, dp⟫_ℝ + s ^ 2 * ‖dg‖ ^ 2) =
          4 * s * ((1 + s ^ 2 * m ^ 2) * ⟪dg, dp⟫_ℝ - (m * ‖dp‖ ^ 2 + s ^ 2 * m * ‖dg‖ ^ 2)) := by
        ring
      nlinarith
    · rw [reflectedProxRate_eq_of_ge hm hmL hs_ge]
      have hf_conv : ConvexOn ℝ univ f := strongConvexOn_zero.1 (hf.mono hm.le)
      have hbh : ‖dg‖ ^ 2 ≤ L * ⟪dg, dp⟫_ℝ :=
        TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hL hf_conv hsmooth.hasFDerivAt
          hsmooth.apply_le_add_inner_add_div_norm_sq px py
      have hsmL : 1 ≤ s ^ 2 * (m * L) := by
        have hsq_pos : 0 < Real.sqrt (m * L) := Real.sqrt_pos.mpr (mul_pos hm hL)
        have h1 : 1 ^ 2 ≤ (s * Real.sqrt (m * L)) ^ 2 :=
          pow_le_pow_left₀ zero_le_one ((div_le_iff₀ hsq_pos).1 hs_ge) 2
        rwa [mul_pow, Real.sq_sqrt (mul_pos hm hL).le, one_pow] at h1
      have hc : 0 ≤ s ^ 2 * m * L - 1 := by linarith
      have hcomb : m * L * ‖dp‖ ^ 2 + s ^ 2 * m * L * ‖dg‖ ^ 2 ≤
          m * (1 + s ^ 2 * L ^ 2) * ⟪dg, dp⟫_ℝ := by
        nlinarith
      have hcomb_div : L * ‖dp‖ ^ 2 + s ^ 2 * L * ‖dg‖ ^ 2 ≤
          (1 + s ^ 2 * L ^ 2) * ⟪dg, dp⟫_ℝ := by
        have hmul : m * (L * ‖dp‖ ^ 2 + s ^ 2 * L * ‖dg‖ ^ 2) ≤
            m * ((1 + s ^ 2 * L ^ 2) * ⟪dg, dp⟫_ℝ) := by
          linarith
        exact le_of_mul_le_mul_left hmul hm
      have hden : 1 + s * L ≠ 0 := by nlinarith
      have hrate : (1 - 2 / (1 + s * L)) ^ 2 = (s * L - 1) ^ 2 / (1 + s * L) ^ 2 := by
        field_simp
        ring
      rw [hrate, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_ne_zero hden)]
      have hdiff : (s * L - 1) ^ 2 * (‖dp‖ ^ 2 + 2 * s * ⟪dg, dp⟫_ℝ + s ^ 2 * ‖dg‖ ^ 2) -
          (1 + s * L) ^ 2 * (‖dp‖ ^ 2 - 2 * s * ⟪dg, dp⟫_ℝ + s ^ 2 * ‖dg‖ ^ 2) =
          4 * s * ((1 + s ^ 2 * L ^ 2) * ⟪dg, dp⟫_ℝ - (L * ‖dp‖ ^ 2 + s ^ 2 * L * ‖dg‖ ^ 2)) := by
        ring
      nlinarith

variable [CompleteSpace H]

/-- **Giselsson–Boyd reflected proximal contraction**: for an `m`-strongly convex (`0 < m`),
`L`-smooth (`0 < L`) potential `f : H → ℝ` on a real Hilbert space `H` and any stepsize `s > 0`,
`‖reflectedOp prox_{s f} x - reflectedOp prox_{s f} y‖ ≤ reflectedProxRate m L s * ‖x - y‖`. -/
theorem norm_reflectedOp_proximalOp_sub_le {m L s : ℝ} {f : H → ℝ} {g : H → H}
    (hm : 0 < m) (hL : 0 < L) (hs : 0 < s) (hf : StrongConvexOn univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : H) :
    ‖MonotoneOperator.reflectedOp
          (VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨s, hs.le⟩) x -
        MonotoneOperator.reflectedOp
          (VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨s, hs.le⟩) y‖ ≤
      reflectedProxRate m L s * ‖x - y‖ := by
  have hf_conv : ConvexOn ℝ univ f := strongConvexOn_zero.1 (hf.mono hm.le)
  set P : H → H := VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨s, hs.le⟩
  have hpx : P x + s • g (P x) = x := proximalOp_add_smul_eq hf_conv hsmooth.hasFDerivAt hs x
  have hpy : P y + s • g (P y) = y := proximalOp_add_smul_eq hf_conv hsmooth.hasFDerivAt hs y
  have hrx : MonotoneOperator.reflectedOp P x = P x - s • g (P x) :=
    reflectedOp_proximalOp_eq_sub_smul hf_conv hsmooth.hasFDerivAt hs x
  have hry : MonotoneOperator.reflectedOp P y = P y - s • g (P y) :=
    reflectedOp_proximalOp_eq_sub_smul hf_conv hsmooth.hasFDerivAt hs y
  have hsq := reflected_pair_sq_le hm hL hs hf hsmooth (P x) (P y)
  rw [hpx, hpy, ← hrx, ← hry] at hsq
  have hrhs_nn : 0 ≤ reflectedProxRate m L s * ‖x - y‖ :=
    mul_nonneg (reflectedProxRate_nonneg m L s) (norm_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) hrhs_nn).1 (by simpa [mul_pow] using hsq)

/-- `LipschitzWith` form of the reflected proximal contraction for any `s > 0`. -/
theorem lipschitzWith_reflectedOp_proximalOp {m L s : ℝ} {f : H → ℝ} {g : H → H}
    (hm : 0 < m) (hL : 0 < L) (hs : 0 < s) (hf : StrongConvexOn univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) :
    LipschitzWith ⟨reflectedProxRate m L s, reflectedProxRate_nonneg m L s⟩
      (MonotoneOperator.reflectedOp
        (VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨s, hs.le⟩)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  change _ ≤ NNReal.toReal (NNReal.mk (reflectedProxRate m L s) _) * _
  rw [NNReal.coe_mk]
  exact norm_reflectedOp_proximalOp_sub_le hm hL hs hf hsmooth x y

/-- `ContractingWith` (Banach contraction) form of the reflected proximal contraction for any
`s > 0`. -/
theorem contractingWith_reflectedOp_proximalOp {m L s : ℝ} {f : H → ℝ} {g : H → H}
    (hm : 0 < m) (hL : 0 < L) (hs : 0 < s) (hf : StrongConvexOn univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) :
    ContractingWith ⟨reflectedProxRate m L s, reflectedProxRate_nonneg m L s⟩
      (MonotoneOperator.reflectedOp
        (VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨s, hs.le⟩)) :=
  ⟨by exact_mod_cast reflectedProxRate_lt_one hm hL hs,
    lipschitzWith_reflectedOp_proximalOp hm hL hs hf hsmooth⟩

/-- **Optimal-stepsize reflected proximal contraction**: for `0 < m ≤ L` and optimal stepsize
`s = 1 / √(m * L)`, `2 • prox_{s f} - id` contracts distances by `1 - 2 / (√(L / m) + 1)`. -/
theorem norm_reflectedOp_proximalOp_sub_le_optimal {m L : ℝ} {f : H → ℝ} {g : H → H}
    (hm : 0 < m) (hmL : m ≤ L) (hf : StrongConvexOn univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : H) :
    have hs : 0 < 1 / Real.sqrt (m * L) :=
      div_pos zero_lt_one (Real.sqrt_pos.mpr (mul_pos hm (hm.trans_le hmL)))
    ‖MonotoneOperator.reflectedOp
          (VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨_, hs.le⟩) x -
        MonotoneOperator.reflectedOp
          (VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨_, hs.le⟩) y‖ ≤
      (1 - 2 / (Real.sqrt (L / m) + 1)) * ‖x - y‖ := by
  have hL : 0 < L := hm.trans_le hmL
  have hs : 0 < 1 / Real.sqrt (m * L) := div_pos zero_lt_one (Real.sqrt_pos.mpr (mul_pos hm hL))
  have hbound := norm_reflectedOp_proximalOp_sub_le hm hL hs hf hsmooth x y
  rwa [reflectedProxRate_optimal_stepsize hm hmL] at hbound

/-- Nontrivial-space optimal-stepsize reflected proximal contraction (`m ≤ L` is inferred
automatically). -/
theorem norm_reflectedOp_proximalOp_sub_le_optimal_of_nontrivial [Nontrivial H]
    {m L : ℝ} {f : H → ℝ} {g : H → H} (hm : 0 < m)
    (hf : StrongConvexOn univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : H) :
    have hmL : m ≤ L := hf.le_of_hasLipschitzGrad hsmooth
    have hs : 0 < 1 / Real.sqrt (m * L) :=
      div_pos zero_lt_one (Real.sqrt_pos.mpr (mul_pos hm (hm.trans_le hmL)))
    ‖MonotoneOperator.reflectedOp
          (VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨_, hs.le⟩) x -
        MonotoneOperator.reflectedOp
          (VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨_, hs.le⟩) y‖ ≤
      (1 - 2 / (Real.sqrt (L / m) + 1)) * ‖x - y‖ :=
  norm_reflectedOp_proximalOp_sub_le_optimal hm (hf.le_of_hasLipschitzGrad hsmooth) hf hsmooth x y

/-- Nonnegativity of the optimal reflected proximal contraction rate `1 - 2 / (√(L / m) + 1)` for
`0 < m ≤ L`. -/
theorem reflectedProxRate_optimal_nonneg {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L) :
    0 ≤ 1 - 2 / (Real.sqrt (L / m) + 1) := by
  rw [← reflectedProxRate_optimal_stepsize hm hmL]
  exact reflectedProxRate_nonneg m L _

/-- `ContractingWith` form of the optimal-stepsize reflected proximal contraction. -/
theorem contractingWith_reflectedOp_proximalOp_optimal {m L : ℝ} {f : H → ℝ} {g : H → H}
    (hm : 0 < m) (hmL : m ≤ L) (hf : StrongConvexOn univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) :
    have hs : 0 < 1 / Real.sqrt (m * L) :=
      div_pos zero_lt_one (Real.sqrt_pos.mpr (mul_pos hm (hm.trans_le hmL)))
    ContractingWith ⟨1 - 2 / (Real.sqrt (L / m) + 1), reflectedProxRate_optimal_nonneg hm hmL⟩
      (MonotoneOperator.reflectedOp
        (VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨_, hs.le⟩)) := by
  have hL : 0 < L := hm.trans_le hmL
  have hs : 0 < 1 / Real.sqrt (m * L) := div_pos zero_lt_one (Real.sqrt_pos.mpr (mul_pos hm hL))
  have hc := contractingWith_reflectedOp_proximalOp hm hL hs hf hsmooth
  have heq : (⟨reflectedProxRate m L (1 / Real.sqrt (m * L)),
      reflectedProxRate_nonneg m L _⟩ : ℝ≥0) =
      ⟨1 - 2 / (Real.sqrt (L / m) + 1), reflectedProxRate_optimal_nonneg hm hmL⟩ :=
    Subtype.ext (reflectedProxRate_optimal_stepsize hm hmL)
  rwa [heq] at hc

/-- Nontrivial-space `ContractingWith` form of the optimal-stepsize reflected proximal contraction.
-/
theorem contractingWith_reflectedOp_proximalOp_optimal_of_nontrivial [Nontrivial H]
    {m L : ℝ} {f : H → ℝ} {g : H → H} (hm : 0 < m)
    (hf : StrongConvexOn univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g) :
    have hmL : m ≤ L := hf.le_of_hasLipschitzGrad hsmooth
    have hs : 0 < 1 / Real.sqrt (m * L) :=
      div_pos zero_lt_one (Real.sqrt_pos.mpr (mul_pos hm (hm.trans_le hmL)))
    ContractingWith ⟨1 - 2 / (Real.sqrt (L / m) + 1),
        reflectedProxRate_optimal_nonneg hm (hf.le_of_hasLipschitzGrad hsmooth)⟩
      (MonotoneOperator.reflectedOp
        (VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨_, hs.le⟩)) :=
  contractingWith_reflectedOp_proximalOp_optimal hm (hf.le_of_hasLipschitzGrad hsmooth) hf hsmooth

/-- `HasGradientAt` bridge version of `Optimization.norm_reflectedOp_proximalOp_sub_le`. -/
theorem norm_reflectedOp_proximalOp_sub_le_of_hasGradientAt {m L s : ℝ} {f : H → ℝ} {g : H → H}
    (hm : 0 < m) (hL : 0 < L) (hs : 0 < s) (hf : StrongConvexOn univ m f)
    (hg : ∀ z : H, HasGradientAt f (g z) z) (hlip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (x y : H) :
    ‖MonotoneOperator.reflectedOp
          (VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨s, hs.le⟩) x -
        MonotoneOperator.reflectedOp
          (VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨s, hs.le⟩) y‖ ≤
      reflectedProxRate m L s * ‖x - y‖ :=
  norm_reflectedOp_proximalOp_sub_le hm hL hs hf
    ⟨hL.le, fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.1 (hg z), hlip⟩ x y

/-- `TauCeti.proximalMap` bridge version of `Optimization.norm_reflectedOp_proximalOp_sub_le`. -/
theorem norm_reflectedOp_proximalMap_sub_le {m L s : ℝ} {f : H → ℝ} {g : H → H}
    (hm : 0 < m) (hL : 0 < L) (hs : 0 < s) (hf : StrongConvexOn univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : H) :
    ‖MonotoneOperator.reflectedOp
          (TauCeti.proximalMap (fun z ↦ (f z : EReal)) ⟨s, hs.le⟩) x -
        MonotoneOperator.reflectedOp
          (TauCeti.proximalMap (fun z ↦ (f z : EReal)) ⟨s, hs.le⟩) y‖ ≤
      reflectedProxRate m L s * ‖x - y‖ := by
  have hf_conv : ConvexOn ℝ univ f := strongConvexOn_zero.1 (hf.mono hm.le)
  have hτ : (0 : ℝ≥0) < ⟨s, hs.le⟩ := hs
  have heq : ∀ z : H, TauCeti.proximalMap (fun w ↦ (f w : EReal)) ⟨s, hs.le⟩ z =
      VariationalAnalysis.proximalOp (fun w ↦ (f w : EReal)) ⟨s, hs.le⟩ z := fun z ↦
    proximalMap_eq_proximalOp (isProperPotential_coe f) (convex_epigraph_coe hf_conv)
      (lowerSemicontinuous_coe hsmooth.continuous) hτ z
  simp only [MonotoneOperator.reflectedOp_apply]
  rw [heq x, heq y]
  simpa only [MonotoneOperator.reflectedOp_apply] using
    norm_reflectedOp_proximalOp_sub_le hm hL hs hf hsmooth x y

/-- `MonotoneOperator.resolvent` bridge version of
`Optimization.norm_reflectedOp_proximalOp_sub_le`. -/
theorem norm_reflectedOp_resolvent_subdifferential_sub_le {m L s : ℝ} {f : H → ℝ} {g : H → H}
    (hm : 0 < m) (hL : 0 < L) (hs : 0 < s) (hf : StrongConvexOn univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : H) :
    ‖MonotoneOperator.reflectedOp
          (MonotoneOperator.resolvent (TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)))
            s) x -
        MonotoneOperator.reflectedOp
          (MonotoneOperator.resolvent (TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)))
            s) y‖ ≤
      reflectedProxRate m L s * ‖x - y‖ := by
  have hf_conv : ConvexOn ℝ univ f := strongConvexOn_zero.1 (hf.mono hm.le)
  have heq : ∀ z : H,
      MonotoneOperator.resolvent (TauCeti.subdifferential (innerₗ H) (fun w ↦ (f w : EReal))) s z =
        VariationalAnalysis.proximalOp (fun w ↦ (f w : EReal)) ⟨s, hs.le⟩ z := fun z ↦
    MonotoneOperator.resolvent_subdifferential_eq_proximalOp_of_pos (isProperPotential_coe f)
      (convex_epigraph_coe hf_conv) (lowerSemicontinuous_coe hsmooth.continuous) hs z
  simp only [MonotoneOperator.reflectedOp_apply]
  rw [heq x, heq y]
  simpa only [MonotoneOperator.reflectedOp_apply] using
    norm_reflectedOp_proximalOp_sub_le hm hL hs hf hsmooth x y

end ReflectedContraction

/-! ### Aggregate smoothness and coordinatewise decoupling on `PiLp 2` -/

section NetworkSeparability

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Aggregate `HasLipschitzGrad` bound for `Optimization.networkCost f` on
`PiLp 2 (fun _ : ι ↦ H)`. -/
theorem hasLipschitzGrad_networkCost {f : ι → H → ℝ} {g : ι → H → H} {L : ι → ℝ} {LMax : ℝ}
    (hL_max : 0 ≤ LMax) (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hle : ∀ i, L i ≤ LMax) :
    TauCeti.HasLipschitzGrad LMax (networkCost f) (networkGrad g) := by
  refine ⟨hL_max, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hterm : ∀ i : ι, HasFDerivAt (fun z : PiLp 2 fun _ : ι ↦ H ↦ f i (z i))
        ((innerSL ℝ (g i (x i))).comp (PiLp.proj 2 (fun _ : ι ↦ H) i)) x := fun i ↦
      ((hsmooth i).hasFDerivAt (x i)).comp x (PiLp.proj 2 (fun _ : ι ↦ H) i).hasFDerivAt
    have hsum_raw := HasFDerivAt.sum (u := (Finset.univ : Finset ι)) fun i _ ↦ hterm i
    have hsum : HasFDerivAt (networkCost f)
        (∑ i : ι, (innerSL ℝ (g i (x i))).comp (PiLp.proj 2 (fun _ : ι ↦ H) i)) x := by
      convert hsum_raw using 1
      ext z
      simp [networkCost_def]
    have hclm : (∑ i : ι, (innerSL ℝ (g i (x i))).comp (PiLp.proj 2 (fun _ : ι ↦ H) i)) =
        innerSL ℝ (networkGrad g x) := by
      ext v
      simp [PiLp.inner_apply, PiLp.proj_apply]
    rwa [hclm] at hsum
  · have hM : ∀ i, LipschitzWith (Real.toNNReal LMax) (g i) := fun i ↦
      LipschitzWith.of_dist_le_mul fun u v ↦ by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal LMax hL_max]
        exact ((hsmooth i).lipschitz u v).trans
          (mul_le_mul_of_nonneg_right (hle i) (norm_nonneg _))
    have hnet := lipschitzWith_networkGrad hM (fun _ ↦ le_rfl)
    simpa [dist_eq_norm, Real.coe_toNNReal LMax hL_max] using hnet.dist_le_mul x y

/-- Coordinatewise decoupling of `VariationalAnalysis.proximalOp` for the separable network cost
`Optimization.networkCost f` on `PiLp 2`. -/
theorem proximalOp_networkCost_apply [CompleteSpace H] {f : ι → H → ℝ}
    (hf : ∀ i, ConvexOn ℝ univ (f i)) (hcont : ∀ i, Continuous (f i))
    {τ : ℝ≥0} (hτ : 0 < τ) (z : PiLp 2 fun _ : ι ↦ H) (i : ι) :
    VariationalAnalysis.proximalOp (fun w ↦ (networkCost f w : EReal)) τ z i =
      VariationalAnalysis.proximalOp (fun u ↦ (f i u : EReal)) τ (z i) := by
  have hnet_conv : ConvexOn ℝ univ (networkCost f) := convexOn_networkCost hf
  have hnet_cont : Continuous (networkCost f) :=
    continuous_finsetSum _ fun j _ ↦
      (hcont j).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ H) j).continuous
  let p : PiLp 2 fun _ : ι ↦ H :=
    WithLp.toLp 2 fun j ↦ VariationalAnalysis.proximalOp (fun u ↦ (f j u : EReal)) τ (z j)
  have hp_sub : ∀ j : ι, (τ : ℝ)⁻¹ • (z j - p j) ∈
      TauCeti.subdifferential (innerₗ H) (fun u ↦ (f j u : EReal)) (p j) := fun j ↦ by
    change (τ : ℝ)⁻¹ • (z j - VariationalAnalysis.proximalOp (fun u ↦ (f j u : EReal)) τ (z j)) ∈
      _
    exact VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential (isProperPotential_coe (f j))
      (convex_epigraph_coe (hf j)) (lowerSemicontinuous_coe (hcont j)) hτ (z j)
  have hnet_sub : (τ : ℝ)⁻¹ • (z - p) ∈
      TauCeti.subdifferential (innerₗ (PiLp 2 fun _ : ι ↦ H))
        (fun w ↦ (networkCost f w : EReal)) p := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro w
    rw [innerₗ_apply_apply, real_inner_comm, PiLp.inner_apply, networkCost_def, networkCost_def,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (f j)).1 (hp_sub j) (w j)
    rw [innerₗ_apply_apply, real_inner_comm] at hj
    simpa [PiLp.sub_apply, PiLp.smul_apply] using hj
  have hp_eq : p =
      VariationalAnalysis.proximalOp (fun w ↦ (networkCost f w : EReal)) τ z :=
    (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
      (isProperPotential_coe (networkCost f)) (convex_epigraph_coe hnet_conv)
      (lowerSemicontinuous_coe hnet_cont) hτ).2 hnet_sub
  rw [← hp_eq]

/-- Coordinatewise decoupling of `reflectedOp` of `VariationalAnalysis.proximalOp` for
`Optimization.networkCost f` on `PiLp 2`. -/
theorem reflectedOp_proximalOp_networkCost_apply [CompleteSpace H] {f : ι → H → ℝ}
    (hf : ∀ i, ConvexOn ℝ univ (f i)) (hcont : ∀ i, Continuous (f i))
    {τ : ℝ≥0} (hτ : 0 < τ) (z : PiLp 2 fun _ : ι ↦ H) (i : ι) :
    MonotoneOperator.reflectedOp
        (VariationalAnalysis.proximalOp (fun w ↦ (networkCost f w : EReal)) τ) z i =
      MonotoneOperator.reflectedOp
        (VariationalAnalysis.proximalOp (fun u ↦ (f i u : EReal)) τ) (z i) := by
  simp only [MonotoneOperator.reflectedOp_apply, PiLp.sub_apply, PiLp.smul_apply,
    proximalOp_networkCost_apply hf hcont hτ z i]

end NetworkSeparability

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Closed form of the reflected proximal operator of `x ↦ (m / 2) * ‖x‖ ^ 2` (`0 < m`,
`0 < s`) on any Hilbert space `H`. -/
theorem reflectedOp_proximalOp_half_mul_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {m s : ℝ} (hm : 0 < m) (hs : 0 < s) (x : H) :
    MonotoneOperator.reflectedOp
        (VariationalAnalysis.proximalOp (fun z : H ↦ ((m / 2 * ‖z‖ ^ 2 : ℝ) : EReal))
          ⟨s, hs.le⟩) x =
      ((1 - s * m) / (1 + s * m)) • x := by
  set f : H → ℝ := fun z ↦ m / 2 * ‖z‖ ^ 2
  set g : H → H := fun z ↦ m • z
  have hf_sc : StrongConvexOn univ m f := TauCeti.strongConvexOn_half_mul_norm_sq m
  have hf_conv : ConvexOn ℝ univ f := strongConvexOn_zero.1 (hf_sc.mono hm.le)
  have hd : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z := fun z ↦ by
    have hq : HasFDerivAt (fun w : H ↦ m / 2 * ‖w‖ ^ 2) ((m / 2) • (2 • innerSL ℝ z)) z :=
      ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_smul (m / 2)
    refine hq.congr_fderiv ?_
    ext v
    simp [g]
    ring
  have hden : 1 + s * m ≠ 0 := by nlinarith
  set p : H := (1 + s * m)⁻¹ • x
  have hp_add : p + s • g p = x := by
    dsimp only [p, g]
    rw [smul_smul, smul_smul, ← add_smul,
      show (1 + s * m)⁻¹ + s * m * (1 + s * m)⁻¹ = 1 by field_simp, one_smul]
  have hp_eq : p = VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨s, hs.le⟩ x :=
    (eq_proximalOp_iff_add_smul_eq hf_conv hd hs x p).2 hp_add
  rw [MonotoneOperator.reflectedOp_apply, ← hp_eq]
  dsimp only [p]
  rw [smul_smul]
  calc (2 * (1 + s * m)⁻¹) • x - x
      = (2 * (1 + s * m)⁻¹ - 1) • x := by rw [sub_smul, one_smul]
    _ = ((1 - s * m) / (1 + s * m)) • x := by
      congr 1
      field_simp
      ring

/-- **Tightness witness on any nontrivial Hilbert space**: for `f(x) = (m / 2) * ‖x‖ ^ 2`
(`0 < m`, `0 < s`), there exist distinct points `x ≠ y` attaining exact equality
`‖refl_{s f} x - refl_{s f} y‖ = reflectedProxRate m m s * ‖x - y‖`. -/
theorem exists_nontrivial_reflectedOp_proximalOp_eq (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] {m s : ℝ} (hm : 0 < m)
    (hs : 0 < s) :
    ∃ x y : H, x ≠ y ∧
      ‖MonotoneOperator.reflectedOp
            (VariationalAnalysis.proximalOp (fun z : H ↦ ((m / 2 * ‖z‖ ^ 2 : ℝ) : EReal))
              ⟨s, hs.le⟩) x -
          MonotoneOperator.reflectedOp
            (VariationalAnalysis.proximalOp (fun z : H ↦ ((m / 2 * ‖z‖ ^ 2 : ℝ) : EReal))
              ⟨s, hs.le⟩) y‖ =
        reflectedProxRate m m s * ‖x - y‖ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨v, 0, hv, ?_⟩
  rw [reflectedOp_proximalOp_half_mul_norm_sq hm hs v,
    reflectedOp_proximalOp_half_mul_norm_sq hm hs 0, smul_zero, sub_zero, sub_zero, norm_smul,
    Real.norm_eq_abs, reflectedProxRate_self]
  have heq : 1 - 2 / (1 + s * m) = -((1 - s * m) / (1 + s * m)) := by
    have hden : 1 + s * m ≠ 0 := by nlinarith
    field_simp
    ring
  rw [heq, abs_neg]

/-- **Two-regime tightness on `EuclideanSpace ℝ (Fin 2)`**: for `0 < m ≤ L`, the decoupled
quadratic `f(x) = (m / 2) x_0 ^ 2 + (L / 2) x_1 ^ 2` is `m`-strongly convex and `L`-smooth, and at
the optimal stepsize `s = 1 / √(m * L)` attains the exact Giselsson–Boyd contraction rate
`1 - 2 / (√(L / m) + 1)` along nonzero points. -/
theorem exists_two_dim_reflectedOp_optimal_tight {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L) :
    let H := EuclideanSpace ℝ (Fin 2)
    let f : H → ℝ := fun z ↦ m / 2 * z 0 ^ 2 + L / 2 * z 1 ^ 2
    let g : H → H := fun z ↦ WithLp.toLp 2 ![m * z 0, L * z 1]
    have hs : 0 < 1 / Real.sqrt (m * L) :=
      div_pos zero_lt_one (Real.sqrt_pos.mpr (mul_pos hm (hm.trans_le hmL)))
    StrongConvexOn univ m f ∧ TauCeti.HasLipschitzGrad L f g ∧
      ∃ x y : H, x ≠ y ∧
        ‖MonotoneOperator.reflectedOp
              (VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨_, hs.le⟩) x -
            MonotoneOperator.reflectedOp
              (VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) ⟨_, hs.le⟩) y‖ =
          (1 - 2 / (Real.sqrt (L / m) + 1)) * ‖x - y‖ := by
  intro H f g hs
  have hL : 0 < L := hm.trans_le hmL
  let φ : Fin 2 → ℝ → ℝ := fun i t ↦ (if i = 0 then m else L) / 2 * t ^ 2
  let ψ : Fin 2 → ℝ → ℝ := fun i t ↦ (if i = 0 then m else L) * t
  have hf_eq : f = networkCost φ := by
    ext z
    simp [f, networkCost_def, Fin.sum_univ_two, φ]
  have hg_eq : g = networkGrad ψ := by
    ext z i
    fin_cases i <;> simp [g, networkGrad_apply, ψ]
  have hf_sc : StrongConvexOn univ m f := by
    rw [hf_eq]
    refine strongConvexOn_networkCost (m := fun i ↦ if i = 0 then m else L) (fun i ↦ ?_)
      (fun i ↦ by fin_cases i <;> simp [hmL])
    have heq : (fun t : ℝ ↦ (if i = 0 then m else L) / 2 * t ^ 2) =
        fun t : ℝ ↦ (if i = 0 then m else L) / 2 * ‖t‖ ^ 2 := by
      ext t
      simp
    simpa [φ, heq] using TauCeti.strongConvexOn_half_mul_norm_sq (E := ℝ) (if i = 0 then m else L)
  have hφ_sm : ∀ i : Fin 2, TauCeti.HasLipschitzGrad (if i = 0 then m else L) (φ i) (ψ i) :=
    fun i ↦ by
      have hc : (0 : ℝ) ≤ if i = 0 then m else L := by
        split_ifs <;> linarith
      have heq : φ i = fun t : ℝ ↦ (if i = 0 then m else L) / 2 * ‖t‖ ^ 2 := by
        ext t
        simp [φ]
      have hψ : ψ i = fun t : ℝ ↦ (if i = 0 then m else L) • t := by
        ext t
        simp [ψ]
      rw [heq, hψ]
      exact TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := ℝ) hc
  have hsmooth : TauCeti.HasLipschitzGrad L f g := by
    rw [hf_eq, hg_eq]
    exact hasLipschitzGrad_networkCost hL.le hφ_sm fun i ↦ by fin_cases i <;> simp [hmL]
  refine ⟨hf_sc, hsmooth, ?_⟩
  let x : H := WithLp.toLp 2 ![0, 1]
  have hx_ne : x ≠ 0 := by
    intro h
    have h1 := congrArg (fun z : H ↦ z 1) h
    simp [x] at h1
  refine ⟨x, 0, hx_ne, ?_⟩
  have hcont : ∀ i : Fin 2, Continuous (φ i) := fun i ↦ by
    dsimp only [φ]
    fun_prop
  have hconv : ∀ i : Fin 2, ConvexOn ℝ univ (φ i) := fun i ↦ by
    have heq : φ i = fun t : ℝ ↦ (if i = 0 then m else L) / 2 * ‖t‖ ^ 2 := by
      ext t
      simp [φ]
    rw [heq]
    have hc : (0 : ℝ) ≤ if i = 0 then m else L := by
      split_ifs <;> linarith
    exact strongConvexOn_zero.1
      ((TauCeti.strongConvexOn_half_mul_norm_sq (E := ℝ) (if i = 0 then m else L)).mono hc)
  set s : ℝ := 1 / Real.sqrt (m * L)
  have hx0_norm : (fun t : ℝ ↦ ((m / 2 * ‖t‖ ^ 2 : ℝ) : EReal)) = fun t ↦ (φ 0 t : EReal) := by
    ext t
    simp [φ]
  have hx1_norm : (fun t : ℝ ↦ ((L / 2 * ‖t‖ ^ 2 : ℝ) : EReal)) = fun t ↦ (φ 1 t : EReal) := by
    ext t
    simp [φ]
  have hr_eq : ∀ z : H,
      MonotoneOperator.reflectedOp
          (VariationalAnalysis.proximalOp (fun w ↦ (f w : EReal)) ⟨s, hs.le⟩) z =
        WithLp.toLp 2 ![((1 - s * m) / (1 + s * m)) * z 0,
          ((1 - s * L) / (1 + s * L)) * z 1] := fun z ↦ by
    apply WithLp.ofLp_injective 2
    ext i
    have hcoord := reflectedOp_proximalOp_networkCost_apply hconv hcont (τ := ⟨s, hs.le⟩) hs z i
    rw [← hf_eq] at hcoord
    fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero] at hcoord ⊢
      rw [hcoord, ← hx0_norm]
      simpa [smul_eq_mul] using reflectedOp_proximalOp_half_mul_norm_sq hm hs (z 0)
    · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hcoord ⊢
      rw [hcoord, ← hx1_norm]
      simpa [smul_eq_mul] using reflectedOp_proximalOp_half_mul_norm_sq hL hs (z 1)
  rw [hr_eq x, hr_eq 0]
  have hnorm_x : ‖x - 0‖ = 1 := by
    rw [sub_zero, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, x]
  have hnorm_r : ‖WithLp.toLp 2 ![((1 - s * m) / (1 + s * m)) * x 0,
        ((1 - s * L) / (1 + s * L)) * x 1] -
      WithLp.toLp 2 ![((1 - s * m) / (1 + s * m)) * (0 : H) 0,
        ((1 - s * L) / (1 + s * L)) * (0 : H) 1]‖ =
      |(1 - s * L) / (1 + s * L)| := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, x, Real.sqrt_sq_eq_abs]
  rw [hnorm_r, hnorm_x, mul_one]
  have hsm : Real.sqrt m ≠ 0 := Real.sqrt_ne_zero'.mpr hm
  have hsL : Real.sqrt L ≠ 0 := Real.sqrt_ne_zero'.mpr hL
  have hs_mul_L : s * L = Real.sqrt (L / m) := by
    dsimp only [s]
    rw [one_div, Real.sqrt_mul hm.le, Real.sqrt_div hL.le, mul_inv]
    field_simp [hsm, hsL]
    rw [Real.sq_sqrt hL.le]
  have h1_le_sqrt : 1 ≤ Real.sqrt (L / m) :=
    Real.one_le_sqrt.mpr ((one_le_div hm).2 hmL)
  have hden_pos : 0 < Real.sqrt (L / m) + 1 := by linarith
  have h_abs : |(1 - s * L) / (1 + s * L)| = (Real.sqrt (L / m) - 1) / (Real.sqrt (L / m) + 1) := by
    rw [hs_mul_L, abs_div, abs_of_nonpos (by linarith), abs_of_pos (by linarith), neg_sub]
    ring_nf
  rw [h_abs, one_sub_two_div_sqrt_add_one (L / m)]

/-- **Non-contraction without strong convexity**: for the constant zero potential `f = 0` (`m = 0`),
`reflectedOp prox_{s f}` is the identity and is not `ContractingWith K` for any `K : ℝ≥0` on a
nontrivial Hilbert space. -/
theorem not_contractingWith_reflectedOp_proximalOp_zero (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] {s : ℝ} (hs : 0 < s) (K : ℝ≥0) :
    ¬ ContractingWith K
        (MonotoneOperator.reflectedOp
          (VariationalAnalysis.proximalOp (fun _ : H ↦ ((0 : ℝ) : EReal)) ⟨s, hs.le⟩)) := by
  have heq : MonotoneOperator.reflectedOp
      (VariationalAnalysis.proximalOp (fun _ : H ↦ ((0 : ℝ) : EReal)) ⟨s, hs.le⟩) = id := by
    ext x
    have hadd : x + s • (0 : H) = x := by simp
    have hpx : x = VariationalAnalysis.proximalOp (fun _ : H ↦ ((0 : ℝ) : EReal))
        ⟨s, hs.le⟩ x :=
      (eq_proximalOp_iff_add_smul_eq (f := fun _ : H ↦ (0 : ℝ)) (g := fun _ : H ↦ (0 : H))
        (convexOn_const (0 : ℝ) convex_univ)
        (fun z ↦ by simpa using hasFDerivAt_const (0 : ℝ) z) hs x x).2 hadd
    rw [MonotoneOperator.reflectedOp_apply, ← hpx, two_smul, add_sub_cancel_right]
    rfl
  rw [heq]
  intro hK
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  exact hv (hK.fixedPoint_unique' rfl rfl (x := v) (y := 0))

end Witnesses

end Optimization
