/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorTheory.LeibnizOperator.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Algebra.Order.Archimedean
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Flat
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Exponential Linearization and Fixed-Order $C^k$ Jet Reduction for Leibniz Operators

This module establishes the two core analytic pillars behind König–Milman's theorem on an open
subset `I : TopologicalSpace.Opens ℝ`:
1. **Germ locality (`PaperLib.ContMDiffMap.isLeibniz_eq_of_eventuallyEq`)**: any map
   `T : C^k(I, ℝ) → C(I, ℝ)` satisfying `PaperLib.Algebra.IsLeibnizMap T` depends at `x : ↥I`
   only on the germ of its input near `x`.
2. **Exponential conjugation & automatic `ℝ`-linearity
   (`PaperLib.ContMDiffMap.expConjugateLinearMap`)**:
   setting `S u := exp (-u) * T (exp u)` yields an `ℝ`-linear operator
   `C^k(I, ℝ) →ₗ[ℝ] C(I, ℝ)` via paired `C^k` spike trains, without any a priori continuity
   assumption on `T`.
3. **Fixed-order `C^k` jet reduction (`PaperLib.ContMDiffMap.exists_expConjugate_eq_firstOrder`)**:
   a `C^k` Peetre estimate combined with an `o(1)` `C^k` flat cutoff bound shows `S u x` depends
   only on the `k`-jet of `u` at `x`, and testing `t ↦ t - x₀` via local logarithms inductively
   kills every Taylor coefficient of order `m ≥ 2`.

These results provide the exponential-linearization and jet-reduction steps underlying
`PaperLib.Analysis.OperatorTheory.LeibnizOperator.KonigMilman`.

## Main definitions

* `PaperLib.ContMDiffMap.restrictOfContDiff`: restriction of a global `C^k` map `ℝ → ℝ` to an
  open subset `I : TopologicalSpace.Opens ℝ`.
* `PaperLib.ContMDiffMap.expContMDiff`: pointwise exponential `y ↦ Real.exp (u y)` as a `C^k` map
  on `I`.
* `PaperLib.ContMDiffMap.expConjugate`, `PaperLib.ContMDiffMap.expConjugateLinearMap`:
  exponential conjugation `S u := exp (-u) * T (exp u)` as an `AddMonoidHom` and `ℝ`-linear map
  `C^k(I, ℝ) →ₗ[ℝ] C(I, ℝ)`.

## Main results

* `PaperLib.ContMDiffMap.isLeibnizMap_iff_mul_continuousMap`: pointwise `ContinuousMap`
  multiplication characterization of `PaperLib.Algebra.IsLeibnizMap`.
* `PaperLib.ContMDiffMap.isLeibniz_eq_of_eventuallyEq`: germ locality of non-additive Leibniz
  operators.
* `PaperLib.AddMonoidHom.exists_mem_Ioo_lt_abs_of_ne_mul`: unboundedness on `(-δ, δ)` of any
  additive map `α : ℝ →+ ℝ` that is not `ℝ`-homogeneous.
* `PaperLib.ContMDiffMap.expConjugate_eq_zero_of_iteratedDeriv_eq_zero`,
  `PaperLib.ContMDiffMap.exists_expConjugate_eq_firstOrder`: Peetre-type `k`-jet vanishing and
  reduction to a first-order continuous differential operator.

## References

* J. Aczél and J. Dhombres, *Functional Equations in Several Variables*, Cambridge University
  Press, 1989. DOI: `10.1017/cbo9781139086578`.
* H. König and V. Milman, *Characterizing the derivative and the entropy function by the Leibniz
  rule*, Journal of Functional Analysis **261** (2011), no. 5, 1325–1344.
  DOI: `10.1016/j.jfa.2011.05.003`.
* J. Peetre, *Une caractérisation abstraite des opérateurs différentiels*, Mathematica Scandinavica
  **7** (1959), 211–218. DOI: `10.7146/math.scand.a-10574`.
* J. Peetre, *Rectification à l'article «Une caractérisation abstraite des opérateurs
  différentiels»*, Mathematica Scandinavica **8** (1960), 116–120.
  DOI: `10.7146/math.scand.a-10598`.
-/

public section

open Filter Function Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology PaperLib.ContMDiffMap

namespace PaperLib.AddMonoidHom

/-- **Unboundedness of non-homogeneous additive maps near zero**: if an additive map `α : ℝ →+ ℝ`
satisfies `α t₀ ≠ t₀ * α 1` for some `t₀ : ℝ`, then on every open interval `Ioo (-δ) δ` (`0 < δ`)
and for every bound `B : ℝ`, there exists `t ∈ Ioo (-δ) δ` with `B < |α t|`. -/
theorem exists_mem_Ioo_lt_abs_of_ne_mul (α : ℝ →+ ℝ)
    (hne : ∃ t : ℝ, α t ≠ t * α 1) {δ : ℝ} (hδ : 0 < δ) (B : ℝ) :
    ∃ t ∈ Ioo (-δ) δ, B < |α t| := by
  by_contra! hbdd
  obtain ⟨t₀, ht₀⟩ := hne
  apply ht₀
  have hcont0 : ContinuousAt α 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((B + 1) / ε)
    have hB0 : 0 ≤ B := by simpa using hbdd 0 ⟨by linarith, hδ⟩
    have hNpos : (0 : ℝ) < N := (div_pos (by linarith) hε).trans hN
    refine ⟨δ / N, div_pos hδ hNpos, fun x hx ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    rw [map_zero, Real.dist_eq, sub_zero]
    have hNx : |(N : ℝ) * x| < δ := by
      rw [abs_mul, abs_of_pos hNpos]
      exact (mul_lt_mul_of_pos_left hx hNpos).trans_eq (mul_div_cancel₀ δ hNpos.ne')
    have hle := hbdd ((N : ℝ) * x) (abs_lt.mp hNx)
    have hNsmul : α ((N : ℝ) * x) = (N : ℝ) * α x := by
      rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    rw [hNsmul, abs_mul, abs_of_pos hNpos] at hle
    have hlt : (N : ℝ) * |α x| < (N : ℝ) * ε := by
      calc (N : ℝ) * |α x| ≤ B := hle
        _ < B + 1 := lt_add_one B
        _ < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    exact lt_of_mul_lt_mul_left hlt hNpos.le
  have hcont : Continuous α := by
    rw [continuous_iff_continuousAt]
    intro x
    have htr : Tendsto (fun y : ℝ ↦ α (y - x) + α x) (𝓝 x) (𝓝 (α 0 + α x)) :=
      (hcont0.tendsto.comp ((continuous_id.sub continuous_const).continuousAt.tendsto.trans_eq
        (by simp))).add tendsto_const_nhds
    have heq : (fun y : ℝ ↦ α (y - x) + α x) = α := funext fun y ↦ by simp [map_sub]
    rw [heq, map_zero, zero_add] at htr
    exact htr
  have hrat : ∀ q : ℚ, α (q : ℝ) = (q : ℝ) * α 1 := fun q ↦ by
    simpa [Rat.smul_def] using map_ratCast_smul α ℚ ℚ q (1 : ℝ)
  have heq : (α : ℝ → ℝ) = fun t ↦ t * α 1 :=
    Rat.denseRange_cast.equalizer hcont (continuous_id.mul continuous_const) (funext hrat)
  exact congrFun heq t₀

end PaperLib.AddMonoidHom

namespace PaperLib.ContMDiffMap

open _root_.ContMDiffMap

/-! ### 1. Equivalence with `PaperLib.Algebra.IsLeibnizMap`, cutoffs, and germ locality -/

/-- Pointwise `ContinuousMap` multiplication form of `PaperLib.Algebra.IsLeibnizMap` for operators
`T : C^k(I, ℝ) → C(I, ℝ)`. -/
theorem isLeibnizMap_iff_mul_continuousMap {I : Opens ℝ} {k : ℕ}
    {T : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ → C(↥I, ℝ)} :
    PaperLib.Algebra.IsLeibnizMap T ↔
      ∀ f g, T (f * g) = T f * (g : C(↥I, ℝ)) + (f : C(↥I, ℝ)) * T g := by
  simp only [PaperLib.Algebra.isLeibnizMap_iff, smul_continuousMap_def]
  refine forall₂_congr fun f g ↦ ?_
  rw [mul_comm (g : C(↥I, ℝ)) (T f), add_comm]

/-- Restriction of a global `C^k` function `F : ℝ → ℝ` to an open subset `I : Opens ℝ`. -/
noncomputable def restrictOfContDiff (I : Opens ℝ) {k : ℕ} (F : ℝ → ℝ) (hF : ContDiff ℝ k F) :
    C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun y : ↥I ↦ F (y : ℝ), hF.contMDiff.comp contMDiff_subtype_val⟩

@[simp]
theorem restrictOfContDiff_apply {I : Opens ℝ} {k : ℕ} (F : ℝ → ℝ) (hF : ContDiff ℝ k F)
    (x : ↥I) :
    restrictOfContDiff I F hF x = F (x : ℝ) :=
  (rfl)

/-- Multiplying a function that is `C^k` on `ball x₀ (3 * r)` by a smooth bump `η` with
`η.rOut = 2 * r` produces a global `C^k` function `ℝ → ℝ`. -/
theorem contDiff_bump_mul_zero_outside {k : ℕ} {x₀ r : ℝ} (hr : 0 < r)
    (η : ContDiffBump x₀) (hη_out : η.rOut = 2 * r)
    (U : ℝ → ℝ) (hU : ∀ z ∈ ball x₀ (3 * r), ContDiffAt ℝ k U z) :
    ContDiff ℝ (k : ℕ∞) (fun z ↦ η z * U z) := by
  refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
  by_cases hz : dist z x₀ < 3 * r
  · exact η.contDiff.contDiffAt.mul (hU z (mem_ball.mpr hz))
  · have hzB : z ∉ closedBall x₀ (2 * r) := fun hmem ↦
      hz ((mem_closedBall.mp hmem).trans_lt (by linarith))
    have hev : (fun w ↦ η w * U w) =ᶠ[𝓝 z] 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hzB] with w hw
      have h0 : η w = 0 := notMem_support.mp fun hs ↦
        hw (hη_out ▸ η.tsupport_eq ▸ subset_tsupport _ hs)
      simp [h0]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev

/-- **Germ locality of non-additive Leibniz operators**: if `T : C^k(I, ℝ) → C(I, ℝ)` satisfies
the Leibniz rule and `f, g` agree on a neighborhood of `x : ↥I`, then `T f x = T g x`. -/
theorem isLeibniz_eq_of_eventuallyEq {I : Opens ℝ} {k : ℕ}
    {T : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ → C(↥I, ℝ)}
    (hT : PaperLib.Algebra.IsLeibnizMap T)
    {f g : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯} {x : ↥I}
    (hfg : (f : ↥I → ℝ) =ᶠ[𝓝 x] g) :
    T f x = T g x := by
  have hfx : f x = g x := hfg.eq_of_nhds
  have hext :
      extend (Subtype.val : ↥I → ℝ) f 0 =ᶠ[𝓝 (x : ℝ)] extend (Subtype.val : ↥I → ℝ) g 0 := by
    have hf0 : (fun y : ↥I ↦ extend (Subtype.val : ↥I → ℝ) g 0 (y : ℝ)) =ᶠ[𝓝 x] f := by
      filter_upwards [hfg] with y hy
      rw [Subtype.val_injective.extend_apply, hy]
    exact (eventuallyEq_extend_of_eventuallyEq f 0 hf0).symm
  obtain ⟨R, _, hR_sub⟩ := Metric.eventually_nhds_iff_ball.mp
    (hext.and (I.isOpen.eventually_mem x.2))
  set r : ℝ := R / 3
  have hr : 0 < r := by positivity
  let η : ContDiffBump (x : ℝ) := ⟨r, 2 * r, hr, by linarith⟩
  let ηI : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ :=
    restrictOfContDiff I η (η.contDiff (n := (k : ℕ∞)))
  have hηx : ηI x = 1 := η.one_of_mem_closedBall (mem_closedBall_self hr.le)
  have hmul : ηI * f = ηI * g := by
    ext y
    simp only [coe_mul, Pi.mul_apply]
    by_cases hy : (y : ℝ) ∈ closedBall (x : ℝ) (2 * r)
    · have hyR : dist (y : ℝ) (x : ℝ) < R :=
        (mem_closedBall.mp hy).trans_lt (by dsimp [r]; linarith)
      have heq := (hR_sub (y : ℝ) hyR).1
      simp only [Subtype.val_injective.extend_apply] at heq
      rw [heq]
    · have h0 : η (y : ℝ) = 0 := notMem_support.mp fun hs ↦
        hy (η.tsupport_eq ▸ subset_tsupport _ hs)
      have hη0 : ηI y = 0 := h0
      rw [hη0, zero_mul, zero_mul]
  have key := congrArg (fun h ↦ T h x) hmul
  simp only [hT.map_mul ηI f, hT.map_mul ηI g, ContinuousMap.add_apply, smul_continuousMap_def,
    ContinuousMap.mul_apply, ContinuousMap.coe_ofClass, hηx, one_mul, hfx] at key
  linarith

/-! ### 2. Exponential conjugation `S u := exp (-u) * T (exp u)` -/

/-- Pointwise exponential `y ↦ Real.exp (u y)` as a bundled `C^k` map on `I : Opens ℝ`. -/
noncomputable def expContMDiff {I : Opens ℝ} {k : ℕ}
    (u : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun y ↦ Real.exp (u y), Real.contDiff_exp.comp_contMDiff u.contMDiff⟩

@[simp]
theorem expContMDiff_apply {I : Opens ℝ} {k : ℕ}
    (u : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) (x : ↥I) :
    expContMDiff u x = Real.exp (u x) :=
  (rfl)

@[simp]
theorem expContMDiff_zero {I : Opens ℝ} {k : ℕ} :
    expContMDiff (0 : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) = 1 := by
  ext x
  simp

/-- Pointwise exponential of a sum of `C^k` maps equals the product of their exponentials. -/
theorem expContMDiff_add {I : Opens ℝ} {k : ℕ}
    (u v : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) :
    expContMDiff (u + v) = expContMDiff u * expContMDiff v := by
  ext x
  simp [Real.exp_add]

/-- Exponential conjugation `S u := e^{-u} T(e^u)` as an additive homomorphism
`C^k(I, ℝ) →+ C(I, ℝ)`. -/
noncomputable def expConjugate {I : Opens ℝ} {k : ℕ}
    {T : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ → C(↥I, ℝ)}
    (hT : PaperLib.Algebra.IsLeibnizMap T) :
    C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ →+ C(↥I, ℝ) where
  toFun u := (expContMDiff (-u) : C(↥I, ℝ)) * T (expContMDiff u)
  map_zero' := by
    simp [hT.map_one]
  map_add' u v := by
    ext x
    simp only [expContMDiff_add, hT.map_mul (expContMDiff u) (expContMDiff v),
      ContinuousMap.mul_apply, ContinuousMap.add_apply, smul_continuousMap_def,
      ContinuousMap.coe_ofClass, expContMDiff_apply, coe_neg, Pi.neg_apply]
    rw [show -(u + v) x = -u x + -v x from by simp; ring, Real.exp_add]
    have hexpu : Real.exp (-u x) * Real.exp (u x) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexpv : Real.exp (-v x) * Real.exp (v x) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc Real.exp (-u x) * Real.exp (-v x) *
          (Real.exp (u x) * T (expContMDiff v) x + Real.exp (v x) * T (expContMDiff u) x)
        = (Real.exp (-v x) * Real.exp (v x)) * (Real.exp (-u x) * T (expContMDiff u) x) +
            (Real.exp (-u x) * Real.exp (u x)) * (Real.exp (-v x) * T (expContMDiff v) x) := by
          ring
      _ = Real.exp (-u x) * T (expContMDiff u) x + Real.exp (-v x) * T (expContMDiff v) x := by
          rw [hexpu, hexpv, one_mul, one_mul]

@[simp]
theorem expConjugate_apply {I : Opens ℝ} {k : ℕ}
    {T : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ → C(↥I, ℝ)}
    (hT : PaperLib.Algebra.IsLeibnizMap T)
    (u : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) (x : ↥I) :
    expConjugate hT u x = Real.exp (-u x) * T (expContMDiff u) x :=
  (rfl)

private theorem expConjugate_eq_of_eventuallyEq {I : Opens ℝ} {k : ℕ}
    {T : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ → C(↥I, ℝ)}
    (hT : PaperLib.Algebra.IsLeibnizMap T)
    {u v : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯} {x : ↥I}
    (huv : (u : ↥I → ℝ) =ᶠ[𝓝 x] v) :
    expConjugate hT u x = expConjugate hT v x := by
  have hux : u x = v x := huv.eq_of_nhds
  have hexp : (expContMDiff u : ↥I → ℝ) =ᶠ[𝓝 x] expContMDiff v :=
    huv.mono fun y hy ↦ congrArg Real.exp hy
  rw [expConjugate_apply, expConjugate_apply, hux, isLeibniz_eq_of_eventuallyEq hT hexp]

/-! ### 3. `ℝ`-homogeneity of `expConjugate` via paired spike trains -/

private theorem exists_contDiff_eq_on_closedBall {I : Opens ℝ} {k : ℕ}
    (u : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : ℝ) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hsub : ball x₀ (3 * R₀) ⊆ (I : Set ℝ)) :
    ∃ U : ℝ → ℝ, ContDiff ℝ k U ∧
      ∀ z ∈ closedBall x₀ R₀, ∀ hz : z ∈ I, U z = u ⟨z, hz⟩ := by
  let η₀ : ContDiffBump x₀ := ⟨R₀, 2 * R₀, hR₀, by linarith⟩
  let F := extend (Subtype.val : ↥I → ℝ) u 0
  refine ⟨fun z ↦ η₀ z * F z, contDiff_bump_mul_zero_outside hR₀ η₀ rfl F fun z hz ↦
    contDiffAt_extend u ⟨z, hsub hz⟩, fun z hz hzI ↦ ?_⟩
  dsimp only
  rw [η₀.one_of_mem_closedBall hz, one_mul]
  exact Subtype.val_injective.extend_apply u 0 ⟨z, hzI⟩

private theorem exists_bound_iteratedFDeriv_spike {k : ℕ} {U : ℝ → ℝ} (hU : ContDiff ℝ k U)
    (y : ℝ) {d : ℝ} (hd : 0 < d) :
    let χ : ContDiffBump y := ⟨d, 2 * d, hd, by linarith⟩
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (-1 : ℝ) 1, ∀ i ≤ k, ∀ z : ℝ,
      ‖iteratedFDeriv ℝ i (fun w : ℝ ↦ χ w * Real.exp (t * U w / 2)) z‖ ≤ M := by
  intro χ
  let Φ : ℝ × ℝ → ℝ := fun p ↦ χ p.2 * Real.exp (p.1 * U p.2 / 2)
  have hΦ : ContDiff ℝ k Φ :=
    ((χ.contDiff (n := (k : ℕ∞))).comp contDiff_snd).mul
      (Real.contDiff_exp.comp ((contDiff_fst.mul (hU.comp contDiff_snd)).div_const 2))
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ closedBall y (2 * d)) :=
    isCompact_Icc.prod (isCompact_closedBall y (2 * d))
  choose! C hC using fun i (hi : i ≤ k) ↦
    hK.exists_bound_of_continuousOn
      ((hΦ.continuous_iteratedFDeriv (by exact_mod_cast hi)).norm).continuousOn
  let M : ℝ := ∑ i ∈ Finset.range (k + 1), max 0 (C i)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
  refine ⟨M, hM0, fun t ht i hi z ↦ ?_⟩
  by_cases hz : z ∈ closedBall y (2 * d)
  · have hslice : (fun w : ℝ ↦ χ w * Real.exp (t * U w / 2)) =
        (fun p : ℝ × ℝ ↦ Φ ((t, 0) + p)) ∘ (ContinuousLinearMap.inr ℝ ℝ ℝ) := by
      ext w
      simp [Φ]
    have hshift : ContDiff ℝ k (fun p : ℝ × ℝ ↦ Φ ((t, 0) + p)) :=
      hΦ.comp (contDiff_const.add contDiff_id)
    have hrw1 : iteratedFDeriv ℝ i (fun w : ℝ ↦ χ w * Real.exp (t * U w / 2)) z =
        (iteratedFDeriv ℝ i (fun p : ℝ × ℝ ↦ Φ ((t, 0) + p))
          (ContinuousLinearMap.inr ℝ ℝ ℝ z)).compContinuousLinearMap
          (fun _ ↦ ContinuousLinearMap.inr ℝ ℝ ℝ) := by
      rw [hslice]
      exact (ContinuousLinearMap.inr ℝ ℝ ℝ).iteratedFDeriv_comp_right hshift z
        (by exact_mod_cast hi)
    rw [hrw1, iteratedFDeriv_comp_add_left]
    have htz : (t, (0 : ℝ)) + ContinuousLinearMap.inr ℝ ℝ ℝ z = (t, z) := by simp
    have hle1 :
        ‖(iteratedFDeriv ℝ i Φ
          ((t, 0) + ContinuousLinearMap.inr ℝ ℝ ℝ z)).compContinuousLinearMap
          (fun _ ↦ ContinuousLinearMap.inr ℝ ℝ ℝ)‖ ≤ ‖iteratedFDeriv ℝ i Φ (t, z)‖ := by
      have hb := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ i Φ ((t, 0) + ContinuousLinearMap.inr ℝ ℝ ℝ z))
        (fun _ : Fin i ↦ ContinuousLinearMap.inr ℝ ℝ ℝ)
      have hprod : (∏ _ : Fin i, ‖ContinuousLinearMap.inr ℝ ℝ ℝ‖) ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
          (fun _ _ ↦ ContinuousLinearMap.norm_inr_le_one ℝ ℝ ℝ)
      have hb' := hb.trans (mul_le_of_le_one_right (norm_nonneg _) hprod)
      simpa [htz] using hb'
    have hle2 : ‖iteratedFDeriv ℝ i Φ (t, z)‖ ≤ max 0 (C i) :=
      ((by simpa using hC i hi (t, z) ⟨ht, hz⟩ : ‖iteratedFDeriv ℝ i Φ (t, z)‖ ≤ C i)).trans
        (le_max_right 0 (C i))
    exact (hle1.trans hle2).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_left 0 (C j))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  · have hev : (fun w : ℝ ↦ χ w * Real.exp (t * U w / 2)) =ᶠ[𝓝 z] (fun _ ↦ 0) := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
      have h0 : χ w = 0 := notMem_support.mp fun hs ↦
        hw (χ.tsupport_eq ▸ subset_tsupport _ hs)
      simp [h0]
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [norm_iteratedFDeriv_zero, norm_zero]
      exact hM0
    · rw [iteratedFDeriv_const_of_ne hi0]
      simp [hM0]

private theorem exists_shrinking_annuli_mem {I : Opens ℝ} (x₀ : ↥I) {W : Set ↥I}
    (hx₀ : x₀ ∈ closure (W \ {x₀})) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ (ym : ℕ → ↥I) (dm : ℕ → ℝ) (A : ℕ → Set ℝ),
      (∀ m, ym m ∈ W) ∧ (∀ m, 0 < dm m) ∧ Pairwise (Disjoint on A) ∧
      (∀ m, closedBall (ym m : ℝ) (2 * dm m) ⊆ A m) ∧
      (∀ m, closedBall (ym m : ℝ) (2 * dm m) ⊆ closedBall (x₀ : ℝ) R₀) ∧
      (∀ m, (x₀ : ℝ) ∉ closedBall (ym m : ℝ) (2 * dm m)) ∧
      Tendsto ym atTop (𝓝 x₀) := by
  have hstep : ∀ r : ℝ, 0 < r → ∃ (y' : ↥I) (d' r' : ℝ),
      y' ∈ W ∧ 0 < d' ∧ 0 < r' ∧ r' ≤ r / 2 ∧
      closedBall (y' : ℝ) (2 * d') ⊆ ball (x₀ : ℝ) r \ closedBall (x₀ : ℝ) r' := by
    intro r hr
    obtain ⟨y', ⟨hy'W, hy'ne⟩, hy'dist⟩ :=
      Metric.mem_closure_iff.mp hx₀ (r / 2) (half_pos hr)
    rw [mem_singleton_iff] at hy'ne
    have hdist_pos : 0 < dist (y' : ℝ) (x₀ : ℝ) :=
      dist_pos.mpr (Subtype.coe_ne_coe.mpr hy'ne)
    have hdist_lt : dist (y' : ℝ) (x₀ : ℝ) < r / 2 := by
      simpa [Subtype.dist_eq, dist_comm] using hy'dist
    set ρ : ℝ := dist (y' : ℝ) (x₀ : ℝ)
    refine ⟨y', ρ / 4, ρ / 4, hy'W, by positivity, by positivity, by linarith, fun z hz ↦ ?_⟩
    have hzy : dist z (y' : ℝ) ≤ 2 * (ρ / 4) := mem_closedBall.mp hz
    refine ⟨mem_ball.mpr ?_, fun hz' ↦ ?_⟩
    · linarith [dist_triangle z (y' : ℝ) (x₀ : ℝ)]
    · have hzx : dist z (x₀ : ℝ) ≤ ρ / 4 := mem_closedBall.mp hz'
      linarith [dist_triangle (y' : ℝ) z (x₀ : ℝ), dist_comm (y' : ℝ) z]
  choose y' d' r' hy'W hd' hr' hr'le hsub_ann using fun r (hr : 0 < r) ↦ hstep r hr
  let rad : ℕ → ℝ := fun m ↦ Nat.rec R₀ (fun _ ρ ↦ if hρ : 0 < ρ then r' ρ hρ else R₀) m
  have hrad : ∀ m : ℕ, 0 < rad m ∧ rad m ≤ R₀ / 2 ^ m := by
    intro m
    induction m with
    | zero => exact ⟨hR₀, by simp [rad]⟩
    | succ m ih =>
      have hnext : rad (m + 1) = r' (rad m) ih.1 := dite_eq_left ih.1
      rw [hnext]
      refine ⟨hr' (rad m) ih.1, (hr'le (rad m) ih.1).trans ?_⟩
      rw [pow_succ, ← div_div]
      gcongr
      exact ih.2
  have hrad_pos : ∀ m, 0 < rad m := fun m ↦ (hrad m).1
  have hrad_succ : ∀ m, rad (m + 1) = r' (rad m) (hrad_pos m) := fun m ↦
    dite_eq_left (hrad_pos m)
  have hrad_le_R₀ : ∀ m, rad m ≤ R₀ := fun m ↦
    (hrad m).2.trans (div_le_self hR₀.le (one_le_pow₀ one_le_two))
  have hanti : Antitone rad := antitone_nat_of_succ_le fun m ↦ by
    rw [hrad_succ]
    linarith [hr'le (rad m) (hrad_pos m), hrad_pos m]
  let A : ℕ → Set ℝ := fun m ↦ ball (x₀ : ℝ) (rad m) \ closedBall (x₀ : ℝ) (rad (m + 1))
  have hA_disj : Pairwise (Disjoint on A) := by
    have hlt : ∀ j m, j < m → Disjoint (A j) (A m) := fun j m hjm ↦
      Set.disjoint_left.mpr fun z hzj hzm ↦ hzj.2 <|
        ball_subset_closedBall (ball_subset_ball (hanti (Nat.succ_le_of_lt hjm)) hzm.1)
    intro j m hjm
    rcases lt_or_gt_of_ne hjm with h | h
    exacts [hlt j m h, (hlt m j h).symm]
  let ym : ℕ → ↥I := fun m ↦ y' (rad m) (hrad_pos m)
  let dm : ℕ → ℝ := fun m ↦ d' (rad m) (hrad_pos m)
  have hBm_A : ∀ m, closedBall (ym m : ℝ) (2 * dm m) ⊆ A m := fun m ↦ by
    simpa [A, ym, dm, hrad_succ] using hsub_ann (rad m) (hrad_pos m)
  refine ⟨ym, dm, A, fun m ↦ hy'W _ _, fun m ↦ hd' _ _, hA_disj, hBm_A, fun m ↦
    (hBm_A m).trans (sdiff_subset.trans ((ball_subset_ball (hrad_le_R₀ m)).trans
      ball_subset_closedBall)), fun m h ↦ (hBm_A m h).2 (mem_closedBall_self (hrad_pos (m + 1)).le),
    ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun m : ℕ ↦ R₀ / 2 ^ m) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num)).const_mul R₀
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_) hlim
  have hdm : 0 < dm m := hd' _ _
  have hymA : (ym m : ℝ) ∈ A m := hBm_A m (mem_closedBall_self (by positivity))
  exact (mem_ball.mp hymA.1).le.trans (hrad m).2

private theorem contDiff_spike_series {k : ℕ} {U : ℝ → ℝ} (hU : ContDiff ℝ k U)
    {ym : ℕ → ℝ} {dm Mm : ℕ → ℝ} (hdm : ∀ m, 0 < dm m) (hMm0 : ∀ m, 0 ≤ Mm m)
    (hMm : ∀ m t, t ∈ Icc (-1 : ℝ) 1 → ∀ i ≤ k, ∀ z : ℝ,
      ‖iteratedFDeriv ℝ i (fun w : ℝ ↦
        (⟨dm m, 2 * dm m, hdm m, by linarith [hdm m]⟩ : ContDiffBump (ym m)) w *
          Real.exp (t * U w / 2)) z‖ ≤ Mm m)
    {tm : ℕ → ℝ} (htm : ∀ m, tm m ∈ Ioo (-1 : ℝ) 1) {sgn : ℝ} (hsgn : |sgn| ≤ 1) :
    ContDiff ℝ (k : ℕ∞) (fun z : ℝ ↦ ∑' m,
      (2⁻¹ ^ m / (Mm m + 1)) *
        ((⟨dm m, 2 * dm m, hdm m, by linarith [hdm m]⟩ : ContDiffBump (ym m)) z *
          Real.exp ((sgn * tm m) * U z / 2))) := by
  let χm : ∀ m : ℕ, ContDiffBump (ym m) := fun m ↦ ⟨dm m, 2 * dm m, hdm m, by linarith [hdm m]⟩
  let β : ℕ → ℝ := fun m ↦ 2⁻¹ ^ m / (Mm m + 1)
  have hβ_pos : ∀ m, 0 < β m := fun m ↦ div_pos (by positivity) (by linarith [hMm0 m])
  have hterm : ∀ m : ℕ,
      ContDiff ℝ k (fun z : ℝ ↦ β m * (χm m z * Real.exp ((sgn * tm m) * U z / 2))) ∧
      ∀ i ≤ k, ∀ z : ℝ,
        ‖iteratedFDeriv ℝ i (fun z : ℝ ↦ β m * (χm m z * Real.exp ((sgn * tm m) * U z / 2))) z‖ ≤
          2⁻¹ ^ m := by
    intro m
    have ht_icc : sgn * tm m ∈ Icc (-1 : ℝ) 1 := abs_le.mp <| by
      rw [abs_mul]
      calc |sgn| * |tm m|
          ≤ 1 * 1 := mul_le_mul hsgn (abs_lt.mpr (htm m)).le (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hbase : ContDiff ℝ k (fun z ↦ χm m z * Real.exp ((sgn * tm m) * U z / 2)) :=
      (χm m).contDiff.mul (Real.contDiff_exp.comp ((contDiff_const.mul hU).div_const 2))
    refine ⟨contDiff_const.mul hbase, fun i hi z ↦ ?_⟩
    have hsmul : (fun w ↦ β m * (χm m w * Real.exp ((sgn * tm m) * U w / 2))) =
        (β m) • (fun w ↦ χm m w * Real.exp ((sgn * tm m) * U w / 2)) := rfl
    rw [hsmul, iteratedFDeriv_const_smul_apply (hbase.contDiffAt.of_le (by exact_mod_cast hi)),
      norm_smul, Real.norm_of_nonneg (hβ_pos m).le]
    calc β m * ‖iteratedFDeriv ℝ i (fun w ↦ χm m w * Real.exp ((sgn * tm m) * U w / 2)) z‖
        ≤ β m * Mm m := mul_le_mul_of_nonneg_left (hMm m (sgn * tm m) ht_icc i hi z) (hβ_pos m).le
      _ ≤ 2⁻¹ ^ m := by
          dsimp [β]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hMm0 m])]
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) m]
  exact contDiff_tsum (v := fun _ m ↦ 2⁻¹ ^ m) (fun m ↦ (hterm m).1)
    (fun _ _ ↦ summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (fun i m z hi ↦ (hterm m).2 i (WithTop.coe_le_coe.mp hi) z)

private theorem notMem_closure_nonhomogeneous {I : Opens ℝ} {k : ℕ}
    {T : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ → C(↥I, ℝ)}
    (hT : PaperLib.Algebra.IsLeibnizMap T)
    (u : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : ↥I) :
    x₀ ∉ closure
      ({x : ↥I | ∃ t : ℝ, expConjugate hT (t • u) x ≠ t * expConjugate hT u x} \ {x₀}) := by
  set S := expConjugate hT
  set W : Set ↥I := {x : ↥I | ∃ t : ℝ, S (t • u) x ≠ t * S u x}
  intro hx₀
  obtain ⟨R₁, hR₁, hR₁I⟩ := Metric.isOpen_iff.mp I.isOpen (x₀ : ℝ) x₀.2
  set R₀ : ℝ := R₁ / 4
  have hR₀ : 0 < R₀ := by positivity
  have h3R₀I : ball (x₀ : ℝ) (3 * R₀) ⊆ (I : Set ℝ) :=
    (ball_subset_ball (by dsimp [R₀]; linarith)).trans hR₁I
  obtain ⟨U, hU, hUeq⟩ := exists_contDiff_eq_on_closedBall u (x₀ : ℝ) hR₀ h3R₀I
  obtain ⟨ym, dm, A, hymW, hdm, hA_disj, hBm_A, hBm_R₀, hx₀_not_B, hym_conv⟩ :=
    exists_shrinking_annuli_mem x₀ hx₀ hR₀
  let χm : ∀ m : ℕ, ContDiffBump (ym m : ℝ) := fun m ↦ ⟨dm m, 2 * dm m, hdm m, by linarith [hdm m]⟩
  choose Mm hMm0 hMm using fun m : ℕ ↦ exists_bound_iteratedFDeriv_spike hU (ym m : ℝ) (hdm m)
  let β : ℕ → ℝ := fun m ↦ 2⁻¹ ^ m / (Mm m + 1)
  have hβ_pos : ∀ m, 0 < β m := fun m ↦ div_pos (by positivity) (by linarith [hMm0 m])
  have htm_ex : ∀ m : ℕ, ∃ t ∈ Ioo (-1 : ℝ) 1, (β m)⁻¹ ^ 2 * 2 ^ m < |S (t • u) (ym m)| := by
    intro m
    let αm : ℝ →+ ℝ :=
      { toFun := fun t ↦ S (t • u) (ym m)
        map_zero' := by simp [S]
        map_add' := fun a b ↦ by simp [add_smul, map_add] }
    obtain ⟨t, ht⟩ := hymW m
    exact PaperLib.AddMonoidHom.exists_mem_Ioo_lt_abs_of_ne_mul αm
      ⟨t, by simpa [αm] using ht⟩ one_pos ((β m)⁻¹ ^ 2 * 2 ^ m)
  choose tm htm_mem htm_gt using htm_ex
  let ψ : ℝ → ℕ → ℝ → ℝ := fun sgn m z ↦ β m * (χm m z * Real.exp ((sgn * tm m) * U z / 2))
  have hPos_smooth : ContDiff ℝ (k : ℕ∞) (fun z ↦ ∑' m, ψ 1 m z) :=
    contDiff_spike_series hU hdm hMm0 hMm htm_mem (by norm_num : |(1 : ℝ)| ≤ 1)
  have hNeg_smooth : ContDiff ℝ (k : ℕ∞) (fun z ↦ ∑' m, ψ (-1) m z) :=
    contDiff_spike_series hU hdm hMm0 hMm htm_mem (by norm_num : |(-1 : ℝ)| ≤ 1)
  let HPos : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ := restrictOfContDiff I _ hPos_smooth
  let HNeg : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ := restrictOfContDiff I _ hNeg_smooth
  have hH_x₀ : ∀ sgn : ℝ, (∑' m, ψ sgn m (x₀ : ℝ)) = 0 := fun sgn ↦ by
    have heach : ∀ m, ψ sgn m (x₀ : ℝ) = 0 := fun m ↦ by
      have h0 : χm m (x₀ : ℝ) = 0 := notMem_support.mp fun hs ↦
        hx₀_not_B m ((χm m).tsupport_eq ▸ subset_tsupport _ hs)
      simp [ψ, h0]
    simp_rw [heach, tsum_zero]
  have hTHPos_x₀ : T (HPos ^ 2) x₀ = 0 := by
    rw [hT.map_sq, two_nsmul, ContinuousMap.add_apply, smul_continuousMap_def,
      ContinuousMap.mul_apply, ContinuousMap.coe_ofClass]
    have h0 : HPos x₀ = 0 := hH_x₀ 1
    rw [h0, zero_mul, add_zero]
  have hTHNeg_x₀ : T (HNeg ^ 2) x₀ = 0 := by
    rw [hT.map_sq, two_nsmul, ContinuousMap.add_apply, smul_continuousMap_def,
      ContinuousMap.mul_apply, ContinuousMap.coe_ofClass]
    have h0 : HNeg x₀ = 0 := hH_x₀ (-1)
    rw [h0, zero_mul, add_zero]
  have hpair_loc : ∀ (sgn : ℝ) (H : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯),
      (∀ z, H z = ∑' m, ψ sgn m (z : ℝ)) → ∀ m : ℕ,
      ((H ^ 2 : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) : ↥I → ℝ) =ᶠ[𝓝 (ym m)]
        ((_root_.ContMDiffMap.const ((β m) ^ 2) * expContMDiff ((sgn * tm m) • u) :
          C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) : ↥I → ℝ) := by
    intro sgn H hH m
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (ball_mem_nhds (ym m : ℝ) (hdm m))] with y hy
    have hyB : (y : ℝ) ∈ closedBall (ym m : ℝ) (dm m) := ball_subset_closedBall hy
    have hyA : (y : ℝ) ∈ A m :=
      hBm_A m (closedBall_subset_closedBall (by linarith [hdm m]) hyB)
    have htsum : (∑' j, ψ sgn j (y : ℝ)) = ψ sgn m (y : ℝ) := by
      refine tsum_eq_single m fun j hj ↦ ?_
      have hnotB : (y : ℝ) ∉ closedBall (ym j : ℝ) (2 * dm j) := fun hyBj ↦
        Set.disjoint_left.mp (hA_disj hj) (hBm_A j hyBj) hyA
      have h0 : χm j (y : ℝ) = 0 := notMem_support.mp fun hs ↦
        hnotB ((χm j).tsupport_eq ▸ subset_tsupport _ hs)
      simp [ψ, h0]
    have hχ1 : χm m (y : ℝ) = 1 := (χm m).one_of_mem_closedBall hyB
    have hUy : U (y : ℝ) = u y :=
      hUeq (y : ℝ) (hBm_R₀ m (closedBall_subset_closedBall (by linarith [hdm m]) hyB)) y.2
    rw [coe_pow, Pi.pow_apply, hH y, htsum]
    dsimp only [ψ]
    rw [hχ1, one_mul, hUy, coe_mul, Pi.mul_apply, expContMDiff_apply, coe_smul, Pi.smul_apply,
      smul_eq_mul, mul_pow, ← Real.exp_nat_mul]
    have hCval : (_root_.ContMDiffMap.const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (M := ↥I)
        (n := (k : ℕ∞ω)) ((β m) ^ 2) : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) y =
        (β m) ^ 2 := rfl
    rw [hCval]
    congr 2
    ring
  have hpair : ∀ m : ℕ,
      Real.exp (-tm m * u (ym m)) * T (HPos ^ 2) (ym m) -
        Real.exp (tm m * u (ym m)) * T (HNeg ^ 2) (ym m) =
        2 * (β m) ^ 2 * S (tm m • u) (ym m) := by
    intro m
    let Cm : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ := _root_.ContMDiffMap.const ((β m) ^ 2)
    have hPos_loc : ((HPos ^ 2 : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) : ↥I → ℝ) =ᶠ[𝓝 (ym m)]
        ((Cm * expContMDiff (tm m • u) : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) : ↥I → ℝ) := by
      simpa only [one_mul] using hpair_loc 1 HPos (fun _ ↦ rfl) m
    have hNeg_loc : ((HNeg ^ 2 : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) : ↥I → ℝ) =ᶠ[𝓝 (ym m)]
        ((Cm * expContMDiff ((-tm m) • u) : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) : ↥I → ℝ) := by
      simpa only [neg_one_mul] using hpair_loc (-1) HNeg (fun _ ↦ rfl) m
    rw [isLeibniz_eq_of_eventuallyEq hT hPos_loc, isLeibniz_eq_of_eventuallyEq hT hNeg_loc,
      hT.map_mul Cm _, hT.map_mul Cm _]
    simp only [ContinuousMap.add_apply, smul_continuousMap_def, ContinuousMap.mul_apply,
      ContinuousMap.coe_ofClass, expContMDiff_apply, coe_smul, Pi.smul_apply, smul_eq_mul]
    have hCm_val : Cm (ym m) = (β m) ^ 2 := rfl
    rw [hCm_val]
    have hSpos : Real.exp (-tm m * u (ym m)) * T (expContMDiff (tm m • u)) (ym m) =
        S (tm m • u) (ym m) := by
      simp [S, neg_mul]
    have hSneg : Real.exp (tm m * u (ym m)) * T (expContMDiff ((-tm m) • u)) (ym m) =
        -S (tm m • u) (ym m) := by
      have h1 : (-tm m) • u = -(tm m • u) := neg_smul (tm m) u
      have h2 : S ((-tm m) • u) (ym m) = -S (tm m • u) (ym m) := by
        rw [h1, map_neg, ContinuousMap.neg_apply]
      have h3 : Real.exp (tm m * u (ym m)) * T (expContMDiff ((-tm m) • u)) (ym m) =
          S ((-tm m) • u) (ym m) := by
        rw [expConjugate_apply]
        simp
      exact h3.trans h2
    calc Real.exp (-tm m * u (ym m)) *
            ((β m) ^ 2 * T (expContMDiff (tm m • u)) (ym m) +
              Real.exp (tm m * u (ym m)) * T Cm (ym m)) -
          Real.exp (tm m * u (ym m)) *
            ((β m) ^ 2 * T (expContMDiff ((-tm m) • u)) (ym m) +
              Real.exp (-tm m * u (ym m)) * T Cm (ym m))
        = (β m) ^ 2 * (Real.exp (-tm m * u (ym m)) * T (expContMDiff (tm m • u)) (ym m)) -
            (β m) ^ 2 * (Real.exp (tm m * u (ym m)) * T (expContMDiff ((-tm m) • u)) (ym m)) +
            (Real.exp (-tm m * u (ym m)) * Real.exp (tm m * u (ym m)) -
              Real.exp (tm m * u (ym m)) * Real.exp (-tm m * u (ym m))) * T Cm (ym m) := by
          ring
      _ = 2 * (β m) ^ 2 * S (tm m • u) (ym m) := by
          rw [hSpos, hSneg, mul_comm (Real.exp (tm m * u (ym m))) (Real.exp (-tm m * u (ym m))),
            sub_self, zero_mul, add_zero]
          ring
  have hu_conv : Tendsto (fun m ↦ |u (ym m)|) atTop (𝓝 |u x₀|) :=
    ((map_continuous u).continuousAt.tendsto.comp hym_conv).abs
  have hTPos_conv : Tendsto (fun m ↦ |T (HPos ^ 2) (ym m)|) atTop (𝓝 0) := by
    have ht := ((T (HPos ^ 2)).continuous.continuousAt.tendsto.comp hym_conv).abs
    rwa [hTHPos_x₀, abs_zero] at ht
  have hTNeg_conv : Tendsto (fun m ↦ |T (HNeg ^ 2) (ym m)|) atTop (𝓝 0) := by
    have ht := ((T (HNeg ^ 2)).continuous.continuousAt.tendsto.comp hym_conv).abs
    rwa [hTHNeg_x₀, abs_zero] at ht
  let K : ℝ := Real.exp (|u x₀| + 1)
  have hev1 : ∀ᶠ m in atTop, |u (ym m)| < |u x₀| + 1 :=
    hu_conv.eventually (gt_mem_nhds (lt_add_one |u x₀|))
  have hev2 : ∀ᶠ m in atTop, |T (HPos ^ 2) (ym m)| < 1 / (2 * K) :=
    hTPos_conv.eventually (gt_mem_nhds (by positivity))
  have hev3 : ∀ᶠ m in atTop, |T (HNeg ^ 2) (ym m)| < 1 / (2 * K) :=
    hTNeg_conv.eventually (gt_mem_nhds (by positivity))
  obtain ⟨m, ⟨⟨hm1, hm2⟩, hm3⟩⟩ := (hev1.and hev2 |>.and hev3).exists
  have htm_le : |tm m| ≤ 1 := (abs_lt.mpr (htm_mem m)).le
  have hexp_pos_le : Real.exp (-tm m * u (ym m)) ≤ K := by
    refine Real.exp_le_exp.mpr ?_
    calc -tm m * u (ym m) ≤ |-tm m * u (ym m)| := le_abs_self _
      _ = |tm m| * |u (ym m)| := by rw [abs_mul, abs_neg]
      _ ≤ 1 * (|u x₀| + 1) := mul_le_mul htm_le hm1.le (abs_nonneg _) (by positivity)
      _ = |u x₀| + 1 := one_mul _
  have hexp_neg_le : Real.exp (tm m * u (ym m)) ≤ K := by
    refine Real.exp_le_exp.mpr ?_
    calc tm m * u (ym m) ≤ |tm m * u (ym m)| := le_abs_self _
      _ = |tm m| * |u (ym m)| := abs_mul _ _
      _ ≤ 1 * (|u x₀| + 1) := mul_le_mul htm_le hm1.le (abs_nonneg _) (by positivity)
      _ = |u x₀| + 1 := one_mul _
  have hlhs_lt : |Real.exp (-tm m * u (ym m)) * T (HPos ^ 2) (ym m) -
      Real.exp (tm m * u (ym m)) * T (HNeg ^ 2) (ym m)| < 1 := by
    calc |Real.exp (-tm m * u (ym m)) * T (HPos ^ 2) (ym m) -
            Real.exp (tm m * u (ym m)) * T (HNeg ^ 2) (ym m)|
        ≤ |Real.exp (-tm m * u (ym m)) * T (HPos ^ 2) (ym m)| +
            |Real.exp (tm m * u (ym m)) * T (HNeg ^ 2) (ym m)| := abs_sub _ _
      _ = Real.exp (-tm m * u (ym m)) * |T (HPos ^ 2) (ym m)| +
            Real.exp (tm m * u (ym m)) * |T (HNeg ^ 2) (ym m)| := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      _ < K * (1 / (2 * K)) + K * (1 / (2 * K)) := by
          refine add_lt_add ?_ ?_
          · exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hexp_pos_le hm2
              (abs_nonneg _) (by positivity)
          · exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hexp_neg_le hm3
              (abs_nonneg _) (by positivity)
      _ = 1 := by
          have hK0 : K ≠ 0 := (Real.exp_pos _).ne'
          field_simp
          ring
  have hβ2_pos : 0 < 2 * (β m) ^ 2 := mul_pos two_pos (sq_pos_of_pos (hβ_pos m))
  have hrhs_gt : (2 : ℝ) < |2 * (β m) ^ 2 * S (tm m • u) (ym m)| := by
    rw [abs_mul, abs_of_pos hβ2_pos]
    have hgt := mul_lt_mul_of_pos_left (htm_gt m) hβ2_pos
    have hcancel : 2 * (β m) ^ 2 * ((β m)⁻¹ ^ 2 * 2 ^ m) = 2 * 2 ^ m := by
      have hβ0 : β m ≠ 0 := (hβ_pos m).ne'
      field_simp
    rw [hcancel] at hgt
    have hpow1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
    linarith
  rw [hpair m] at hlhs_lt
  linarith

/-- Exponential conjugation `S u := e^{-u} T(e^u)` promoted to an `ℝ`-linear map
`C^k(I, ℝ) →ₗ[ℝ] C(I, ℝ)`. -/
noncomputable def expConjugateLinearMap {I : Opens ℝ} {k : ℕ}
    {T : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ → C(↥I, ℝ)}
    (hT : PaperLib.Algebra.IsLeibnizMap T) :
    C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ →ₗ[ℝ] C(↥I, ℝ) where
  toFun := expConjugate hT
  map_add' := (expConjugate hT).map_add'
  map_smul' t u := by
    ext x₀
    simp only [RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul]
    by_contra hne
    set W : Set ↥I := {x : ↥I | ∃ s : ℝ, expConjugate hT (s • u) x ≠ s * expConjugate hT u x}
    have hx₀_not : x₀ ∉ closure (W \ {x₀}) := notMem_closure_nonhomogeneous hT u x₀
    obtain ⟨r, hr, hrI⟩ := Metric.isOpen_iff.mp I.isOpen (x₀ : ℝ) x₀.2
    obtain ⟨δ, hδ, hδW⟩ :=
      Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hx₀_not)
    set ε : ℝ := min r δ / 2
    let z : ℕ → ↥I := fun n ↦ ⟨(x₀ : ℝ) + ε / (n + 1 : ℝ), hrI (mem_ball.mpr (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      calc ε / (n + 1 : ℝ) ≤ ε / 1 := by gcongr; linarith
        _ = min r δ / 2 := by ring
        _ < r := by linarith [min_le_left r δ]))⟩
    have hz_conv : Tendsto z atTop (𝓝 x₀) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hlim : Tendsto (fun n : ℕ ↦ ε / (n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hlim
      simp only [z, Subtype.dist_eq, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos (show 0 < ε / (n + 1 : ℝ) by positivity), le_refl]
    have hz_notW : ∀ n : ℕ, z n ∉ W := by
      intro n hzW
      have hz_ne : z n ≠ x₀ := by
        intro heq
        have hval := congrArg Subtype.val heq
        dsimp [z] at hval
        have : 0 < ε / (n + 1 : ℝ) := by positivity
        linarith
      have hdist : dist (z n) x₀ < δ := by
        simp only [z, Subtype.dist_eq, Real.dist_eq, add_sub_cancel_left,
          abs_of_pos (show 0 < ε / (n + 1 : ℝ) by positivity)]
        calc ε / (n + 1 : ℝ) ≤ ε / 1 := by gcongr; linarith
          _ = min r δ / 2 := by ring
          _ < δ := by linarith [min_le_right r δ]
      exact hδW (mem_ball.mpr hdist) (subset_closure ⟨hzW, hz_ne⟩)
    have hz_eq : ∀ n : ℕ, expConjugate hT (t • u) (z n) = t * expConjugate hT u (z n) := fun n ↦ by
      by_contra h
      exact hz_notW n ⟨t, h⟩
    have hlim1 : Tendsto (fun n ↦ expConjugate hT (t • u) (z n)) atTop
        (𝓝 (expConjugate hT (t • u) x₀)) :=
      (expConjugate hT (t • u)).continuous.continuousAt.tendsto.comp hz_conv
    have hlim2 : Tendsto (fun n ↦ t * expConjugate hT u (z n)) atTop
        (𝓝 (t * expConjugate hT u x₀)) :=
      tendsto_const_nhds.mul ((expConjugate hT u).continuous.continuousAt.tendsto.comp hz_conv)
    simp_rw [hz_eq] at hlim1
    exact hne (tendsto_nhds_unique hlim1 hlim2)

@[simp]
theorem expConjugateLinearMap_apply {I : Opens ℝ} {k : ℕ}
    {T : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ → C(↥I, ℝ)}
    (hT : PaperLib.Algebra.IsLeibnizMap T)
    (u : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) :
    expConjugateLinearMap hT u = expConjugate hT u :=
  (rfl)

/-! ### 4. Fixed-order `C^k` Peetre `k`-jet vanishing for `expConjugateLinearMap` -/

private noncomputable def unitBumpReal : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private theorem exists_cutoff_iteratedFDeriv_small {k : ℕ} {u : ℝ → ℝ} (hu : ContDiff ℝ k u)
    {y : ℝ} (hflat : ∀ i ≤ k, iteratedFDeriv ℝ i u y = 0) {μ : ℝ} (hμ : 0 < μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ ε ∈ Ioc 0 δ₀, ∀ i ≤ k, ∀ z : ℝ,
      ‖iteratedFDeriv ℝ i (fun w : ℝ ↦ unitBumpReal (ε⁻¹ • (w - y)) • u w) z‖ ≤ μ := by
  have hχ : ContDiff ℝ k unitBumpReal := unitBumpReal.contDiff
  have hχs : tsupport (unitBumpReal : ℝ → ℝ) ⊆ closedBall (0 : ℝ) 1 :=
    unitBumpReal.tsupport_eq.subset
  have hχc : HasCompactSupport (unitBumpReal : ℝ → ℝ) :=
    (isCompact_closedBall (0 : ℝ) 1).of_isClosed_subset (isClosed_tsupport _) hχs
  choose! c hc using fun l (hl : l ≤ k) ↦
    (hχ.continuous_iteratedFDeriv (by exact_mod_cast hl)).bounded_above_of_compact_support
      (hχc.iteratedFDeriv l)
  let c' : ℝ := ∑ l ∈ Finset.range (k + 1), max 0 (c l)
  have hc'0 : 0 ≤ c' := Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
  have hc' : ∀ l ≤ k, ∀ w : ℝ, ‖iteratedFDeriv ℝ l (unitBumpReal : ℝ → ℝ) w‖ ≤ c' := fun l hl w ↦
    ((hc l hl w).trans (le_max_right 0 (c l))).trans
      (Finset.single_le_sum (fun _ _ ↦ le_max_left 0 _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)))
  set η : ℝ := μ / (2 ^ k * (c' + 1))
  have hη : 0 < η := by positivity
  have hcont_k : ContinuousAt (fun w ↦ ‖iteratedFDeriv ℝ k u w‖) y :=
    ((hu.continuous_iteratedFDeriv le_rfl).norm).continuousAt
  obtain ⟨δ₁, hδ₁, hδ₁_eta⟩ := Metric.continuousAt_iff.mp hcont_k η hη
  refine ⟨min 1 (δ₁ / 2), by positivity, min_le_left _ _, fun ε ⟨hε, hεle⟩ i hi z ↦ ?_⟩
  have hε1 : ε ≤ 1 := hεle.trans (min_le_left _ _)
  have hεδ₁ : ε < δ₁ := by linarith [min_le_right 1 (δ₁ / 2)]
  by_cases hz : z ∈ closedBall y ε
  swap
  · have hsupp : z ∉ tsupport (fun w : ℝ ↦ unitBumpReal (ε⁻¹ • (w - y)) • u w) := fun hz' ↦
      hz (TauCeti.tsupport_comp_inv_smul_sub_subset_closedBall hχs hε y
        (tsupport_smul_subset_left _ u hz'))
    rw [notMem_support.mp fun h ↦ hsupp (support_iteratedFDeriv_subset i h), norm_zero]
    exact hμ.le
  have hη_ball : ∀ w ∈ closedBall y ε, ‖iteratedFDeriv ℝ k u w‖ ≤ η := fun w hw ↦ by
    have hlt := hδ₁_eta ((mem_closedBall.mp hw).trans_lt hεδ₁)
    rw [hflat k le_rfl, norm_zero, Real.dist_eq, sub_zero, abs_norm] at hlt
    exact hlt.le
  have htaylor : ∀ q ≤ k, ∀ w ∈ closedBall y ε,
      ‖iteratedFDeriv ℝ q u w‖ ≤ η * ε ^ (k - q) := by
    intro q hqk w hw
    have hwy : ‖w - y‖ ≤ ε := by simpa [dist_eq_norm] using mem_closedBall.mp hw
    rcases eq_or_lt_of_le hqk with rfl | hqlt
    · simpa using hη_ball w hw
    · rcases k with _ | m
      · omega
      · have hqm : q ≤ m := Nat.lt_succ_iff.mp hqlt
        have hm := TauCeti.norm_iteratedFDeriv_sub_le_of_iteratedFDeriv_eq_zero (k := m)
          (s := closedBall y ε) (fun p _ ↦ hu.contDiffAt) (convex_closedBall y ε)
          (mem_closedBall_self hε.le) hη_ball (fun j _ hj ↦ hflat j (Nat.le_succ_of_le hj))
          (m - q) (Nat.sub_le m q) w hw
        rw [Nat.sub_sub_self hqm, hflat q hqk, sub_zero, show m - q + 1 = m + 1 - q by omega] at hm
        exact hm.trans (by gcongr)
  have hχε : ContDiff ℝ k (fun w : ℝ ↦ unitBumpReal (ε⁻¹ • (w - y))) := hχ.comp (by fun_prop)
  refine (norm_iteratedFDeriv_smul_le hχε hu z (by exact_mod_cast hi)).trans ?_
  have hterm : ∀ l ∈ Finset.range (i + 1),
      (i.choose l : ℝ) * ‖iteratedFDeriv ℝ l (fun w : ℝ ↦ unitBumpReal (ε⁻¹ • (w - y))) z‖ *
        ‖iteratedFDeriv ℝ (i - l) u z‖ ≤ (i.choose l : ℝ) * (c' * η) := by
    intro l hl
    have hli : l ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [iteratedFDeriv_comp_sub (f := fun w : ℝ ↦ unitBumpReal (ε⁻¹ • w)) l y z,
      iteratedFDeriv_comp_const_smul ε⁻¹ (hχ.of_le (by exact_mod_cast hli.trans hi)), norm_smul,
      norm_pow, norm_inv, Real.norm_of_nonneg hε.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc (ε⁻¹ ^ l * ‖iteratedFDeriv ℝ l (unitBumpReal : ℝ → ℝ) (ε⁻¹ • (z - y))‖) *
            ‖iteratedFDeriv ℝ (i - l) u z‖
        ≤ (ε⁻¹ ^ l * c') * (η * ε ^ (k - (i - l))) := by
          gcongr
          · exact hc' l (hli.trans hi) _
          · exact htaylor (i - l) ((Nat.sub_le i l).trans hi) z hz
      _ = c' * η * ε ^ (k - i) := by
          rw [show k - (i - l) = (k - i) + l by omega, pow_add, inv_pow]
          have hε0 : ε ^ l ≠ 0 := pow_ne_zero l hε.ne'
          field_simp
      _ ≤ c' * η := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hε.le hε1)
  calc ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) *
        ‖iteratedFDeriv ℝ l (fun w : ℝ ↦ unitBumpReal (ε⁻¹ • (w - y))) z‖ *
          ‖iteratedFDeriv ℝ (i - l) u z‖
      ≤ ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * (c' * η) := Finset.sum_le_sum hterm
    _ = 2 ^ i * (c' * η) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 2 ^ k * ((c' + 1) * η) := by
        have hpow : (2 : ℝ) ^ i ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hi
        have hc1 : c' * η ≤ (c' + 1) * η :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le
        exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans
          (mul_le_mul_of_nonneg_left hc1 (by positivity))
    _ = μ := by
        dsimp [η]
        field_simp

private theorem exists_puncturedBall_bound_ck {I : Opens ℝ} {k : ℕ}
    (P : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ →ₗ[ℝ] C(↥I, ℝ))
    (hloc : ∀ φ : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯, ∀ x : ↥I,
      (φ : ℝ → ℝ) =ᶠ[𝓝 (x : ℝ)] 0 → P φ x = 0)
    (x₀ : ↥I) :
    ∃ ρ > 0, ball (x₀ : ℝ) ρ ⊆ (I : Set ℝ) ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ φ : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯,
        tsupport (φ : ℝ → ℝ) ⊆ ball (x₀ : ℝ) ρ \ {(x₀ : ℝ)} → ∀ M : ℝ,
          (∀ i ≤ k, ∀ z : ℝ, ‖iteratedFDeriv ℝ i φ z‖ ≤ M) → ∀ y : ↥I, ‖P φ y‖ ≤ C * M := by
  obtain ⟨ρ₀, hρ₀, hρ₀I⟩ := Metric.isOpen_iff.mp I.isOpen (x₀ : ℝ) x₀.2
  by_contra! H
  have hann : ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∀ m : ℕ,
      ∃ ψ : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯, ∃ ρ' : ℝ,
        0 < ρ' ∧ ρ' ≤ ρ / 2 ∧
        tsupport (ψ : ℝ → ℝ) ⊆ ball (x₀ : ℝ) ρ \ closedBall (x₀ : ℝ) ρ' ∧
        (∀ i ≤ k, ∀ z : ℝ, ‖iteratedFDeriv ℝ i ψ z‖ ≤ 2⁻¹ ^ m) ∧
        ∃ y : ↥I, (y : ℝ) ∈ ball (x₀ : ℝ) ρ \ closedBall (x₀ : ℝ) ρ' ∧ 2 ^ m < ‖P ψ y‖ := by
    intro ρ hρ hρle m
    obtain ⟨φ, hφs, M, hM, y, hy⟩ :=
      H ρ hρ ((ball_subset_ball hρle).trans hρ₀I) (4 ^ m) (by positivity)
    have hM0 : 0 < M := by
      have hle : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le k) 0)
      refine hle.lt_of_ne fun h0 ↦ ?_
      have hφ0 : φ = 0 := _root_.ContMDiffMap.ext fun z ↦ by
        simpa [← h0] using hM 0 (Nat.zero_le k) z
      simp [hφ0, ← h0] at hy
    set c : ℝ := (2 ^ m * M)⁻¹
    have hc0 : 0 < c := by positivity
    let ψ : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ := c • φ
    have hψs : tsupport (ψ : ℝ → ℝ) ⊆ tsupport (φ : ℝ → ℝ) := by
      rw [_root_.ContMDiffMap.coe_smul]
      exact tsupport_smul_subset_right (fun _ ↦ c) φ
    have hx₀ψ : (x₀ : ℝ) ∉ tsupport (ψ : ℝ → ℝ) := fun h ↦ (hφs (hψs h)).2 rfl
    obtain ⟨ε, hε, hεψ⟩ :=
      Metric.mem_nhds_iff.mp ((isClosed_tsupport _).isOpen_compl.mem_nhds hx₀ψ)
    set ρ' : ℝ := min (ρ / 2) (ε / 2)
    have hsub : tsupport (ψ : ℝ → ℝ) ⊆ ball (x₀ : ℝ) ρ \ closedBall (x₀ : ℝ) ρ' := by
      intro z hz
      refine ⟨(hφs (hψs hz)).1, fun hz' ↦ hεψ ?_ hz⟩
      exact closedBall_subset_ball (by dsimp [ρ']; linarith [min_le_right (ρ / 2) (ε / 2)]) hz'
    have hyψ : (2 : ℝ) ^ m < ‖P ψ y‖ := by
      rw [map_smul, ContinuousMap.smul_apply, norm_smul, Real.norm_of_nonneg hc0.le]
      have hcM : c * (2 ^ m * M) = 1 := inv_mul_cancel₀ (by positivity)
      calc (2 : ℝ) ^ m = c * (2 ^ m * M) * 2 ^ m := by rw [hcM, one_mul]
        _ = c * (4 ^ m * M) := by
            rw [show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]
            ring
        _ < c * ‖P φ y‖ := by gcongr
    refine ⟨ψ, ρ', by positivity, min_le_left _ _, hsub, fun i hi z ↦ ?_, y, hsub ?_, hyψ⟩
    · rw [_root_.ContMDiffMap.coe_smul, iteratedFDeriv_const_smul_apply
        (φ.contMDiff.contDiff.contDiffAt.of_le (by exact_mod_cast hi)),
        norm_smul, Real.norm_of_nonneg hc0.le]
      calc c * ‖iteratedFDeriv ℝ i φ z‖ ≤ c * M := by gcongr; exact hM i hi z
        _ = 2⁻¹ ^ m := by
            rw [show c = (2 ^ m)⁻¹ * M⁻¹ from mul_inv _ _, mul_assoc, inv_mul_cancel₀ hM0.ne',
              mul_one, inv_pow]
    · by_contra hyn
      rw [hloc ψ y (notMem_tsupport_iff_eventuallyEq.mp hyn), norm_zero] at hyψ
      exact (pow_pos two_pos m).not_gt hyψ
  choose! ψ ρ' hρ'0 hρ'le hψs hψb y hyA hyP using hann
  let s : ℕ → ℝ := fun m ↦ Nat.rec ρ₀ (fun m ρ ↦ ρ' ρ m) m
  have hs_succ : ∀ m, s (m + 1) = ρ' (s m) m := fun _ ↦ rfl
  have hs : ∀ m, 0 < s m ∧ s m ≤ ρ₀ / 2 ^ m := by
    intro m
    induction m with
    | zero => exact ⟨hρ₀, by simp [s]⟩
    | succ m ih =>
      have hle : s m ≤ ρ₀ := ih.2.trans (div_le_self hρ₀.le (one_le_pow₀ one_le_two))
      rw [hs_succ]
      refine ⟨hρ'0 _ ih.1 hle m, (hρ'le _ ih.1 hle m).trans ?_⟩
      rw [pow_succ, ← div_div]
      gcongr
      exact ih.2
  have hs0 : ∀ m, 0 < s m := fun m ↦ (hs m).1
  have hsρ₀ : ∀ m, s m ≤ ρ₀ := fun m ↦
    (hs m).2.trans (div_le_self hρ₀.le (one_le_pow₀ one_le_two))
  have hanti : Antitone s := antitone_nat_of_succ_le fun m ↦ by
    rw [hs_succ]
    linarith [hρ'le _ (hs0 m) (hsρ₀ m) m, hs0 m]
  let A : ℕ → Set ℝ := fun m ↦ ball (x₀ : ℝ) (s m) \ closedBall (x₀ : ℝ) (s (m + 1))
  have hdisj : Pairwise (Disjoint on A) := by
    have hlt : ∀ j m, j < m → Disjoint (A j) (A m) := fun j m hjm ↦
      Set.disjoint_left.mpr fun z hzj hzm ↦ hzj.2 <|
        ball_subset_closedBall (ball_subset_ball (hanti (Nat.succ_le_of_lt hjm)) hzm.1)
    intro j m hjm
    rcases lt_or_gt_of_ne hjm with h | h
    exacts [hlt j m h, (hlt m j h).symm]
  let Ψ : ℕ → C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ := fun m ↦ ψ (s m) m
  let Y : ℕ → ↥I := fun m ↦ y (s m) (hs0 m) (hsρ₀ m) m
  have hsmooth : ContDiff ℝ (k : ℕ∞) (fun z : ℝ ↦ ∑' m, Ψ m z) := by
    refine contDiff_tsum (v := fun _ m ↦ 2⁻¹ ^ m)
      (fun m ↦ (Ψ m).contMDiff.contDiff)
      (fun _ _ ↦ summable_geometric_of_lt_one (by norm_num) (by norm_num))
      (fun i m z hi ↦ hψb (s m) (hs0 m) (hsρ₀ m) m i (WithTop.coe_le_coe.mp hi) z)
  let Ψs : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun z ↦ ∑' m, Ψ m z, hsmooth.contMDiff⟩
  have hPY' : ∀ m, (2 : ℝ) ^ m < ‖P Ψs (Y m)‖ := fun m ↦ by
    have heq : P Ψs (Y m) = P (Ψ m) (Y m) := by
      have h0 : P (Ψs - Ψ m) (Y m) = 0 := by
        refine hloc (Ψs - Ψ m) (Y m) ?_
        have hopen : IsOpen (A m) := isOpen_ball.sdiff isClosed_closedBall
        filter_upwards [hopen.mem_nhds (hyA (s m) (hs0 m) (hsρ₀ m) m)] with z hz
        rw [_root_.ContMDiffMap.coe_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
        exact tsum_eq_single m fun j hj ↦ image_eq_zero_of_notMem_tsupport fun hz' ↦
          Set.disjoint_left.mp (hdisj hj) (hψs (s j) (hs0 j) (hsρ₀ j) j hz') hz
      rwa [map_sub, ContinuousMap.sub_apply, sub_eq_zero] at h0
    rw [heq]
    exact hyP (s m) (hs0 m) (hsρ₀ m) m
  have hY : Tendsto Y atTop (𝓝 x₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun m : ℕ ↦ ρ₀ / 2 ^ m) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, inv_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          (by norm_num)).const_mul ρ₀
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_) hlim
    exact (mem_ball.mp (hyA (s m) (hs0 m) (hsρ₀ m) m).1).le.trans (hs m).2
  have hcontx : Tendsto (fun m ↦ ‖P Ψs (Y m)‖) atTop (𝓝 ‖P Ψs x₀‖) :=
    ((P Ψs).continuous.continuousAt.tendsto.comp hY).norm
  obtain ⟨m, hm1, hm2⟩ :=
    ((hcontx.eventually (gt_mem_nhds (lt_add_one ‖P Ψs x₀‖))).and
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop
        (‖P Ψs x₀‖ + 1))).exists
  linarith [hPY' m]

private theorem localLinear_eq_zero_of_iteratedFDeriv_eq_zero {I : Opens ℝ} {k : ℕ}
    (P : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ →ₗ[ℝ] C(↥I, ℝ))
    (hloc : ∀ φ : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯, ∀ x : ↥I,
      (φ : ℝ → ℝ) =ᶠ[𝓝 (x : ℝ)] 0 → P φ x = 0)
    (u : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : ↥I)
    (hflat : ∀ i ≤ k, iteratedFDeriv ℝ i u (x₀ : ℝ) = 0) :
    P u x₀ = 0 := by
  obtain ⟨ρ, hρ, hρI, C, _, hC⟩ := exists_puncturedBall_bound_ck P hloc x₀
  let cut : ℝ → ℝ → C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ → C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ :=
    fun y ε v ↦ ⟨fun z ↦ unitBumpReal (ε⁻¹ • (z - y)) • v z,
      ((unitBumpReal.contDiff.comp (by fun_prop)).smul v.contMDiff.contDiff).contMDiff⟩
  have hcut_ev : ∀ (y : ℝ) {ε : ℝ}, 0 < ε → ∀ v : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯,
      (cut y ε v : ℝ → ℝ) =ᶠ[𝓝 y] v := by
    intro y ε hε v
    filter_upwards [ball_mem_nhds y (half_pos hε)] with z hz
    change unitBumpReal (ε⁻¹ • (z - y)) • v z = v z
    rw [unitBumpReal.one_of_mem_closedBall, one_smul]
    have hrIn : unitBumpReal.rIn = 1 / 2 := rfl
    rw [hrIn, TauCeti.inv_smul_sub_mem_closedBall_zero_iff hε]
    exact ball_subset_closedBall (by rwa [mul_one_div])
  have hcut_supp : ∀ (y : ℝ) {ε : ℝ}, 0 < ε → ∀ v : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯,
      tsupport (cut y ε v : ℝ → ℝ) ⊆ closedBall y ε := fun y ε hε v ↦
    (tsupport_smul_subset_left _ _).trans
      (TauCeti.tsupport_comp_inv_smul_sub_subset_closedBall unitBumpReal.tsupport_eq.subset hε y)
  have haway : ∀ w : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯, ∀ M : ℝ,
      tsupport (w : ℝ → ℝ) ⊆ ball (x₀ : ℝ) ρ →
      (∀ i ≤ k, iteratedFDeriv ℝ i w (x₀ : ℝ) = 0) →
      (∀ i ≤ k, ∀ z : ℝ, ‖iteratedFDeriv ℝ i w z‖ ≤ M) →
      ∀ y' : ↥I, (y' : ℝ) ≠ (x₀ : ℝ) → ‖P w y'‖ ≤ C * M := by
    intro w M hws hwflat hwM y' hne
    refine TauCeti.le_of_forall_pos_mul_le (C := C) fun μ hμ ↦ ?_
    obtain ⟨δ₀, hδ₀, _, hδ₀_small⟩ :=
      exists_cutoff_iteratedFDeriv_small w.contMDiff.contDiff hwflat hμ
    have hd : 0 < dist (y' : ℝ) (x₀ : ℝ) := dist_pos.mpr hne
    set δ : ℝ := min δ₀ (dist (y' : ℝ) (x₀ : ℝ) / 2)
    have hδ : 0 < δ := by positivity
    have hδ_le : δ ≤ δ₀ := min_le_left _ _
    have hδ_dist : δ < dist (y' : ℝ) (x₀ : ℝ) := by
      dsimp [δ]; linarith [min_le_right δ₀ (dist (y' : ℝ) (x₀ : ℝ) / 2)]
    let v := w - cut (x₀ : ℝ) δ w
    have hPv : P v y' = P w y' := by
      have h0 : P (cut (x₀ : ℝ) δ w) y' = 0 :=
        hloc _ y' (notMem_tsupport_iff_eventuallyEq.mp fun h ↦
          (mem_closedBall.mp (hcut_supp (x₀ : ℝ) hδ w h)).not_gt hδ_dist)
      rw [map_sub, ContinuousMap.sub_apply, h0, sub_zero]
    have hvs : tsupport (v : ℝ → ℝ) ⊆ ball (x₀ : ℝ) ρ \ {(x₀ : ℝ)} := by
      intro z hz
      refine ⟨?_, fun hzx ↦ ?_⟩
      · rw [_root_.ContMDiffMap.coe_sub] at hz
        rcases tsupport_sub _ _ hz with hz | hz
        exacts [hws hz, hws (tsupport_smul_subset_right _ _ hz)]
      · rw [mem_singleton_iff] at hzx
        subst hzx
        refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hz
        filter_upwards [hcut_ev (x₀ : ℝ) hδ w] with z hz'
        rw [_root_.ContMDiffMap.coe_sub, Pi.sub_apply, hz', sub_self, Pi.zero_apply]
    have hvM : ∀ i ≤ k, ∀ z : ℝ, ‖iteratedFDeriv ℝ i v z‖ ≤ M + μ := by
      intro i hi z
      rw [_root_.ContMDiffMap.iteratedFDeriv_sub_apply _ _ (by exact_mod_cast hi)]
      exact (norm_sub_le _ _).trans (add_le_add (hwM i hi z) (hδ₀_small δ ⟨hδ, hδ_le⟩ i hi z))
    have hbound := hC v hvs (M + μ) hvM y'
    rw [hPv] at hbound
    exact hbound.trans_eq (by ring)
  refine norm_le_zero_iff.mp (TauCeti.le_of_forall_pos_mul_le (m := 0) (C := C) fun μ hμ ↦ ?_)
  obtain ⟨δ₀, hδ₀, _, hδ₀_small⟩ :=
    exists_cutoff_iteratedFDeriv_small u.contMDiff.contDiff hflat hμ
  set ε : ℝ := min δ₀ (ρ / 2)
  have hε : 0 < ε := by positivity
  have hε_δ₀ : ε ≤ δ₀ := min_le_left _ _
  have hε_ρ : ε < ρ := by dsimp [ε]; linarith [min_le_right δ₀ (ρ / 2)]
  let w := cut (x₀ : ℝ) ε u
  have hPw : P w x₀ = P u x₀ := by
    have h0 : P (w - u) x₀ = 0 := by
      refine hloc (w - u) x₀ ?_
      filter_upwards [hcut_ev (x₀ : ℝ) hε u] with z hz
      rw [_root_.ContMDiffMap.coe_sub, Pi.sub_apply, hz, sub_self, Pi.zero_apply]
    rwa [map_sub, ContinuousMap.sub_apply, sub_eq_zero] at h0
  have hws : tsupport (w : ℝ → ℝ) ⊆ ball (x₀ : ℝ) ρ :=
    (hcut_supp (x₀ : ℝ) hε u).trans (closedBall_subset_ball hε_ρ)
  have hwflat : ∀ i ≤ k, iteratedFDeriv ℝ i w (x₀ : ℝ) = 0 := fun i hi ↦ by
    rw [((hcut_ev (x₀ : ℝ) hε u).iteratedFDeriv ℝ i).eq_of_nhds, hflat i hi]
  rw [← hPw]
  let zn : ℕ → ↥I := fun n ↦ ⟨(x₀ : ℝ) + ρ / (n + 2 : ℝ), hρI (mem_ball.mpr (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    calc ρ / (n + 2 : ℝ) ≤ ρ / 2 := by gcongr; linarith
      _ < ρ := half_lt_self hρ))⟩
  have hzn_conv : Tendsto zn atTop (𝓝 x₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ ↦ ρ / (n + 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hlim
    simp only [zn, Subtype.dist_eq, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos (show 0 < ρ / (n + 2 : ℝ) by positivity), le_refl]
  have hzn_ne : ∀ n, (zn n : ℝ) ≠ (x₀ : ℝ) := fun n h ↦ by
    dsimp [zn] at h
    have : 0 < ρ / (n + 2 : ℝ) := by positivity
    linarith
  have hlim_norm : Tendsto (fun n ↦ ‖P w (zn n)‖) atTop (𝓝 ‖P w x₀‖) :=
    ((P w).continuous.continuousAt.tendsto.comp hzn_conv).norm
  refine le_of_tendsto hlim_norm (Eventually.of_forall fun n ↦ ?_)
  calc ‖P w (zn n)‖ ≤ C * μ := haway w μ hws hwflat (hδ₀_small ε ⟨hε, hε_δ₀⟩) (zn n) (hzn_ne n)
    _ = 0 + μ * C := by ring

/-- Fixed-order `C^k` Peetre `k`-jet vanishing for `expConjugate`. -/
theorem expConjugate_eq_zero_of_iteratedDeriv_eq_zero {I : Opens ℝ} {k : ℕ}
    {T : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ → C(↥I, ℝ)}
    (hT : PaperLib.Algebra.IsLeibnizMap T)
    (u : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : ↥I)
    (hflat : ∀ i ≤ k, iteratedDeriv i (extend (Subtype.val : ↥I → ℝ) u 0) (x₀ : ℝ) = 0) :
    expConjugate hT u x₀ = 0 := by
  obtain ⟨R₁, hR₁, hR₁I⟩ := Metric.isOpen_iff.mp I.isOpen (x₀ : ℝ) x₀.2
  set R₀ : ℝ := R₁ / 4
  have hR₀ : 0 < R₀ := by positivity
  have h3R₀I : ball (x₀ : ℝ) (3 * R₀) ⊆ (I : Set ℝ) :=
    (ball_subset_ball (by dsimp [R₀]; linarith)).trans hR₁I
  obtain ⟨U, hU, hUeq⟩ := exists_contDiff_eq_on_closedBall u (x₀ : ℝ) hR₀ h3R₀I
  let Umap : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨U, hU.contMDiff⟩
  let restrictL : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ →ₗ[ℝ]
      C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ :=
    { toFun := fun φ ↦ ⟨fun y : ↥I ↦ φ (y : ℝ), φ.contMDiff.comp contMDiff_subtype_val⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  let P : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ →ₗ[ℝ] C(↥I, ℝ) :=
    (expConjugateLinearMap hT).comp restrictL
  have hPloc : ∀ φ : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯, ∀ x : ↥I,
      (φ : ℝ → ℝ) =ᶠ[𝓝 (x : ℝ)] 0 → P φ x = 0 := by
    intro φ x hφ
    have hsub : (restrictL φ : ↥I → ℝ) =ᶠ[𝓝 x] (0 : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) :=
      continuous_subtype_val.continuousAt.eventually hφ
    have heq := expConjugate_eq_of_eventuallyEq hT (u := restrictL φ) (v := 0) hsub
    change (expConjugateLinearMap hT) (restrictL φ) x = 0
    rw [expConjugateLinearMap_apply, heq, map_zero, ContinuousMap.zero_apply]
  have hu_loc : (fun y : ↥I ↦ U (y : ℝ)) =ᶠ[𝓝 x₀] u := by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (ball_mem_nhds (x₀ : ℝ) hR₀)] with y hy
    exact hUeq (y : ℝ) (ball_subset_closedBall hy) y.2
  have hU_ext : U =ᶠ[𝓝 (x₀ : ℝ)] extend (Subtype.val : ↥I → ℝ) u 0 :=
    eventuallyEq_extend_of_eventuallyEq u 0 hu_loc
  have hU_flat : ∀ i ≤ k, iteratedFDeriv ℝ i Umap (x₀ : ℝ) = 0 := fun i hi ↦ by
    rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_eq_zero]
    change iteratedDeriv i U (x₀ : ℝ) = 0
    rw [hU_ext.iteratedDeriv_eq i, hflat i hi]
  rw [← expConjugate_eq_of_eventuallyEq hT (u := restrictOfContDiff I U hU) hu_loc]
  exact localLinear_eq_zero_of_iteratedFDeriv_eq_zero P hPloc Umap x₀ hU_flat

/-! ### 5. Taylor reduction and vanishing of orders `≥ 2` -/

private theorem iteratedDeriv_log_succ (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    iteratedDeriv (n + 1) Real.log z = (-1) ^ n * (n.factorial : ℝ) * z⁻¹ ^ (n + 1) := by
  induction n generalizing z with
  | zero =>
    simp [iteratedDeriv_succ]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv (n + 1) Real.log =ᶠ[𝓝 z]
        fun w : ℝ ↦ (-1) ^ n * (n.factorial : ℝ) * (w ^ (n + 1))⁻¹ := by
      filter_upwards [eventually_ne_nhds hz] with w hw
      rw [ih hw, inv_pow]
    rw [hev.deriv_eq]
    have hpow0 : z ^ (n + 1) ≠ 0 := pow_ne_zero _ hz
    have hd : HasDerivAt (fun w : ℝ ↦ (-1) ^ n * (n.factorial : ℝ) * (w ^ (n + 1))⁻¹)
        ((-1) ^ n * (n.factorial : ℝ) * (-(((n + 1 : ℕ) : ℝ) * z ^ n) / (z ^ (n + 1)) ^ 2)) z :=
      ((hasDerivAt_pow (n + 1) z).inv hpow0).const_mul ((-1) ^ n * (n.factorial : ℝ))
    rw [hd.deriv, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hpow_eq : z ^ n / (z ^ (n + 1)) ^ 2 = z⁻¹ ^ (n + 2) := by
      rw [inv_pow, div_eq_inv_mul]
      have hz2 : z ^ (n + 2) ≠ 0 := pow_ne_zero _ hz
      have hprod : z ^ n * z ^ (n + 2) = (z ^ (n + 1)) ^ 2 := by
        rw [← pow_add, ← pow_mul]
        congr 1
        omega
      field_simp
      exact hprod
    calc (-1) ^ n * (n.factorial : ℝ) * (-(((n : ℝ) + 1) * z ^ n) / (z ^ (n + 1)) ^ 2)
        = (-1) ^ (n + 1) * (((n : ℝ) + 1) * (n.factorial : ℝ)) * (z ^ n / (z ^ (n + 1)) ^ 2) := by
          rw [pow_succ]
          ring
      _ = (-1) ^ (n + 1) * (((n : ℝ) + 1) * (n.factorial : ℝ)) * z⁻¹ ^ (n + 2) := by
          rw [hpow_eq]

private theorem exists_expConjugate_eq_taylor {I : Opens ℝ} {k : ℕ}
    {T : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ → C(↥I, ℝ)}
    (hT : PaperLib.Algebra.IsLeibnizMap T) :
    ∃ coeff : ℕ → C(↥I, ℝ), ∀ (u : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) (x : ↥I),
      expConjugate hT u x = ∑ j ∈ Finset.range (k + 1),
        coeff j x * iteratedDeriv j (extend (Subtype.val : ↥I → ℝ) u 0) (x : ℝ) := by
  let S := expConjugateLinearMap hT
  let Xpow : ℕ → C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ := fun l ↦ (subtypeVal I (k : ℕ∞ω)) ^ l
  let coeff : ℕ → C(↥I, ℝ) := fun j ↦
    ((j.factorial : ℝ)⁻¹) • ∑ l ∈ Finset.range (j + 1),
      ⟨fun x : ↥I ↦ (j.choose l : ℝ) * (-(x : ℝ)) ^ (j - l), by fun_prop⟩ * S (Xpow l)
  refine ⟨coeff, fun u x ↦ ?_⟩
  let F := extend (Subtype.val : ↥I → ℝ) u 0
  let Pxj : ℕ → C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ := fun j ↦
    ((j.factorial : ℝ)⁻¹) • (subtypeVal I (k : ℕ∞ω) - _root_.ContMDiffMap.const (x : ℝ)) ^ j
  have hSP : ∀ j : ℕ, S (Pxj j) x = coeff j x := fun j ↦ by
    have hbinom : (subtypeVal I (k : ℕ∞ω) - _root_.ContMDiffMap.const (x : ℝ)) ^ j =
        ∑ l ∈ Finset.range (j + 1),
          ((j.choose l : ℝ) * (-(x : ℝ)) ^ (j - l)) • Xpow l := by
      ext y
      simp only [coe_pow, Pi.pow_apply, _root_.ContMDiffMap.coe_sum, Finset.sum_apply, coe_smul,
        Pi.smul_apply, smul_eq_mul, Xpow]
      have hsub : (subtypeVal I (k : ℕ∞ω) -
          (_root_.ContMDiffMap.const (x : ℝ) : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯)) y =
          (y : ℝ) - (x : ℝ) := by
        rw [coe_sub, Pi.sub_apply, subtypeVal_apply]
        rfl
      have hX : ∀ l, (subtypeVal I (k : ℕ∞ω) y) ^ l = (y : ℝ) ^ l := fun l ↦ by
        rw [subtypeVal_apply]
      rw [hsub]
      simp_rw [hX]
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    simp only [Pxj, hbinom, map_smul, map_sum, ContinuousMap.smul_apply,
      ContinuousMap.sum_apply, smul_eq_mul, coeff, ContinuousMap.mul_apply,
      ContinuousMap.coe_mk]
  let rem : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ :=
    u - ∑ j ∈ Finset.range (k + 1), (iteratedDeriv j F (x : ℝ)) • Pxj j
  have hrem_zero : S rem x = 0 := by
    refine expConjugate_eq_zero_of_iteratedDeriv_eq_zero hT rem x fun i hi ↦ ?_
    let G : ℝ → ℝ := fun z ↦ F z - ∑ j ∈ Finset.range (k + 1),
      iteratedDeriv j F (x : ℝ) * ((z - (x : ℝ)) ^ j / (j.factorial : ℝ))
    have hG_loc : (fun y : ↥I ↦ G (y : ℝ)) =ᶠ[𝓝 x] rem := by
      refine Eventually.of_forall fun y ↦ ?_
      have hPxj_y : ∀ j, Pxj j y = (j.factorial : ℝ)⁻¹ * ((y : ℝ) - (x : ℝ)) ^ j := fun j ↦ by
        simp only [Pxj, coe_smul, Pi.smul_apply, coe_pow, Pi.pow_apply, coe_sub, Pi.sub_apply,
          subtypeVal_apply, smul_eq_mul]
        rfl
      simp only [G, F, Subtype.val_injective.extend_apply, rem, coe_sub, Pi.sub_apply,
        _root_.ContMDiffMap.coe_sum, Finset.sum_apply, coe_smul, Pi.smul_apply, smul_eq_mul,
        hPxj_y, div_eq_inv_mul]
    rw [(eventuallyEq_extend_of_eventuallyEq rem 0 hG_loc).symm.iteratedDeriv_eq i]
    have hF_diff : ContDiffAt ℝ i F (x : ℝ) :=
      (contDiffAt_extend u x).of_le (by exact_mod_cast hi)
    have hsum_diff : ContDiffAt ℝ i
        (fun z : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
          iteratedDeriv j F (x : ℝ) * ((z - (x : ℝ)) ^ j / (j.factorial : ℝ))) (x : ℝ) :=
      ContDiffAt.sum fun j _ ↦ by fun_prop
    change iteratedDeriv i (F - fun z ↦ ∑ j ∈ Finset.range (k + 1),
      iteratedDeriv j F (x : ℝ) * ((z - (x : ℝ)) ^ j / (j.factorial : ℝ))) (x : ℝ) = 0
    rw [iteratedDeriv_sub hF_diff hsum_diff, iteratedDeriv_fun_sum fun j _ ↦ by fun_prop]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        iteratedDeriv i (fun z : ℝ ↦ iteratedDeriv j F (x : ℝ) *
          ((z - (x : ℝ)) ^ j / (j.factorial : ℝ))) (x : ℝ) =
          if i = j then iteratedDeriv j F (x : ℝ) else 0 := by
      intro j _
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_div_const,
        congrFun (iteratedDeriv_comp_sub_const i (· ^ j) (x : ℝ)) (x : ℝ), sub_self,
        iteratedDeriv_fun_pow_zero]
      split_ifs with hij
      · have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        field_simp
      · simp
    rw [Finset.sum_congr rfl hterm]
    have himem : i ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    simp [himem]
  have hlin : S rem x = S u x - ∑ j ∈ Finset.range (k + 1),
      iteratedDeriv j F (x : ℝ) * S (Pxj j) x := by
    simp [rem, map_sub, map_sum, map_smul, smul_eq_mul]
  rw [hrem_zero] at hlin
  have heq : (S u) x = ∑ j ∈ Finset.range (k + 1), iteratedDeriv j F (x : ℝ) * S (Pxj j) x :=
    sub_eq_zero.mp hlin.symm
  change S u x = _
  rw [heq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hSP j, mul_comm]

private theorem coeff_vanish_step {I : Opens ℝ} {k : ℕ}
    {T : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ → C(↥I, ℝ)}
    (hT : PaperLib.Algebra.IsLeibnizMap T)
    (coeff : ℕ → C(↥I, ℝ))
    (hTaylor : ∀ (u : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯) (x : ↥I),
      expConjugate hT u x = ∑ j ∈ Finset.range (k + 1),
        coeff j x * iteratedDeriv j (extend (Subtype.val : ↥I → ℝ) u 0) (x : ℝ))
    {m : ℕ} (hm2 : 2 ≤ m) (hmk : m ≤ k)
    (hhi : ∀ j : ℕ, m < j → j ≤ k → coeff j = 0) :
    coeff m = 0 := by
  ext x₀
  change coeff m x₀ = 0
  let f : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ :=
    subtypeVal I (k : ℕ∞ω) - _root_.ContMDiffMap.const (x₀ : ℝ)
  obtain ⟨R₁, hR₁, hR₁I⟩ := Metric.isOpen_iff.mp I.isOpen (x₀ : ℝ) x₀.2
  set R : ℝ := R₁ / 2
  have hR : 0 < R := half_pos hR₁
  have hident : ∀ ε : ℝ, 0 < ε → ε < R →
      ∃ hxε : (x₀ : ℝ) + ε ∈ I,
        ε ^ (m - 1) * T f ⟨(x₀ : ℝ) + ε, hxε⟩ =
          coeff 0 ⟨(x₀ : ℝ) + ε, hxε⟩ * (ε ^ (m - 1) * (ε * Real.log ε)) +
          (∑ i ∈ Finset.range (m - 1),
            coeff (i + 1) ⟨(x₀ : ℝ) + ε, hxε⟩ *
              ((-1) ^ i * (i.factorial : ℝ)) * ε ^ (m - 1 - i)) +
          coeff m ⟨(x₀ : ℝ) + ε, hxε⟩ *
            ((-1) ^ (m - 1) * ((m - 1).factorial : ℝ)) := by
    intro ε hε hεR
    have hxε : (x₀ : ℝ) + ε ∈ I := hR₁I (mem_ball.mpr (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]
      dsimp [R] at hεR; linarith))
    refine ⟨hxε, ?_⟩
    let xpt : ↥I := ⟨(x₀ : ℝ) + ε, hxε⟩
    let ηε : ContDiffBump ((x₀ : ℝ) + ε) := ⟨ε / 3, 2 * ε / 3, by positivity, by linarith⟩
    let Uε : ℝ → ℝ := fun z ↦ ηε z * Real.log (z - (x₀ : ℝ))
    have hUε : ContDiff ℝ (k : ℕ∞) Uε := by
      have hpos_r : 0 < ε / 3 := by positivity
      exact contDiff_bump_mul_zero_outside hpos_r ηε (by ring)
        (fun z ↦ Real.log (z - (x₀ : ℝ))) fun z hz ↦ by
          have hd := mem_ball.mp hz
          rw [Real.dist_eq] at hd
          have hpos : (x₀ : ℝ) < z := by linarith [(abs_lt.mp hd).1]
          exact (Real.contDiffAt_log.mpr (sub_ne_zero.mpr hpos.ne')).comp z
            (contDiffAt_id.sub contDiffAt_const)
    let uε : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ := restrictOfContDiff I Uε hUε
    have huε_loc : (fun y : ↥I ↦ Real.log ((y : ℝ) - (x₀ : ℝ))) =ᶠ[𝓝 xpt] uε := by
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        (ball_mem_nhds ((x₀ : ℝ) + ε) (by positivity : 0 < ε / 3))] with y hy
      simp only [uε, restrictOfContDiff_apply, Uε]
      rw [ηε.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
    have hf_loc : (f : ↥I → ℝ) =ᶠ[𝓝 xpt] expContMDiff uε := by
      filter_upwards [huε_loc, continuous_subtype_val.continuousAt.preimage_mem_nhds
        (ball_mem_nhds ((x₀ : ℝ) + ε) (by positivity : 0 < ε / 3))] with y hy1 hy2
      have hpos : 0 < (y : ℝ) - (x₀ : ℝ) := by
        have hd := mem_ball.mp hy2
        rw [Real.dist_eq] at hd
        linarith [(abs_lt.mp hd).1]
      have hfy : f y = (y : ℝ) - (x₀ : ℝ) := by
        change (subtypeVal I (k : ℕ∞ω) - (_root_.ContMDiffMap.const (x₀ : ℝ) :
            C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯)) y = (y : ℝ) - (x₀ : ℝ)
        rw [coe_sub, Pi.sub_apply, subtypeVal_apply]
        rfl
      rw [hfy, expContMDiff_apply, ← hy1, Real.exp_log hpos]
    have hTf : T f xpt = ε * expConjugate hT uε xpt := by
      have hux : uε xpt = Real.log ε := by
        have := huε_loc.eq_of_nhds.symm
        simpa [xpt] using this
      rw [isLeibniz_eq_of_eventuallyEq hT hf_loc, expConjugate_apply, hux]
      have hcancel : ε * (Real.exp (-Real.log ε) * T (expContMDiff uε) xpt) =
          (ε * Real.exp (-Real.log ε)) * T (expContMDiff uε) xpt := by ring
      have hexp_inv : ε * Real.exp (-Real.log ε) = 1 := by
        rw [Real.exp_neg, Real.exp_log hε, mul_inv_cancel₀ hε.ne']
      rw [hcancel, hexp_inv, one_mul]
    have hSuε : expConjugate hT uε xpt =
        coeff 0 xpt * Real.log ε +
        ∑ i ∈ Finset.range m,
          coeff (i + 1) xpt * ((-1) ^ i * (i.factorial : ℝ) * ε⁻¹ ^ (i + 1)) := by
      rw [hTaylor uε xpt, Finset.sum_range_succ']
      have hderiv : ∀ j : ℕ,
          iteratedDeriv j (extend (Subtype.val : ↥I → ℝ) uε 0) (xpt : ℝ) =
            iteratedDeriv j (fun z : ℝ ↦ Real.log (z - (x₀ : ℝ))) ((x₀ : ℝ) + ε) := fun j ↦
        (eventuallyEq_extend_of_eventuallyEq uε 0 huε_loc).symm.iteratedDeriv_eq j
      have h0 : iteratedDeriv 0 (extend (Subtype.val : ↥I → ℝ) uε 0) (xpt : ℝ) = Real.log ε := by
        rw [hderiv 0, iteratedDeriv_zero, add_sub_cancel_left]
      have hsucc : ∀ i : ℕ,
          iteratedDeriv (i + 1) (extend (Subtype.val : ↥I → ℝ) uε 0) (xpt : ℝ) =
            (-1) ^ i * (i.factorial : ℝ) * ε⁻¹ ^ (i + 1) := fun i ↦ by
        rw [hderiv (i + 1),
          congrFun (iteratedDeriv_comp_sub_const (i + 1) Real.log (x₀ : ℝ)) ((x₀ : ℝ) + ε),
          add_sub_cancel_left, iteratedDeriv_log_succ i hε.ne']
      simp_rw [h0, hsucc]
      rw [add_comm]
      congr 1
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega : m ≤ k)) fun i hik him ↦ ?_
      have hi_lt_k : i < k := Finset.mem_range.mp hik
      have hm_le_i : m ≤ i := Nat.not_lt.mp (fun hlt ↦ him (Finset.mem_range.mpr hlt))
      have hcz : coeff (i + 1) = 0 := hhi (i + 1) (by omega) (by omega)
      simp [hcz]
    rw [hTf, hSuε]
    have hm_eq : m = m - 1 + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm
    have hsplit : (∑ i ∈ Finset.range m,
          coeff (i + 1) xpt * ((-1) ^ i * (i.factorial : ℝ) * ε⁻¹ ^ (i + 1))) =
        (∑ i ∈ Finset.range (m - 1),
          coeff (i + 1) xpt * ((-1) ^ i * (i.factorial : ℝ) * ε⁻¹ ^ (i + 1))) +
        coeff m xpt * ((-1) ^ (m - 1) * ((m - 1).factorial : ℝ) * ε⁻¹ ^ m) := by
      conv_lhs => rw [hm_eq, Finset.sum_range_succ]
      rw [← hm_eq]
    rw [hsplit]
    have hε0 : ε ≠ 0 := hε.ne'
    have htop : ε ^ (m - 1) * (ε * (coeff m xpt *
        ((-1) ^ (m - 1) * ((m - 1).factorial : ℝ) * ε⁻¹ ^ m))) =
        coeff m xpt * ((-1) ^ (m - 1) * ((m - 1).factorial : ℝ)) := by
      have hpow_m : ε ^ (m - 1) * ε * ε⁻¹ ^ m = 1 := by
        rw [← pow_succ, ← hm_eq, ← mul_pow, mul_inv_cancel₀ hε0, one_pow]
      calc ε ^ (m - 1) * (ε * (coeff m xpt *
            ((-1) ^ (m - 1) * ((m - 1).factorial : ℝ) * ε⁻¹ ^ m)))
          = coeff m xpt * ((-1) ^ (m - 1) * ((m - 1).factorial : ℝ)) *
              (ε ^ (m - 1) * ε * ε⁻¹ ^ m) := by ring
        _ = coeff m xpt * ((-1) ^ (m - 1) * ((m - 1).factorial : ℝ)) := by rw [hpow_m, mul_one]
    have hlow : ε ^ (m - 1) * (ε * ∑ i ∈ Finset.range (m - 1),
          coeff (i + 1) xpt * ((-1) ^ i * (i.factorial : ℝ) * ε⁻¹ ^ (i + 1))) =
        ∑ i ∈ Finset.range (m - 1),
          coeff (i + 1) xpt * ((-1) ^ i * (i.factorial : ℝ)) * ε ^ (m - 1 - i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hil : i < m - 1 := Finset.mem_range.mp hi
      have hexp : m = (m - 1 - i) + (i + 1) := by omega
      have hpow_i : ε ^ (m - 1) * ε * ε⁻¹ ^ (i + 1) = ε ^ (m - 1 - i) := by
        rw [← pow_succ, ← hm_eq]
        conv_lhs => rw [hexp, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hε0, one_pow, mul_one]
      calc ε ^ (m - 1) * (ε * (coeff (i + 1) xpt *
            ((-1) ^ i * (i.factorial : ℝ) * ε⁻¹ ^ (i + 1))))
          = coeff (i + 1) xpt * ((-1) ^ i * (i.factorial : ℝ)) *
              (ε ^ (m - 1) * ε * ε⁻¹ ^ (i + 1)) := by ring
        _ = coeff (i + 1) xpt * ((-1) ^ i * (i.factorial : ℝ)) * ε ^ (m - 1 - i) := by
            rw [hpow_i]
    have hdist : ε ^ (m - 1) * (ε * (coeff 0 xpt * Real.log ε +
          ((∑ i ∈ Finset.range (m - 1),
            coeff (i + 1) xpt * ((-1) ^ i * (i.factorial : ℝ) * ε⁻¹ ^ (i + 1))) +
          coeff m xpt * ((-1) ^ (m - 1) * ((m - 1).factorial : ℝ) * ε⁻¹ ^ m)))) =
        coeff 0 xpt * (ε ^ (m - 1) * (ε * Real.log ε)) +
        (ε ^ (m - 1) * (ε * ∑ i ∈ Finset.range (m - 1),
          coeff (i + 1) xpt * ((-1) ^ i * (i.factorial : ℝ) * ε⁻¹ ^ (i + 1)))) +
        (ε ^ (m - 1) * (ε * (coeff m xpt *
          ((-1) ^ (m - 1) * ((m - 1).factorial : ℝ) * ε⁻¹ ^ m)))) := by ring
    rw [hdist, hlow, htop]
  let εn : ℕ → ℝ := fun n ↦ R / (n + 2 : ℝ)
  have hεn_pos : ∀ n, 0 < εn n := fun n ↦ by dsimp [εn]; positivity
  have hεn_lt : ∀ n, εn n < R := fun n ↦ by
    dsimp [εn]
    calc R / (n + 2 : ℝ) ≤ R / 2 := by gcongr; linarith
      _ < R := half_lt_self hR
  have hεn_lim : Tendsto εn atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let xn : ℕ → ↥I := fun n ↦ ⟨(x₀ : ℝ) + εn n, (hident (εn n) (hεn_pos n) (hεn_lt n)).1⟩
  have hxn_lim : Tendsto xn atTop (𝓝 x₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hεn_lim
    simp only [xn, Subtype.dist_eq, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos (hεn_pos n), le_refl]
  have hm1_ne : m - 1 ≠ 0 := by omega
  have hpow_zero : Tendsto (fun n ↦ (εn n) ^ (m - 1)) atTop (𝓝 0) := by
    simpa [zero_pow hm1_ne] using hεn_lim.pow (m - 1)
  have hlhs_lim : Tendsto (fun n ↦ (εn n) ^ (m - 1) * T f (xn n)) atTop (𝓝 0) := by
    simpa using hpow_zero.mul ((T f).continuous.continuousAt.tendsto.comp hxn_lim)
  have h0_lim : Tendsto (fun n ↦ coeff 0 (xn n) * ((εn n) ^ (m - 1) * (εn n * Real.log (εn n))))
      atTop (𝓝 0) := by
    have hmullog : Tendsto (fun n ↦ εn n * Real.log (εn n)) atTop (𝓝 0) :=
      (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto.comp hεn_lim |>.trans_eq
        (by simp)
    simpa using ((coeff 0).continuous.continuousAt.tendsto.comp hxn_lim).mul
      (hpow_zero.mul hmullog)
  have hsum_lim : Tendsto (fun n ↦ ∑ i ∈ Finset.range (m - 1),
        coeff (i + 1) (xn n) * ((-1) ^ i * (i.factorial : ℝ)) * (εn n) ^ (m - 1 - i))
      atTop (𝓝 0) := by
    have hsum0 : Tendsto (fun n ↦ ∑ i ∈ Finset.range (m - 1),
        coeff (i + 1) (xn n) * ((-1) ^ i * (i.factorial : ℝ)) * (εn n) ^ (m - 1 - i))
        atTop (𝓝 (∑ _ ∈ Finset.range (m - 1), (0 : ℝ))) := by
      refine tendsto_finsetSum (Finset.range (m - 1)) fun i hi ↦ ?_
      have hpos_exp : m - 1 - i ≠ 0 := by
        have := Finset.mem_range.mp hi
        omega
      have hpow_i : Tendsto (fun n ↦ (εn n) ^ (m - 1 - i)) atTop (𝓝 0) := by
        simpa [zero_pow hpos_exp] using hεn_lim.pow (m - 1 - i)
      simpa using (((coeff (i + 1)).continuous.continuousAt.tendsto.comp hxn_lim).mul
        tendsto_const_nhds).mul hpow_i
    simpa using hsum0
  have htop_lim : Tendsto (fun n ↦ coeff m (xn n) * ((-1) ^ (m - 1) * ((m - 1).factorial : ℝ)))
      atTop (𝓝 (coeff m x₀ * ((-1) ^ (m - 1) * ((m - 1).factorial : ℝ)))) :=
    ((coeff m).continuous.continuousAt.tendsto.comp hxn_lim).mul tendsto_const_nhds
  have hrhs_lim : Tendsto (fun n ↦
        coeff 0 (xn n) * ((εn n) ^ (m - 1) * (εn n * Real.log (εn n))) +
        (∑ i ∈ Finset.range (m - 1),
          coeff (i + 1) (xn n) * ((-1) ^ i * (i.factorial : ℝ)) * (εn n) ^ (m - 1 - i)) +
        coeff m (xn n) * ((-1) ^ (m - 1) * ((m - 1).factorial : ℝ)))
      atTop (𝓝 (coeff m x₀ * ((-1) ^ (m - 1) * ((m - 1).factorial : ℝ)))) := by
    simpa using (h0_lim.add hsum_lim).add htop_lim
  have heq_seq : (fun n ↦ (εn n) ^ (m - 1) * T f (xn n)) = fun n ↦
      coeff 0 (xn n) * ((εn n) ^ (m - 1) * (εn n * Real.log (εn n))) +
      (∑ i ∈ Finset.range (m - 1),
        coeff (i + 1) (xn n) * ((-1) ^ i * (i.factorial : ℝ)) * (εn n) ^ (m - 1 - i)) +
      coeff m (xn n) * ((-1) ^ (m - 1) * ((m - 1).factorial : ℝ)) :=
    funext fun n ↦ (hident (εn n) (hεn_pos n) (hεn_lt n)).2
  rw [heq_seq] at hlhs_lim
  have hprod_zero := (tendsto_nhds_unique hlhs_lim hrhs_lim).symm
  have hfac_ne : (-1 : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact (mul_eq_zero.mp hprod_zero).resolve_right hfac_ne

/-- First-order continuous representation of `expConjugate hT`: there exist `c d : C(↥I, ℝ)` such
that `expConjugate hT u = c * u + d * openDeriv hk u` for `1 ≤ k`, and `c * u` for `k = 0`. -/
theorem exists_expConjugate_eq_firstOrder {I : Opens ℝ} {k : ℕ}
    {T : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯ → C(↥I, ℝ)}
    (hT : PaperLib.Algebra.IsLeibnizMap T) :
    ∃ c d : C(↥I, ℝ), ∀ u : C^(k : ℕ∞ω)⟮𝓘(ℝ, ℝ), ↥I; 𝓘(ℝ, ℝ), ℝ⟯,
      expConjugate hT u = if hk : 1 ≤ k then
        c * (u : C(↥I, ℝ)) + d * openDeriv hk u
      else
        c * (u : C(↥I, ℝ)) := by
  obtain ⟨coeff, hTaylor⟩ := exists_expConjugate_eq_taylor hT
  have hvanish_all : ∀ r : ℕ, ∀ m : ℕ, m = k - r → 2 ≤ m → m ≤ k → coeff m = 0 := fun r ↦ by
    refine Nat.strongRecOn r fun r ih m hm hm2 hmk ↦ ?_
    exact coeff_vanish_step hT coeff hTaylor hm2 hmk fun j hmj hjk ↦
      ih (k - j) (by omega) j (by omega) (by omega) hjk
  have hcoeff_zero : ∀ j : ℕ, 2 ≤ j → j ≤ k → coeff j = 0 := fun j hj2 hjk ↦
    hvanish_all (k - j) j (by omega) hj2 hjk
  refine ⟨coeff 0, coeff 1, fun u ↦ ?_⟩
  ext x
  rw [hTaylor u x]
  by_cases hk : 1 ≤ k
  · rw [dite_eq_left hk]
    have hsub : Finset.range 2 ⊆ Finset.range (k + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : iteratedDeriv 0 (extend (Subtype.val : ↥I → ℝ) u 0) (x : ℝ) = u x := by
        rw [iteratedDeriv_zero]
        exact Subtype.val_injective.extend_apply u 0 x
      have h1 : iteratedDeriv 1 (extend (Subtype.val : ↥I → ℝ) u 0) (x : ℝ) =
          openDeriv hk u x := by
        rw [iteratedDeriv_one, openDeriv_apply]
      simp [h0, h1]
    · intro j hjk hj2
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjk)
      have hj_ge : 2 ≤ j := Nat.not_lt.mp (fun hlt ↦ hj2 (Finset.mem_range.mpr hlt))
      simp [hcoeff_zero j hj_ge hj_le]
  · rw [dite_eq_right hk]
    have hk0 : k = 0 := by omega
    subst hk0
    rw [Finset.sum_range_one, iteratedDeriv_zero, Subtype.val_injective.extend_apply u 0 x]
    simp

end PaperLib.ContMDiffMap
