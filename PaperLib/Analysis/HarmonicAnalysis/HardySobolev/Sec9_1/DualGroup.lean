/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1.ModulatedGroup
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.Topology.Algebra.PontryaginDual

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Bases

/-!
# Pontryagin Duals of ℝ, ℝ>0, and ℝ>0-Modulated LCA Groups

This module classifies the Pontryagin duals of `Multiplicative ℝ` and `ℝ≥0ˣ`, establishes the
canonical topological group splitting of the Pontryagin dual `PontryaginDual G` of any
$\mathbb{R}_{>0}$-modulated locally compact abelian group `M : ModulatedGroup G`, proves
countability of the discrete dual `PontryaginDual M.kerOne` when `G` is second-countable, and
constructs the canonical dual Haar measure `M.dualHaar` together with its disintegration formulas.

## Main declarations

* `HarmonicAnalysis.realFourierChar`, `HarmonicAnalysis.posRealChar`: the continuous characters
  `ofAdd u ↦ exp(-2π i x u)` on `Multiplicative ℝ` and `t ↦ t^(-2π i x)` on `ℝ≥0ˣ`.
* `HarmonicAnalysis.existsUnique_realFourierChar`: classification of continuous characters of
  `Multiplicative ℝ`.
* `HarmonicAnalysis.realDualMulEquiv`, `HarmonicAnalysis.realDualHomeo`,
  `HarmonicAnalysis.posRealDualMulEquiv`, `HarmonicAnalysis.posRealDualHomeo`: canonical
  topological group isomorphisms and homeomorphisms identifying `PontryaginDual (Multiplicative ℝ)`
  and `PontryaginDual ℝ≥0ˣ` with `Multiplicative ℝ` and `ℝ`.
* `HarmonicAnalysis.ModulatedGroup.dualSplitEquiv`,
  `HarmonicAnalysis.ModulatedGroup.dualSplitHomeo`: canonical topological group and topological
  splittings `PontryaginDual G ≃ₜ* PontryaginDual M.kerOne × Multiplicative ℝ` and
  `PontryaginDual G ≃ₜ PontryaginDual M.kerOne × ℝ`.
* `HarmonicAnalysis.ModulatedGroup.dualSplitHomeo_fst_apply`,
  `HarmonicAnalysis.ModulatedGroup.apply_sectionHom_eq_posRealChar`,
  `HarmonicAnalysis.ModulatedGroup.coe_apply_expSection`,
  `HarmonicAnalysis.ModulatedGroup.coe_apply_eq_mul_cexp`: explicit evaluation formulas for
  characters of `G` under the splitting.
* `HarmonicAnalysis.ModulatedGroup.countable_pontryaginDual_kerOne`: countability of the discrete
  dual `PontryaginDual M.kerOne` for second-countable `G`.
* `HarmonicAnalysis.ModulatedGroup.dualHaar`,
  `HarmonicAnalysis.ModulatedGroup.measurePreserving_dualSplitHomeo`,
  `HarmonicAnalysis.ModulatedGroup.measurePreserving_dualSplitHomeo_symm`,
  `HarmonicAnalysis.ModulatedGroup.isHaarMeasure_dualHaar`,
  `HarmonicAnalysis.ModulatedGroup.sigmaFinite_dualHaar`: the canonical dual Haar measure on
  `PontryaginDual G` and its Haar / σ-finiteness properties.
* `HarmonicAnalysis.ModulatedGroup.integral_dualHaar`,
  `HarmonicAnalysis.ModulatedGroup.lintegral_dualHaar`: disintegration of Bochner and Lebesgue
  integrals against `M.dualHaar` as a countable sum over `PontryaginDual M.kerOne` of real
  integrals.

## Source correspondence

Corresponds to the Pontryagin dual identification, character decomposition (9.1.2.11), and
canonical dual Haar measure disintegration in Chapter 9 (Section 9.1).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace HarmonicAnalysis

/-! ### Pontryagin dual of `Multiplicative ℝ` and `ℝ≥0ˣ` -/

section RealDual

/-- The continuous Fourier character `ofAdd u ↦ Circle.exp (-2 * π * x * u)` on
`Multiplicative ℝ`. -/
def realFourierChar (x : ℝ) : PontryaginDual (Multiplicative ℝ) where
  toFun u := Circle.exp (-2 * Real.pi * x * Multiplicative.toAdd u)
  map_one' := by
    change Circle.exp (-2 * Real.pi * x * 0) = 1
    simp
  map_mul' u v := by
    change Circle.exp (-2 * Real.pi * x * (Multiplicative.toAdd u + Multiplicative.toAdd v)) =
      Circle.exp (-2 * Real.pi * x * Multiplicative.toAdd u) *
        Circle.exp (-2 * Real.pi * x * Multiplicative.toAdd v)
    rw [mul_add, Circle.exp_add]
  continuous_toFun :=
    Circle.exp.continuous.comp (continuous_const.mul continuous_id)

@[simp, grind =]
theorem realFourierChar_apply (x : ℝ) (u : Multiplicative ℝ) :
    realFourierChar x u = Circle.exp (-2 * Real.pi * x * Multiplicative.toAdd u) := rfl

/-- Complex-valued evaluation of `realFourierChar`. -/
@[grind =]
theorem coe_realFourierChar_apply (x : ℝ) (u : Multiplicative ℝ) :
    (realFourierChar x u : ℂ) =
      Complex.exp (-2 * Real.pi * Complex.I * x * Multiplicative.toAdd u) := by
  rw [realFourierChar_apply, Circle.coe_exp]
  congr 1
  push_cast
  ring

@[simp, grind =]
theorem realFourierChar_zero : realFourierChar 0 = 1 := by
  ext u
  simp

@[simp, grind =]
theorem realFourierChar_add (x y : ℝ) :
    realFourierChar (x + y) = realFourierChar x * realFourierChar y := by
  refine PontryaginDual.ext fun u ↦ ?_
  rw [PontryaginDual.mul_apply, realFourierChar_apply, realFourierChar_apply,
    realFourierChar_apply, ← Circle.exp_add]
  exact congrArg Circle.exp (by ring)

@[simp, grind =]
theorem realFourierChar_neg (x : ℝ) : realFourierChar (-x) = (realFourierChar x)⁻¹ := by
  refine PontryaginDual.ext fun u ↦ ?_
  rw [PontryaginDual.inv_apply, realFourierChar_apply, realFourierChar_apply, ← Circle.exp_neg]
  exact congrArg Circle.exp (by ring)

/-- The continuous character `t ↦ Circle.exp (-2 * π * x * log t)` on `ℝ≥0ˣ`, matching
`t ↦ t ^ (-2π i x)`. -/
def posRealChar (x : ℝ) : PontryaginDual ℝ≥0ˣ :=
  PontryaginDual.map (posRealMulEquivReal : ℝ≥0ˣ →ₜ* Multiplicative ℝ) (realFourierChar x)

/-- Definitional unfolding of `posRealChar`. -/
theorem posRealChar_def (x : ℝ) :
    posRealChar x =
      PontryaginDual.map (posRealMulEquivReal : ℝ≥0ˣ →ₜ* Multiplicative ℝ)
        (realFourierChar x) := rfl

@[simp, grind =]
theorem posRealChar_apply (x : ℝ) (t : ℝ≥0ˣ) :
    posRealChar x t = Circle.exp (-2 * Real.pi * x * Real.log ((t : ℝ≥0) : ℝ)) := by
  rw [posRealChar_def, PontryaginDual.map_apply]
  change realFourierChar x (posRealMulEquivReal t) = _
  rw [posRealMulEquivReal_apply, realFourierChar_apply, toAdd_ofAdd]

@[simp, grind =]
theorem posRealChar_zero : posRealChar 0 = 1 := by
  refine PontryaginDual.ext fun t ↦ ?_
  simp

@[simp, grind =]
theorem posRealChar_add (x y : ℝ) : posRealChar (x + y) = posRealChar x * posRealChar y := by
  refine PontryaginDual.ext fun t ↦ ?_
  rw [PontryaginDual.mul_apply, posRealChar_apply, posRealChar_apply, posRealChar_apply,
    ← Circle.exp_add]
  exact congrArg Circle.exp (by ring)

@[simp, grind =]
theorem posRealChar_neg (x : ℝ) : posRealChar (-x) = (posRealChar x)⁻¹ := by
  refine PontryaginDual.ext fun t ↦ ?_
  rw [PontryaginDual.inv_apply, posRealChar_apply, posRealChar_apply, ← Circle.exp_neg]
  exact congrArg Circle.exp (by ring)

/-- Complex evaluation formula `(posRealChar x t : ℂ) = ((t : ℝ) : ℂ) ^ (-(2 * π * I * x))`. -/
theorem coe_posRealChar_apply (x : ℝ) (t : ℝ≥0ˣ) :
    (posRealChar x t : ℂ) = (((t : ℝ≥0) : ℝ) : ℂ) ^ (-(2 * Real.pi * Complex.I * x)) := by
  have htpos : (0 : ℝ) < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr t.ne_zero.bot_lt
  have htne : (((t : ℝ≥0) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
  rw [posRealChar_apply, Circle.coe_exp, Complex.cpow_def_of_ne_zero htne,
    ← Complex.ofReal_log htpos.le]
  congr 1
  push_cast
  ring

/-- `realFourierChar` is injective: distinct frequencies give distinct characters of
`Multiplicative ℝ`. -/
theorem realFourierChar_injective : Function.Injective realFourierChar := by
  intro x y hxy
  by_contra hne
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hne
  let u : ℝ := (2 * (x - y))⁻¹
  have h1 : realFourierChar x (Multiplicative.ofAdd u) =
      realFourierChar y (Multiplicative.ofAdd u) := by
    rw [hxy]
  simp only [realFourierChar_apply, toAdd_ofAdd] at h1
  have hdiff : Circle.exp (-2 * Real.pi * x * u - -2 * Real.pi * y * u) = 1 := by
    rw [Circle.exp_sub, h1, div_self']
  have hval : -2 * Real.pi * x * u - -2 * Real.pi * y * u = -Real.pi := by
    dsimp only [u]
    field_simp [hd]
    ring
  rw [hval, Circle.exp_neg, inv_eq_one] at hdiff
  exact Circle.exp_pi_ne_one hdiff

private theorem arg_mul_eq_add_of_abs_lt {z w : Circle}
    (hz : |Complex.arg (z : ℂ)| < Real.pi / 2)
    (hw : |Complex.arg (w : ℂ)| < Real.pi / 2) :
    Complex.arg ((z * w : Circle) : ℂ) = Complex.arg (z : ℂ) + Complex.arg (w : ℂ) := by
  rw [Circle.coe_mul]
  refine Complex.arg_mul (Circle.coe_ne_zero z) (Circle.coe_ne_zero w) ?_
  have hz' := abs_lt.mp hz
  have hw' := abs_lt.mp hw
  exact ⟨by linarith, by linarith⟩

/-- Every continuous character of `Multiplicative ℝ` is of the form `realFourierChar x` for a
unique `x : ℝ`. -/
theorem existsUnique_realFourierChar (χ : PontryaginDual (Multiplicative ℝ)) :
    ∃! x : ℝ, χ = realFourierChar x := by
  have hcont_at : ContinuousAt (fun u : ℝ ↦ χ (Multiplicative.ofAdd u)) 0 :=
    (map_continuous χ).continuousAt.comp continuous_ofAdd.continuousAt
  have h0_mem : χ (Multiplicative.ofAdd (0 : ℝ)) ∈ Circle.centeredArc (Real.pi / 2) := by
    have h1 : χ (Multiplicative.ofAdd (0 : ℝ)) = 1 := map_one χ
    rw [h1, Circle.mem_centeredArc (by linarith [Real.pi_pos])]
    simp [Real.pi_pos]
  have hnhds :
      {u : ℝ | χ (Multiplicative.ofAdd u) ∈ Circle.centeredArc (Real.pi / 2)} ∈ 𝓝 (0 : ℝ) :=
    hcont_at.preimage_mem_nhds ((Circle.isOpen_centeredArc (Real.pi / 2)).mem_nhds h0_mem)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  have harg_small : ∀ u : ℝ, |u| < δ →
      |Complex.arg (χ (Multiplicative.ofAdd u) : ℂ)| < Real.pi / 2 := by
    intro u hu
    have hmem : u ∈ Metric.ball (0 : ℝ) δ := by simpa [Metric.mem_ball, Real.dist_eq] using hu
    exact (Circle.mem_centeredArc (by linarith [Real.pi_pos])).mp (hδ_sub hmem)
  let t0 : ℝ := δ / 2
  have ht0_pos : 0 < t0 := by positivity
  let a : ℕ → ℝ := fun n ↦ t0 / (2 : ℝ) ^ n
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by dsimp only [a]; positivity
  have ha_lt : ∀ n, |a n| < δ := fun n ↦ by
    rw [abs_of_pos (ha_pos n)]
    dsimp only [a, t0]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
    have hle : δ / 2 / (2 : ℝ) ^ n ≤ δ / 2 := div_le_self (by positivity) hpow
    linarith
  have ha_double : ∀ n, a n = a (n + 1) + a (n + 1) := fun n ↦ by
    dsimp only [a]
    rw [pow_succ]
    ring
  have harg_step : ∀ n : ℕ,
      Complex.arg (χ (Multiplicative.ofAdd (a n)) : ℂ) =
        2 * Complex.arg (χ (Multiplicative.ofAdd (a (n + 1))) : ℂ) := by
    intro n
    have hmul : χ (Multiplicative.ofAdd (a n)) =
        χ (Multiplicative.ofAdd (a (n + 1))) * χ (Multiplicative.ofAdd (a (n + 1))) := by
      rw [ha_double n, ofAdd_add, map_mul]
    rw [hmul, arg_mul_eq_add_of_abs_lt (harg_small _ (ha_lt (n + 1)))
      (harg_small _ (ha_lt (n + 1))), two_mul]
  let c : ℝ := Complex.arg (χ (Multiplicative.ofAdd t0) : ℂ) / t0
  have harg_an : ∀ n : ℕ,
      Complex.arg (χ (Multiplicative.ofAdd (a n)) : ℂ) = c * a n := by
    intro n
    induction n with
    | zero =>
      dsimp only [a, c]
      simp [ht0_pos.ne']
    | succ n ih =>
      have hstep := harg_step n
      rw [ih] at hstep
      have ha_eq : a n = 2 * a (n + 1) := by rw [ha_double n, two_mul]
      rw [ha_eq] at hstep
      linarith
  let x : ℝ := -c / (2 * Real.pi)
  have hcoeff : -2 * Real.pi * x = c := by
    dsimp only [x]
    field_simp [Real.pi_ne_zero]
  have hmatch_an : ∀ n : ℕ,
      χ (Multiplicative.ofAdd (a n)) = realFourierChar x (Multiplicative.ofAdd (a n)) := by
    intro n
    rw [realFourierChar_apply, toAdd_ofAdd, hcoeff, ← harg_an n, Circle.exp_arg]
  let S : Subgroup (Multiplicative ℝ) :=
    χ.toMonoidHom.eqLocus (realFourierChar x).toMonoidHom
  have hSdense : Dense (S : Set (Multiplicative ℝ)) := by
    let _ : OrderTopology (Multiplicative ℝ) := inferInstanceAs (OrderTopology ℝ)
    apply S.dense_of_not_isolated_one
    intro ε hε
    have htend : Tendsto a atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
      have hmul := hpow.const_mul t0
      simpa only [mul_zero, a, div_eq_mul_inv, inv_pow] using hmul
    have hlt : ∀ᶠ n in atTop, a n < Multiplicative.toAdd ε :=
      (tendsto_order.1 htend).2 _ hε
    obtain ⟨n, hn⟩ := hlt.exists
    refine ⟨Multiplicative.ofAdd (a n), hmatch_an n, ha_pos n, hn⟩
  have heq : χ = realFourierChar x := by
    apply PontryaginDual.ext
    exact congrFun (Continuous.ext_on hSdense (map_continuous χ)
      (map_continuous (realFourierChar x)) fun _ ht ↦ ht)
  exact ⟨x, heq, fun y hy ↦ realFourierChar_injective (hy.symm.trans heq)⟩

/-- `realFourierChar : ℝ → PontryaginDual (Multiplicative ℝ)` is continuous. -/
@[fun_prop]
theorem continuous_realFourierChar : Continuous realFourierChar :=
  ContinuousMonoidHom.continuous_of_continuous_uncurry realFourierChar <|
    Circle.exp.continuous.comp
      (((continuous_const.mul continuous_fst).mul continuous_snd))

/-- Canonical topological group isomorphism
`PontryaginDual (Multiplicative ℝ) ≃ₜ* Multiplicative ℝ` inverse to `realFourierChar`. -/
def realDualMulEquiv : PontryaginDual (Multiplicative ℝ) ≃ₜ* Multiplicative ℝ where
  toFun χ := Multiplicative.ofAdd (existsUnique_realFourierChar χ).choose
  invFun x := realFourierChar (Multiplicative.toAdd x)
  left_inv χ := ((existsUnique_realFourierChar χ).choose_spec.1).symm
  right_inv x := by
    change Multiplicative.ofAdd
      (existsUnique_realFourierChar (realFourierChar (Multiplicative.toAdd x))).choose = x
    have h :=
      (existsUnique_realFourierChar (realFourierChar (Multiplicative.toAdd x))).choose_spec.1
    have heq := realFourierChar_injective h.symm
    rw [heq, ofAdd_toAdd]
  map_mul' χ ψ := by
    have hχ := (existsUnique_realFourierChar χ).choose_spec.1
    have hψ := (existsUnique_realFourierChar ψ).choose_spec.1
    have hprod : χ * ψ = realFourierChar
        ((existsUnique_realFourierChar χ).choose + (existsUnique_realFourierChar ψ).choose) := by
      rw [realFourierChar_add, ← hχ, ← hψ]
    have huniq := (existsUnique_realFourierChar (χ * ψ)).choose_spec.2
      ((existsUnique_realFourierChar χ).choose + (existsUnique_realFourierChar ψ).choose) hprod
    change Multiplicative.ofAdd (existsUnique_realFourierChar (χ * ψ)).choose =
      Multiplicative.ofAdd (existsUnique_realFourierChar χ).choose *
        Multiplicative.ofAdd (existsUnique_realFourierChar ψ).choose
    rw [← huniq, ofAdd_add]
  continuous_toFun := by
    let inv : PontryaginDual (Multiplicative ℝ) → ℝ :=
      fun χ ↦ (existsUnique_realFourierChar χ).choose
    have hspec : ∀ χ, χ = realFourierChar (inv χ) :=
      fun χ ↦ (existsUnique_realFourierChar χ).choose_spec.1
    have hinv_char : ∀ x : ℝ, inv (realFourierChar x) = x := fun x ↦
      realFourierChar_injective ((hspec (realFourierChar x)).symm)
    have hinv_mul : ∀ χ ψ, inv (χ * ψ) = inv χ + inv ψ := fun χ ψ ↦ by
      have h : χ * ψ = realFourierChar (inv χ + inv ψ) := by
        rw [realFourierChar_add, ← hspec χ, ← hspec ψ]
      rw [h, hinv_char]
    have hinv_inv : ∀ χ, inv χ⁻¹ = -inv χ := fun χ ↦ by
      have h : χ⁻¹ = realFourierChar (-inv χ) := by
        rw [realFourierChar_neg, ← hspec χ]
      rw [h, hinv_char]
    have hcont_one : ContinuousAt inv 1 := by
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have h1 : inv 1 = 0 := by
        have hzero : (1 : PontryaginDual (Multiplicative ℝ)) = realFourierChar 0 :=
          realFourierChar_zero.symm
        rw [hzero, hinv_char]
      rw [h1]
      let R : ℝ := 1 / ε
      have hR_pos : 0 < R := by positivity
      let K : Set (Multiplicative ℝ) := Multiplicative.ofAdd '' Icc 0 R
      have hK_comp : IsCompact K := isCompact_Icc.image continuous_ofAdd
      let U : Set (PontryaginDual (Multiplicative ℝ)) :=
        {χ | Set.MapsTo χ K (Circle.centeredArc (Real.pi / 2))}
      have hU_open : IsOpen U :=
        isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hK_comp
          (Circle.isOpen_centeredArc (Real.pi / 2)))
      have h1U : (1 : PontryaginDual (Multiplicative ℝ)) ∈ U := by
        intro u _
        rw [PontryaginDual.one_apply, Circle.mem_centeredArc (by linarith [Real.pi_pos])]
        simp [Real.pi_pos]
      filter_upwards [hU_open.mem_nhds h1U] with χ hχ
      rw [Real.dist_eq, sub_zero]
      by_contra hge
      push Not at hge
      have hx_pos : 0 < |inv χ| := hε.trans_le hge
      let u₀ : ℝ := 1 / (2 * |inv χ|)
      have hu₀_pos : 0 < u₀ := by positivity
      have hu₀_le : u₀ ≤ R := by
        dsimp only [u₀, R]
        have h1' : 1 / (2 * |inv χ|) ≤ 1 / (2 * ε) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have h2' : 1 / (2 * ε) ≤ 1 / ε :=
          one_div_le_one_div_of_le hε (by linarith)
        exact h1'.trans h2'
      have hu₀K : Multiplicative.ofAdd u₀ ∈ K := ⟨u₀, ⟨hu₀_pos.le, hu₀_le⟩, rfl⟩
      have hmem := hχ hu₀K
      rw [hspec χ, realFourierChar_apply, toAdd_ofAdd,
        Circle.mem_centeredArc (by linarith [Real.pi_pos])] at hmem
      have hangle : |-2 * Real.pi * inv χ * u₀| = Real.pi := by
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos,
          abs_of_pos hu₀_pos]
        dsimp only [u₀]
        field_simp [hx_pos.ne']
      have hexp_pi : Circle.exp Real.pi = -1 := by
        apply Circle.ext
        rw [Circle.coe_exp, Complex.exp_pi_mul_I]
        rfl
      have hval_eq : Circle.exp (-2 * Real.pi * inv χ * u₀) = -1 := by
        rcases eq_or_eq_neg_of_abs_eq hangle with hpos | hneg
        · rw [hpos, hexp_pi]
        · rw [hneg, Circle.exp_neg, hexp_pi, inv_neg, inv_one]
      rw [hval_eq] at hmem
      have harg_neg_one : Complex.arg ((-1 : Circle) : ℂ) = Real.pi := by
        change Complex.arg (-1 : ℂ) = Real.pi
        exact Complex.arg_neg_one
      rw [harg_neg_one, abs_of_pos Real.pi_pos] at hmem
      linarith [Real.pi_pos]
    have hcont_inv : Continuous inv := by
      rw [continuous_iff_continuousAt]
      intro χ₀
      have hshift : inv = (fun y : ℝ ↦ y + inv χ₀) ∘ inv ∘ (fun χ ↦ χ * χ₀⁻¹) := by
        funext χ
        simp only [Function.comp_apply, hinv_mul, hinv_inv]
        ring
      rw [hshift]
      refine (continuous_id.add continuous_const).continuousAt.comp ?_
      refine ContinuousAt.comp ?_ (continuous_id.mul continuous_const).continuousAt
      simpa only [mul_inv_cancel] using hcont_one
    exact continuous_ofAdd.comp hcont_inv
  continuous_invFun := continuous_realFourierChar.comp continuous_toAdd

@[simp, grind =]
theorem realDualMulEquiv_symm_apply (x : Multiplicative ℝ) :
    realDualMulEquiv.symm x = realFourierChar (Multiplicative.toAdd x) := rfl

@[simp, grind =]
theorem realDualMulEquiv_realFourierChar (x : ℝ) :
    realDualMulEquiv (realFourierChar x) = Multiplicative.ofAdd x :=
  realDualMulEquiv.apply_symm_apply (Multiplicative.ofAdd x)

@[simp, grind =]
theorem realFourierChar_toAdd_realDualMulEquiv (χ : PontryaginDual (Multiplicative ℝ)) :
    realFourierChar (Multiplicative.toAdd (realDualMulEquiv χ)) = χ :=
  realDualMulEquiv.symm_apply_apply χ

/-- Canonical homeomorphism `PontryaginDual (Multiplicative ℝ) ≃ₜ ℝ` inverse to
`realFourierChar`. -/
def realDualHomeo : PontryaginDual (Multiplicative ℝ) ≃ₜ ℝ where
  toFun χ := Multiplicative.toAdd (realDualMulEquiv χ)
  invFun x := realFourierChar x
  left_inv χ := realDualMulEquiv.symm_apply_apply χ
  right_inv x := by
    change Multiplicative.toAdd (realDualMulEquiv (realFourierChar x)) = x
    rw [realDualMulEquiv_realFourierChar, toAdd_ofAdd]
  continuous_toFun := continuous_toAdd.comp realDualMulEquiv.continuous
  continuous_invFun := continuous_realFourierChar

@[simp, grind =]
theorem realDualHomeo_apply (χ : PontryaginDual (Multiplicative ℝ)) :
    realDualHomeo χ = Multiplicative.toAdd (realDualMulEquiv χ) := rfl

@[simp, grind =]
theorem realDualHomeo_symm_apply (x : ℝ) :
    realDualHomeo.symm x = realFourierChar x := rfl

/-- `realDualHomeo` is left-inverse to `realFourierChar`. -/
@[grind =]
theorem realDualHomeo_realFourierChar (x : ℝ) :
    realDualHomeo (realFourierChar x) = x :=
  realDualHomeo.apply_symm_apply x

/-- `realFourierChar` is right-inverse to `realDualHomeo`. -/
@[grind =]
theorem realFourierChar_realDualHomeo (χ : PontryaginDual (Multiplicative ℝ)) :
    realFourierChar (realDualHomeo χ) = χ :=
  realDualHomeo.symm_apply_apply χ

/-- Canonical topological group isomorphism `PontryaginDual ℝ≥0ˣ ≃ₜ* Multiplicative ℝ` inverse to
`posRealChar`. -/
def posRealDualMulEquiv : PontryaginDual ℝ≥0ˣ ≃ₜ* Multiplicative ℝ where
  toFun χ :=
    realDualMulEquiv
      (PontryaginDual.map (posRealMulEquivReal.symm : Multiplicative ℝ →ₜ* ℝ≥0ˣ) χ)
  invFun x := posRealChar (Multiplicative.toAdd x)
  left_inv χ := by
    refine PontryaginDual.ext fun t ↦ ?_
    change realFourierChar (Multiplicative.toAdd (realDualMulEquiv
        (PontryaginDual.map (posRealMulEquivReal.symm : Multiplicative ℝ →ₜ* ℝ≥0ˣ) χ)))
      (posRealMulEquivReal t) = χ t
    rw [← realDualMulEquiv_symm_apply, realDualMulEquiv.symm_apply_apply]
    change χ (posRealMulEquivReal.symm (posRealMulEquivReal t)) = χ t
    rw [posRealMulEquivReal.symm_apply_apply]
  right_inv x := by
    have hmap :
        PontryaginDual.map (posRealMulEquivReal.symm : Multiplicative ℝ →ₜ* ℝ≥0ˣ)
          (posRealChar (Multiplicative.toAdd x)) =
          realFourierChar (Multiplicative.toAdd x) := by
      refine PontryaginDual.ext fun u ↦ ?_
      change realFourierChar (Multiplicative.toAdd x)
        (posRealMulEquivReal (posRealMulEquivReal.symm u)) = _
      rw [posRealMulEquivReal.apply_symm_apply]
    change realDualMulEquiv
      (PontryaginDual.map (posRealMulEquivReal.symm : Multiplicative ℝ →ₜ* ℝ≥0ˣ)
        (posRealChar (Multiplicative.toAdd x))) = x
    rw [hmap, realDualMulEquiv_realFourierChar, ofAdd_toAdd]
  map_mul' χ ψ := by
    rw [map_mul, map_mul]
  continuous_toFun :=
    realDualMulEquiv.continuous.comp
      (PontryaginDual.map (posRealMulEquivReal.symm : Multiplicative ℝ →ₜ* ℝ≥0ˣ)).continuous
  continuous_invFun :=
    (PontryaginDual.map (posRealMulEquivReal : ℝ≥0ˣ →ₜ* Multiplicative ℝ)).continuous.comp
      (continuous_realFourierChar.comp continuous_toAdd)

@[simp, grind =]
theorem posRealDualMulEquiv_symm_apply (x : Multiplicative ℝ) :
    posRealDualMulEquiv.symm x = posRealChar (Multiplicative.toAdd x) := rfl

@[simp, grind =]
theorem posRealDualMulEquiv_posRealChar (x : ℝ) :
    posRealDualMulEquiv (posRealChar x) = Multiplicative.ofAdd x :=
  posRealDualMulEquiv.apply_symm_apply (Multiplicative.ofAdd x)

@[simp, grind =]
theorem posRealChar_toAdd_posRealDualMulEquiv (χ : PontryaginDual ℝ≥0ˣ) :
    posRealChar (Multiplicative.toAdd (posRealDualMulEquiv χ)) = χ :=
  posRealDualMulEquiv.symm_apply_apply χ

/-- Canonical homeomorphism `PontryaginDual ℝ≥0ˣ ≃ₜ ℝ` inverse to `posRealChar`. -/
def posRealDualHomeo : PontryaginDual ℝ≥0ˣ ≃ₜ ℝ where
  toFun χ := Multiplicative.toAdd (posRealDualMulEquiv χ)
  invFun x := posRealChar x
  left_inv χ := posRealDualMulEquiv.symm_apply_apply χ
  right_inv x := by
    change Multiplicative.toAdd (posRealDualMulEquiv (posRealChar x)) = x
    rw [posRealDualMulEquiv_posRealChar, toAdd_ofAdd]
  continuous_toFun := continuous_toAdd.comp posRealDualMulEquiv.continuous
  continuous_invFun :=
    (PontryaginDual.map (posRealMulEquivReal : ℝ≥0ˣ →ₜ* Multiplicative ℝ)).continuous.comp
      continuous_realFourierChar

@[simp, grind =]
theorem posRealDualHomeo_apply (χ : PontryaginDual ℝ≥0ˣ) :
    posRealDualHomeo χ = Multiplicative.toAdd (posRealDualMulEquiv χ) := rfl

@[simp, grind =]
theorem posRealDualHomeo_symm_apply (x : ℝ) :
    posRealDualHomeo.symm x = posRealChar x := rfl

/-- `posRealDualHomeo` is left-inverse to `posRealChar`. -/
@[grind =]
theorem posRealDualHomeo_posRealChar (x : ℝ) :
    posRealDualHomeo (posRealChar x) = x :=
  posRealDualHomeo.apply_symm_apply x

/-- `posRealChar` is right-inverse to `posRealDualHomeo`. -/
@[grind =]
theorem posRealChar_posRealDualHomeo (χ : PontryaginDual ℝ≥0ˣ) :
    posRealChar (posRealDualHomeo χ) = χ :=
  posRealDualHomeo.symm_apply_apply χ

/-- `posRealChar : ℝ → PontryaginDual ℝ≥0ˣ` is continuous. -/
@[fun_prop]
theorem continuous_posRealChar : Continuous posRealChar :=
  posRealDualHomeo.symm.continuous

end RealDual

/-! ### Pontryagin dual splitting and canonical dual Haar measure of `ModulatedGroup G` -/

namespace ModulatedGroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

section DualSplitting

variable (M : ModulatedGroup G)

/-- Continuous homomorphism embedding `M.kerOne` into `G`. -/
def kerOneIncl : M.kerOne →ₜ* G where
  toFun k := (k : G)
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val

@[simp, grind =]
theorem kerOneIncl_apply (k : M.kerOne) : M.kerOneIncl k = (k : G) := rfl

/-- Continuous homomorphism `Multiplicative ℝ →ₜ* G` sending `ofAdd u ↦ M.expSection u`. -/
def expSectionHom : Multiplicative ℝ →ₜ* G where
  toFun u := M.expSection (Multiplicative.toAdd u)
  map_one' := M.expSection_zero
  map_mul' u v := M.expSection_add (Multiplicative.toAdd u) (Multiplicative.toAdd v)
  continuous_toFun := M.continuous_expSection.comp continuous_toAdd

@[simp, grind =]
theorem expSectionHom_apply (u : Multiplicative ℝ) :
    M.expSectionHom u = M.expSection (Multiplicative.toAdd u) := rfl

/-- Canonical topological group splitting
`PontryaginDual G ≃ₜ* PontryaginDual M.kerOne × Multiplicative ℝ` induced by `M.splitRealEquiv`. -/
def dualSplitEquiv :
    PontryaginDual G ≃ₜ* PontryaginDual M.kerOne × Multiplicative ℝ where
  toFun χ :=
    (PontryaginDual.map M.kerOneIncl χ,
      realDualMulEquiv (PontryaginDual.map M.expSectionHom χ))
  invFun p :=
    { toFun g := p.1 (M.splitRealEquiv g).1 * realFourierChar (Multiplicative.toAdd p.2)
        (M.splitRealEquiv g).2
      map_one' := by simp
      map_mul' g h := by
        simp only [map_mul, Prod.fst_mul, Prod.snd_mul]
        exact mul_mul_mul_comm _ _ _ _
      continuous_toFun :=
        ((map_continuous p.1).comp (continuous_fst.comp M.splitRealEquiv.continuous)).mul
          ((map_continuous (realFourierChar (Multiplicative.toAdd p.2))).comp
            (continuous_snd.comp M.splitRealEquiv.continuous)) }
  left_inv χ := by
    refine PontryaginDual.ext fun g ↦ ?_
    change χ ((M.splitRealEquiv g).1 : G) *
      realFourierChar (Multiplicative.toAdd
        (realDualMulEquiv (PontryaginDual.map M.expSectionHom χ)))
        (M.splitRealEquiv g).2 = χ g
    rw [← realDualMulEquiv_symm_apply, realDualMulEquiv.symm_apply_apply]
    change χ ((M.splitRealEquiv g).1 : G) *
      χ (M.expSection (Multiplicative.toAdd (M.splitRealEquiv g).2)) = χ g
    rw [← map_mul, ← M.splitRealEquiv_symm_apply, M.splitRealEquiv.symm_apply_apply]
  right_inv p := by
    rcases p with ⟨ω, x⟩
    refine Prod.ext ?_ ?_
    · refine PontryaginDual.ext fun k ↦ ?_
      change ω (M.splitRealEquiv (k : G)).1 *
        realFourierChar (Multiplicative.toAdd x) (M.splitRealEquiv (k : G)).2 = ω k
      have hk1 : (M.splitRealEquiv (k : G)).1 = k := by
        apply Subtype.ext
        rw [M.coe_splitRealEquiv_fst, M.mem_kerOne_iff.mp k.2, map_one, inv_one, mul_one]
      have hk2 : (M.splitRealEquiv (k : G)).2 = 1 := by
        rw [M.splitRealEquiv_snd, M.logMod_coe_kerOne]
        rfl
      rw [hk1, hk2, map_one, mul_one]
    · have hmap : PontryaginDual.map M.expSectionHom
          ({ toFun g := ω (M.splitRealEquiv g).1 * realFourierChar (Multiplicative.toAdd x)
                (M.splitRealEquiv g).2
             map_one' := by simp
             map_mul' g h := by
               simp only [map_mul, Prod.fst_mul, Prod.snd_mul]
               exact mul_mul_mul_comm _ _ _ _
             continuous_toFun :=
               ((map_continuous ω).comp (continuous_fst.comp M.splitRealEquiv.continuous)).mul
                 ((map_continuous (realFourierChar (Multiplicative.toAdd x))).comp
                   (continuous_snd.comp M.splitRealEquiv.continuous)) } : PontryaginDual G) =
          realFourierChar (Multiplicative.toAdd x) := by
        refine PontryaginDual.ext fun u ↦ ?_
        change ω (M.splitRealEquiv (M.expSection (Multiplicative.toAdd u))).1 *
          realFourierChar (Multiplicative.toAdd x)
            (M.splitRealEquiv (M.expSection (Multiplicative.toAdd u))).2 =
          realFourierChar (Multiplicative.toAdd x) u
        have hu1 : (M.splitRealEquiv (M.expSection (Multiplicative.toAdd u))).1 = 1 := by
          apply Subtype.ext
          rw [M.coe_splitRealEquiv_fst, M.expSection_def, M.moduleHom_sectionHom, mul_inv_cancel]
          rfl
        have hu2 : (M.splitRealEquiv (M.expSection (Multiplicative.toAdd u))).2 = u := by
          rw [M.splitRealEquiv_snd, M.logMod_expSection, ofAdd_toAdd]
        rw [hu1, hu2, map_one, one_mul]
      change realDualMulEquiv (PontryaginDual.map M.expSectionHom _) = x
      rw [hmap, realDualMulEquiv_realFourierChar, ofAdd_toAdd]
  map_mul' χ ψ := by
    refine Prod.ext rfl ?_
    change realDualMulEquiv (PontryaginDual.map M.expSectionHom (χ * ψ)) =
      realDualMulEquiv (PontryaginDual.map M.expSectionHom χ) *
        realDualMulEquiv (PontryaginDual.map M.expSectionHom ψ)
    rw [map_mul, map_mul]
  continuous_toFun :=
    (PontryaginDual.map M.kerOneIncl).continuous.prodMk
      (realDualMulEquiv.continuous.comp (PontryaginDual.map M.expSectionHom).continuous)
  continuous_invFun := by
    refine ContinuousMonoidHom.continuous_of_continuous_uncurry _ ?_
    have h1 : Continuous (fun q : (PontryaginDual M.kerOne × Multiplicative ℝ) × G ↦
        q.1.1 (M.splitRealEquiv q.2).1) := by
      have heval : Continuous (fun r : PontryaginDual M.kerOne × M.kerOne ↦ r.1 r.2) :=
        continuous_prod_of_discrete_left.mpr fun ω ↦ map_continuous ω
      exact heval.comp
        ((continuous_fst.comp continuous_fst).prodMk
          (continuous_fst.comp (M.splitRealEquiv.continuous.comp continuous_snd)))
    have h2 : Continuous (fun q : (PontryaginDual M.kerOne × Multiplicative ℝ) × G ↦
        realFourierChar (Multiplicative.toAdd q.1.2) (M.splitRealEquiv q.2).2) :=
      Circle.exp.continuous.comp
        ((continuous_const.mul (continuous_toAdd.comp (continuous_snd.comp continuous_fst))).mul
          (continuous_toAdd.comp
            (continuous_snd.comp (M.splitRealEquiv.continuous.comp continuous_snd))))
    exact h1.mul h2

/-- Canonical homeomorphism `PontryaginDual G ≃ₜ PontryaginDual M.kerOne × ℝ` induced by
`M.dualSplitEquiv`. -/
def dualSplitHomeo : PontryaginDual G ≃ₜ PontryaginDual M.kerOne × ℝ where
  toFun χ := ((M.dualSplitEquiv χ).1, Multiplicative.toAdd (M.dualSplitEquiv χ).2)
  invFun p := M.dualSplitEquiv.symm (p.1, Multiplicative.ofAdd p.2)
  left_inv χ := by
    change M.dualSplitEquiv.symm ((M.dualSplitEquiv χ).1,
      Multiplicative.ofAdd (Multiplicative.toAdd (M.dualSplitEquiv χ).2)) = χ
    rw [ofAdd_toAdd]
    exact M.dualSplitEquiv.symm_apply_apply χ
  right_inv p := by
    rcases p with ⟨ω, x⟩
    change ((M.dualSplitEquiv (M.dualSplitEquiv.symm (ω, Multiplicative.ofAdd x))).1,
      Multiplicative.toAdd
        (M.dualSplitEquiv (M.dualSplitEquiv.symm (ω, Multiplicative.ofAdd x))).2) = (ω, x)
    rw [M.dualSplitEquiv.apply_symm_apply, toAdd_ofAdd]
  continuous_toFun :=
    (continuous_fst.comp M.dualSplitEquiv.continuous).prodMk
      (continuous_toAdd.comp (continuous_snd.comp M.dualSplitEquiv.continuous))
  continuous_invFun :=
    M.dualSplitEquiv.symm.continuous.comp
      (continuous_fst.prodMk (continuous_ofAdd.comp continuous_snd))

@[simp, grind =]
theorem dualSplitHomeo_fst (χ : PontryaginDual G) :
    (M.dualSplitHomeo χ).1 = (M.dualSplitEquiv χ).1 := rfl

@[simp, grind =]
theorem dualSplitHomeo_snd (χ : PontryaginDual G) :
    (M.dualSplitHomeo χ).2 = Multiplicative.toAdd (M.dualSplitEquiv χ).2 := rfl

@[simp, grind =]
theorem dualSplitEquiv_symm_apply_apply (p : PontryaginDual M.kerOne × Multiplicative ℝ) (g : G) :
    M.dualSplitEquiv.symm p g =
      p.1 (M.splitRealHomeo g).1 *
        Circle.exp (-2 * Real.pi * Multiplicative.toAdd p.2 * M.logMod g) := by
  change p.1 (M.splitRealEquiv g).1 *
    realFourierChar (Multiplicative.toAdd p.2) (M.splitRealEquiv g).2 = _
  rw [M.splitRealEquiv_snd, realFourierChar_apply, toAdd_ofAdd]
  rfl

@[simp, grind =]
theorem dualSplitHomeo_symm_apply_apply (p : PontryaginDual M.kerOne × ℝ) (g : G) :
    M.dualSplitHomeo.symm p g =
      p.1 (M.splitRealHomeo g).1 * Circle.exp (-2 * Real.pi * p.2 * M.logMod g) := by
  change M.dualSplitEquiv.symm (p.1, Multiplicative.ofAdd p.2) g = _
  rw [M.dualSplitEquiv_symm_apply_apply, toAdd_ofAdd]

/-- The first component `ω = (M.dualSplitHomeo χ).1` is the restriction of `χ` to `M.kerOne`. -/
@[grind =]
theorem dualSplitHomeo_fst_apply (χ : PontryaginDual G) (g₀ : M.kerOne) :
    (M.dualSplitHomeo χ).1 g₀ = χ (g₀ : G) := rfl

/-- On the section `M.sectionHom`, a character `χ : PontryaginDual G` evaluates to
`posRealChar (M.dualSplitHomeo χ).2`. -/
theorem apply_sectionHom_eq_posRealChar (χ : PontryaginDual G) (t : ℝ≥0ˣ) :
    χ (M.sectionHom t) = posRealChar (M.dualSplitHomeo χ).2 t := by
  have hre : χ = M.dualSplitHomeo.symm (M.dualSplitHomeo χ) :=
    (M.dualSplitHomeo.symm_apply_apply χ).symm
  conv_lhs => rw [hre]
  rw [M.dualSplitHomeo_symm_apply_apply]
  have hfst : (M.splitRealHomeo (M.sectionHom t)).1 = 1 := by
    apply Subtype.ext
    rw [M.coe_splitRealHomeo_fst, M.moduleHom_sectionHom, mul_inv_cancel]
    rfl
  rw [hfst, map_one, one_mul, M.logMod_sectionHom, posRealChar_apply]

/-- Uniqueness of the real frequency coordinate `(M.dualSplitHomeo χ).2` from values on
`M.sectionHom`. -/
theorem dualSplitHomeo_snd_eq_iff (χ : PontryaginDual G) (x : ℝ) :
    (M.dualSplitHomeo χ).2 = x ↔ ∀ t : ℝ≥0ˣ, χ (M.sectionHom t) = posRealChar x t := by
  constructor
  · rintro rfl t
    exact M.apply_sectionHom_eq_posRealChar χ t
  · intro h
    have heq : posRealChar (M.dualSplitHomeo χ).2 = posRealChar x := by
      ext t
      rw [← M.apply_sectionHom_eq_posRealChar χ t, h t]
    have hmap := congrArg posRealDualHomeo heq
    simpa only [posRealDualHomeo_posRealChar] using hmap

/-- On the exponential section `M.expSection`, `(χ (M.expSection u) : ℂ)` equals
`Complex.exp (-2 * π * I * x * u)` where `x = (M.dualSplitHomeo χ).2`. -/
theorem coe_apply_expSection (χ : PontryaginDual G) (u : ℝ) :
    (χ (M.expSection u) : ℂ) =
      Complex.exp (-2 * Real.pi * Complex.I * (M.dualSplitHomeo χ).2 * u) := by
  rw [M.expSection_def, M.apply_sectionHom_eq_posRealChar, posRealChar_apply,
    log_coe_expPosReal, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- Explicit character factorization on `G` matching (9.1.2.11):
`(χ g : ℂ) = ((M.dualSplitHomeo χ).1 (M.splitRealHomeo g).1 : ℂ) * exp(-2π i x log |g|_G)`. -/
theorem coe_apply_eq_mul_cexp (χ : PontryaginDual G) (g : G) :
    (χ g : ℂ) =
      ((M.dualSplitHomeo χ).1 (M.splitRealHomeo g).1 : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (M.dualSplitHomeo χ).2 * M.logMod g) := by
  have hre : χ = M.dualSplitHomeo.symm (M.dualSplitHomeo χ) :=
    (M.dualSplitHomeo.symm_apply_apply χ).symm
  conv_lhs => rw [hre]
  rw [M.dualSplitHomeo_symm_apply_apply, Circle.coe_mul, Circle.coe_exp]
  congr 2
  push_cast
  ring

/-- When `G` is second-countable, the discrete Pontryagin dual `PontryaginDual M.kerOne` of the
compact kernel `G¹` is countable. -/
theorem countable_pontryaginDual_kerOne [SecondCountableTopology G] :
    Countable (PontryaginDual M.kerOne) := by
  have _ : SecondCountableTopology M.kerOne :=
    TopologicalSpace.secondCountableTopology_induced M.kerOne G Subtype.val
  have _ : PolishSpace (PontryaginDual M.kerOne) := TauCeti.instPolishSpacePontryaginDual
  exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance

end DualSplitting

/-! ### Canonical dual Haar measure and disintegration -/

section DualHaar

/-- The Borel/discrete `MeasurableSpace` on `PontryaginDual M.kerOne` (which equals `⊤` because
`PontryaginDual M.kerOne` has the discrete topology). -/
@[instance_reducible]
def kerOneDualMeasurableSpace (M : ModulatedGroup G) :
    MeasurableSpace (PontryaginDual M.kerOne) :=
  borel (PontryaginDual M.kerOne)

/-- `kerOneDualMeasurableSpace` equals the discrete `⊤` σ-algebra. -/
theorem kerOneDualMeasurableSpace_eq_top (M : ModulatedGroup G) :
    M.kerOneDualMeasurableSpace = ⊤ :=
  borel_eq_top_of_discrete

/-- `kerOneDualMeasurableSpace` is a `BorelSpace`. -/
theorem borelSpace_kerOneDual (M : ModulatedGroup G) :
    @BorelSpace (PontryaginDual M.kerOne) _ M.kerOneDualMeasurableSpace :=
  @BorelSpace.mk _ _ M.kerOneDualMeasurableSpace rfl

/-- The canonical product measure `Measure.count.prod volume` on `PontryaginDual M.kerOne × ℝ`
(equipped with `M.kerOneDualMeasurableSpace` on the discrete factor). -/
def dualProdMeasure (M : ModulatedGroup G) :
    @Measure (PontryaginDual M.kerOne × ℝ)
      (@Prod.instMeasurableSpace _ _ M.kerOneDualMeasurableSpace inferInstance) :=
  @Measure.prod _ _ M.kerOneDualMeasurableSpace inferInstance
    (@Measure.count _ M.kerOneDualMeasurableSpace) (volume : Measure ℝ)

/-- Definitional unfolding of `dualProdMeasure`. -/
theorem dualProdMeasure_def (M : ModulatedGroup G) :
    M.dualProdMeasure =
      @Measure.prod _ _ M.kerOneDualMeasurableSpace inferInstance
        (@Measure.count _ M.kerOneDualMeasurableSpace) (volume : Measure ℝ) := rfl

private theorem measurableSingletonClass_kerOneDual (M : ModulatedGroup G) :
    @MeasurableSingletonClass (PontryaginDual M.kerOne) M.kerOneDualMeasurableSpace := by
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  have _ : BorelSpace (PontryaginDual M.kerOne) := M.borelSpace_kerOneDual
  exact ⟨fun x ↦ isClosed_singleton.measurableSet⟩

/-- The canonical dual Haar measure on `PontryaginDual G`, defined as the pushforward along
`M.dualSplitHomeo.symm` of `Measure.count × volume` on `PontryaginDual M.kerOne × ℝ`. -/
def dualHaar [MeasurableSpace (PontryaginDual G)] (M : ModulatedGroup G) :
    Measure (PontryaginDual G) :=
  @Measure.map _ _ (@Prod.instMeasurableSpace _ _ M.kerOneDualMeasurableSpace inferInstance)
    _ M.dualSplitHomeo.symm M.dualProdMeasure

/-- Definitional unfolding of `dualHaar`. -/
theorem dualHaar_def [MeasurableSpace (PontryaginDual G)] (M : ModulatedGroup G) :
    M.dualHaar =
      @Measure.map _ _ (@Prod.instMeasurableSpace _ _ M.kerOneDualMeasurableSpace inferInstance)
        _ M.dualSplitHomeo.symm M.dualProdMeasure := rfl

variable [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
variable (M : ModulatedGroup G)

omit [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
private theorem borelSpace_kerOneDual_prod_real [SecondCountableTopology G] :
    @BorelSpace (PontryaginDual M.kerOne × ℝ) _
      (@Prod.instMeasurableSpace _ _ M.kerOneDualMeasurableSpace inferInstance) := by
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  have _ : BorelSpace (PontryaginDual M.kerOne) := M.borelSpace_kerOneDual
  have _ : Countable (PontryaginDual M.kerOne) := M.countable_pontryaginDual_kerOne
  have _ : SecondCountableTopology (PontryaginDual M.kerOne) := inferInstance
  exact Prod.borelSpace

private theorem measurable_dualSplitHomeo [SecondCountableTopology G] :
    @Measurable _ _ _ (@Prod.instMeasurableSpace _ _ M.kerOneDualMeasurableSpace inferInstance)
      M.dualSplitHomeo := by
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  have _ : BorelSpace (PontryaginDual M.kerOne × ℝ) := M.borelSpace_kerOneDual_prod_real
  exact M.dualSplitHomeo.continuous.measurable

private theorem measurable_dualSplitHomeo_symm [SecondCountableTopology G] :
    @Measurable _ _ (@Prod.instMeasurableSpace _ _ M.kerOneDualMeasurableSpace inferInstance) _
      M.dualSplitHomeo.symm := by
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  have _ : BorelSpace (PontryaginDual M.kerOne × ℝ) := M.borelSpace_kerOneDual_prod_real
  exact M.dualSplitHomeo.symm.continuous.measurable

/-- `dualSplitHomeo.symm` is measure-preserving from `(PontryaginDual M.kerOne × ℝ, count × volume)`
to `(PontryaginDual G, M.dualHaar)`. -/
theorem measurePreserving_dualSplitHomeo_symm [SecondCountableTopology G] :
    @MeasurePreserving _ _
      (@Prod.instMeasurableSpace _ _ M.kerOneDualMeasurableSpace inferInstance) _
      M.dualSplitHomeo.symm M.dualProdMeasure M.dualHaar := by
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  exact ⟨M.measurable_dualSplitHomeo_symm, rfl⟩

/-- `dualSplitHomeo` is measure-preserving from `(PontryaginDual G, M.dualHaar)` to
`(PontryaginDual M.kerOne × ℝ, count × volume)`. -/
theorem measurePreserving_dualSplitHomeo [SecondCountableTopology G] :
    @MeasurePreserving _ _ _
      (@Prod.instMeasurableSpace _ _ M.kerOneDualMeasurableSpace inferInstance)
      M.dualSplitHomeo M.dualHaar M.dualProdMeasure := by
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  refine ⟨M.measurable_dualSplitHomeo, ?_⟩
  rw [M.dualHaar_def,
    Measure.map_map M.measurable_dualSplitHomeo M.measurable_dualSplitHomeo_symm]
  have hcomp : (M.dualSplitHomeo : PontryaginDual G → PontryaginDual M.kerOne × ℝ) ∘
      M.dualSplitHomeo.symm = id := by
    funext p
    exact M.dualSplitHomeo.apply_symm_apply p
  rw [hcomp, Measure.map_id]

omit [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
private theorem isHaarMeasure_count_kerOneDual :
    let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
    (Measure.count : Measure (PontryaginDual M.kerOne)).IsHaarMeasure := by
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  have _ : BorelSpace (PontryaginDual M.kerOne) := M.borelSpace_kerOneDual
  have _ : MeasurableSingletonClass (PontryaginDual M.kerOne) :=
    M.measurableSingletonClass_kerOneDual
  refine
    { map_mul_left_eq_self := fun ω ↦ by
        ext s hs
        rw [Measure.map_apply (continuous_const_mul ω).measurable hs]
        have himg : (ω * ·) '' ((ω * ·) ⁻¹' s) = s := by
          ext y
          simp only [Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨ω⁻¹ * y, by simp [hy], by simp⟩⟩
        have hcount := Measure.count_injective_image (mul_right_injective ω) ((ω * ·) ⁻¹' s)
        rw [himg] at hcount
        exact hcount.symm
      lt_top_of_isCompact := fun K hK ↦
        (Measure.count_apply_lt_top (s := K)).mpr hK.finite_of_discrete
      open_pos := fun U _ hne ↦ by
        obtain ⟨ω, hω⟩ := hne
        have hle : (1 : ℝ≥0∞) ≤ Measure.count U := by
          rw [← Measure.count_singleton ω]
          exact measure_mono (Set.singleton_subset_iff.mpr hω)
        exact (zero_lt_one.trans_le hle).ne' }

/-- `M.dualHaar` is a Haar measure on `PontryaginDual G` (under `[SecondCountableTopology G]`). -/
instance isHaarMeasure_dualHaar [SecondCountableTopology G] : M.dualHaar.IsHaarMeasure := by
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  have _ : BorelSpace (PontryaginDual M.kerOne) := M.borelSpace_kerOneDual
  have _ : Countable (PontryaginDual M.kerOne) := M.countable_pontryaginDual_kerOne
  have _ : SecondCountableTopology (PontryaginDual M.kerOne) := inferInstance
  have _ : (Measure.count : Measure (PontryaginDual M.kerOne)).IsHaarMeasure :=
    M.isHaarMeasure_count_kerOneDual
  let ν : Measure (Multiplicative ℝ) := (volume : Measure ℝ)
  have _ : ν.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative (volume : Measure ℝ)
  have _ : SigmaFinite ν := (inferInstance : SigmaFinite (volume : Measure ℝ))
  have _ : BorelSpace (PontryaginDual M.kerOne × Multiplicative ℝ) := Prod.borelSpace
  have hprod : M.dualHaar =
      ((Measure.count : Measure (PontryaginDual M.kerOne)).prod ν).map M.dualSplitEquiv.symm := by
    rw [M.dualHaar_def, M.dualProdMeasure_def]
    rfl
  rw [hprod]
  have _ : ((Measure.count : Measure (PontryaginDual M.kerOne)).prod ν).IsHaarMeasure :=
    Measure.prod.instIsHaarMeasure (Measure.count : Measure (PontryaginDual M.kerOne)) ν
  exact M.dualSplitEquiv.symm.isHaarMeasure_map
    ((Measure.count : Measure (PontryaginDual M.kerOne)).prod ν)

/-- `M.dualHaar` is σ-finite when `G` is second-countable. -/
instance sigmaFinite_dualHaar [SecondCountableTopology G] : SigmaFinite M.dualHaar := by
  have _ : PolishSpace (PontryaginDual G) := TauCeti.instPolishSpacePontryaginDual
  have _ : SecondCountableTopology (PontryaginDual G) := inferInstance
  infer_instance

/-- Disintegration of Lebesgue (`lintegral`) integrals against `M.dualHaar` into a countable sum
over `PontryaginDual M.kerOne` of Lebesgue integrals over `ℝ`. -/
theorem lintegral_dualHaar [SecondCountableTopology G]
    {F : PontryaginDual G → ℝ≥0∞} (hF : AEMeasurable F M.dualHaar) :
    ∫⁻ χ, F χ ∂M.dualHaar =
      ∑' ω : PontryaginDual M.kerOne, ∫⁻ x : ℝ, F (M.dualSplitHomeo.symm (ω, x)) := by
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  have _ : BorelSpace (PontryaginDual M.kerOne) := M.borelSpace_kerOneDual
  have _ : MeasurableSingletonClass (PontryaginDual M.kerOne) :=
    M.measurableSingletonClass_kerOneDual
  have _ : Countable (PontryaginDual M.kerOne) := M.countable_pontryaginDual_kerOne
  have _ : SigmaFinite (Measure.count : Measure (PontryaginDual M.kerOne)) := inferInstance
  have hmeas : AEMeasurable (fun p : PontryaginDual M.kerOne × ℝ ↦ F (M.dualSplitHomeo.symm p))
      M.dualProdMeasure :=
    hF.comp_quasiMeasurePreserving M.measurePreserving_dualSplitHomeo_symm.quasiMeasurePreserving
  rw [M.dualHaar_def, lintegral_map' hF M.measurable_dualSplitHomeo_symm.aemeasurable]
  change ∫⁻ p : PontryaginDual M.kerOne × ℝ, F (M.dualSplitHomeo.symm p)
    ∂((Measure.count : Measure (PontryaginDual M.kerOne)).prod (volume : Measure ℝ)) = _
  rw [lintegral_prod _ hmeas, lintegral_count]

/-- Disintegration of Bochner integrals against `M.dualHaar` into a countable sum over
`PontryaginDual M.kerOne` of real Bochner integrals. -/
theorem integral_dualHaar [SecondCountableTopology G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : PontryaginDual G → E} (hF : Integrable F M.dualHaar) :
    ∫ χ, F χ ∂M.dualHaar =
      ∑' ω : PontryaginDual M.kerOne, ∫ x : ℝ, F (M.dualSplitHomeo.symm (ω, x)) := by
  let _ : MeasurableSpace (PontryaginDual M.kerOne) := M.kerOneDualMeasurableSpace
  have _ : BorelSpace (PontryaginDual M.kerOne) := M.borelSpace_kerOneDual
  have _ : MeasurableSingletonClass (PontryaginDual M.kerOne) :=
    M.measurableSingletonClass_kerOneDual
  have _ : Countable (PontryaginDual M.kerOne) := M.countable_pontryaginDual_kerOne
  have _ : SigmaFinite (Measure.count : Measure (PontryaginDual M.kerOne)) := inferInstance
  have hFprod : Integrable (fun p : PontryaginDual M.kerOne × ℝ ↦ F (M.dualSplitHomeo.symm p))
      ((Measure.count : Measure (PontryaginDual M.kerOne)).prod (volume : Measure ℝ)) :=
    M.measurePreserving_dualSplitHomeo_symm.integrable_comp_of_integrable hF
  rw [M.dualHaar_def,
    integral_map M.measurable_dualSplitHomeo_symm.aemeasurable hF.aestronglyMeasurable]
  change ∫ p : PontryaginDual M.kerOne × ℝ, F (M.dualSplitHomeo.symm p)
    ∂((Measure.count : Measure (PontryaginDual M.kerOne)).prod (volume : Measure ℝ)) = _
  rw [integral_prod _ hFprod, integral_countable hFprod.integral_prod_left]
  refine tsum_congr fun ω ↦ ?_
  have hcount : (Measure.count : Measure (PontryaginDual M.kerOne)).real {ω} = 1 :=
    count_real_singleton ω
  rw [hcount, one_smul]

end DualHaar

end ModulatedGroup

end HarmonicAnalysis
