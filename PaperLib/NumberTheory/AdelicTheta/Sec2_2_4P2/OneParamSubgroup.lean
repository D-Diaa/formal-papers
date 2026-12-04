module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Continuous One-Parameter Subgroups of the Idele Group

This file develops the structure theory and differential calculus of continuous one-parameter
subgroups `γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F` of the idele group of a number field `F`.

Every continuous homomorphism from `ℝ≥0ˣ` to `IdeleGroup (𝓞 F) F` is trivial at every finite place,
because `ℝ≥0ˣ` is connected (homeomorphic to `ℝ` via `exp`/`log`) while each finite completion
`v.adicCompletion F` is a nonarchimedean local field and hence totally disconnected. At the
archimedean places, composing with `InfiniteAdeleRing.homeomorphMixedSpace F` yields a family of
continuous real/complex multiplicative homomorphisms; the interval-integral smoothing trick shows
that every continuous homomorphism `(ℝ, +) → (𝕜, *)` (`𝕜 = ℝ` or `ℂ`) is an exponential
`s ↦ exp (a * s)`. Consequently, `γ` is smooth on `(0, ∞)` in the Minkowski mixed space with a
canonical Lie generator `oneParamGenerator γ`, and its idele norm is a pure power function
`t ↦ t ^ normExponent γ`.

## Main declarations

* `TauCeti.GlobalNumberFields.mkPos`: constructs a positive real unit in `ℝ≥0ˣ`.
* `TauCeti.GlobalNumberFields.posRealExpHomeomorph`: the homeomorphism `ℝ ≃ₜ ℝ≥0ˣ` given by
  `Real.exp` and `Real.log`.
* `TauCeti.GlobalNumberFields.connectedSpace_nnrealUnits`: connectedness of `ℝ≥0ˣ`.
* `TauCeti.GlobalNumberFields.exists_eq_exp_mul_of_continuous_add_mul_real`,
  `TauCeti.GlobalNumberFields.exists_eq_exp_mul_of_continuous_add_mul_complex`: automatic
  smoothness and exponential classification of continuous homomorphisms `(ℝ, +) → (𝕜, *)`.
* `TauCeti.GlobalNumberFields.exists_eq_rpow_of_continuousMonoidHom_nnrealUnits`: every continuous
  endomorphism of `ℝ≥0ˣ` is a real power map.
* `TauCeti.GlobalNumberFields.ideleFiniteCoord_oneParamSubgroup_eq_one`,
  `TauCeti.GlobalNumberFields.toFiniteIdele_oneParamSubgroup_eq_one`,
  `TauCeti.GlobalNumberFields.snd_coe_oneParamSubgroup_eq_one`: triviality of finite-place
  components of continuous one-parameter subgroups of the idele group.
* `TauCeti.GlobalNumberFields.mixedOneParamVal`,
  `TauCeti.GlobalNumberFields.mixedOneParamCurve`,
  `TauCeti.GlobalNumberFields.oneParamGenerator`: the archimedean mixed-space trajectory, its
  real-line extension, and its Lie generator.
* `TauCeti.GlobalNumberFields.mixedOneParamVal_fst_eq_exp`,
  `TauCeti.GlobalNumberFields.mixedOneParamVal_snd_eq_exp`,
  `TauCeti.GlobalNumberFields.contDiffOn_mixedOneParamCurve`,
  `TauCeti.GlobalNumberFields.hasDerivAt_mixedOneParamCurve`,
  `TauCeti.GlobalNumberFields.hasDerivAt_mixedOneParamCurve_one`,
  `TauCeti.GlobalNumberFields.hasDerivAt_mixedOneParamCurve_mul`,
  `TauCeti.GlobalNumberFields.hasDerivAt_mixedOneParamCurve_mul_one`,
  `TauCeti.GlobalNumberFields.oneParamGenerator_eq_deriv`: exponential representation, smoothness,
  and derivative formulas in mixed space.
* `TauCeti.GlobalNumberFields.normExponent`,
  `TauCeti.GlobalNumberFields.coe_ideleNorm_oneParamSubgroup`,
  `TauCeti.GlobalNumberFields.hasDerivAt_inv_coe_ideleNorm_oneParamSubgroup_one`,
  `TauCeti.GlobalNumberFields.normExponent_eq_zero_iff`,
  `TauCeti.GlobalNumberFields.normExponent_ideleNormSection`,
  `TauCeti.GlobalNumberFields.normExponent_one`: the idele-norm exponent and its derivative and
  section evaluations.

## Source correspondence

Self-contained reusable number-field infrastructure for continuous one-parameter subgroups of the
idele group.
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped NNReal NumberField

namespace TauCeti.GlobalNumberFields

attribute [local instance] Classical.propDecidable

/-! ### Positive real units and connectedness -/

/-- Construct a unit of `ℝ≥0` from a strictly positive real number `r`. -/
def mkPos (r : ℝ) (hr : 0 < r) : ℝ≥0ˣ :=
  Units.mk0 ⟨r, hr.le⟩ (by intro h; exact hr.ne' (congrArg Subtype.val h))

/-- Definitional unfolding of `mkPos`. -/
theorem mkPos_def (r : ℝ) (hr : 0 < r) :
    mkPos r hr = Units.mk0 ⟨r, hr.le⟩ (by intro h; exact hr.ne' (congrArg Subtype.val h)) := by
  rfl

/-- Coercing `mkPos r hr` to `ℝ` recovers `r`. -/
@[simp, grind =]
theorem coe_mkPos (r : ℝ) (hr : 0 < r) : ((mkPos r hr : ℝ≥0) : ℝ) = r := by
  rfl

/-- `mkPos 1 zero_lt_one` is the identity unit `1 : ℝ≥0ˣ`. -/
@[simp, grind =]
theorem mkPos_one : mkPos 1 zero_lt_one = 1 :=
  Units.ext <| NNReal.eq <| coe_mkPos 1 zero_lt_one

/-- `mkPos` sends products of positive reals to products in `ℝ≥0ˣ`. -/
@[simp, grind =]
theorem mkPos_mul {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    mkPos (r * s) (mul_pos hr hs) = mkPos r hr * mkPos s hs :=
  Units.ext <| NNReal.eq <| by simp [coe_mkPos]

/-- `mkPos` sends inverses of positive reals to inverses in `ℝ≥0ˣ`. -/
@[simp, grind =]
theorem mkPos_inv {r : ℝ} (hr : 0 < r) :
    mkPos r⁻¹ (inv_pos.mpr hr) = (mkPos r hr)⁻¹ := by
  refine Units.ext <| NNReal.eq ?_
  rw [coe_mkPos, Units.val_inv_eq_inv_val, NNReal.coe_inv, coe_mkPos]

/-- Rewrapping the positive real coercion of `t : ℝ≥0ˣ` via `mkPos` recovers `t`. -/
@[simp, grind =]
theorem mkPos_coe (t : ℝ≥0ˣ) (ht : 0 < ((t : ℝ≥0) : ℝ)) :
    mkPos ((t : ℝ≥0) : ℝ) ht = t :=
  Units.ext <| NNReal.eq <| coe_mkPos _ ht

/-- The positive real coercion of a unit `t : ℝ≥0ˣ` is strictly positive. -/
private lemma coe_nnrealUnits_pos (t : ℝ≥0ˣ) : 0 < ((t : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr t.ne_zero)

/-- The homeomorphism `ℝ ≃ₜ ℝ≥0ˣ` sending `s ↦ exp s` with inverse `t ↦ log t`. -/
def posRealExpHomeomorph : ℝ ≃ₜ ℝ≥0ˣ where
  toFun s := mkPos (Real.exp s) (Real.exp_pos s)
  invFun t := Real.log ((t : ℝ≥0) : ℝ)
  left_inv s := by simp [Real.log_exp]
  right_inv t := by
    refine Units.ext <| NNReal.eq ?_
    simp [Real.exp_log (coe_nnrealUnits_pos t)]
  continuous_toFun := by
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · refine (continuous_real_toNNReal.comp Real.continuous_exp).congr fun s ↦ NNReal.eq ?_
      change ((Real.exp s).toNNReal : ℝ) = ((mkPos (Real.exp s) (Real.exp_pos s) : ℝ≥0) : ℝ)
      rw [coe_mkPos, Real.coe_toNNReal _ (Real.exp_pos s).le]
    · refine (continuous_real_toNNReal.comp (Real.continuous_exp.comp continuous_neg)).congr
        fun s ↦ NNReal.eq ?_
      change ((Real.exp (-s)).toNNReal : ℝ) =
        (((mkPos (Real.exp s) (Real.exp_pos s))⁻¹ : ℝ≥0ˣ) : ℝ≥0)
      rw [← mkPos_inv (Real.exp_pos s), coe_mkPos, Real.exp_neg,
        Real.coe_toNNReal _ (inv_nonneg.mpr (Real.exp_pos s).le)]
  continuous_invFun :=
    Real.continuousOn_log.comp_continuous (NNReal.continuous_coe.comp Units.continuous_val)
      fun t ↦ (coe_nnrealUnits_pos t).ne'

/-- Definitional evaluation of `posRealExpHomeomorph`. -/
theorem posRealExpHomeomorph_def (s : ℝ) :
    posRealExpHomeomorph s = mkPos (Real.exp s) (Real.exp_pos s) := by
  rfl

/-- Applying `posRealExpHomeomorph` yields `mkPos (Real.exp s) (Real.exp_pos s)`. -/
@[simp, grind =]
theorem posRealExpHomeomorph_apply (s : ℝ) :
    posRealExpHomeomorph s = mkPos (Real.exp s) (Real.exp_pos s) := by
  rfl

/-- Applying `posRealExpHomeomorph.symm` yields `Real.log ((t : ℝ≥0) : ℝ)`. -/
@[simp, grind =]
theorem posRealExpHomeomorph_symm_apply (t : ℝ≥0ˣ) :
    posRealExpHomeomorph.symm t = Real.log ((t : ℝ≥0) : ℝ) := by
  rfl

/-- Coercing `posRealExpHomeomorph s` to `ℝ` yields `Real.exp s`. -/
theorem coe_posRealExpHomeomorph (s : ℝ) :
    ((posRealExpHomeomorph s : ℝ≥0) : ℝ) = Real.exp s := by
  rw [posRealExpHomeomorph_apply, coe_mkPos]

/-- The positive real units `ℝ≥0ˣ` form a connected topological space. -/
theorem connectedSpace_nnrealUnits : ConnectedSpace ℝ≥0ˣ :=
  posRealExpHomeomorph.connectedSpace_iff.mp inferInstance

/-! ### Automatic smoothness and exponential classification -/

/-- Interval-integral smoothing for a continuous homomorphism `(ℝ, +) → (𝕜, *)` (`𝕜 = ℝ` or `ℂ`):
every such map is differentiable everywhere with derivative proportional to itself. -/
private lemma exists_hasDerivAt_mul_of_continuous_add_mul
    {𝕜 : Type*} [RCLike 𝕜] {φ : ℝ → 𝕜} (h0 : φ 0 = 1)
    (hmul : ∀ s t : ℝ, φ (s + t) = φ s * φ t) (hcont : Continuous φ) :
    ∃ a : 𝕜, ∀ s : ℝ, HasDerivAt φ (a * φ s) s := by
  -- Choose `δ > 0` such that `‖φ u - 1‖ ≤ 1 / 2` for `u ∈ [0, δ / 2]`.
  have hnhds : Metric.closedBall (1 : 𝕜) (1 / 2 : ℝ) ∈ nhds (φ 0) := by
    rw [h0]
    exact Metric.closedBall_mem_nhds 1 (by norm_num)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp (hcont.continuousAt.preimage_mem_nhds hnhds)
  set δ' : ℝ := δ / 2 with hδ'_def
  have hδ'pos : 0 < δ' := half_pos hδpos
  have hclose : ∀ u ∈ Set.Icc 0 δ', ‖φ u - 1‖ ≤ 1 / 2 := fun u hu ↦ by
    have hu_ball : u ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      linarith [hu.2, hδ'_def]
    have hmem := hδ hu_ball
    simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
  -- The integral `C = ∫ u in 0..δ', φ u` is nonzero since `‖C - δ'‖ ≤ δ' / 2`.
  set C : 𝕜 := ∫ u in (0 : ℝ)..δ', φ u
  have hC_ne : C ≠ 0 := by
    have hsub : C - (δ' : 𝕜) = ∫ u in (0 : ℝ)..δ', (φ u - (1 : 𝕜)) := by
      rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 δ')
        (continuous_const.intervalIntegrable 0 δ'),
        intervalIntegral.integral_const, sub_zero, RCLike.real_smul_eq_coe_mul, mul_one]
    have hnorm : ‖C - (δ' : 𝕜)‖ ≤ (1 / 2 : ℝ) * |δ' - 0| := by
      rw [hsub]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
      rw [Set.uIoc_of_le hδ'pos.le] at hu
      exact hclose u ⟨hu.1.le, hu.2⟩
    intro hC0
    rw [hC0, zero_sub, norm_neg, RCLike.norm_ofReal, abs_of_pos hδ'pos, sub_zero,
      abs_of_pos hδ'pos] at hnorm
    linarith
  -- Key identity: `C * φ s = ∫ y in s..(s + δ'), φ y`.
  have hshift (s : ℝ) : C * φ s = ∫ y in s..(s + δ'), φ y := by
    have h1 : ∫ y in s..(s + δ'), φ y = ∫ u in (0 : ℝ)..δ', φ (u + s) := by
      rw [intervalIntegral.integral_comp_add_right (f := φ) (a := 0) (b := δ') s, zero_add,
        add_comm]
    rw [h1]
    have h2 : (fun u : ℝ ↦ φ (u + s)) = fun u ↦ φ u * φ s := funext fun u ↦ hmul u s
    rw [h2, intervalIntegral.integral_mul_const]
  -- Differentiate both sides with respect to `s`.
  refine ⟨C⁻¹ * (φ δ' - 1), fun s ↦ ?_⟩
  have hderiv_right : HasDerivAt (fun x : ℝ ↦ ∫ y in (0 : ℝ)..(x + δ'), φ y) (φ (s + δ')) s := by
    have htop := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 (s + δ'))
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    simpa [Function.comp_def, one_smul] using htop.scomp s ((hasDerivAt_id s).add_const δ')
  have hderiv_left : HasDerivAt (fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, φ y) (φ s) s :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 s)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hderiv_sub : HasDerivAt
      (fun x : ℝ ↦ (∫ y in (0 : ℝ)..(x + δ'), φ y) - ∫ y in (0 : ℝ)..x, φ y)
      (φ (s + δ') - φ s) s :=
    hderiv_right.sub hderiv_left
  have hEq : (fun x : ℝ ↦ C * φ x) =
      fun x : ℝ ↦ (∫ y in (0 : ℝ)..(x + δ'), φ y) - ∫ y in (0 : ℝ)..x, φ y := by
    funext x
    rw [hshift x]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 x)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) x (x + δ'))
    exact eq_sub_of_add_eq' hsplit
  rw [← hEq] at hderiv_sub
  have hscaled := hderiv_sub.const_mul C⁻¹
  have hsimp_fun : (fun x : ℝ ↦ C⁻¹ * (C * φ x)) = φ := by
    funext x
    rw [← mul_assoc, inv_mul_cancel₀ hC_ne, one_mul]
  rw [hsimp_fun] at hscaled
  convert hscaled using 1
  rw [hmul s δ', mul_comm (φ s) (φ δ')]
  ring

/-- Every continuous homomorphism `(ℝ, +) → (ℝ, *)` sending `0 ↦ 1` is an exponential
`s ↦ Real.exp (a * s)`. -/
theorem exists_eq_exp_mul_of_continuous_add_mul_real {φ : ℝ → ℝ}
    (h0 : φ 0 = 1) (hmul : ∀ s t : ℝ, φ (s + t) = φ s * φ t) (hcont : Continuous φ) :
    ∃ a : ℝ, ∀ s : ℝ, φ s = Real.exp (a * s) := by
  obtain ⟨a, ha⟩ := exists_hasDerivAt_mul_of_continuous_add_mul h0 hmul hcont
  refine ⟨a, fun s ↦ ?_⟩
  let g : ℝ → ℝ := fun x ↦ φ x * Real.exp (-(a * x))
  have hg_deriv (x : ℝ) : HasDerivAt g 0 x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(a * t)) (-a) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
        simpa using (hasDerivAt_id x).const_mul a
      exact h1.neg
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(a * t))) (Real.exp (-(a * x)) * (-a)) x :=
      hlin.exp
    convert (ha x).mul hexp using 1
    ring
  have hg_const : g s = g 0 := is_const_of_deriv_eq_zero
    (fun x ↦ (hg_deriv x).differentiableAt) (fun x ↦ (hg_deriv x).deriv) s 0
  have hg0 : g 0 = 1 := by simp [g, h0]
  have hgs : φ s * Real.exp (-(a * s)) = 1 := by simpa [g, hg0] using hg_const
  calc
    φ s = φ s * Real.exp (-(a * s)) * Real.exp (a * s) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = 1 * Real.exp (a * s) := by rw [hgs]
    _ = Real.exp (a * s) := one_mul _

/-- Every continuous homomorphism `(ℝ, +) → (ℂ, *)` sending `0 ↦ 1` is an exponential
`s ↦ Complex.exp (c * s)`. -/
theorem exists_eq_exp_mul_of_continuous_add_mul_complex {φ : ℝ → ℂ}
    (h0 : φ 0 = 1) (hmul : ∀ s t : ℝ, φ (s + t) = φ s * φ t) (hcont : Continuous φ) :
    ∃ c : ℂ, ∀ s : ℝ, φ s = Complex.exp (c * s) := by
  obtain ⟨c, hc⟩ := exists_hasDerivAt_mul_of_continuous_add_mul h0 hmul hcont
  refine ⟨c, fun s ↦ ?_⟩
  let g : ℝ → ℂ := fun x ↦ φ x * Complex.exp (-(c * (x : ℂ)))
  have hg_deriv (x : ℝ) : HasDerivAt g 0 x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(c * (t : ℂ))) (-c) x := by
      have hcast : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
        simpa using hcast.const_mul c
      exact h1.neg
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(c * (t : ℂ))))
        (Complex.exp (-(c * (x : ℂ))) * (-c)) x :=
      hlin.cexp
    convert (hc x).mul hexp using 1
    ring
  have hg_const : g s = g 0 := is_const_of_deriv_eq_zero
    (fun x ↦ (hg_deriv x).differentiableAt) (fun x ↦ (hg_deriv x).deriv) s 0
  have hg0 : g 0 = 1 := by simp [g, h0]
  have hgs : φ s * Complex.exp (-(c * (s : ℂ))) = 1 := by simpa [g, hg0] using hg_const
  calc
    φ s = φ s * Complex.exp (-(c * (s : ℂ))) * Complex.exp (c * (s : ℂ)) := by
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = 1 * Complex.exp (c * (s : ℂ)) := by rw [hgs]
    _ = Complex.exp (c * (s : ℂ)) := one_mul _

/-- Every continuous monoid endomorphism of `ℝ≥0ˣ` is a real power map `t ↦ t ^ c`. -/
theorem exists_eq_rpow_of_continuousMonoidHom_nnrealUnits (χ : ℝ≥0ˣ →ₜ* ℝ≥0ˣ) :
    ∃ c : ℝ, ∀ t : ℝ≥0ˣ, ((χ t : ℝ≥0) : ℝ) = ((t : ℝ≥0) : ℝ) ^ c := by
  let φ : ℝ → ℝ := fun s ↦ ((χ (posRealExpHomeomorph s) : ℝ≥0) : ℝ)
  have h0 : φ 0 = 1 := by
    simp [φ, posRealExpHomeomorph_apply, Real.exp_zero]
  have hmul (s u : ℝ) : φ (s + u) = φ s * φ u := by
    have hpos : posRealExpHomeomorph (s + u) =
        posRealExpHomeomorph s * posRealExpHomeomorph u := by
      rw [posRealExpHomeomorph_apply, posRealExpHomeomorph_apply, posRealExpHomeomorph_apply]
      refine Units.ext <| NNReal.eq ?_
      simp [coe_mkPos, Real.exp_add]
    simp only [φ, hpos, map_mul, Units.val_mul, NNReal.coe_mul]
  have hcont : Continuous φ :=
    NNReal.continuous_coe.comp <| Units.continuous_val.comp <|
      χ.continuous.comp posRealExpHomeomorph.continuous
  obtain ⟨c, hc⟩ := exists_eq_exp_mul_of_continuous_add_mul_real h0 hmul hcont
  refine ⟨c, fun t ↦ ?_⟩
  have ht : posRealExpHomeomorph (Real.log ((t : ℝ≥0) : ℝ)) = t :=
    posRealExpHomeomorph.apply_symm_apply t
  have h := hc (Real.log ((t : ℝ≥0) : ℝ))
  dsimp only [φ] at h
  rw [ht] at h
  rw [h, Real.rpow_def_of_pos (coe_nnrealUnits_pos t), mul_comm]

/-! ### Triviality of finite-place components -/

section NumberFieldOneParam

variable {F : Type*} [Field F] [NumberField F]

/-- At every finite place `v`, the local component of a continuous one-parameter subgroup
`γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F` is trivial. -/
@[simp]
theorem ideleFiniteCoord_oneParamSubgroup_eq_one
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (t : ℝ≥0ˣ) (v : HeightOneSpectrum (𝓞 F)) :
    v.ideleFiniteCoord (γ t) = 1 := by
  let _ : ConnectedSpace ℝ≥0ˣ := connectedSpace_nnrealUnits
  let _ : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : IsNonarchimedeanLocalField (v.adicCompletion F) := inferInstance
  let _ : TotallyDisconnectedSpace (v.adicCompletion F) := inferInstance
  let f : ℝ≥0ˣ → v.adicCompletion F := fun u ↦ (v.ideleFiniteCoord (γ u) : v.adicCompletion F)
  have hf_cont : Continuous f := by
    have heq : f = fun u ↦ ((γ u : AdeleRing (𝓞 F) F).2) v := by
      funext u
      exact HeightOneSpectrum.coe_ideleFiniteCoord v (γ u)
    rw [heq]
    have hval : Continuous fun u : ℝ≥0ˣ ↦ (γ u : AdeleRing (𝓞 F) F) :=
      Units.continuous_val.comp γ.continuous
    exact (RestrictedProduct.continuous_eval v).comp (continuous_snd.comp hval)
  have hsub : (f '' Set.univ).Subsingleton :=
    (isPreconnected_univ.image f hf_cont.continuousOn).subsingleton
  have heq_one : f t = f 1 := hsub ⟨t, Set.mem_univ t, rfl⟩ ⟨1, Set.mem_univ 1, rfl⟩
  apply Units.ext
  simpa [f] using heq_one

/-- The finite-idele projection of a continuous one-parameter subgroup of `IdeleGroup (𝓞 F) F`
is identically `1`. -/
@[simp]
theorem toFiniteIdele_oneParamSubgroup_eq_one
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (t : ℝ≥0ˣ) :
    IdeleGroup.toFiniteIdele (𝓞 F) F (γ t) = 1 := by
  apply Units.ext
  apply FiniteAdeleRing.ext F
  intro v
  have hv := congrArg Units.val (ideleFiniteCoord_oneParamSubgroup_eq_one γ t v)
  rw [HeightOneSpectrum.coe_ideleFiniteCoord, Units.val_one] at hv
  rw [IdeleGroup.coe_toFiniteIdele, Units.val_one]
  exact hv

/-- The finite-adele coordinate of a continuous one-parameter subgroup of `IdeleGroup (𝓞 F) F`
is identically `1`. -/
@[simp]
theorem snd_coe_oneParamSubgroup_eq_one
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (t : ℝ≥0ˣ) :
    ((γ t : AdeleRing (𝓞 F) F).2) = 1 := by
  have h := congrArg Units.val (toFiniteIdele_oneParamSubgroup_eq_one γ t)
  rw [IdeleGroup.coe_toFiniteIdele, Units.val_one] at h
  exact h

/-! ### Mixed-space representation, Lie generator, smoothness, and derivatives -/

/-- The archimedean component of a continuous one-parameter subgroup `γ`, viewed in the Minkowski
mixed space `mixedEmbedding.mixedSpace F`. -/
def mixedOneParamVal (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (t : ℝ≥0ˣ) :
    mixedEmbedding.mixedSpace F :=
  InfiniteAdeleRing.homeomorphMixedSpace F ((γ t : AdeleRing (𝓞 F) F).1)

/-- Definitional unfolding of `mixedOneParamVal`. -/
theorem mixedOneParamVal_def (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (t : ℝ≥0ˣ) :
    mixedOneParamVal γ t =
      InfiniteAdeleRing.homeomorphMixedSpace F ((γ t : AdeleRing (𝓞 F) F).1) := by
  rfl

/-- `mixedOneParamVal γ 1 = 1`. -/
@[simp, grind =]
theorem mixedOneParamVal_one (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) :
    mixedOneParamVal γ 1 = 1 := by
  rw [mixedOneParamVal_def, map_one, Units.val_one, InfiniteAdeleRing.homeomorphMixedSpace_apply]
  exact map_one (InfiniteAdeleRing.ringEquiv_mixedSpace F)

/-- `mixedOneParamVal γ` is multiplicative in the group parameter `t : ℝ≥0ˣ`. -/
@[simp, grind =]
theorem mixedOneParamVal_mul (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (s t : ℝ≥0ˣ) :
    mixedOneParamVal γ (s * t) = mixedOneParamVal γ s * mixedOneParamVal γ t := by
  rw [mixedOneParamVal_def, mixedOneParamVal_def, mixedOneParamVal_def,
    InfiniteAdeleRing.homeomorphMixedSpace_apply, InfiniteAdeleRing.homeomorphMixedSpace_apply,
    InfiniteAdeleRing.homeomorphMixedSpace_apply, map_mul, Units.val_mul,
    AdeleRing.fst_mul, map_mul]

/-- Left inverse cancellation for `mixedOneParamVal γ`. -/
@[simp, grind =]
theorem mixedOneParamVal_inv_mul (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (t : ℝ≥0ˣ) :
    mixedOneParamVal γ t⁻¹ * mixedOneParamVal γ t = 1 := by
  rw [← mixedOneParamVal_mul, inv_mul_cancel, mixedOneParamVal_one]

/-- Right inverse cancellation for `mixedOneParamVal γ`. -/
@[simp, grind =]
theorem mixedOneParamVal_mul_inv (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (t : ℝ≥0ˣ) :
    mixedOneParamVal γ t * mixedOneParamVal γ t⁻¹ = 1 := by
  rw [← mixedOneParamVal_mul, mul_inv_cancel, mixedOneParamVal_one]

/-- The mixed-space trajectory `mixedOneParamVal γ : ℝ≥0ˣ → mixedSpace F` is continuous. -/
@[continuity, fun_prop]
theorem continuous_mixedOneParamVal (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) :
    Continuous (mixedOneParamVal γ) :=
  (InfiniteAdeleRing.homeomorphMixedSpace F).continuous.comp <|
    continuous_fst.comp <| Units.continuous_val.comp γ.continuous

/-- Every value `mixedOneParamVal γ t` is a unit of the ring `mixedEmbedding.mixedSpace F`. -/
theorem isUnit_mixedOneParamVal (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (t : ℝ≥0ˣ) :
    IsUnit (mixedOneParamVal γ t) :=
  ⟨⟨mixedOneParamVal γ t, mixedOneParamVal γ t⁻¹,
    mixedOneParamVal_mul_inv γ t, mixedOneParamVal_inv_mul γ t⟩, rfl⟩

/-- The mixed-space trajectory of `γ` extended to all `r : ℝ` (by `0` on `r ≤ 0`). -/
def mixedOneParamCurve (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (r : ℝ) :
    mixedEmbedding.mixedSpace F :=
  if hr : 0 < r then mixedOneParamVal γ (mkPos r hr) else 0

/-- Definitional unfolding of `mixedOneParamCurve`. -/
theorem mixedOneParamCurve_def (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (r : ℝ) :
    mixedOneParamCurve γ r =
      if hr : 0 < r then mixedOneParamVal γ (mkPos r hr) else 0 := by
  rfl

/-- On positive reals, `mixedOneParamCurve γ r` evaluates to `mixedOneParamVal γ (mkPos r hr)`. -/
@[simp, grind =]
theorem mixedOneParamCurve_of_pos (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) {r : ℝ} (hr : 0 < r) :
    mixedOneParamCurve γ r = mixedOneParamVal γ (mkPos r hr) := by
  rw [mixedOneParamCurve_def, dite_eq_left_of_eq_true (eq_true hr)]

/-- At `r = 1`, `mixedOneParamCurve γ 1 = 1`. -/
theorem mixedOneParamCurve_one (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) :
    mixedOneParamCurve γ 1 = 1 := by
  rw [mixedOneParamCurve_of_pos γ zero_lt_one, mkPos_one, mixedOneParamVal_one]

/-- Evaluating `mixedOneParamCurve γ` at the coercion of `mkPos r hr` gives
`mixedOneParamVal γ (mkPos r hr)`. -/
theorem mixedOneParamCurve_mkPos (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (r : ℝ) (hr : 0 < r) :
    mixedOneParamCurve γ ((mkPos r hr : ℝ≥0) : ℝ) = mixedOneParamVal γ (mkPos r hr) := by
  rw [coe_mkPos, mixedOneParamCurve_of_pos γ hr]

/-- Existence of a real exponential parameter at each real place `w`. -/
private lemma exists_real_exp_param (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (w : {w : InfinitePlace F // w.IsReal}) :
    ∃ a : ℝ, ∀ s : ℝ, (mixedOneParamVal γ (posRealExpHomeomorph s)).1 w = Real.exp (a * s) := by
  refine exists_eq_exp_mul_of_continuous_add_mul_real ?_ ?_ ?_
  · have h0 : posRealExpHomeomorph 0 = 1 := by simp [posRealExpHomeomorph_apply]
    simp [h0]
  · intro s u
    have hadd : posRealExpHomeomorph (s + u) =
        posRealExpHomeomorph s * posRealExpHomeomorph u := by
      rw [posRealExpHomeomorph_apply, posRealExpHomeomorph_apply, posRealExpHomeomorph_apply]
      refine Units.ext <| NNReal.eq ?_
      simp [coe_mkPos, Real.exp_add]
    rw [hadd, mixedOneParamVal_mul, Prod.fst_mul, Pi.mul_apply]
  · exact (continuous_apply w).comp <|
      continuous_fst.comp <| (continuous_mixedOneParamVal γ).comp posRealExpHomeomorph.continuous

/-- Existence of a complex exponential parameter at each complex place `w`. -/
private lemma exists_complex_exp_param (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (w : {w : InfinitePlace F // w.IsComplex}) :
    ∃ c : ℂ, ∀ s : ℝ,
      (mixedOneParamVal γ (posRealExpHomeomorph s)).2 w = Complex.exp (c * (s : ℂ)) := by
  refine exists_eq_exp_mul_of_continuous_add_mul_complex ?_ ?_ ?_
  · have h0 : posRealExpHomeomorph 0 = 1 := by simp [posRealExpHomeomorph_apply]
    simp [h0]
  · intro s u
    have hadd : posRealExpHomeomorph (s + u) =
        posRealExpHomeomorph s * posRealExpHomeomorph u := by
      rw [posRealExpHomeomorph_apply, posRealExpHomeomorph_apply, posRealExpHomeomorph_apply]
      refine Units.ext <| NNReal.eq ?_
      simp [coe_mkPos, Real.exp_add]
    rw [hadd, mixedOneParamVal_mul, Prod.snd_mul, Pi.mul_apply]
  · exact (continuous_apply w).comp <|
      continuous_snd.comp <| (continuous_mixedOneParamVal γ).comp posRealExpHomeomorph.continuous

/-- The Lie generator of a continuous one-parameter subgroup `γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F`,
an element of `mixedEmbedding.mixedSpace F` whose coordinates are the real and complex exponential
rates at the infinite places of `F`. -/
def oneParamGenerator (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) : mixedEmbedding.mixedSpace F :=
  (fun w ↦ Classical.choose (exists_real_exp_param γ w),
   fun w ↦ Classical.choose (exists_complex_exp_param γ w))

/-- At a real infinite place `w`, the coordinate of `mixedOneParamVal γ t` is
`Real.exp ((oneParamGenerator γ).1 w * Real.log t)`. -/
theorem mixedOneParamVal_fst_eq_exp (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (t : ℝ≥0ˣ)
    (w : {w : InfinitePlace F // w.IsReal}) :
    (mixedOneParamVal γ t).1 w =
      Real.exp ((oneParamGenerator γ).1 w * Real.log ((t : ℝ≥0) : ℝ)) := by
  have hspec := Classical.choose_spec (exists_real_exp_param γ w) (Real.log ((t : ℝ≥0) : ℝ))
  have ht : posRealExpHomeomorph (Real.log ((t : ℝ≥0) : ℝ)) = t :=
    posRealExpHomeomorph.apply_symm_apply t
  rw [ht] at hspec
  exact hspec

/-- At a complex infinite place `w`, the coordinate of `mixedOneParamVal γ t` is
`Complex.exp ((oneParamGenerator γ).2 w * Real.log t)`. -/
theorem mixedOneParamVal_snd_eq_exp (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (t : ℝ≥0ˣ)
    (w : {w : InfinitePlace F // w.IsComplex}) :
    (mixedOneParamVal γ t).2 w =
      Complex.exp ((oneParamGenerator γ).2 w * (Real.log ((t : ℝ≥0) : ℝ) : ℂ)) := by
  have hspec := Classical.choose_spec (exists_complex_exp_param γ w) (Real.log ((t : ℝ≥0) : ℝ))
  have ht : posRealExpHomeomorph (Real.log ((t : ℝ≥0) : ℝ)) = t :=
    posRealExpHomeomorph.apply_symm_apply t
  rw [ht] at hspec
  exact hspec

/-- Explicit exponential model of `mixedOneParamCurve γ` on `(0, ∞)`. -/
private def mixedExpModel (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (r : ℝ) :
    mixedEmbedding.mixedSpace F :=
  (fun w ↦ Real.exp ((oneParamGenerator γ).1 w * Real.log r),
   fun w ↦ Complex.exp ((oneParamGenerator γ).2 w * (Real.log r : ℂ)))

private lemma mixedOneParamCurve_eqOn_mixedExpModel (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) :
    Set.EqOn (mixedOneParamCurve γ) (mixedExpModel γ) (Set.Ioi 0) := fun r hr ↦ by
  have hrpos : 0 < r := hr
  rw [mixedOneParamCurve_of_pos γ hrpos]
  refine Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
  · rw [mixedOneParamVal_fst_eq_exp γ (mkPos r hrpos) w, coe_mkPos]; rfl
  · rw [mixedOneParamVal_snd_eq_exp γ (mkPos r hrpos) w, coe_mkPos]; rfl

/-- The mixed-space curve `mixedOneParamCurve γ` is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn_mixedOneParamCurve (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) :
    ContDiffOn ℝ ⊤ (mixedOneParamCurve γ) (Set.Ioi 0) := by
  have hlog : ContDiffOn ℝ ⊤ Real.log (Set.Ioi (0 : ℝ)) :=
    Real.contDiffOn_log.mono fun r (hr : 0 < r) ↦ hr.ne'
  have hfst : ContDiffOn ℝ ⊤
      (fun r : ℝ ↦ fun w : {w : InfinitePlace F // w.IsReal} ↦
        Real.exp ((oneParamGenerator γ).1 w * Real.log r)) (Set.Ioi 0) := by
    refine contDiffOn_pi.mpr fun w ↦ ?_
    exact Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hlog)
  have hsnd : ContDiffOn ℝ ⊤
      (fun r : ℝ ↦ fun w : {w : InfinitePlace F // w.IsComplex} ↦
        Complex.exp ((oneParamGenerator γ).2 w * (Real.log r : ℂ))) (Set.Ioi 0) := by
    refine contDiffOn_pi.mpr fun w ↦ ?_
    have hlogC : ContDiffOn ℝ ⊤ (fun r : ℝ ↦ (Real.log r : ℂ)) (Set.Ioi 0) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hlog
    have hcexp : ContDiff ℝ ⊤ Complex.exp :=
      (Complex.contDiff_exp (𝕜 := ℂ) (n := (⊤ : WithTop ℕ∞))).restrict_scalars ℝ
    exact hcexp.comp_contDiffOn (contDiffOn_const.mul hlogC)
  exact (hfst.prodMk hsnd).congr (mixedOneParamCurve_eqOn_mixedExpModel γ)

/-- Derivative of `mixedOneParamCurve γ` at any positive real `r > 0`. -/
theorem hasDerivAt_mixedOneParamCurve (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (mixedOneParamCurve γ)
      (r⁻¹ • (oneParamGenerator γ * mixedOneParamVal γ (mkPos r hr))) r := by
  have hfst : HasDerivAt
      (fun u : ℝ ↦ fun w : {w : InfinitePlace F // w.IsReal} ↦
        Real.exp ((oneParamGenerator γ).1 w * Real.log u))
      (fun w ↦ r⁻¹ * ((oneParamGenerator γ).1 w * (mixedOneParamVal γ (mkPos r hr)).1 w)) r := by
    refine hasDerivAt_pi.mpr fun w ↦ ?_
    have h1 : HasDerivAt (fun u : ℝ ↦ (oneParamGenerator γ).1 w * Real.log u)
        ((oneParamGenerator γ).1 w * r⁻¹) r :=
      (Real.hasDerivAt_log hr.ne').const_mul ((oneParamGenerator γ).1 w)
    convert h1.exp using 1
    rw [mixedOneParamVal_fst_eq_exp, coe_mkPos]
    ring
  have hsnd : HasDerivAt
      (fun u : ℝ ↦ fun w : {w : InfinitePlace F // w.IsComplex} ↦
        Complex.exp ((oneParamGenerator γ).2 w * (Real.log u : ℂ)))
      (fun w ↦ (r⁻¹ : ℝ) • ((oneParamGenerator γ).2 w *
        (mixedOneParamVal γ (mkPos r hr)).2 w)) r := by
    refine hasDerivAt_pi.mpr fun w ↦ ?_
    have hlogC : HasDerivAt (fun u : ℝ ↦ (Real.log u : ℂ)) ((r⁻¹ : ℝ) : ℂ) r := by
      simpa [Function.comp_def, Complex.real_smul] using
        Complex.ofRealCLM.hasDerivAt.scomp r (Real.hasDerivAt_log hr.ne')
    have h1 : HasDerivAt (fun u : ℝ ↦ (oneParamGenerator γ).2 w * (Real.log u : ℂ))
        ((oneParamGenerator γ).2 w * ((r⁻¹ : ℝ) : ℂ)) r :=
      hlogC.const_mul ((oneParamGenerator γ).2 w)
    convert h1.cexp using 1
    rw [mixedOneParamVal_snd_eq_exp, coe_mkPos, Complex.real_smul]
    ring
  have hmodel : HasDerivAt (mixedExpModel γ)
      (r⁻¹ • (oneParamGenerator γ * mixedOneParamVal γ (mkPos r hr))) r :=
    hfst.prodMk hsnd
  refine hmodel.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hr] with u hu
  exact mixedOneParamCurve_eqOn_mixedExpModel γ hu

/-- Derivative of `mixedOneParamCurve γ` at `1` is `oneParamGenerator γ`. -/
theorem hasDerivAt_mixedOneParamCurve_one (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) :
    HasDerivAt (mixedOneParamCurve γ) (oneParamGenerator γ) 1 := by
  simpa [mkPos_one, mixedOneParamVal_one] using hasDerivAt_mixedOneParamCurve γ zero_lt_one

/-- Derivative of `u ↦ mixedOneParamCurve γ u * x` at any positive real `r > 0`. -/
theorem hasDerivAt_mixedOneParamCurve_mul (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (x : mixedEmbedding.mixedSpace F) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun u ↦ mixedOneParamCurve γ u * x)
      (r⁻¹ • (oneParamGenerator γ * (mixedOneParamVal γ (mkPos r hr) * x))) r := by
  let L : mixedEmbedding.mixedSpace F →L[ℝ] mixedEmbedding.mixedSpace F :=
    (ContinuousLinearMap.mul ℝ (mixedEmbedding.mixedSpace F)).flip x
  have hcomp := L.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_mixedOneParamCurve γ hr)
  have hfun : (L ∘ mixedOneParamCurve γ) = fun u ↦ mixedOneParamCurve γ u * x := rfl
  have hval : L (r⁻¹ • (oneParamGenerator γ * mixedOneParamVal γ (mkPos r hr))) =
      r⁻¹ • (oneParamGenerator γ * (mixedOneParamVal γ (mkPos r hr) * x)) := by
    change (r⁻¹ • (oneParamGenerator γ * mixedOneParamVal γ (mkPos r hr))) * x = _
    rw [smul_mul_assoc, mul_assoc]
  rw [hfun, hval] at hcomp
  exact hcomp

/-- Derivative of `u ↦ mixedOneParamCurve γ u * x` at `1` is `oneParamGenerator γ * x`. -/
theorem hasDerivAt_mixedOneParamCurve_mul_one (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (x : mixedEmbedding.mixedSpace F) :
    HasDerivAt (fun u ↦ mixedOneParamCurve γ u * x) (oneParamGenerator γ * x) 1 := by
  simpa [mkPos_one, mixedOneParamVal_one] using hasDerivAt_mixedOneParamCurve_mul γ x zero_lt_one

/-- The Lie generator `oneParamGenerator γ` equals the derivative of `mixedOneParamCurve γ`
at `1`. -/
theorem oneParamGenerator_eq_deriv (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) :
    oneParamGenerator γ = deriv (mixedOneParamCurve γ) 1 :=
  (hasDerivAt_mixedOneParamCurve_one γ).deriv.symm

/-! ### Norm exponent and idele-norm differentiation -/

/-- The real exponent `c` such that `ideleNorm (γ t) = t ^ c` for all `t : ℝ≥0ˣ`, given by the
weighted trace of `oneParamGenerator γ` over the infinite places of `F`. -/
def normExponent (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) : ℝ :=
  (∑ w : {w : InfinitePlace F // w.IsReal}, (oneParamGenerator γ).1 w) +
    2 * ∑ w : {w : InfinitePlace F // w.IsComplex}, ((oneParamGenerator γ).2 w).re

/-- Definitional formula for `normExponent`. -/
theorem normExponent_def (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) :
    normExponent γ =
      (∑ w : {w : InfinitePlace F // w.IsReal}, (oneParamGenerator γ).1 w) +
        2 * ∑ w : {w : InfinitePlace F // w.IsComplex}, ((oneParamGenerator γ).2 w).re := by
  rfl

/-- The idele norm of `γ t` is `t ^ normExponent γ`. -/
theorem coe_ideleNorm_oneParamSubgroup (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (t : ℝ≥0ˣ) :
    ((ideleNorm (γ t) : ℝ≥0) : ℝ) = ((t : ℝ≥0) : ℝ) ^ normExponent γ := by
  have hfin : IdeleGroup.toFiniteIdele (𝓞 F) F (γ t) ∈ FiniteAdeleRing.integralUnits (𝓞 F) F := by
    rw [toFiniteIdele_oneParamSubgroup_eq_one]
    exact one_mem _
  rw [← mixedEmbedding_norm_eq_ideleNorm hfin, ← InfiniteAdeleRing.homeomorphMixedSpace_apply,
    ← mixedOneParamVal_def, mixedEmbedding.norm_apply]
  rw [InfinitePlace.prod_eq_prod_mul_prod]
  have hreal : (∏ w : {w : InfinitePlace F // w.IsReal},
      mixedEmbedding.normAtPlace w.1 (mixedOneParamVal γ t) ^ w.1.mult) =
      Real.exp ((∑ w : {w : InfinitePlace F // w.IsReal}, (oneParamGenerator γ).1 w) *
        Real.log ((t : ℝ≥0) : ℝ)) := by
    rw [Finset.sum_mul, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [w.2.mult_eq_one, pow_one, mixedEmbedding.normAtPlace_apply_of_isReal w.2,
      mixedOneParamVal_fst_eq_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hcmplx : (∏ w : {w : InfinitePlace F // w.IsComplex},
      mixedEmbedding.normAtPlace w.1 (mixedOneParamVal γ t) ^ w.1.mult) =
      Real.exp ((2 * ∑ w : {w : InfinitePlace F // w.IsComplex}, ((oneParamGenerator γ).2 w).re) *
        Real.log ((t : ℝ≥0) : ℝ)) := by
    rw [Finset.mul_sum, Finset.sum_mul, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [w.2.mult_eq_two, mixedEmbedding.normAtPlace_apply_of_isComplex w.2,
      mixedOneParamVal_snd_eq_exp, Complex.norm_exp, ← Real.exp_nat_mul]
    congr 1
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  rw [hreal, hcmplx, ← Real.exp_add, ← add_mul, ← normExponent_def,
    Real.rpow_def_of_pos (coe_nnrealUnits_pos t), mul_comm]

/-- Differentiating `r ↦ (ideleNorm (γ r))⁻¹` at `r = 1` yields `-normExponent γ`. -/
theorem hasDerivAt_inv_coe_ideleNorm_oneParamSubgroup_one (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) :
    HasDerivAt
      (fun r : ℝ ↦ if hr : 0 < r then ((ideleNorm (γ (mkPos r hr)) : ℝ≥0) : ℝ)⁻¹ else 0)
      (-normExponent γ) 1 := by
  have hrpow : HasDerivAt (fun r : ℝ ↦ r ^ (-normExponent γ)) (-normExponent γ) 1 := by
    simpa using (Real.hasDerivAt_rpow_const (p := -normExponent γ) (x := (1 : ℝ))
      (Or.inl one_ne_zero))
  refine hrpow.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with r hr
  have hrpos : 0 < r := hr
  rw [dite_eq_left_of_eq_true (eq_true hrpos), coe_ideleNorm_oneParamSubgroup, coe_mkPos,
    Real.rpow_neg hrpos.le]

/-- The norm exponent vanishes if and only if `γ` takes values in the norm-one ideles. -/
theorem normExponent_eq_zero_iff (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) :
    normExponent γ = 0 ↔ ∀ t : ℝ≥0ˣ, ideleNorm (γ t) = 1 := by
  constructor
  · intro h0 t
    refine Units.ext <| NNReal.eq ?_
    rw [coe_ideleNorm_oneParamSubgroup, h0, Real.rpow_zero, Units.val_one, NNReal.coe_one]
  · intro hall
    have h2 : ((2 : ℝ) ^ normExponent γ) = 1 := by
      have h := coe_ideleNorm_oneParamSubgroup γ (mkPos 2 (by norm_num))
      rw [hall, Units.val_one, NNReal.coe_one, coe_mkPos] at h
      exact h.symm
    have hlog := congrArg Real.log h2
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_one] at hlog
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    exact (mul_eq_zero.mp hlog).resolve_right hlog2

/-- The idele-norm section at any infinite place `w` has norm exponent `1`. -/
@[simp]
theorem normExponent_ideleNormSection (w : InfinitePlace F) :
    normExponent (ideleNormSection F w) = 1 := by
  have h2 : ((2 : ℝ) ^ normExponent (ideleNormSection F w)) = 2 := by
    have h := coe_ideleNorm_oneParamSubgroup (ideleNormSection F w) (mkPos 2 (by norm_num))
    rw [ideleNorm_ideleNormSection, coe_mkPos] at h
    exact h.symm
  have hlog := congrArg Real.log h2
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  exact mul_right_cancel₀ hlog2 (by simpa using hlog)

/-- The trivial one-parameter subgroup has norm exponent `0`. -/
@[simp]
theorem normExponent_one :
    normExponent (1 : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) = 0 :=
  (normExponent_eq_zero_iff 1).mpr fun t ↦ by simp

end NumberFieldOneParam

end TauCeti.GlobalNumberFields

end
