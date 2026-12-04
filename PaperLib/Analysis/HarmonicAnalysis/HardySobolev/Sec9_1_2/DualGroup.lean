/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.PontryaginDual

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.RepresentationTheory.Compact.PeterWeyl
import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Pontryagin Duality Foundations for Modulated LCA Groups

This module establishes the Pontryagin duality constructions needed for harmonic analysis on
locally compact abelian groups with a continuous positive-real modulation:

1. **Functoriality and binary products**: topological group isomorphisms induce topological group
   isomorphisms on Pontryagin duals (`PontryaginDual.congr`), and the Pontryagin dual of a binary
   product splits as the product of the Pontryagin duals (`PontryaginDual.prodEquiv`).
2. **Self-duality of `ℝ` and duality of `ℝ_{>0}`**: every continuous character of
   `Multiplicative ℝ` has the unique form `t ↦ exp(2π i ξ t)`, giving a topological group
   isomorphism `PontryaginDual.multiplicativeRealEquiv`; transporting along `log : ℝ≥0ˣ ≃ₜ* ℝ`
   gives the basic-character isomorphism `PontryaginDual.posRealEquiv` for `ℝ≥0ˣ`.
3. **One-parameter subgroup rigidity**: every continuous homomorphism from a connected topological
   group into a discrete group is trivial (`ContinuousMonoidHom.eq_one_of_connected_discrete`),
   and continuous homomorphisms from `Multiplicative ℝ` or `ℝ≥0ˣ` into `Multiplicative ℝ` are
   uniquely determined by a real scalar.
4. **Compact-abelian Peter–Weyl character basis and countability**: for a compact abelian group
   `K`, the continuous characters form an `IsIrrepSkeleton` of one-dimensional unitary
   representations, yielding the Hilbert basis `PontryaginDual.hilbertBasis K` of
   `L²(K, TauCeti.haarProb K)` together with `PontryaginDual.countable_of_secondCountable`.

## Main definitions

* `PontryaginDual.congr`: functoriality of `PontryaginDual` on continuous multiplicative
  equivalences.
* `PontryaginDual.prodEquiv`: canonical topological group isomorphism
  `PontryaginDual (A × B) ≃ₜ* PontryaginDual A × PontryaginDual B`.
* `PontryaginDual.basicRealChar`, `PontryaginDual.multiplicativeRealEquiv`: self-duality of
  `Multiplicative ℝ`.
* `PontryaginDual.posRealChar`, `PontryaginDual.posRealEquiv`: duality between `ℝ≥0ˣ` and
  `Multiplicative ℝ`.
* `PontryaginDual.charContinuousMap`, `PontryaginDual.charLp`, `PontryaginDual.hilbertBasis`:
  the character Hilbert basis of `L²(K)` for a compact abelian group `K`.
-/

public section

noncomputable section

open MeasureTheory Topology
open scoped InnerProductSpace NNReal

/-! ### Functoriality and Binary Products -/

namespace PontryaginDual

section Functoriality

variable {A B : Type*} [Monoid A] [Monoid B] [TopologicalSpace A] [TopologicalSpace B]

/-- A topological group isomorphism `e : A ≃ₜ* B` induces a topological group isomorphism
`PontryaginDual A ≃ₜ* PontryaginDual B` by precomposition with `e.symm`. -/
def congr (e : A ≃ₜ* B) : PontryaginDual A ≃ₜ* PontryaginDual B where
  toFun χ := χ.comp (ContinuousMonoidHom.toContinuousMonoidHom e.symm)
  invFun ψ := ψ.comp (ContinuousMonoidHom.toContinuousMonoidHom e)
  left_inv χ := PontryaginDual.ext fun a ↦ by
    change χ (e.symm (e a)) = χ a
    simp
  right_inv ψ := PontryaginDual.ext fun b ↦ by
    change ψ (e (e.symm b)) = ψ b
    simp
  map_mul' _ _ := PontryaginDual.ext fun _ ↦ rfl
  continuous_toFun :=
    (PontryaginDual.map (ContinuousMonoidHom.toContinuousMonoidHom e.symm)).continuous
  continuous_invFun :=
    (PontryaginDual.map (ContinuousMonoidHom.toContinuousMonoidHom e)).continuous

/-- Defining equation of `PontryaginDual.congr` as precomposition with `e.symm`. -/
theorem congr_def (e : A ≃ₜ* B) (χ : PontryaginDual A) :
    congr e χ = χ.comp (ContinuousMonoidHom.toContinuousMonoidHom e.symm) :=
  (rfl)

/-- Defining equation of `(PontryaginDual.congr e).symm` as precomposition with `e`. -/
theorem congr_symm_def (e : A ≃ₜ* B) (ψ : PontryaginDual B) :
    (congr e).symm ψ = ψ.comp (ContinuousMonoidHom.toContinuousMonoidHom e) :=
  (rfl)

/-- Evaluation of `PontryaginDual.congr e χ` at `b : B`. -/
@[simp]
theorem congr_apply (e : A ≃ₜ* B) (χ : PontryaginDual A) (b : B) :
    congr e χ b = χ (e.symm b) :=
  (rfl)

/-- Evaluation of `(PontryaginDual.congr e).symm ψ` at `a : A`. -/
@[simp]
theorem congr_symm_apply (e : A ≃ₜ* B) (ψ : PontryaginDual B) (a : A) :
    (congr e).symm ψ a = ψ (e a) :=
  (rfl)

/-- The Pontryagin dual of a binary product is canonically isomorphic as a topological group to
the product of the Pontryagin duals of the factors. -/
def prodEquiv : PontryaginDual (A × B) ≃ₜ* PontryaginDual A × PontryaginDual B where
  toFun χ := (χ.comp (ContinuousMonoidHom.inl A B), χ.comp (ContinuousMonoidHom.inr A B))
  invFun p :=
    (p.1.comp (ContinuousMonoidHom.fst A B)) * (p.2.comp (ContinuousMonoidHom.snd A B))
  left_inv χ := PontryaginDual.ext fun x ↦ by
    change χ (x.1, 1) * χ (1, x.2) = χ x
    rw [← _root_.map_mul]
    simp
  right_inv p := Prod.ext
    (PontryaginDual.ext fun a ↦ by
      change p.1 a * p.2 1 = p.1 a
      simp)
    (PontryaginDual.ext fun b ↦ by
      change p.1 1 * p.2 b = p.2 b
      simp)
  map_mul' _ _ := Prod.ext (PontryaginDual.ext fun _ ↦ rfl) (PontryaginDual.ext fun _ ↦ rfl)
  continuous_toFun :=
    (PontryaginDual.map (ContinuousMonoidHom.inl A B)).continuous.prodMk
      (PontryaginDual.map (ContinuousMonoidHom.inr A B)).continuous
  continuous_invFun :=
    ((PontryaginDual.map (ContinuousMonoidHom.fst A B)).continuous.comp continuous_fst).mul
      ((PontryaginDual.map (ContinuousMonoidHom.snd A B)).continuous.comp continuous_snd)

/-- Defining equation of `PontryaginDual.prodEquiv`. -/
theorem prodEquiv_def (χ : PontryaginDual (A × B)) :
    prodEquiv χ = (χ.comp (ContinuousMonoidHom.inl A B), χ.comp (ContinuousMonoidHom.inr A B)) :=
  (rfl)

/-- Defining equation of `PontryaginDual.prodEquiv.symm`. -/
theorem prodEquiv_symm_def (p : PontryaginDual A × PontryaginDual B) :
    prodEquiv.symm p =
      (p.1.comp (ContinuousMonoidHom.fst A B)) * (p.2.comp (ContinuousMonoidHom.snd A B)) :=
  (rfl)

/-- Evaluation of the first factor of `PontryaginDual.prodEquiv χ`. -/
@[simp]
theorem prodEquiv_apply_fst (χ : PontryaginDual (A × B)) (a : A) :
    (prodEquiv χ).1 a = χ (a, 1) :=
  (rfl)

/-- Evaluation of the second factor of `PontryaginDual.prodEquiv χ`. -/
@[simp]
theorem prodEquiv_apply_snd (χ : PontryaginDual (A × B)) (b : B) :
    (prodEquiv χ).2 b = χ (1, b) :=
  (rfl)

/-- Evaluation of `PontryaginDual.prodEquiv.symm (χ₁, χ₂)` at `(a, b)`. -/
@[simp]
theorem prodEquiv_symm_apply (p : PontryaginDual A × PontryaginDual B) (x : A × B) :
    prodEquiv.symm p x = p.1 x.1 * p.2 x.2 :=
  (rfl)

end Functoriality

/-! ### Self-Duality of `Multiplicative ℝ` and Duality of `ℝ≥0ˣ` -/

/-- The basic continuous character `t ↦ exp(2π i ξ t)` of `Multiplicative ℝ`. -/
def basicRealChar (ξ : Multiplicative ℝ) :
    PontryaginDual (Multiplicative ℝ) where
  toFun t := Circle.exp (2 * Real.pi * Multiplicative.toAdd ξ * Multiplicative.toAdd t)
  map_one' := by simp
  map_mul' _ _ := by simp [mul_add, Circle.exp_add]
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_toAdd)

/-- Defining equation of `PontryaginDual.basicRealChar`. -/
theorem basicRealChar_def (ξ : Multiplicative ℝ) :
    (basicRealChar ξ : Multiplicative ℝ → Circle) = fun t ↦
      Circle.exp (2 * Real.pi * Multiplicative.toAdd ξ * Multiplicative.toAdd t) :=
  (rfl)

/-- Evaluation of `PontryaginDual.basicRealChar ξ` at `t`. -/
@[simp]
theorem basicRealChar_apply (ξ t : Multiplicative ℝ) :
    basicRealChar ξ t =
      Circle.exp (2 * Real.pi * Multiplicative.toAdd ξ * Multiplicative.toAdd t) :=
  (rfl)

/-- Complex-valued form of `PontryaginDual.basicRealChar ξ t`. -/
theorem coe_basicRealChar_apply (ξ t : Multiplicative ℝ) :
    (basicRealChar ξ t : ℂ) =
      Complex.exp (↑(2 * Real.pi * Multiplicative.toAdd ξ * Multiplicative.toAdd t) * Complex.I) :=
  Circle.coe_exp _

/-- The trivial frequency `1 : Multiplicative ℝ` gives the trivial character. -/
@[simp]
theorem basicRealChar_one : basicRealChar (1 : Multiplicative ℝ) = 1 :=
  PontryaginDual.ext fun _ ↦ by simp

/-- Multiplying frequencies multiplies the corresponding basic characters of `Multiplicative ℝ`. -/
@[simp]
theorem basicRealChar_mul (ξ η : Multiplicative ℝ) :
    basicRealChar (ξ * η) = basicRealChar ξ * basicRealChar η :=
  PontryaginDual.ext fun t ↦ by
    simp only [basicRealChar_apply, toAdd_mul, PontryaginDual.mul_apply, ← Circle.exp_add]
    congr 1
    ring

private theorem basicRealChar_injective : Function.Injective basicRealChar := by
  intro ξ₁ ξ₂ h
  set a : ℝ := Multiplicative.toAdd ξ₁ - Multiplicative.toAdd ξ₂
  suffices ha : a = 0 by
    exact Multiplicative.toAdd.injective (sub_eq_zero.mp ha)
  by_contra ha
  have h1 : basicRealChar (ξ₁ * ξ₂⁻¹) = 1 := by
    rw [basicRealChar_mul, h]
    ext t
    simp [basicRealChar_apply, mul_neg, Circle.exp_neg]
  have heval := DFunLike.congr_fun h1 (Multiplicative.ofAdd (1 / (4 * a)))
  simp only [basicRealChar_apply, toAdd_mul, toAdd_inv, toAdd_ofAdd, one_apply] at heval
  have harg : 2 * Real.pi * (Multiplicative.toAdd ξ₁ + -Multiplicative.toAdd ξ₂) *
      (1 / (4 * a)) = Real.pi / 2 := by
    have : Multiplicative.toAdd ξ₁ + -Multiplicative.toAdd ξ₂ = a := by simp [a, sub_eq_add_neg]
    rw [this]
    field_simp [ha]
    ring
  rw [harg] at heval
  have hcoe := congrArg (fun z : Circle ↦ (z : ℂ)) heval
  rw [Circle.coe_exp, Circle.coe_one, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I] at hcoe
  have hre := congrArg Complex.re hcoe
  simp at hre

/-- Every continuous character of `Multiplicative ℝ` equals `basicRealChar ξ` for a unique
`ξ : Multiplicative ℝ`. -/
theorem existsUnique_multiplicativeReal_eq (χ : PontryaginDual (Multiplicative ℝ)) :
    ∃! ξ : Multiplicative ℝ, χ = basicRealChar ξ := by
  let f : ℝ → ℂ := fun t ↦ (χ (Multiplicative.ofAdd t) : ℂ)
  have hf_cont : Continuous f := continuous_subtype_val.comp (χ.continuous.comp continuous_ofAdd)
  have hf_zero : f 0 = 1 := by simp [f]
  have hf_add : ∀ s t : ℝ, f (s + t) = f s * f t := fun s t ↦ by
    simp [f, ofAdd_add]
  let F : ℝ → ℂ := fun x ↦ ∫ s in (0 : ℝ)..x, f s
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (f x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 x)
      (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
  have hF_zero : F 0 = 0 := intervalIntegral.integral_same
  have hex_delta : ∃ δ : ℝ, F δ ≠ 0 := by
    have htend : Filter.Tendsto (slope F 0) (𝓝[≠] 0) (𝓝 (f 0)) :=
      hasDerivAt_iff_tendsto_slope.mp (hF_deriv 0)
    have hev : ∀ᶠ h : ℝ in 𝓝[≠] 0, slope F 0 h ≠ 0 :=
      htend.eventually (isOpen_ne.mem_nhds (by rw [hf_zero]; exact one_ne_zero))
    obtain ⟨δ, hδ⟩ := hev.exists
    refine ⟨δ, fun h0 ↦ hδ ?_⟩
    simp [slope_def_module, h0, hF_zero]
  obtain ⟨δ, hδ⟩ := hex_delta
  set c : ℂ := F δ
  have hshift : ∀ t : ℝ, f t * c = F (t + δ) - F t := fun t ↦ by
    have hmul : f t * c = ∫ s in (0 : ℝ)..δ, f (t + s) := by
      calc f t * c = ∫ s in (0 : ℝ)..δ, f t * f s := by
            rw [intervalIntegral.integral_const_mul]
        _ = ∫ s in (0 : ℝ)..δ, f (t + s) := by
            congr 1; ext s; exact (hf_add t s).symm
    have hcomp : ∫ s in (0 : ℝ)..δ, f (t + s) = ∫ u in t..(t + δ), f u := by
      simp [intervalIntegral.integral_comp_add_left]
    have hadj : F t + ∫ u in t..(t + δ), f u = F (t + δ) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable 0 t) (hf_cont.intervalIntegrable t (t + δ))
    rw [hmul, hcomp]
    exact eq_sub_of_add_eq' hadj
  have hf_eq : ∀ t : ℝ, f t = c⁻¹ * (F (t + δ) - F t) := fun t ↦ by
    calc f t = c⁻¹ * (f t * c) := by
          rw [mul_comm (f t) c, ← mul_assoc, inv_mul_cancel₀ hδ, one_mul]
      _ = c⁻¹ * (F (t + δ) - F t) := by rw [hshift t]
  let α : ℂ := c⁻¹ * (f δ - 1)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (α * f t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ F (x + δ)) (f (t + δ)) t :=
      (hF_deriv (t + δ)).comp_add_const t δ
    have h2 : HasDerivAt (fun x : ℝ ↦ c⁻¹ * (F (x + δ) - F x))
        (c⁻¹ * (f (t + δ) - f t)) t :=
      (h1.sub (hF_deriv t)).const_mul c⁻¹
    have hval : c⁻¹ * (f (t + δ) - f t) = α * f t := by
      rw [hf_add t δ]
      dsimp only [α]
      ring
    rw [← hval]
    convert h2 using 1
    exact funext hf_eq
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-α * (t : ℂ)) * f t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
    have hcoe : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := by
      simpa [Complex.real_smul] using (hasDerivAt_id t).smul_const (1 : ℂ)
    have hlin : HasDerivAt (fun x : ℝ ↦ -α * (x : ℂ)) (-α) t := by
      simpa using hcoe.const_mul (-α)
    have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-α * (x : ℂ)))
        (Complex.exp (-α * (t : ℂ)) * (-α)) t :=
      hlin.cexp
    have hprod := hexp.mul (hf_deriv t)
    convert hprod using 1
    ring
  have hg_const : ∀ t : ℝ, g t = 1 := fun t ↦ by
    have h0 : g t = g 0 :=
      is_const_of_deriv_eq_zero (fun x ↦ (hg_deriv x).differentiableAt)
        (fun x ↦ (hg_deriv x).deriv) t 0
    simpa [g, hf_zero] using h0
  have hf_exp : ∀ t : ℝ, f t = Complex.exp (α * (t : ℂ)) := fun t ↦ by
    have hgt : Complex.exp (-α * (t : ℂ)) * f t = 1 := hg_const t
    calc f t = Complex.exp (α * (t : ℂ)) * (Complex.exp (-α * (t : ℂ)) * f t) := by
          rw [← mul_assoc, ← Complex.exp_add]
          have : α * (t : ℂ) + -α * (t : ℂ) = 0 := by ring
          rw [this, Complex.exp_zero, one_mul]
      _ = Complex.exp (α * (t : ℂ)) := by rw [hgt, mul_one]
  have hα_re : α.re = 0 := by
    have hnorm : ‖f 1‖ = 1 := Circle.norm_coe _
    rw [hf_exp 1, Complex.ofReal_one, mul_one, Complex.norm_exp] at hnorm
    exact Real.exp_injective (by simpa using hnorm)
  have hα_eq : α = (α.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hα_re]
  have hχ_eq : χ = basicRealChar (Multiplicative.ofAdd (α.im / (2 * Real.pi))) := by
    ext t
    rw [coe_basicRealChar_apply]
    have hft : (χ t : ℂ) = f (Multiplicative.toAdd t) := by simp [f]
    conv_lhs => rw [hft, hf_exp, hα_eq]
    congr 1
    simp only [toAdd_ofAdd]
    push_cast
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    field_simp [hpi]
  exact ⟨Multiplicative.ofAdd (α.im / (2 * Real.pi)), hχ_eq,
    fun η hη ↦ basicRealChar_injective (hη.symm.trans hχ_eq)⟩

private theorem continuousAt_one_multiplicativeRealEquiv
    (toFun : PontryaginDual (Multiplicative ℝ) → Multiplicative ℝ)
    (ht : ∀ χ, χ = basicRealChar (toFun χ)) :
    ContinuousAt toFun 1 := by
  have h1 : toFun 1 = 1 :=
    basicRealChar_injective ((ht 1).symm.trans basicRealChar_one.symm)
  rw [ContinuousAt, h1]
  have hnhds : Filter.Tendsto (fun χ ↦ Multiplicative.toAdd (toFun χ)) (𝓝 1) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η : ℝ := min 1 (4 * ε)
    have hη_pos : 0 < η := lt_min one_pos (by positivity)
    let K : Set (Multiplicative ℝ) := Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1
    let U : Set Circle := {z : Circle | ‖(z : ℂ) - 1‖ < η}
    have hK : IsCompact K := isCompact_Icc.image continuous_ofAdd
    have hU : IsOpen U :=
      isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const
    let V : Set (PontryaginDual (Multiplicative ℝ)) := {χ | Set.MapsTo χ K U}
    have hV_open : IsOpen V :=
      isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hK hU)
    have h1V : (1 : PontryaginDual (Multiplicative ℝ)) ∈ V := fun _ _ ↦ by
      simpa [U] using hη_pos
    filter_upwards [hV_open.mem_nhds h1V] with χ hχ
    set x : ℝ := Multiplicative.toAdd (toFun χ)
    have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(Circle.exp (2 * Real.pi * x * t) : ℂ) - 1‖ < η := by
      intro t htIcc
      have hmem := hχ ⟨t, htIcc, rfl⟩
      rw [ht χ] at hmem
      simpa [U, x] using hmem
    have hx_lt : |x| < 1 / 4 := by
      by_contra hx_ge
      push Not at hx_ge
      have hx_pos : 0 < |x| := lt_of_lt_of_le (by norm_num) hx_ge
      set t : ℝ := 1 / (4 * |x|)
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_one (by positivity)]
        linarith
      have hlt : ‖(Circle.exp (2 * Real.pi * x * t) : ℂ) - 1‖ < 1 :=
        (hbound t htIcc).trans_le (min_le_left _ _)
      have hcos : Real.cos (2 * Real.pi * x * t) = 0 := by
        rcases le_or_gt 0 x with hx0 | hx0
        · have habs : |x| = x := abs_of_nonneg hx0
          have harg : 2 * Real.pi * x * t = Real.pi / 2 := by
            simp only [t, habs]
            have hxne : x ≠ 0 := (habs ▸ hx_pos).ne'
            field_simp [hxne]
            ring
          rw [harg, Real.cos_pi_div_two]
        · have habs : |x| = -x := abs_of_neg hx0
          have harg : 2 * Real.pi * x * t = -(Real.pi / 2) := by
            simp only [t, habs]
            have hxne : x ≠ 0 := hx0.ne
            field_simp [hxne]
            ring
          rw [harg, Real.cos_neg, Real.cos_pi_div_two]
      have hre : ((Circle.exp (2 * Real.pi * x * t) : ℂ) - 1).re = -1 := by
        rw [Complex.sub_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, hcos, Complex.one_re,
          zero_sub]
      have hge1 : (1 : ℝ) ≤ ‖(Circle.exp (2 * Real.pi * x * t) : ℂ) - 1‖ := by
        have h := Complex.abs_re_le_norm ((Circle.exp (2 * Real.pi * x * t) : ℂ) - 1)
        rw [hre] at h
        simpa using h
      linarith
    have h1Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hlt1 : ‖(Circle.exp (2 * Real.pi * x * 1) : ℂ) - 1‖ < 4 * ε :=
      (hbound 1 h1Icc).trans_le (min_le_right _ _)
    have hjordan : 4 * |x| ≤ Real.sin (2 * Real.pi * |x|) := by
      have h0 : 0 ≤ 2 * Real.pi * |x| := by positivity
      have hle : 2 * Real.pi * |x| ≤ Real.pi / 2 := by
        have hpi := Real.pi_pos
        nlinarith
      have h := Real.mul_le_sin h0 hle
      have hlhs : 2 / Real.pi * (2 * Real.pi * |x|) = 4 * |x| := by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hpi]
        ring
      rwa [hlhs] at h
    have hsin_le : Real.sin (2 * Real.pi * |x|) ≤
        ‖(Circle.exp (2 * Real.pi * x * 1) : ℂ) - 1‖ := by
      have him : ((Circle.exp (2 * Real.pi * x * 1) : ℂ) - 1).im = Real.sin (2 * Real.pi * x) := by
        rw [mul_one, Complex.sub_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
          Complex.one_im, sub_zero]
      have habs_sin : Real.sin (2 * Real.pi * |x|) = |Real.sin (2 * Real.pi * x)| := by
        rcases le_or_gt 0 x with hx0 | hx0
        · rw [abs_of_nonneg hx0, abs_of_nonneg]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
            (by nlinarith [Real.pi_pos, abs_of_nonneg hx0])
        · have hneg : Real.sin (2 * Real.pi * |x|) = -Real.sin (2 * Real.pi * x) := by
            rw [abs_of_neg hx0, mul_neg, Real.sin_neg]
          have hnonneg : 0 ≤ Real.sin (2 * Real.pi * |x|) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
              (by nlinarith [Real.pi_pos])
          calc Real.sin (2 * Real.pi * |x|)
              = |Real.sin (2 * Real.pi * |x|)| := (abs_of_nonneg hnonneg).symm
            _ = |-Real.sin (2 * Real.pi * x)| := by rw [hneg]
            _ = |Real.sin (2 * Real.pi * x)| := abs_neg _
      rw [habs_sin, ← him]
      exact Complex.abs_im_le_norm _
    rw [Real.dist_eq, sub_zero]
    linarith
  have hcomp := (continuous_ofAdd.tendsto 0).comp hnhds
  simpa [Function.comp_def] using hcomp

/-- Self-duality of `Multiplicative ℝ`: the topological group isomorphism sending
`basicRealChar ξ` to `ξ`. -/
def multiplicativeRealEquiv :
    PontryaginDual (Multiplicative ℝ) ≃ₜ* Multiplicative ℝ :=
  let toFun : PontryaginDual (Multiplicative ℝ) → Multiplicative ℝ :=
    fun χ ↦ (existsUnique_multiplicativeReal_eq χ).choose
  have hspec : ∀ χ, χ = basicRealChar (toFun χ) :=
    fun χ ↦ (existsUnique_multiplicativeReal_eq χ).choose_spec.1
  have hleft : Function.LeftInverse basicRealChar toFun := fun χ ↦ (hspec χ).symm
  have hright : Function.RightInverse basicRealChar toFun := fun ξ ↦
    basicRealChar_injective (hspec (basicRealChar ξ)).symm
  have hmul : ∀ χ₁ χ₂, toFun (χ₁ * χ₂) = toFun χ₁ * toFun χ₂ := fun χ₁ χ₂ ↦
    basicRealChar_injective <| by
      rw [← hspec (χ₁ * χ₂), basicRealChar_mul, ← hspec χ₁, ← hspec χ₂]
  let toHom : PontryaginDual (Multiplicative ℝ) →* Multiplicative ℝ :=
    { toFun := toFun
      map_one' := basicRealChar_injective ((hspec 1).symm.trans basicRealChar_one.symm)
      map_mul' := hmul }
  { toFun := toFun
    invFun := basicRealChar
    left_inv := hleft
    right_inv := hright
    map_mul' := hmul
    continuous_toFun :=
      continuous_of_continuousAt_one toHom
        (continuousAt_one_multiplicativeRealEquiv toFun hspec)
    continuous_invFun :=
      ContinuousMonoidHom.continuous_of_continuous_uncurry basicRealChar <|
        Circle.exp.continuous.comp <|
          (continuous_const.mul (continuous_toAdd.comp continuous_fst)).mul
            (continuous_toAdd.comp continuous_snd) }

/-- Defining equation of `PontryaginDual.multiplicativeRealEquiv.symm`. -/
theorem multiplicativeRealEquiv_symm_def :
    ⇑multiplicativeRealEquiv.symm = basicRealChar :=
  (rfl)

/-- The inverse of `PontryaginDual.multiplicativeRealEquiv` sends `ξ` to `basicRealChar ξ`. -/
@[simp]
theorem multiplicativeRealEquiv_symm_apply (ξ : Multiplicative ℝ) :
    multiplicativeRealEquiv.symm ξ = basicRealChar ξ :=
  (rfl)

/-- `PontryaginDual.multiplicativeRealEquiv` sends `basicRealChar ξ` back to `ξ`. -/
@[simp]
theorem multiplicativeRealEquiv_basicRealChar (ξ : Multiplicative ℝ) :
    multiplicativeRealEquiv (basicRealChar ξ) = ξ :=
  multiplicativeRealEquiv.apply_symm_apply ξ

/-- Evaluating a character of `Multiplicative ℝ` via `PontryaginDual.multiplicativeRealEquiv`. -/
theorem apply_eq_circleExp_multiplicativeRealEquiv
    (χ : PontryaginDual (Multiplicative ℝ)) (t : Multiplicative ℝ) :
    χ t = Circle.exp (2 * Real.pi * Multiplicative.toAdd (multiplicativeRealEquiv χ) *
      Multiplicative.toAdd t) := by
  conv_lhs => rw [← multiplicativeRealEquiv.symm_apply_apply χ]
  rfl

private def posRealLogEquiv : ℝ≥0ˣ ≃ₜ* Multiplicative ℝ where
  toFun t := Multiplicative.ofAdd (Real.log (t : ℝ))
  invFun x := Units.mk0 ⟨Real.exp (Multiplicative.toAdd x), (Real.exp_pos _).le⟩
    (NNReal.coe_ne_zero.mp (Real.exp_pos _).ne')
  left_inv t := by
    apply Units.ext
    apply NNReal.eq
    exact Real.exp_log (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr t.ne_zero))
  right_inv x := by
    apply Multiplicative.toAdd.injective
    change Real.log (Real.exp (Multiplicative.toAdd x)) = Multiplicative.toAdd x
    exact Real.log_exp _
  map_mul' s t := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd, Units.val_mul, NNReal.coe_mul]
    exact Real.log_mul
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr s.ne_zero)).ne'
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr t.ne_zero)).ne'
  continuous_toFun := by
    refine continuous_ofAdd.comp (continuous_iff_continuousAt.mpr fun t ↦ ?_)
    have ht : ((t : ℝ≥0) : ℝ) ≠ 0 :=
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr t.ne_zero)).ne'
    exact ContinuousAt.comp (f := fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0) : ℝ))
      (Real.continuousAt_log ht)
      (NNReal.continuous_coe.comp Units.continuous_val).continuousAt
  continuous_invFun :=
    Units.isEmbedding_val₀.continuous_iff.mpr <|
      Continuous.subtype_mk (Real.continuous_exp.comp continuous_toAdd) _

/-- The basic continuous character `t ↦ exp(2π i ξ log t)` of `ℝ≥0ˣ`. -/
def posRealChar (ξ : Multiplicative ℝ) : PontryaginDual ℝ≥0ˣ :=
  (basicRealChar ξ).comp (ContinuousMonoidHom.toContinuousMonoidHom posRealLogEquiv)

/-- Defining equation of `PontryaginDual.posRealChar`. -/
theorem posRealChar_def (ξ : Multiplicative ℝ) :
    (posRealChar ξ : ℝ≥0ˣ → Circle) = fun t : ℝ≥0ˣ ↦
      Circle.exp (2 * Real.pi * Multiplicative.toAdd ξ * Real.log (t : ℝ)) :=
  (rfl)

/-- Evaluation of `PontryaginDual.posRealChar ξ` at `t : ℝ≥0ˣ`. -/
@[simp]
theorem posRealChar_apply (ξ : Multiplicative ℝ) (t : ℝ≥0ˣ) :
    posRealChar ξ t = Circle.exp (2 * Real.pi * Multiplicative.toAdd ξ * Real.log (t : ℝ)) :=
  (rfl)

/-- Pontryagin duality for `ℝ≥0ˣ`: the topological group isomorphism
`PontryaginDual ℝ≥0ˣ ≃ₜ* Multiplicative ℝ` whose inverse sends `ξ` to `posRealChar ξ`. -/
def posRealEquiv : PontryaginDual ℝ≥0ˣ ≃ₜ* Multiplicative ℝ :=
  (congr posRealLogEquiv).trans multiplicativeRealEquiv

/-- Defining equation of `PontryaginDual.posRealEquiv.symm`. -/
theorem posRealEquiv_symm_def : ⇑posRealEquiv.symm = posRealChar :=
  (rfl)

/-- The inverse of `PontryaginDual.posRealEquiv` sends `ξ` to `posRealChar ξ`. -/
@[simp]
theorem posRealEquiv_symm_apply (ξ : Multiplicative ℝ) :
    posRealEquiv.symm ξ = posRealChar ξ :=
  (rfl)

/-- `PontryaginDual.posRealEquiv` sends `posRealChar ξ` back to `ξ`. -/
@[simp]
theorem posRealEquiv_posRealChar (ξ : Multiplicative ℝ) :
    posRealEquiv (posRealChar ξ) = ξ :=
  posRealEquiv.apply_symm_apply ξ

/-- Evaluating a character of `ℝ≥0ˣ` via `PontryaginDual.posRealEquiv`. -/
theorem apply_eq_circleExp_posRealEquiv (χ : PontryaginDual ℝ≥0ˣ) (t : ℝ≥0ˣ) :
    χ t = Circle.exp (2 * Real.pi * Multiplicative.toAdd (posRealEquiv χ) * Real.log (t : ℝ)) := by
  conv_lhs => rw [← posRealEquiv.symm_apply_apply χ]
  rfl

end PontryaginDual

/-! ### One-Parameter Subgroup Rigidity -/

namespace ContinuousMonoidHom

/-- Every continuous homomorphism from a connected topological group into a discrete group is
trivial. -/
theorem eq_one_of_connected_discrete {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [ConnectedSpace G] [DiscreteTopology H]
    (f : G →ₜ* H) : f = 1 := by
  ext g
  have hclopen : IsClopen ((f : G → H) ⁻¹' {1}) :=
    (isClopen_discrete ({1} : Set H)).preimage f.continuous
  have hne : ((f : G → H) ⁻¹' {1}).Nonempty := ⟨1, map_one f⟩
  have huniv : (f : G → H) ⁻¹' {1} = Set.univ := hclopen.eq_univ hne
  have hg : g ∈ (f : G → H) ⁻¹' {1} := huniv ▸ Set.mem_univ g
  simpa using hg

/-- Every continuous endomorphism of `Multiplicative ℝ` is scalar multiplication by a unique real
constant. -/
theorem existsUnique_multiplicativeReal_eq_smul
    (γ : Multiplicative ℝ →ₜ* Multiplicative ℝ) :
    ∃! c : ℝ, ∀ t : ℝ, Multiplicative.toAdd (γ (Multiplicative.ofAdd t)) = c * t := by
  let g : ℝ →+ ℝ :=
    { toFun := fun t ↦ Multiplicative.toAdd (γ (Multiplicative.ofAdd t))
      map_zero' := by simp
      map_add' := fun s t ↦ by simp [ofAdd_add, map_mul] }
  have hg_cont : Continuous g := continuous_toAdd.comp (γ.continuous.comp continuous_ofAdd)
  refine ⟨g 1, fun t ↦ ?_, fun c hc ↦ ?_⟩
  · have h := map_real_smul g hg_cont t (1 : ℝ)
    simpa [g, smul_eq_mul, mul_comm] using h
  · simpa [g] using (hc 1).symm

/-- Every continuous homomorphism `ℝ≥0ˣ →ₜ* Multiplicative ℝ` is a unique real multiple of
`Real.log`. -/
theorem existsUnique_posReal_to_multiplicativeReal_eq (γ : ℝ≥0ˣ →ₜ* Multiplicative ℝ) :
    ∃! c : ℝ, ∀ t : ℝ≥0ˣ, Multiplicative.toAdd (γ t) = c * Real.log (t : ℝ) := by
  let γ' : Multiplicative ℝ →ₜ* Multiplicative ℝ :=
    γ.comp (ContinuousMonoidHom.toContinuousMonoidHom PontryaginDual.posRealLogEquiv.symm)
  obtain ⟨c, hc, huniq⟩ := existsUnique_multiplicativeReal_eq_smul γ'
  refine ⟨c, fun t ↦ ?_, fun c' hc' ↦ huniq c' fun s ↦ ?_⟩
  · have ht := hc (Real.log (t : ℝ))
    have hlog : PontryaginDual.posRealLogEquiv.symm (Multiplicative.ofAdd (Real.log (t : ℝ))) = t :=
      PontryaginDual.posRealLogEquiv.symm_apply_apply t
    simpa [γ', hlog] using ht
  · have hs := hc' (PontryaginDual.posRealLogEquiv.symm (Multiplicative.ofAdd s))
    have hexp : Real.log ((PontryaginDual.posRealLogEquiv.symm (Multiplicative.ofAdd s) : ℝ)) =
        s := by
      have h := PontryaginDual.posRealLogEquiv.apply_symm_apply (Multiplicative.ofAdd s)
      exact Multiplicative.ofAdd.injective h
    simpa [γ', hexp] using hs

end ContinuousMonoidHom

/-! ### Compact-Abelian Peter–Weyl Character Hilbert Basis and Countability -/

namespace PontryaginDual

section CompactAbelian

variable {K : Type*} [CommGroup K] [TopologicalSpace K]

/-- A continuous character of `K`, viewed as a complex-valued continuous function `C(K, ℂ)`. -/
def charContinuousMap (ψ : PontryaginDual K) : C(K, ℂ) :=
  ⟨fun k ↦ (ψ k : ℂ), continuous_subtype_val.comp ψ.continuous⟩

/-- Defining equation of `PontryaginDual.charContinuousMap`. -/
theorem charContinuousMap_def (ψ : PontryaginDual K) :
    (charContinuousMap ψ : K → ℂ) = fun k ↦ (ψ k : ℂ) :=
  (rfl)

/-- Evaluation of `PontryaginDual.charContinuousMap ψ` at `k : K`. -/
@[simp]
theorem charContinuousMap_apply (ψ : PontryaginDual K) (k : K) :
    charContinuousMap ψ k = (ψ k : ℂ) :=
  (rfl)

private def charLinearChar (ψ : PontryaginDual K) : K →* ℂˣ :=
  Circle.toUnits.comp ψ.toMonoidHom

private def charRep (ψ : PontryaginDual K) : ContRepresentation ℂ K ℂ :=
  .ofMonoidHom
    { toFun := fun k ↦ (ψ k : ℂ) • (1 : ℂ →L[ℂ] ℂ)
      map_one' := ContinuousLinearMap.ext fun z ↦ by simp
      map_mul' := fun x y ↦ ContinuousLinearMap.ext fun z ↦ by
        simp [mul_assoc]
        ring }

private theorem charRep_apply (ψ : PontryaginDual K) (k : K) (z : ℂ) :
    charRep ψ k z = (ψ k : ℂ) * z :=
  (rfl)

private theorem toRepresentation_charRep (ψ : PontryaginDual K) :
    (charRep ψ).toRepresentation = Representation.ofLinearCharacter (charLinearChar ψ) :=
  MonoidHom.ext fun k ↦ LinearMap.ext fun z ↦ by
    rw [Representation.ofLinearCharacter_apply]
    rfl

private theorem continuous_charRep (ψ : PontryaginDual K) : Continuous (charRep ψ) :=
  Continuous.congr (f := fun k : K ↦ (ψ k : ℂ) • (1 : ℂ →L[ℂ] ℂ))
    ((continuous_subtype_val.comp ψ.continuous).smul continuous_const)
    fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl

private theorem isUnitary_charRep (ψ : PontryaginDual K) :
    ContRepresentation.IsUnitary (charRep ψ) := by
  rw [ContRepresentation.isUnitary_iff_norm_map]
  intro k z
  rw [charRep_apply, norm_mul, Circle.norm_coe, one_mul]

private theorem isIrreducible_charRep (ψ : PontryaginDual K) :
    Representation.IsIrreducible (charRep ψ).toRepresentation := by
  rw [toRepresentation_charRep]
  infer_instance

private theorem nonempty_equiv_charRep_iff {ψ₁ ψ₂ : PontryaginDual K} :
    Nonempty ((charRep ψ₁).Equiv (charRep ψ₂)) ↔ ψ₁ = ψ₂ := by
  refine ⟨fun ⟨φ⟩ ↦ PontryaginDual.ext fun k ↦ Circle.ext ?_, fun h ↦ h ▸ ⟨.refl _⟩⟩
  have h1 : φ (1 : ℂ) ≠ 0 := by
    intro h0
    have := φ.symm_apply_apply (1 : ℂ)
    rw [h0, map_zero] at this
    exact one_ne_zero this.symm
  have hlin : ∀ c : ℂ, φ c = c * φ 1 := fun c ↦ by
    simpa [smul_eq_mul] using map_smul φ c (1 : ℂ)
  have hx := congrArg (fun g : ℂ →L[ℂ] ℂ ↦ g 1) (φ.toContIntertwiningMap.isIntertwining' k)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, charRep_apply, mul_one] at hx
  refine mul_right_cancel₀ h1 ?_
  calc (ψ₁ k : ℂ) * φ 1 = φ (ψ₁ k : ℂ) := (hlin _).symm
    _ = (ψ₂ k : ℂ) * φ 1 := hx

variable (K) in
private def charIrrepModel (ψ : PontryaginDual K) : TauCeti.IrrepModel ℂ K where
  dim := 1
  rep := ContinuousLinearEquiv.congr
    (TauCeti.IrrepModel.oneDimensionalEquiv (𝕜 := ℂ)).toContinuousLinearEquiv (charRep ψ)
  continuous_rep := ContinuousLinearEquiv.continuous_congr _ (continuous_charRep ψ)
  isUnitary := (isUnitary_charRep ψ).congr TauCeti.IrrepModel.oneDimensionalEquiv
  isIrreducible := ContinuousLinearEquiv.isIrreducible_congr _ (isIrreducible_charRep ψ)

private theorem charIrrepModel_dim (ψ : PontryaginDual K) :
    (charIrrepModel K ψ).dim = 1 :=
  (rfl)

private theorem charIrrepModel_rep_apply (ψ : PontryaginDual K) (k : K)
    (v : EuclideanSpace ℂ (Fin (charIrrepModel K ψ).dim)) :
    (charIrrepModel K ψ).rep k v = (ψ k : ℂ) • v := by
  change EuclideanSpace ℂ (Fin 1) at v
  change ContinuousLinearEquiv.congr
    (TauCeti.IrrepModel.oneDimensionalEquiv (𝕜 := ℂ)).toContinuousLinearEquiv
    (charRep ψ) k v = (ψ k : ℂ) • v
  rw [ContinuousLinearEquiv.congr_apply, charRep_apply, ← smul_eq_mul, map_smul]
  exact congrArg ((ψ k : ℂ) • ·)
    (LinearIsometryEquiv.apply_symm_apply TauCeti.IrrepModel.oneDimensionalEquiv v)

private theorem isIrrepSkeleton_charIrrepModel :
    TauCeti.IsIrrepSkeleton (charIrrepModel K) where
  pairwise_isEmpty_equiv ψ₁ ψ₂ hne :=
    ⟨fun φ ↦ hne <| nonempty_equiv_charRep_iff.mp ⟨
      ((charRep ψ₁).congrEquiv
        (TauCeti.IrrepModel.oneDimensionalEquiv (𝕜 := ℂ)).toContinuousLinearEquiv).trans <|
        φ.trans ((charRep ψ₂).congrEquiv
          (TauCeti.IrrepModel.oneDimensionalEquiv (𝕜 := ℂ)).toContinuousLinearEquiv).symm⟩⟩
  exists_congr_eq n π hπ hu hirr := by
    have := hirr
    have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = 1 :=
      Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative π.toRepresentation
    have hn : n = 1 := by simpa using hdim
    subst hn
    let e0 : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] ℂ :=
      (TauCeti.IrrepModel.oneDimensionalEquiv (𝕜 := ℂ)).symm
    let π' : ContRepresentation ℂ K ℂ :=
      ContinuousLinearEquiv.congr e0.toContinuousLinearEquiv π
    have hπ' : Continuous π' := ContinuousLinearEquiv.continuous_congr _ hπ
    have hu' : ContRepresentation.IsUnitary π' := hu.congr e0
    have hsmul : ∀ (k : K) (z : ℂ), π' k z = z * π' k 1 := fun k z ↦ by
      simpa using (π' k).map_smul z (1 : ℂ)
    rw [ContRepresentation.isUnitary_iff_norm_map] at hu'
    have hnorm : ∀ k : K, ‖π' k 1‖ = 1 := fun k ↦ by
      simpa using hu' k (1 : ℂ)
    let ψ : PontryaginDual K :=
      { toFun := fun k ↦ ⟨π' k 1, mem_sphere_zero_iff_norm.2 (hnorm k)⟩
        map_one' := Circle.ext (by simp)
        map_mul' := fun x y ↦ Circle.ext (by
          change π' (x * y) 1 = π' x 1 * π' y 1
          rw [_root_.map_mul]
          change π' x (π' y 1) = π' x 1 * π' y 1
          rw [hsmul x (π' y 1), mul_comm])
        continuous_toFun :=
          Continuous.subtype_mk
            ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).continuous.comp hπ') _ }
    have hchar : charRep ψ = π' := by
      refine DFunLike.ext _ _ fun k ↦ ContinuousLinearMap.ext fun z ↦ ?_
      rw [charRep_apply, hsmul k z, mul_comm]
      rfl
    refine ⟨ψ, LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin 1)), ?_⟩
    refine DFunLike.ext _ _ fun k ↦ ContinuousLinearMap.ext fun v ↦ ?_
    change ContinuousLinearEquiv.congr
      (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin 1))).toContinuousLinearEquiv π k v =
      ContinuousLinearEquiv.congr
        (TauCeti.IrrepModel.oneDimensionalEquiv (𝕜 := ℂ)).toContinuousLinearEquiv
        (charRep ψ) k v
    rw [hchar]
    simp [π', e0]

private def charPeterWeylIndexEquiv :
    (Σ ψ : PontryaginDual K, Fin (charIrrepModel K ψ).dim × Fin (charIrrepModel K ψ).dim) ≃
      PontryaginDual K :=
  ((Equiv.sigmaCongrRight fun ψ ↦
      (Equiv.prodCongr (finCongr (charIrrepModel_dim ψ))
        (finCongr (charIrrepModel_dim ψ))).trans (Equiv.prodUnique (Fin 1) (Fin 1))).trans
    (Equiv.sigmaUnique (PontryaginDual K) fun _ ↦ Fin 1)).trans (Equiv.inv (PontryaginDual K))

private theorem charPeterWeylIndexEquiv_symm_fst (ψ : PontryaginDual K) :
    (charPeterWeylIndexEquiv.symm ψ).1 = ψ⁻¹ := by
  have h : charPeterWeylIndexEquiv (charPeterWeylIndexEquiv.symm ψ) = ψ :=
    Equiv.apply_symm_apply _ ψ
  change (charPeterWeylIndexEquiv.symm ψ).1⁻¹ = ψ at h
  simpa using congrArg Inv.inv h

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- A continuous character of a compact abelian group `K`, viewed as an element of
`L²(K, TauCeti.haarProb K)`. -/
def charLp (ψ : PontryaginDual K) : Lp ℂ 2 (TauCeti.haarProb K) :=
  ContinuousMap.toLp 2 (TauCeti.haarProb K) ℂ (charContinuousMap ψ)

/-- Defining equation of `PontryaginDual.charLp`. -/
theorem charLp_def (ψ : PontryaginDual K) :
    charLp ψ = ContinuousMap.toLp 2 (TauCeti.haarProb K) ℂ (charContinuousMap ψ) :=
  (rfl)

/-- Almost-everywhere representative of `PontryaginDual.charLp ψ`. -/
theorem coeFn_charLp (ψ : PontryaginDual K) :
    (charLp ψ : K → ℂ) =ᵐ[TauCeti.haarProb K] fun k ↦ (ψ k : ℂ) :=
  ContinuousMap.coeFn_toLp (TauCeti.haarProb K) (charContinuousMap ψ)

private theorem peterWeylFamily_charIrrepModel (ψ : PontryaginDual K) :
    TauCeti.peterWeylFamily (charIrrepModel K) (charPeterWeylIndexEquiv.symm ψ) = charLp ψ := by
  let y := charPeterWeylIndexEquiv.symm ψ
  have hab : y.2.1 = y.2.2 := by
    apply (finCongr (charIrrepModel_dim y.1)).injective
    exact Subsingleton.elim _ _
  have hsqrt : ((Real.sqrt ((charIrrepModel K y.1).dim : ℝ) : ℝ) : ℂ) = 1 := by
    norm_num [charIrrepModel_dim]
  apply Lp.ext
  filter_upwards [TauCeti.coeFn_peterWeylFamily (charIrrepModel K) y, coeFn_charLp ψ]
    with k hx hy
  rw [hx, hy]
  calc
    _ = 1 * ⟪(charIrrepModel K y.1).rep k ((charIrrepModel K y.1).basis y.2.1),
          (charIrrepModel K y.1).basis y.2.2⟫_ℂ :=
      congrArg (· * ⟪(charIrrepModel K y.1).rep k ((charIrrepModel K y.1).basis y.2.1),
        (charIrrepModel K y.1).basis y.2.2⟫_ℂ) hsqrt
    _ = (ψ k : ℂ) := by
      rw [one_mul, charIrrepModel_rep_apply, hab, inner_smul_left,
        inner_self_eq_norm_sq_to_K, (charIrrepModel K y.1).basis.norm_eq_one]
      norm_num
      have hy1 : y.1 = ψ⁻¹ := charPeterWeylIndexEquiv_symm_fst ψ
      rw [hy1, inv_apply, Circle.coe_inv_eq_conj, starRingEnd_self_apply]

/-- The continuous characters of a compact abelian group form an orthonormal family in
`L²(K, TauCeti.haarProb K)`. -/
theorem orthonormal_charLp : Orthonormal ℂ (charLp (K := K)) := by
  have hfun : (charLp (K := K)) =
      TauCeti.peterWeylFamily (charIrrepModel K) ∘ charPeterWeylIndexEquiv.symm :=
    funext fun ψ ↦ (peterWeylFamily_charIrrepModel ψ).symm
  rw [hfun]
  exact isIrrepSkeleton_charIrrepModel.orthonormal_peterWeylFamily.comp _
    charPeterWeylIndexEquiv.symm.injective

/-- The orthogonal complement of the span of the continuous characters in
`L²(K, TauCeti.haarProb K)` is trivial. -/
theorem orthogonal_span_charLp_eq_bot :
    (Submodule.span ℂ (Set.range (charLp (K := K))))ᗮ = ⊥ := by
  have hrange : Set.range (charLp (K := K)) =
      Set.range (TauCeti.peterWeylFamily (charIrrepModel K)) := by
    have hfun : (charLp (K := K)) =
        TauCeti.peterWeylFamily (charIrrepModel K) ∘ charPeterWeylIndexEquiv.symm :=
      funext fun ψ ↦ (peterWeylFamily_charIrrepModel ψ).symm
    rw [hfun, Set.range_comp, charPeterWeylIndexEquiv.symm.range_eq_univ, Set.image_univ]
  rw [hrange]
  exact isIrrepSkeleton_charIrrepModel.orthogonal_span_peterWeylFamily_eq_bot

variable (K) in
/-- **Compact-abelian Peter–Weyl character Hilbert basis**: the continuous characters of a compact
abelian group `K` form a Hilbert basis of `L²(K, TauCeti.haarProb K)`. -/
def hilbertBasis :
    HilbertBasis (PontryaginDual K) ℂ (Lp ℂ 2 (TauCeti.haarProb K)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_charLp (K := K))
    (orthogonal_span_charLp_eq_bot (K := K))

/-- Defining equation of `PontryaginDual.hilbertBasis`. -/
theorem hilbertBasis_def :
    hilbertBasis K =
      HilbertBasis.mkOfOrthogonalEqBot (orthonormal_charLp (K := K))
        (orthogonal_span_charLp_eq_bot (K := K)) :=
  (rfl)

/-- The `ψ`-th vector of `PontryaginDual.hilbertBasis K` is `charLp ψ`. -/
@[simp]
theorem hilbertBasis_apply (ψ : PontryaginDual K) : hilbertBasis K ψ = charLp ψ :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) ψ

/-- Almost-everywhere representative of the `ψ`-th basis vector of `PontryaginDual.hilbertBasis K`.
-/
theorem coeFn_hilbertBasis (ψ : PontryaginDual K) :
    (hilbertBasis K ψ : K → ℂ) =ᵐ[TauCeti.haarProb K] fun k ↦ (ψ k : ℂ) := by
  rw [hilbertBasis_apply]
  exact coeFn_charLp ψ

/-- The `ψ`-th Fourier coefficient of `f ∈ L²(K)` in `PontryaginDual.hilbertBasis K` is the Haar
integral against `star (ψ k : ℂ)`. -/
theorem hilbertBasis_repr_apply (f : Lp ℂ 2 (TauCeti.haarProb K)) (ψ : PontryaginDual K) :
    (hilbertBasis K).repr f ψ = ∫ k : K, star (ψ k : ℂ) * f k ∂TauCeti.haarProb K := by
  rw [(hilbertBasis K).repr_apply_apply, hilbertBasis_apply, MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [coeFn_charLp ψ] with k hk
  rw [hk, RCLike.inner_apply, mul_comm]
  rfl

/-- The `ψ`-th Fourier coefficient of `f ∈ L²(K)` in `PontryaginDual.hilbertBasis K` written using
the inverse character `ψ⁻¹`. -/
theorem hilbertBasis_repr_apply_inv (f : Lp ℂ 2 (TauCeti.haarProb K)) (ψ : PontryaginDual K) :
    (hilbertBasis K).repr f ψ =
      ∫ k : K, ((ψ⁻¹ k : Circle) : ℂ) * f k ∂TauCeti.haarProb K := by
  rw [hilbertBasis_repr_apply]
  congr 1
  ext k
  rw [inv_apply, Circle.coe_inv_eq_conj]
  rfl

/-- Parseval's identity for `PontryaginDual.hilbertBasis K`. -/
theorem tsum_norm_sq_hilbertBasis_repr (f : Lp ℂ 2 (TauCeti.haarProb K)) :
    ∑' ψ : PontryaginDual K, ‖(hilbertBasis K).repr f ψ‖ ^ 2 = ‖f‖ ^ 2 := by
  simpa only [(hilbertBasis K).repr_apply_apply] using
    (hilbertBasis K).tsum_norm_sq_inner f

end CompactAbelian

/-- The Pontryagin dual of a compact second-countable topological group is countable. -/
theorem countable_of_secondCountable {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K] :
    Countable (PontryaginDual K) :=
  TopologicalSpace.separableSpace_iff_countable.mp inferInstance

end PontryaginDual
