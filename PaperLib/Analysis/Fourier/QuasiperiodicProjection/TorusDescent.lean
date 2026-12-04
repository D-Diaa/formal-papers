/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.AddCircleMulti

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Periodic Parent Functions on $\mathbb{R}^n$ and Torus Rescaling

Box-periodic parent functions `UnitAddTorus.IsBoxPeriodic` of period `T` in each coordinate on
`Fin n → ℝ`, explicit rescaling `UnitAddTorus.toUnitTorus` and torus descent
`UnitAddTorus.toTorusFun` to `UnitAddTorus (Fin n)`, parent Fourier coefficients
`UnitAddTorus.parentFourierCoeff`, and polynomial decay / absolute summability bridges via
`TauCeti.UnitAddTorus.pow_mul_norm_mFourierCoeff_le`.

## Main declarations

* `UnitAddTorus.IsBoxPeriodic`, `UnitAddTorus.isBoxPeriodic_def`,
  `UnitAddTorus.isBoxPeriodic_iff`, `UnitAddTorus.isBoxPeriodic_iff_single`,
  `UnitAddTorus.IsBoxPeriodic.const`, `UnitAddTorus.IsBoxPeriodic.comp`,
  `UnitAddTorus.IsBoxPeriodic.add`, `UnitAddTorus.IsBoxPeriodic.smul`,
  `UnitAddTorus.IsBoxPeriodic.mul`
* `UnitAddTorus.toUnitTorus`, `UnitAddTorus.toUnitTorus_def`, `UnitAddTorus.toUnitTorus_apply`,
  `UnitAddTorus.continuous_toUnitTorus`, `UnitAddTorus.toUnitTorus_add_int_mul`,
  `UnitAddTorus.toUnitTorus_surjective`
* `UnitAddTorus.toTorusFun`, `UnitAddTorus.toTorusFun_def`, `UnitAddTorus.toTorusFun_coe`,
  `UnitAddTorus.toTorusFun_toUnitTorus`, `UnitAddTorus.continuous_toTorusFun`,
  `UnitAddTorus.exists_continuous_comp_toUnitTorus_eq`, `UnitAddTorus.mFourier_toUnitTorus`
* `UnitAddTorus.parentFourierCoeff`, `UnitAddTorus.parentFourierCoeff_def`,
  `UnitAddTorus.parentFourierCoeff_two_pi`, `UnitAddTorus.parentFourierCoeff_eq_mFourierCoeff`,
  `UnitAddTorus.pow_mul_norm_parentFourierCoeff_le`,
  `UnitAddTorus.summable_norm_parentFourierCoeff`
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate Pointwise Real

namespace UnitAddTorus

section BoxPeriodic

variable {n : ℕ} {α : Type*}

/-- A function `F : (Fin n → ℝ) → α` is `T`-periodic in each coordinate if translating by any
integer multiple of `T` in every coordinate preserves `F`. -/
def IsBoxPeriodic (T : ℝ) (F : (Fin n → ℝ) → α) : Prop :=
  ∀ (x : Fin n → ℝ) (m : Fin n → ℤ), F (x + fun i ↦ (m i : ℝ) * T) = F x

/-- Definitional unfolding of `UnitAddTorus.IsBoxPeriodic`. -/
theorem isBoxPeriodic_def (T : ℝ) (F : (Fin n → ℝ) → α) :
    IsBoxPeriodic T F =
      ∀ (x : Fin n → ℝ) (m : Fin n → ℤ), F (x + fun i ↦ (m i : ℝ) * T) = F x := by
  rfl

theorem isBoxPeriodic_iff (T : ℝ) (F : (Fin n → ℝ) → α) :
    IsBoxPeriodic T F ↔
      ∀ (x : Fin n → ℝ) (m : Fin n → ℤ), F (x + fun i ↦ (m i : ℝ) * T) = F x :=
  Iff.rfl

/-- Characterization of `IsBoxPeriodic T F` via single-coordinate shifts `x + Pi.single i T`. -/
theorem isBoxPeriodic_iff_single (T : ℝ) (F : (Fin n → ℝ) → α) :
    IsBoxPeriodic T F ↔ ∀ (x : Fin n → ℝ) (i : Fin n), F (x + Pi.single i T) = F x := by
  classical
  constructor
  · intro hF x i
    have h := hF x (Pi.single i 1)
    convert h using 2
    ext j
    by_cases hj : j = i <;> simp [hj]
  · intro hsingle x m
    have hcoord (i : Fin n) (y : Fin n → ℝ) (k : ℤ) :
        F (y + Pi.single i ((k : ℝ) * T)) = F y := by
      have hper : Function.Periodic (fun t : ℝ ↦ F (y + Pi.single i t)) T := fun t ↦ by
        have h := hsingle (y + Pi.single i t) i
        rwa [add_assoc, ← Pi.single_add] at h
      simpa using hper.int_mul k 0
    have hfin : ∀ (S : Finset (Fin n)) (y : Fin n → ℝ),
        F (y + fun i ↦ if i ∈ S then (m i : ℝ) * T else 0) = F y := by
      intro S
      induction S using Finset.induction with
      | empty =>
        intro y
        have hz : (fun _ : Fin n ↦ (0 : ℝ)) = 0 := rfl
        simp only [Finset.notMem_empty, ↓reduceIte, hz, add_zero]
      | @insert a S ha ih =>
        intro y
        have hsplit : (fun i ↦ if i ∈ insert a S then (m i : ℝ) * T else 0) =
            (fun i ↦ if i ∈ S then (m i : ℝ) * T else 0) + Pi.single a ((m a : ℝ) * T) := by
          ext i
          by_cases hia : i = a
          · subst hia; simp [ha]
          · simp [hia]
        rw [hsplit, ← add_assoc, hcoord a, ih y]
    simpa using hfin Finset.univ x

theorem IsBoxPeriodic.const (T : ℝ) (c : α) :
    IsBoxPeriodic T (fun _ : Fin n → ℝ ↦ c) := fun _ _ ↦ rfl

theorem IsBoxPeriodic.comp {β : Type*} {T : ℝ} {F : (Fin n → ℝ) → α}
    (hF : IsBoxPeriodic T F) (g : α → β) : IsBoxPeriodic T (g ∘ F) :=
  fun x m ↦ congrArg g (hF x m)

theorem IsBoxPeriodic.add [Add α] {T : ℝ} {F G : (Fin n → ℝ) → α}
    (hF : IsBoxPeriodic T F) (hG : IsBoxPeriodic T G) : IsBoxPeriodic T (F + G) :=
  fun x m ↦ congrArg₂ (· + ·) (hF x m) (hG x m)

theorem IsBoxPeriodic.smul {R : Type*} [SMul R α] {T : ℝ} (c : R) {F : (Fin n → ℝ) → α}
    (hF : IsBoxPeriodic T F) : IsBoxPeriodic T (c • F) :=
  fun x m ↦ congrArg (c • ·) (hF x m)

theorem IsBoxPeriodic.mul [Mul α] {T : ℝ} {F G : (Fin n → ℝ) → α}
    (hF : IsBoxPeriodic T F) (hG : IsBoxPeriodic T G) : IsBoxPeriodic T (F * G) :=
  fun x m ↦ congrArg₂ (· * ·) (hF x m) (hG x m)

/-- Rescaling quotient map from `Fin n → ℝ` onto `UnitAddTorus (Fin n)` with period `T`. -/
def toUnitTorus (T : ℝ) (x : Fin n → ℝ) : UnitAddTorus (Fin n) :=
  fun i ↦ ((x i / T : ℝ) : UnitAddCircle)

/-- Definitional unfolding of `UnitAddTorus.toUnitTorus`. -/
theorem toUnitTorus_def (T : ℝ) (x : Fin n → ℝ) :
    toUnitTorus T x = fun i ↦ ((x i / T : ℝ) : UnitAddCircle) := by
  rfl

@[simp, grind =]
theorem toUnitTorus_apply (T : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    toUnitTorus T x i = ((x i / T : ℝ) : UnitAddCircle) :=
  rfl

theorem continuous_toUnitTorus (n : ℕ) (T : ℝ) : Continuous (toUnitTorus (n := n) T) :=
  continuous_pi fun i ↦
    continuous_quotient_mk'.comp ((continuous_apply (A := fun _ : Fin n ↦ ℝ) i).div_const T)

theorem toUnitTorus_add_int_mul {T : ℝ} (hT : T ≠ 0) (x : Fin n → ℝ) (m : Fin n → ℤ) :
    toUnitTorus T (x + fun i ↦ (m i : ℝ) * T) = toUnitTorus T x := by
  ext i
  simp only [toUnitTorus_apply, Pi.add_apply, add_div, mul_div_cancel_right₀ _ hT]
  simp

theorem toUnitTorus_surjective {T : ℝ} (hT : T ≠ 0) :
    Function.Surjective (toUnitTorus (n := n) T) := fun z ↦ by
  obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  refine ⟨fun i ↦ T * y i, ?_⟩
  ext i
  simp [toUnitTorus_apply, mul_div_cancel_left₀ _ hT]

/-- Explicit descent of a `T`-periodic function `F : (Fin n → ℝ) → α` to `UnitAddTorus (Fin n)`.
-/
def toTorusFun (T : ℝ) (F : (Fin n → ℝ) → α) (z : UnitAddTorus (Fin n)) : α :=
  F fun i ↦ T * (AddCircle.equivIco (1 : ℝ) 0 (z i) : ℝ)

/-- Definitional unfolding of `UnitAddTorus.toTorusFun`. -/
theorem toTorusFun_def (T : ℝ) (F : (Fin n → ℝ) → α) (z : UnitAddTorus (Fin n)) :
    toTorusFun T F z = F fun i ↦ T * (AddCircle.equivIco (1 : ℝ) 0 (z i) : ℝ) := by
  rfl

theorem toTorusFun_coe {T : ℝ} {F : (Fin n → ℝ) → α} (hF : IsBoxPeriodic T F)
    (y : Fin n → ℝ) :
    toTorusFun T F (fun i ↦ (y i : UnitAddCircle)) = F (fun i ↦ T * y i) := by
  obtain ⟨m, hm⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.1 (funext fun i ↦
    AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := (y i : UnitAddCircle)))
  have hrep : (fun i ↦ T * (AddCircle.equivIco (1 : ℝ) 0 (y i : UnitAddCircle) : ℝ)) =
      (fun i ↦ T * y i) + fun i ↦ ((-m i : ℤ) : ℝ) * T := by
    ext i
    have hmi' : (AddCircle.equivIco (1 : ℝ) 0 (y i : UnitAddCircle) : ℝ) = y i + (-m i : ℤ) := by
      have hmi := congrFun hm i
      simp only [Pi.add_apply] at hmi
      push_cast
      linarith
    rw [hmi']
    simp only [Pi.add_apply]
    push_cast
    ring
  rw [toTorusFun_def, hrep, hF]

@[simp, grind =]
theorem toTorusFun_toUnitTorus {T : ℝ} (hT : T ≠ 0) {F : (Fin n → ℝ) → α}
    (hF : IsBoxPeriodic T F) (x : Fin n → ℝ) :
    toTorusFun T F (toUnitTorus T x) = F x := by
  rw [toUnitTorus_def, toTorusFun_coe hF]
  congr 1 with i
  exact mul_div_cancel₀ _ hT

theorem continuous_toTorusFun [TopologicalSpace α] {T : ℝ} {F : (Fin n → ℝ) → α}
    (hFc : Continuous F) (hFp : IsBoxPeriodic T F) : Continuous (toTorusFun T F) := by
  refine TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.continuous_iff.2 ?_
  have hcomp : (fun y : Fin n → ℝ ↦ toTorusFun T F fun i ↦ (y i : UnitAddCircle)) =
      fun y ↦ F (fun i ↦ T * y i) := funext (toTorusFun_coe hFp)
  change Continuous fun y : Fin n → ℝ ↦ toTorusFun T F fun i ↦ (y i : UnitAddCircle)
  rw [hcomp]
  exact hFc.comp (continuous_pi fun i ↦
    continuous_const.mul (continuous_apply (A := fun _ : Fin n ↦ ℝ) i))

/-- A continuous `T`-periodic function on `Fin n → ℝ` (`T ≠ 0`) descends to a continuous function
on `UnitAddTorus (Fin n)` via `toUnitTorus T`. -/
theorem exists_continuous_comp_toUnitTorus_eq [TopologicalSpace α] {T : ℝ} (hT : T ≠ 0)
    {F : (Fin n → ℝ) → α} (hFc : Continuous F) (hFp : IsBoxPeriodic T F) :
    ∃ g : UnitAddTorus (Fin n) → α, Continuous g ∧ ∀ x, g (toUnitTorus T x) = F x := by
  have hG : Continuous fun y : Fin n → ℝ ↦ F (fun i ↦ T * y i) :=
    hFc.comp (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i))
  have hper : ∀ m : Fin n → ℤ,
      Function.Periodic (fun y : Fin n → ℝ ↦ F (fun i ↦ T * y i)) fun i ↦ (m i : ℝ) :=
    fun m y ↦ by
      have hmul : (fun i ↦ T * (y i + m i)) = (fun i ↦ T * y i) + fun i ↦ (m i : ℝ) * T := by
        ext i; simp only [Pi.add_apply]; ring
      simpa [hmul] using hFp (fun i ↦ T * y i) m
  obtain ⟨g, hg, hgx⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq hG hper
  refine ⟨g, hg, fun x ↦ ?_⟩
  rw [toUnitTorus_def, hgx]
  congr 1 with i
  exact mul_div_cancel₀ _ hT

theorem mFourier_toUnitTorus {T : ℝ} (hT : T ≠ 0) (k : Fin n → ℤ) (x : Fin n → ℝ) :
    mFourier k (toUnitTorus T x) = Complex.exp
        (Complex.I * ((2 * Real.pi / T : ℝ) : ℂ) * ∑ j : Fin n, (k j : ℂ) * (x j : ℂ)) := by
  rw [toUnitTorus_def, TauCeti.UnitAddTorus.mFourier_coe_apply, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  field_simp [Complex.ofReal_ne_zero.2 hT]

end BoxPeriodic

section ParentFourierCoeff

variable {n : ℕ}

/-- The `k`-th Fourier coefficient of a `T`-periodic parent function `F : (Fin n → ℝ) → ℂ` on
`[0, T]^n`: `T^(-n) ∫_{[0, T]^n} F(x) exp (-i (2π/T) ⟨k, x⟩) dx`. -/
def parentFourierCoeff (T : ℝ) (F : (Fin n → ℝ) → ℂ) (k : Fin n → ℤ) : ℂ :=
  ((T ^ n : ℝ) : ℂ)⁻¹ *
    ∫ x in Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) T),
      F x * Complex.exp
        (-(Complex.I * ((2 * Real.pi / T : ℝ) : ℂ) * ∑ j : Fin n, (k j : ℂ) * (x j : ℂ)))

/-- Definitional unfolding of `UnitAddTorus.parentFourierCoeff`. -/
theorem parentFourierCoeff_def (T : ℝ) (F : (Fin n → ℝ) → ℂ) (k : Fin n → ℤ) :
    parentFourierCoeff T F k = ((T ^ n : ℝ) : ℂ)⁻¹ *
      ∫ x in Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) T),
        F x * Complex.exp (-(Complex.I * ((2 * Real.pi / T : ℝ) : ℂ) *
          ∑ j : Fin n, (k j : ℂ) * (x j : ℂ))) := by
  rfl

/-- For `T = 2π`, the frequency scaling factor `2π / T` cancels to `1`, matching
`(2π)^(-n) ∫_{[0, 2π]^n} F(x) exp (-i ⟨k, x⟩) dx`. -/
theorem parentFourierCoeff_two_pi (F : (Fin n → ℝ) → ℂ) (k : Fin n → ℤ) :
    parentFourierCoeff (2 * Real.pi) F k = (((2 * Real.pi) ^ n : ℝ) : ℂ)⁻¹ *
      ∫ x in Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
        F x * Complex.exp (-(Complex.I * ∑ j : Fin n, (k j : ℂ) * (x j : ℂ))) := by
  simp [parentFourierCoeff_def]

/-- Bridge equating `parentFourierCoeff T F k` (`0 < T`) with `mFourierCoeff (toTorusFun T F) k` on
`UnitAddTorus (Fin n)`. -/
theorem parentFourierCoeff_eq_mFourierCoeff {T : ℝ} (hT : 0 < T) {F : (Fin n → ℝ) → ℂ}
    (hF : IsBoxPeriodic T F) (k : Fin n → ℤ) :
    parentFourierCoeff T F k = mFourierCoeff (toTorusFun T F) k := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ 0, parentFourierCoeff_def]
  simp only [Pi.zero_apply, zero_add]
  have hset : {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} =
      Set.univ.pi (fun _ : Fin n ↦ Set.Ioc (0 : ℝ) 1) := by ext x; simp
  have hsmul_set : T • Set.univ.pi (fun _ : Fin n ↦ Set.Ioc (0 : ℝ) 1) =
      Set.univ.pi (fun _ : Fin n ↦ Set.Ioc (0 : ℝ) T) := by
    ext x
    simp only [Set.mem_smul_set, Set.mem_univ_pi, Set.mem_Ioc]
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      exact ⟨mul_pos hT (hy i).1, by simpa using mul_le_mul_of_nonneg_left (hy i).2 hT.le⟩
    · intro hx
      refine ⟨fun i ↦ x i / T, fun i ↦ ⟨div_pos (hx i).1 hT, (div_le_one hT).2 (hx i).2⟩, ?_⟩
      ext i
      exact mul_div_cancel₀ _ hT.ne'
  let G : (Fin n → ℝ) → ℂ := fun x ↦ F x * Complex.exp
    (-(Complex.I * ((2 * Real.pi / T : ℝ) : ℂ) * ∑ j : Fin n, (k j : ℂ) * (x j : ℂ)))
  have hintegrand (y : Fin n → ℝ) :
      mFourier (-k) (fun i ↦ (y i : UnitAddCircle)) •
          toTorusFun T F (fun i ↦ (y i : UnitAddCircle)) = G (T • y) := by
    rw [smul_eq_mul, toTorusFun_coe hF, TauCeti.UnitAddTorus.mFourier_coe_apply, mul_comm]
    dsimp only [G]
    rw [show (fun i ↦ T * y i) = T • y from rfl]
    congr 2
    simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast; field_simp [Complex.ofReal_ne_zero.2 hT.ne']
  rw [hset]
  simp_rw [hintegrand]
  have hae : (Set.univ.pi fun _ : Fin n ↦ Set.Ioc (0 : ℝ) T) =ᵐ[volume]
      Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) T := by
    rw [volume_pi, Set.pi_univ_Icc]
    exact Measure.univ_pi_Ioc_ae_eq_Icc
  rw [MeasureTheory.Measure.setIntegral_comp_smul_of_pos volume G _ hT, Module.finrank_fin_fun,
    hsmul_set, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
    MeasureTheory.setIntegral_congr_set hae]

/-- Polynomial decay bound for `parentFourierCoeff` of a `C^s` periodic function `F`:
`(2π / T * ‖k‖) ^ s * ‖parentFourierCoeff T F k‖ ≤ M` whenever `‖iteratedFDeriv ℝ s F x‖ ≤ M`. -/
theorem pow_mul_norm_parentFourierCoeff_le {T : ℝ} (hT : 0 < T) {F : (Fin n → ℝ) → ℂ}
    (hFp : IsBoxPeriodic T F) {s : ℕ} (hFs : ContDiff ℝ s F) {M : ℝ}
    (hM : ∀ x : Fin n → ℝ, ‖iteratedFDeriv ℝ s F x‖ ≤ M) (k : Fin n → ℤ) :
    (2 * Real.pi / T * ‖k‖) ^ s * ‖parentFourierCoeff T F k‖ ≤ M := by
  rw [parentFourierCoeff_eq_mFourierCoeff hT hFp]
  let S : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := T • ContinuousLinearMap.id ℝ (Fin n → ℝ)
  have hlift : (fun y : Fin n → ℝ ↦ toTorusFun T F fun i ↦ (y i : UnitAddCircle)) = F ∘ S := by
    funext y; rw [toTorusFun_coe hFp]; rfl
  have hSnorm : ‖S‖ ≤ T := S.opNorm_le_bound hT.le fun y ↦ by
    simp [S, norm_smul, Real.norm_of_nonneg hT.le]
  have hcd : ContDiff ℝ s fun y : Fin n → ℝ ↦ toTorusFun T F fun i ↦ (y i : UnitAddCircle) := by
    rw [hlift]; exact hFs.comp S.contDiff
  have hbound (y : Fin n → ℝ) :
      ‖iteratedFDeriv ℝ s (fun y : Fin n → ℝ ↦ toTorusFun T F fun i ↦ (y i : UnitAddCircle)) y‖ ≤
        M * T ^ s := by
    rw [hlift, S.iteratedFDeriv_comp_right (hFs.of_le le_rfl) y le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (hM (S y)) (pow_le_pow_left₀ (norm_nonneg _) hSnorm s) (by positivity)
      ((norm_nonneg _).trans (hM 0))
  have hdec := TauCeti.UnitAddTorus.pow_mul_norm_mFourierCoeff_le hcd hbound k
  have heq : (2 * Real.pi * ‖k‖) ^ s * ‖mFourierCoeff (toTorusFun T F) k‖ =
      T ^ s * ((2 * Real.pi / T * ‖k‖) ^ s * ‖mFourierCoeff (toTorusFun T F) k‖) := by
    calc (2 * Real.pi * ‖k‖) ^ s * ‖mFourierCoeff (toTorusFun T F) k‖
        = (T * (2 * Real.pi / T * ‖k‖)) ^ s * ‖mFourierCoeff (toTorusFun T F) k‖ := by
          congr 2; field_simp [hT.ne']
      _ = T ^ s * ((2 * Real.pi / T * ‖k‖) ^ s * ‖mFourierCoeff (toTorusFun T F) k‖) := by
          rw [mul_pow, mul_assoc]
  rw [heq] at hdec
  exact (mul_le_mul_iff_right₀ (pow_pos hT s)).1 (by linarith)

/-- Absolute summability of `parentFourierCoeff T F` when `F` is `T`-periodic and `C^s` with
`n < s`. -/
theorem summable_norm_parentFourierCoeff {T : ℝ} (hT : 0 < T) {F : (Fin n → ℝ) → ℂ}
    (hFp : IsBoxPeriodic T F) {s : ℕ} (hs : n < s) (hFs : ContDiff ℝ s F) :
    Summable fun k : Fin n → ℤ ↦ ‖parentFourierCoeff T F k‖ := by
  simp_rw [parentFourierCoeff_eq_mFourierCoeff hT hFp]
  refine TauCeti.UnitAddTorus.summable_norm_mFourierCoeff (d := Fin n) (k := s)
    (by simpa using hs) ?_
  have hcomp : (fun y : Fin n → ℝ ↦ toTorusFun T F fun i ↦ (y i : UnitAddCircle)) =
      fun y ↦ F (fun i ↦ T * y i) := funext (toTorusFun_coe hFp)
  rw [hcomp]
  exact hFs.comp (contDiff_pi.2 fun i ↦
    contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff)

end ParentFourierCoeff

end UnitAddTorus

end
