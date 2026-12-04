module

public import PaperLib.Analysis.QuantitativeRectifiability.DyadicCubes
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Multivariate Fourier Parseval and Taylor Bounds on Dyadic Dilates

This module establishes the multivariate Fourier energy identity, high-frequency `L^2`
Parseval error, low-frequency Hessian `L^2` identity, and averaged 1D Taylor remainder
bounds on `11`-dilates of dyadic cubes.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology ComplexConjugate Pointwise
open MeasureTheory Set Filter

namespace MeasureTheory

/-- Local Haar measure space on `UnitAddCircle`. -/
local instance instUnitAddCircleMeasureSpace : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

section FourierSetup

variable {n : ℕ}

/-- The `ℤ^n`-periodic extension of a real-valued function on `Fin n → ℝ`. -/
def periodicExt (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  f (fun m ↦ Int.fract (x m))

@[simp]
lemma periodicExt_apply (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    periodicExt f x = f (fun m ↦ Int.fract (x m)) := rfl

lemma periodicExt_add_int (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (q : Fin n → ℤ) :
    periodicExt f (fun m ↦ x m + (q m : ℝ)) = periodicExt f x := by
  simp only [periodicExt, Int.fract_add_intCast]

lemma periodicExt_eq_of_mem_unitIco (f : (Fin n → ℝ) → ℝ) {x : Fin n → ℝ}
    (hx : x ∈ unitIcoCube n) : periodicExt f x = f x := by
  rw [periodicExt]
  congr 1
  funext m
  have hm := (mem_unitIcoCube_iff.mp hx) m
  exact Int.fract_eq_self.mpr hm

/-- Lift of a scalar function on `(0, 1]^n` to `UnitAddTorus (Fin n) → ℂ`. -/
def torusLift (f : (Fin n → ℝ) → ℝ) (t : UnitAddTorus (Fin n)) : ℂ :=
  ((f (UnitAddTorus.measurableEquivPiIoc (0 : Fin n → ℝ) t).1 : ℝ) : ℂ)

/-- Squared Euclidean frequency norm `|ξ|^2` on `ℤ^n`. -/
def kappaSq (ξ : Fin n → ℤ) : ℝ :=
  ∑ m : Fin n, (ξ m : ℝ) ^ 2

lemma kappaSq_nonneg (ξ : Fin n → ℤ) : 0 ≤ kappaSq ξ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
lemma kappaSq_zero : kappaSq (0 : Fin n → ℤ) = 0 := by
  simp [kappaSq]

/-- Frequency cube `[-2^j, 2^j]^n ∩ ℤ^n`. -/
def freqBox (n j : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(2 : ℤ) ^ j) ((2 : ℤ) ^ j)

lemma mem_freqBox_iff {j : ℕ} {ξ : Fin n → ℤ} :
    ξ ∈ freqBox n j ↔ ∀ m : Fin n, -(2 : ℤ) ^ j ≤ ξ m ∧ ξ m ≤ (2 : ℤ) ^ j := by
  simp [freqBox, Fintype.mem_piFinset, Finset.mem_Icc]

lemma zero_mem_freqBox (n j : ℕ) : (0 : Fin n → ℤ) ∈ freqBox n j := by
  rw [mem_freqBox_iff]
  intro m
  simp only [Pi.zero_apply]
  have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ j := by positivity
  exact ⟨by omega, hpos⟩

lemma torusLift_mk_eq_of_mem_unitIoc (f : (Fin n → ℝ) → ℝ) {x : Fin n → ℝ}
    (hx : x ∈ unitIocCube n) :
    torusLift f (fun m ↦ (x m : UnitAddCircle)) = (f x : ℂ) := by
  have hx' : ∀ m : Fin n, x m ∈ Set.Ioc ((0 : Fin n → ℝ) m) ((0 : Fin n → ℝ) m + 1) := by
    intro m
    simpa only [Pi.zero_apply, zero_add] using (mem_unitIocCube_iff.mp hx) m
  have heq : (UnitAddTorus.measurableEquivPiIoc (0 : Fin n → ℝ)
      (fun m ↦ (x m : UnitAddCircle))).1 = x := by
    have hsymm : (UnitAddTorus.measurableEquivPiIoc (0 : Fin n → ℝ)).symm ⟨x, hx'⟩ =
        fun m ↦ (x m : UnitAddCircle) := rfl
    rw [← hsymm, MeasurableEquiv.apply_symm_apply]
  simp only [torusLift, heq]

lemma torusLift_mk_eq_periodicExt {f : (Fin n → ℝ) → ℝ}
    (hf_supp : ∀ x : Fin n → ℝ, (∃ m, x m ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8)) → f x = 0)
    (x : Fin n → ℝ) :
    torusLift f (fun m ↦ (x m : UnitAddCircle)) = (periodicExt f x : ℂ) := by
  let t : UnitAddTorus (Fin n) := fun m ↦ (x m : UnitAddCircle)
  let y : Fin n → ℝ := (UnitAddTorus.measurableEquivPiIoc (0 : Fin n → ℝ) t).1
  have hy_mem : ∀ m : Fin n, y m ∈ Set.Ioc (0 : ℝ) 1 := by
    intro m
    simpa only [Pi.zero_apply, zero_add] using
      (UnitAddTorus.measurableEquivPiIoc (0 : Fin n → ℝ) t).2 m
  have hy_diff : ∀ m : Fin n, ∃ k : ℤ, y m - Int.fract (x m) = (k : ℝ) := by
    intro m
    have hmk : (y m : UnitAddCircle) = (x m : UnitAddCircle) :=
      congr_fun ((UnitAddTorus.measurableEquivPiIoc (0 : Fin n → ℝ)).symm_apply_apply t) m
    have hsub : y m - x m ∈ AddSubgroup.zmultiples (1 : ℝ) := by
      have hq : (-x m + y m : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) :=
        QuotientAddGroup.eq.mp hmk.symm
      simpa only [neg_add_eq_sub] using hq
    rcases AddSubgroup.mem_zmultiples_iff.mp hsub with ⟨k, hk⟩
    refine ⟨k + ⌊x m⌋, ?_⟩
    rw [zsmul_eq_mul, mul_one] at hk
    rw [Int.fract, Int.cast_add]
    linarith
  have hval : f y = f (fun m ↦ Int.fract (x m)) := by
    by_cases h0 : ∃ m : Fin n, Int.fract (x m) = 0
    · rcases h0 with ⟨m, hm⟩
      rcases hy_diff m with ⟨k, hk⟩
      have hym_mem := hy_mem m
      rw [hm, sub_zero] at hk
      have hk1 : k = 1 := by
        have hgt : (0 : ℝ) < (k : ℝ) := by linarith [hym_mem.1]
        have hle : (k : ℝ) ≤ 1 := by linarith [hym_mem.2]
        have hgt' : (0 : ℤ) < k := by exact_mod_cast hgt
        have hle' : k ≤ 1 := by exact_mod_cast hle
        omega
      have hym1 : y m = 1 := by
        rw [hk, hk1, Int.cast_one]
      have hfy : f y = 0 := hf_supp y ⟨m, by rw [hym1]; simp [Set.mem_Ioo]; norm_num⟩
      have hfx : f (fun l ↦ Int.fract (x l)) = 0 :=
        hf_supp _ ⟨m, by rw [hm]; simp [Set.mem_Ioo]⟩
      rw [hfy, hfx]
    · push Not at h0
      congr 1
      funext m
      rcases hy_diff m with ⟨k, hk⟩
      have hfr_pos : 0 < Int.fract (x m) := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm (h0 m))
      have hfr_lt : Int.fract (x m) < 1 := Int.fract_lt_one _
      have hym_mem := hy_mem m
      have hlt1 : (-1 : ℝ) < (k : ℝ) := by linarith [hym_mem.1]
      have hlt2 : (k : ℝ) < 1 := by linarith [hym_mem.2]
      have hi1 : (-1 : ℤ) < k := by exact_mod_cast hlt1
      have hi2 : k < 1 := by exact_mod_cast hlt2
      have hk0 : k = 0 := by omega
      rw [hk0, Int.cast_zero] at hk
      linarith
  change ((f y : ℝ) : ℂ) = ((f (fun m ↦ Int.fract (x m)) : ℝ) : ℂ)
  rw [hval]

lemma hasCompactSupport_of_vanish_outside {f : (Fin n → ℝ) → ℝ}
    (hf_supp : ∀ x : Fin n → ℝ, (∃ m, x m ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8)) → f x = 0) :
    HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (1 / 8 : ℝ)) (b := (7 / 8 : ℝ))) ?_
  intro x hx m _
  by_contra hm
  have hnot : x m ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8) := fun h ↦ hm (Set.Ioo_subset_Icc_self h)
  exact hx (hf_supp x ⟨m, hnot⟩)

lemma lineDeriv_eq_zero_of_notMem_unitIoc {f : (Fin n → ℝ) → ℝ}
    (hf_supp : ∀ x : Fin n → ℝ, (∃ m, x m ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8)) → f x = 0)
    {x : Fin n → ℝ} (hx : x ∉ unitIocCube n) (v : Fin n → ℝ) :
    lineDeriv ℝ f x v = 0 := by
  rw [mem_unitIocCube_iff] at hx
  push Not at hx
  rcases hx with ⟨m, hm⟩
  have hnot : x m ≤ 0 ∨ 1 < x m := by
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hm
    exact hm
  have hev : (fun t : ℝ ↦ f (x + t • v)) =ᶠ[𝓝 (0 : ℝ)] (fun _ ↦ (0 : ℝ)) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (x + t • v) m) 0 := by
      have : Continuous (fun t : ℝ ↦ x m + t * v m) := by fun_prop
      exact this.continuousAt
    have hopen : IsOpen {r : ℝ | r < 1 / 8 ∨ 7 / 8 < r} :=
      (isOpen_Iio).union isOpen_Ioi
    have hmem : (x + (0 : ℝ) • v) m ∈ {r : ℝ | r < 1 / 8 ∨ 7 / 8 < r} := by
      simp only [zero_smul, add_zero, Set.mem_ofPred_eq]
      rcases hnot with hle | hgt
      · left; linarith
      · right; linarith
    have hnhds : {r : ℝ | r < 1 / 8 ∨ 7 / 8 < r} ∈ 𝓝 ((x + (0 : ℝ) • v) m) :=
      hopen.mem_nhds hmem
    filter_upwards [hcont.preimage_mem_nhds hnhds] with t ht
    refine hf_supp (x + t • v) ⟨m, ?_⟩
    simp only [Set.mem_Ioo, not_and_or, not_lt]
    rcases ht with h1 | h2
    · left; linarith
    · right; linarith
  simpa [lineDeriv] using hev.deriv_eq

lemma mFourier_neg_mk_eq_cos_sin (ξ : Fin n → ℤ) (x : Fin n → ℝ) :
    UnitAddTorus.mFourier (-ξ) (fun m ↦ (x m : UnitAddCircle)) =
      (Real.cos (2 * Real.pi * ∑ m : Fin n, (ξ m : ℝ) * x m) : ℂ) +
      Complex.I * ((-Real.sin (2 * Real.pi * ∑ m : Fin n, (ξ m : ℝ) * x m) : ℝ) : ℂ) := by
  have hexp : UnitAddTorus.mFourier (-ξ) (fun m ↦ (x m : UnitAddCircle)) =
      Complex.exp (-(2 * Real.pi * (∑ m : Fin n, (ξ m : ℝ) * x m) : ℝ) * Complex.I) := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_coe_apply,
      Complex.ofReal_one, div_one, ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hexp, Complex.exp_mul_I]
  push_cast
  simp only [Complex.cos_neg, Complex.sin_neg]
  ring

lemma mFourier_mk_eq_exp (ξ : Fin n → ℤ) (x : Fin n → ℝ) :
    UnitAddTorus.mFourier ξ (fun m ↦ (x m : UnitAddCircle)) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ m : Fin n, (ξ m : ℂ) * (x m : ℂ)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply,
    Complex.ofReal_one, div_one, ← Complex.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

lemma mFourierCoeff_lineDeriv {K : ℝ≥0} {f : (Fin n → ℝ) → ℝ}
    (hf_lip : LipschitzWith K f)
    (hf_supp : ∀ x : Fin n → ℝ, (∃ m, x m ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8)) → f x = 0)
    (m : Fin n) (ξ : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff
        (torusLift fun x ↦ lineDeriv ℝ f x (Pi.single m (1 : ℝ))) ξ =
      (2 * Real.pi * Complex.I * (ξ m : ℂ)) *
        UnitAddTorus.mFourierCoeff (torusLift f) ξ := by
  let df : (Fin n → ℝ) → ℝ := fun x ↦ lineDeriv ℝ f x (Pi.single m (1 : ℝ))
  let θ : (Fin n → ℝ) → ℝ := fun x ↦ 2 * Real.pi * ∑ l : Fin n, (ξ l : ℝ) * x l
  let L_θ : (Fin n → ℝ) →L[ℝ] ℝ :=
    (2 * Real.pi) • ∑ l : Fin n, (ξ l : ℝ) • ContinuousLinearMap.proj (R := ℝ) l
  have hθ_eq : ∀ x, θ x = L_θ x := by
    intro x
    simp [θ, L_θ]
  have hcos_lip : ∃ C : ℝ≥0, LipschitzWith C (fun x ↦ Real.cos (θ x)) := by
    refine ⟨1 * ‖L_θ‖₊, ?_⟩
    have h1 : LipschitzWith 1 Real.cos := Real.lipschitzWith_cos
    have h2 : LipschitzWith ‖L_θ‖₊ (fun x ↦ θ x) := by
      simpa only [hθ_eq] using L_θ.lipschitzWith
    exact h1.comp h2
  have hsin_lip : ∃ C : ℝ≥0, LipschitzWith C (fun x ↦ -Real.sin (θ x)) := by
    refine ⟨1 * ‖L_θ‖₊, ?_⟩
    have h1 : LipschitzWith 1 (fun t : ℝ ↦ -Real.sin t) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [dist_neg_neg] using Real.lipschitzWith_sin.dist_le_mul x y
    have h2 : LipschitzWith ‖L_θ‖₊ (fun x ↦ θ x) := by
      simpa only [hθ_eq] using L_θ.lipschitzWith
    exact h1.comp h2
  have hcomp : HasCompactSupport f := hasCompactSupport_of_vanish_outside hf_supp
  let em : Fin n → ℝ := Pi.single m (1 : ℝ)
  have hθ_step : ∀ (x : Fin n → ℝ) (t : ℝ),
      θ (x + t • (-em)) = θ x - (2 * Real.pi * (ξ m : ℝ)) * t := by
    intro x t
    have hsum : ∑ l : Fin n, (ξ l : ℝ) * (x + t • (-em)) l =
        (∑ l : Fin n, (ξ l : ℝ) * x l) - (ξ m : ℝ) * t := by
      have h1 : ∀ l : Fin n, (ξ l : ℝ) * (x + t • (-em)) l =
          (ξ l : ℝ) * x l + if l = m then -((ξ m : ℝ) * t) else 0 := by
        intro l
        by_cases hlm : l = m
        · subst hlm; simp [em]; ring
        · simp [em, hlm]
      simp_rw [h1]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    simp only [θ]
    rw [hsum]
    ring
  have hderiv_cos : ∀ x : Fin n → ℝ,
      lineDeriv ℝ (fun y ↦ Real.cos (θ y)) x (-em) =
        (2 * Real.pi * (ξ m : ℝ)) * Real.sin (θ x) := by
    intro x
    have h1 : (fun t : ℝ ↦ Real.cos (θ (x + t • (-em)))) =
        fun t : ℝ ↦ Real.cos (θ x - (2 * Real.pi * (ξ m : ℝ)) * t) := by
      funext t; rw [hθ_step]
    have hd : HasDerivAt (fun t : ℝ ↦ Real.cos (θ x - (2 * Real.pi * (ξ m : ℝ)) * t))
        (-Real.sin (θ x - (2 * Real.pi * (ξ m : ℝ)) * 0) * (0 - (2 * Real.pi * (ξ m : ℝ)) * 1))
        0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ θ x - (2 * Real.pi * (ξ m : ℝ)) * t)
          (0 - (2 * Real.pi * (ξ m : ℝ)) * 1) 0 :=
        (hasDerivAt_const 0 (θ x)).sub ((hasDerivAt_id 0).const_mul (2 * Real.pi * (ξ m : ℝ)))
      exact (Real.hasDerivAt_cos _).comp 0 hlin
    rw [lineDeriv, h1, hd.deriv]
    simp only [mul_zero, sub_zero, zero_sub, mul_one]
    ring
  have hderiv_nsin : ∀ x : Fin n → ℝ,
      lineDeriv ℝ (fun y ↦ -Real.sin (θ y)) x (-em) =
        (2 * Real.pi * (ξ m : ℝ)) * Real.cos (θ x) := by
    intro x
    have h1 : (fun t : ℝ ↦ -Real.sin (θ (x + t • (-em)))) =
        fun t : ℝ ↦ -Real.sin (θ x - (2 * Real.pi * (ξ m : ℝ)) * t) := by
      funext t; rw [hθ_step]
    have hd : HasDerivAt (fun t : ℝ ↦ -Real.sin (θ x - (2 * Real.pi * (ξ m : ℝ)) * t))
        (-(Real.cos (θ x - (2 * Real.pi * (ξ m : ℝ)) * 0) *
          (0 - (2 * Real.pi * (ξ m : ℝ)) * 1))) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ θ x - (2 * Real.pi * (ξ m : ℝ)) * t)
          (0 - (2 * Real.pi * (ξ m : ℝ)) * 1) 0 :=
        (hasDerivAt_const 0 (θ x)).sub ((hasDerivAt_id 0).const_mul (2 * Real.pi * (ξ m : ℝ)))
      exact ((Real.hasDerivAt_sin _).comp 0 hlin).neg
    rw [lineDeriv, h1, hd.deriv]
    simp only [mul_zero, sub_zero, zero_sub, mul_one]
    ring
  have hibp_cos : ∫ x : Fin n → ℝ, df x * Real.cos (θ x) =
      (2 * Real.pi * (ξ m : ℝ)) * ∫ x : Fin n → ℝ, Real.sin (θ x) * f x := by
    rcases hcos_lip with ⟨C, hC⟩
    have h := hC.integral_lineDeriv_mul_eq (μ := volume) hf_lip hcomp (-em)
    simp only [neg_neg] at h
    rw [← h]
    have hfn : (fun x ↦ lineDeriv ℝ (fun y ↦ Real.cos (θ y)) x (-em) * f x) =
        fun x ↦ (2 * Real.pi * (ξ m : ℝ)) * (Real.sin (θ x) * f x) := by
      funext x; rw [hderiv_cos x]; ring
    rw [hfn, integral_const_mul]
  have hibp_nsin : ∫ x : Fin n → ℝ, df x * (-Real.sin (θ x)) =
      (2 * Real.pi * (ξ m : ℝ)) * ∫ x : Fin n → ℝ, Real.cos (θ x) * f x := by
    rcases hsin_lip with ⟨C, hC⟩
    have h := hC.integral_lineDeriv_mul_eq (μ := volume) hf_lip hcomp (-em)
    simp only [neg_neg] at h
    rw [← h]
    have hfn : (fun x ↦ lineDeriv ℝ (fun y ↦ -Real.sin (θ y)) x (-em) * f x) =
        fun x ↦ (2 * Real.pi * (ξ m : ℝ)) * (Real.cos (θ x) * f x) := by
      funext x; rw [hderiv_nsin x]; ring
    rw [hfn, integral_const_mul]
  have hcoeff_eq : ∀ (h : (Fin n → ℝ) → ℝ),
      (∀ x ∉ unitIocCube n, h x = 0) →
      Integrable (fun x ↦ h x * Real.cos (θ x)) volume →
      Integrable (fun x ↦ h x * (-Real.sin (θ x))) volume →
      UnitAddTorus.mFourierCoeff (torusLift h) ξ =
        ((∫ x : Fin n → ℝ, h x * Real.cos (θ x) : ℝ) : ℂ) +
        Complex.I * ((∫ x : Fin n → ℝ, h x * (-Real.sin (θ x)) : ℝ) : ℂ) := by
    intro h hzero hint1 hint2
    rw [UnitAddTorus.mFourierCoeff_eq_integral _ ξ 0]
    have hset : {x : Fin n → ℝ | ∀ l, x l ∈ Set.Ioc ((0 : Fin n → ℝ) l) ((0 : Fin n → ℝ) l + 1)} =
        unitIocCube n := by
      ext x; simp [mem_unitIocCube_iff]
    rw [hset]
    have hcongr : ∫ x in unitIocCube n,
        UnitAddTorus.mFourier (-ξ) (fun l ↦ (x l : UnitAddCircle)) •
          torusLift h (fun l ↦ (x l : UnitAddCircle)) =
        ∫ x in unitIocCube n,
          (((h x * Real.cos (θ x) : ℝ) : ℂ) +
            Complex.I * ((h x * (-Real.sin (θ x)) : ℝ) : ℂ)) := by
      refine setIntegral_congr_fun (measurableSet_unitIocCube n) fun x hx ↦ ?_
      rw [torusLift_mk_eq_of_mem_unitIoc h hx, mFourier_neg_mk_eq_cos_sin]
      simp only [smul_eq_mul, θ]
      push_cast
      ring
    rw [hcongr]
    have hi1 : IntegrableOn (fun x ↦ ((h x * Real.cos (θ x) : ℝ) : ℂ)) (unitIocCube n) volume :=
      (Complex.ofRealCLM.integrable_comp hint1).integrableOn
    have hi2 : IntegrableOn (fun x ↦ Complex.I * ((h x * (-Real.sin (θ x)) : ℝ) : ℂ))
        (unitIocCube n) volume :=
      ((Complex.ofRealCLM.integrable_comp hint2).const_mul Complex.I).integrableOn
    have hc1 : ∫ x in unitIocCube n, ((h x * Real.cos (θ x) : ℝ) : ℂ) =
        ((∫ x in unitIocCube n, h x * Real.cos (θ x) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hint1.integrableOn
    have hc2 : ∫ x in unitIocCube n, ((h x * (-Real.sin (θ x)) : ℝ) : ℂ) =
        ((∫ x in unitIocCube n, h x * (-Real.sin (θ x)) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hint2.integrableOn
    rw [integral_add hi1 hi2, integral_const_mul, hc1, hc2]
    have h1 : ∫ x in unitIocCube n, h x * Real.cos (θ x) = ∫ x, h x * Real.cos (θ x) := by
      rw [← integral_indicator (measurableSet_unitIocCube n)]
      congr 1; funext x
      by_cases hx : x ∈ unitIocCube n
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, hzero x hx]
    have h2 : ∫ x in unitIocCube n, h x * (-Real.sin (θ x)) =
        ∫ x, h x * (-Real.sin (θ x)) := by
      rw [← integral_indicator (measurableSet_unitIocCube n)]
      congr 1; funext x
      by_cases hx : x ∈ unitIocCube n
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, hzero x hx]
    rw [h1, h2]
  have hf_zero : ∀ x ∉ unitIocCube n, f x = 0 := by
    intro x hx
    rw [mem_unitIocCube_iff] at hx
    push Not at hx
    rcases hx with ⟨l, hl⟩
    refine hf_supp x ⟨l, ?_⟩
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hl
    simp only [Set.mem_Ioo, not_and_or, not_lt]
    rcases hl with h1 | h2
    · left; linarith
    · right; linarith
  have hdf_zero : ∀ x ∉ unitIocCube n, df x = 0 :=
    fun x hx ↦ lineDeriv_eq_zero_of_notMem_unitIoc hf_supp hx (Pi.single m 1)
  have hθ_cont : Continuous θ := by
    have : θ = fun x ↦ L_θ x := funext hθ_eq
    rw [this]; exact L_θ.continuous
  have hf_int1 : Integrable (fun x ↦ f x * Real.cos (θ x)) volume :=
    (hf_lip.continuous.mul (Real.continuous_cos.comp hθ_cont)).integrable_of_hasCompactSupport
      hcomp.mul_right
  have hf_int2 : Integrable (fun x ↦ f x * (-Real.sin (θ x))) volume :=
    (hf_lip.continuous.mul ((Real.continuous_sin.comp hθ_cont).neg)).integrable_of_hasCompactSupport
      hcomp.mul_right
  have hdf_int : ∀ (u : (Fin n → ℝ) → ℝ), Continuous u → (∀ x, |u x| ≤ 1) →
      Integrable (fun x ↦ df x * u x) volume := by
    intro u hu hbd
    have hmeas : AEStronglyMeasurable (fun x ↦ df x * u x) volume :=
      (aestronglyMeasurable_lineDeriv hf_lip.continuous volume).mul hu.aestronglyMeasurable
    have hdom : Integrable ((unitIocCube n).indicator fun _ : Fin n → ℝ ↦ (K : ℝ)) volume :=
      (integrable_indicator_iff (measurableSet_unitIocCube n)).mpr
        (integrableOn_const (by rw [volume_unitIocCube]; exact ENNReal.one_ne_top))
    refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ unitIocCube n
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
      have h1 : |df x| ≤ (K : ℝ) := by
        have hld : ‖lineDeriv ℝ f x em‖ ≤ (K : ℝ) * ‖em‖ :=
          norm_lineDeriv_le_of_lipschitz ℝ hf_lip
        have hnorm : ‖em‖ = 1 := by simp [em, Pi.norm_single]
        simpa only [df, em, Real.norm_eq_abs, hnorm, mul_one] using hld
      calc |df x| * |u x| ≤ (K : ℝ) * 1 :=
            mul_le_mul h1 (hbd x) (abs_nonneg _) K.coe_nonneg
        _ = (K : ℝ) := mul_one _
    · rw [Set.indicator_of_notMem hx, hdf_zero x hx, zero_mul, norm_zero]
  have hdf_int1 : Integrable (fun x ↦ df x * Real.cos (θ x)) volume :=
    hdf_int _ (Real.continuous_cos.comp hθ_cont) (fun x ↦ Real.abs_cos_le_one _)
  have hdf_int2 : Integrable (fun x ↦ df x * (-Real.sin (θ x))) volume :=
    hdf_int _ (Real.continuous_sin.comp hθ_cont).neg (fun x ↦ by
      rw [abs_neg]; exact Real.abs_sin_le_one _)
  rw [hcoeff_eq df hdf_zero hdf_int1 hdf_int2, hcoeff_eq f hf_zero hf_int1 hf_int2]
  rw [hibp_cos, hibp_nsin]
  have hswap1 : ∫ x, Real.sin (θ x) * f x = -(∫ x, f x * (-Real.sin (θ x))) := by
    rw [← integral_neg]
    congr 1; funext x; ring
  have hswap2 : ∫ x, Real.cos (θ x) * f x = ∫ x, f x * Real.cos (θ x) := by
    congr 1; funext x; ring
  rw [hswap1, hswap2]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.add_re]
  · simp [Complex.mul_im, Complex.add_im]

lemma memLp_torusLift_of_bound {h : (Fin n → ℝ) → ℝ} (hmeas : Measurable h)
    {B : ℝ} (hB : ∀ x, |h x| ≤ B) :
    MemLp (torusLift h) 2 (volume : Measure (UnitAddTorus (Fin n))) := by
  have hm : AEStronglyMeasurable (torusLift h) (volume : Measure (UnitAddTorus (Fin n))) := by
    have h1 : Measurable (torusLift h) :=
      Complex.continuous_ofReal.measurable.comp
        (hmeas.comp (measurable_subtype_coe.comp
          (UnitAddTorus.measurableEquivPiIoc (0 : Fin n → ℝ)).measurable))
    exact h1.aestronglyMeasurable
  exact MemLp.of_bound hm B (Eventually.of_forall fun t ↦ by
    simpa [torusLift, Complex.norm_real, Real.norm_eq_abs] using hB _)

lemma hasSum_energy_of_lipschitz {K : ℝ≥0} {f : (Fin n → ℝ) → ℝ}
    (hf_lip : LipschitzWith K f)
    (hf_deriv : ∀ (m : Fin n) (x : Fin n → ℝ), |lineDeriv ℝ f x (Pi.single m (1 : ℝ))| ≤ 1)
    (hf_supp : ∀ x : Fin n → ℝ, (∃ m, x m ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8)) → f x = 0) :
    Summable (fun ξ : Fin n → ℤ ↦
      (2 * Real.pi) ^ 2 * kappaSq ξ * ‖UnitAddTorus.mFourierCoeff (torusLift f) ξ‖ ^ 2) ∧
    (∑' ξ : Fin n → ℤ,
      (2 * Real.pi) ^ 2 * kappaSq ξ * ‖UnitAddTorus.mFourierCoeff (torusLift f) ξ‖ ^ 2) ≤
      (n : ℝ) := by
  have hcoord : ∀ m : Fin n,
      HasSum (fun ξ : Fin n → ℤ ↦
        (2 * Real.pi) ^ 2 * (ξ m : ℝ) ^ 2 *
          ‖UnitAddTorus.mFourierCoeff (torusLift f) ξ‖ ^ 2)
        (∫ t : UnitAddTorus (Fin n),
          ‖torusLift (fun x ↦ lineDeriv ℝ f x (Pi.single m (1 : ℝ))) t‖ ^ 2) := by
    intro m
    let dm : (Fin n → ℝ) → ℝ := fun x ↦ lineDeriv ℝ f x (Pi.single m (1 : ℝ))
    have hmem : MemLp (torusLift dm) 2 (volume : Measure (UnitAddTorus (Fin n))) :=
      memLp_torusLift_of_bound (measurable_lineDeriv hf_lip.continuous) (hf_deriv m)
    let F : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) := hmem.toLp (torusLift dm)
    have hF_ae : (F : UnitAddTorus (Fin n) → ℂ) =ᵐ[volume] torusLift dm := hmem.coeFn_toLp
    have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff F
    have hcoeff_eq : ∀ ξ : Fin n → ℤ,
        ‖UnitAddTorus.mFourierCoeff F ξ‖ ^ 2 =
          (2 * Real.pi) ^ 2 * (ξ m : ℝ) ^ 2 *
            ‖UnitAddTorus.mFourierCoeff (torusLift f) ξ‖ ^ 2 := by
      intro ξ
      have heq : UnitAddTorus.mFourierCoeff F ξ = UnitAddTorus.mFourierCoeff (torusLift dm) ξ :=
        integral_congr_ae (hF_ae.mono fun t ht ↦ by simp [ht])
      rw [heq, mFourierCoeff_lineDeriv hf_lip hf_supp m ξ, norm_mul, mul_pow]
      have hnorm : ‖(2 * Real.pi * Complex.I * (ξ m : ℂ))‖ ^ 2 =
          (2 * Real.pi) ^ 2 * (ξ m : ℝ) ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,
          Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le]
        rw [mul_pow, mul_pow, sq_abs]
      rw [hnorm]
    have hint_eq : ∫ t : UnitAddTorus (Fin n), ‖F t‖ ^ 2 =
        ∫ t : UnitAddTorus (Fin n), ‖torusLift dm t‖ ^ 2 :=
      integral_congr_ae (hF_ae.mono fun t ht ↦ by simp [ht])
    rw [hint_eq] at hparseval
    exact hparseval.congr_fun fun ξ ↦ (hcoeff_eq ξ).symm
  have hsum := hasSum_sum fun m (_ : m ∈ (Finset.univ : Finset (Fin n))) ↦ hcoord m
  have hfun : (fun ξ : Fin n → ℤ ↦ ∑ m : Fin n,
      (2 * Real.pi) ^ 2 * (ξ m : ℝ) ^ 2 * ‖UnitAddTorus.mFourierCoeff (torusLift f) ξ‖ ^ 2) =
      fun ξ ↦ (2 * Real.pi) ^ 2 * kappaSq ξ *
        ‖UnitAddTorus.mFourierCoeff (torusLift f) ξ‖ ^ 2 := by
    funext ξ
    simp only [kappaSq, Finset.mul_sum, Finset.sum_mul]
  rw [hfun] at hsum
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq]
  calc ∑ m : Fin n, ∫ t : UnitAddTorus (Fin n),
        ‖torusLift (fun x ↦ lineDeriv ℝ f x (Pi.single m (1 : ℝ))) t‖ ^ 2
      ≤ ∑ _m : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hmem : MemLp (torusLift fun x ↦ lineDeriv ℝ f x (Pi.single m (1 : ℝ))) 2
            (volume : Measure (UnitAddTorus (Fin n))) :=
          memLp_torusLift_of_bound (measurable_lineDeriv hf_lip.continuous) (hf_deriv m)
        have hint : Integrable
            (fun t : UnitAddTorus (Fin n) ↦
              ‖torusLift (fun x ↦ lineDeriv ℝ f x (Pi.single m (1 : ℝ))) t‖ ^ 2) volume :=
          hmem.integrable_norm_pow (by norm_num)
        calc ∫ t : UnitAddTorus (Fin n),
              ‖torusLift (fun x ↦ lineDeriv ℝ f x (Pi.single m (1 : ℝ))) t‖ ^ 2
            ≤ ∫ _t : UnitAddTorus (Fin n), (1 : ℝ) := by
              refine integral_mono hint (integrable_const (1 : ℝ)) fun t ↦ ?_
              have hle : ‖torusLift (fun x ↦ lineDeriv ℝ f x (Pi.single m (1 : ℝ))) t‖ ≤ 1 := by
                simpa [torusLift, Complex.norm_real, Real.norm_eq_abs] using hf_deriv m _
              nlinarith [norm_nonneg
                (torusLift (fun x ↦ lineDeriv ℝ f x (Pi.single m (1 : ℝ))) t)]
          _ = 1 := by simp [Measure.real]
    _ = (n : ℝ) := by simp

end FourierSetup

section TrigPolyAndTaylor

variable {n : ℕ}

/-- Low-frequency trigonometric polynomial on `Fin n → ℝ`. -/
def trigPoly (n j : ℕ) (c : (Fin n → ℤ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  ∑ ξ ∈ freqBox n j, c ξ *
    Complex.exp (2 * Real.pi * Complex.I * ∑ l : Fin n, (ξ l : ℂ) * (x l : ℂ))

/-- Coordinate partial derivative of `trigPoly`. -/
def trigPolyGrad (n j : ℕ) (c : (Fin n → ℤ) → ℂ) (m : Fin n) (x : Fin n → ℝ) : ℂ :=
  ∑ ξ ∈ freqBox n j, (2 * Real.pi * Complex.I * (ξ m : ℂ)) * c ξ *
    Complex.exp (2 * Real.pi * Complex.I * ∑ l : Fin n, (ξ l : ℂ) * (x l : ℂ))

/-- Second partial derivative of `trigPoly`. -/
def trigPolyHess (n j : ℕ) (c : (Fin n → ℤ) → ℂ) (l m : Fin n) (x : Fin n → ℝ) : ℂ :=
  ∑ ξ ∈ freqBox n j, (-(2 * Real.pi) ^ 2 * (ξ l : ℂ) * (ξ m : ℂ)) * c ξ *
    Complex.exp (2 * Real.pi * Complex.I * ∑ r : Fin n, (ξ r : ℂ) * (x r : ℂ))

/-- Squared Frobenius norm of the Hessian of `trigPoly`. -/
def trigPolyHessNormSq (n j : ℕ) (c : (Fin n → ℤ) → ℂ) (x : Fin n → ℝ) : ℝ :=
  ∑ l : Fin n, ∑ m : Fin n, ‖trigPolyHess n j c l m x‖ ^ 2

/-- First-order complex Taylor polynomial of `trigPoly` centered at `y`. -/
def trigPolyTaylor (n j : ℕ) (c : (Fin n → ℤ) → ℂ) (y x : Fin n → ℝ) : ℂ :=
  trigPoly n j c y + ∑ m : Fin n, ((x m - y m : ℝ) : ℂ) * trigPolyGrad n j c m y

lemma addCircle_coe_add_int (r : ℝ) (q : ℤ) :
    ((r + (q : ℝ) : ℝ) : UnitAddCircle) = (r : UnitAddCircle) := by
  refine QuotientAddGroup.eq.mpr ?_
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-q, ?_⟩
  simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
  ring

lemma trigPoly_add_int (n j : ℕ) (c : (Fin n → ℤ) → ℂ) (x : Fin n → ℝ) (q : Fin n → ℤ) :
    trigPoly n j c (fun m ↦ x m + (q m : ℝ)) = trigPoly n j c x := by
  simp only [trigPoly]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  congr 1
  rw [← mFourier_mk_eq_exp, ← mFourier_mk_eq_exp]
  congr 1
  funext m
  exact addCircle_coe_add_int (x m) (q m)

lemma trigPolyHess_add_int (n j : ℕ) (c : (Fin n → ℤ) → ℂ) (l m : Fin n)
    (x : Fin n → ℝ) (q : Fin n → ℤ) :
    trigPolyHess n j c l m (fun r ↦ x r + (q r : ℝ)) = trigPolyHess n j c l m x := by
  simp only [trigPolyHess]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  congr 1
  rw [← mFourier_mk_eq_exp, ← mFourier_mk_eq_exp]
  congr 1
  funext r
  exact addCircle_coe_add_int (x r) (q r)

lemma trigPolyHessNormSq_add_int (n j : ℕ) (c : (Fin n → ℤ) → ℂ)
    (x : Fin n → ℝ) (q : Fin n → ℤ) :
    trigPolyHessNormSq n j c (fun r ↦ x r + (q r : ℝ)) = trigPolyHessNormSq n j c x := by
  simp only [trigPolyHessNormSq, trigPolyHess_add_int]

lemma continuous_trigPoly (n j : ℕ) (c : (Fin n → ℤ) → ℂ) :
    Continuous (trigPoly n j c) := by
  unfold trigPoly
  fun_prop

lemma continuous_trigPolyGrad (n j : ℕ) (c : (Fin n → ℤ) → ℂ) (m : Fin n) :
    Continuous (trigPolyGrad n j c m) := by
  unfold trigPolyGrad
  fun_prop

lemma continuous_trigPolyHess (n j : ℕ) (c : (Fin n → ℤ) → ℂ) (l m : Fin n) :
    Continuous (trigPolyHess n j c l m) := by
  unfold trigPolyHess
  fun_prop

lemma continuous_trigPolyHessNormSq (n j : ℕ) (c : (Fin n → ℤ) → ℂ) :
    Continuous (trigPolyHessNormSq n j c) := by
  unfold trigPolyHessNormSq
  have h : ∀ l m : Fin n, Continuous (fun x ↦ ‖trigPolyHess n j c l m x‖ ^ 2) :=
    fun l m ↦ (continuous_trigPolyHess n j c l m).norm.pow 2
  fun_prop

lemma continuous_trigPolyTaylor (n j : ℕ) (c : (Fin n → ℤ) → ℂ) (y : Fin n → ℝ) :
    Continuous (trigPolyTaylor n j c y) := by
  unfold trigPolyTaylor
  fun_prop

lemma lp_coeFn_finset_sum_mFourierLp (S : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) :
    (((∑ ξ ∈ S, a ξ • UnitAddTorus.mFourierLp (d := Fin n) 2 ξ :
        Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))) :
        UnitAddTorus (Fin n) → ℂ)) =ᵐ[volume]
      fun t ↦ ∑ ξ ∈ S, a ξ * UnitAddTorus.mFourier ξ t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))] with t ht
    simp
  | insert ξ₀ s hξ₀ ih =>
    rw [Finset.sum_insert hξ₀]
    have hadd := Lp.coeFn_add (a ξ₀ • UnitAddTorus.mFourierLp (d := Fin n) 2 ξ₀)
      (∑ ξ ∈ s, a ξ • UnitAddTorus.mFourierLp (d := Fin n) 2 ξ)
    have hsmul := Lp.coeFn_smul (a ξ₀) (UnitAddTorus.mFourierLp (d := Fin n) 2 ξ₀)
    have hmf := UnitAddTorus.coeFn_mFourierLp (d := Fin n) 2 ξ₀
    filter_upwards [hadd, hsmul, hmf, ih] with t ht1 ht2 ht3 ht4
    rw [Finset.sum_insert hξ₀, ht1, Pi.add_apply, ht2, Pi.smul_apply, smul_eq_mul, ht3, ht4]

lemma mFourierCoeff_finset_sum_mFourierLp (S : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ)
    (ζ : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff
      ((∑ ξ ∈ S, a ξ • UnitAddTorus.mFourierLp (d := Fin n) 2 ξ :
        Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))) : UnitAddTorus (Fin n) → ℂ) ζ =
      if ζ ∈ S then a ζ else 0 := by
  rw [← UnitAddTorus.mFourierBasis_repr, map_sum]
  have hterm : ∀ ξ ∈ S,
      (UnitAddTorus.mFourierBasis.repr
        (a ξ • UnitAddTorus.mFourierLp (d := Fin n) 2 ξ) : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ζ =
        if ξ = ζ then a ξ else 0 := by
    intro ξ _
    have hbasis : UnitAddTorus.mFourierLp (d := Fin n) 2 ξ = UnitAddTorus.mFourierBasis ξ := by
      simp [UnitAddTorus.coe_mFourierBasis]
    rw [hbasis, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      UnitAddTorus.mFourierBasis.repr_self, lp.single_apply]
    by_cases h : ξ = ζ
    · subst h; simp
    · have hne : ζ ≠ ξ := Ne.symm h
      simp [h, hne]
  rw [lp.coeFn_sum, Finset.sum_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

lemma integral_trigPoly_finset_sq (S : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) :
    ∫ x in unitIocCube n,
      ‖∑ ξ ∈ S, a ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ l : Fin n, (ξ l : ℂ) * (x l : ℂ))‖ ^ 2 =
      ∑ ξ ∈ S, ‖a ξ‖ ^ 2 := by
  let u : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
    ∑ ξ ∈ S, a ξ • UnitAddTorus.mFourierLp (d := Fin n) 2 ξ
  have hu_ae : (u : UnitAddTorus (Fin n) → ℂ) =ᵐ[volume]
      fun t ↦ ∑ ξ ∈ S, a ξ * UnitAddTorus.mFourier ξ t :=
    lp_coeFn_finset_sum_mFourierLp S a
  have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff u
  have htsum : ∫ t : UnitAddTorus (Fin n), ‖u t‖ ^ 2 = ∑ ξ ∈ S, ‖a ξ‖ ^ 2 := by
    rw [← hparseval.tsum_eq]
    have hterm : ∀ ξ : Fin n → ℤ,
        ‖UnitAddTorus.mFourierCoeff u ξ‖ ^ 2 = if ξ ∈ S then ‖a ξ‖ ^ 2 else 0 := by
      intro ξ
      rw [mFourierCoeff_finset_sum_mFourierLp S a ξ]
      split_ifs <;> simp
    simp_rw [hterm]
    rw [tsum_eq_sum (s := S) (fun ξ hξ ↦ by simp [hξ])]
    exact Finset.sum_congr rfl fun ξ hξ ↦ by simp [hξ]
  rw [← htsum]
  have hint_ae : ∫ t : UnitAddTorus (Fin n), ‖u t‖ ^ 2 =
      ∫ t : UnitAddTorus (Fin n), ‖∑ ξ ∈ S, a ξ * UnitAddTorus.mFourier ξ t‖ ^ 2 :=
    integral_congr_ae (hu_ae.mono fun t ht ↦ by simp [ht])
  rw [hint_ae, UnitAddTorus.integral_preimage _ (0 : Fin n → ℝ)]
  have hset : {x : Fin n → ℝ | ∀ l, x l ∈ Set.Ioc ((0 : Fin n → ℝ) l) ((0 : Fin n → ℝ) l + 1)} =
      unitIocCube n := by
    ext x; simp [mem_unitIocCube_iff]
  rw [hset]
  refine setIntegral_congr_fun (measurableSet_unitIocCube n) fun x _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [mFourier_mk_eq_exp]

lemma highFreq_l2_parseval {K : ℝ≥0} {f : (Fin n → ℝ) → ℝ}
    (hf_lip : LipschitzWith K f)
    (hf_supp : ∀ x : Fin n → ℝ, (∃ m, x m ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8)) → f x = 0)
    (j : ℕ) :
    ∫ x in unitIocCube n,
      ‖(periodicExt f x : ℂ) -
        trigPoly n j (UnitAddTorus.mFourierCoeff (torusLift f)) x‖ ^ 2 =
      ∑' ξ : Fin n → ℤ,
        if ξ ∈ freqBox n j then 0
        else ‖UnitAddTorus.mFourierCoeff (torusLift f) ξ‖ ^ 2 := by
  let c := UnitAddTorus.mFourierCoeff (torusLift f)
  have hbdd : ∃ B : ℝ, ∀ x : Fin n → ℝ, |f x| ≤ B := by
    have hcomp := hasCompactSupport_of_vanish_outside hf_supp
    have hbdd_range := hf_lip.continuous.norm.bounded_above_of_compact_support hcomp.norm
    rcases hbdd_range with ⟨B, hB⟩
    exact ⟨B, fun x ↦ by simpa [Real.norm_eq_abs] using hB x⟩
  rcases hbdd with ⟨B, hB⟩
  have hmem : MemLp (torusLift f) 2 (volume : Measure (UnitAddTorus (Fin n))) :=
    memLp_torusLift_of_bound hf_lip.continuous.measurable hB
  let F : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) := hmem.toLp (torusLift f)
  let P : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
    ∑ ξ ∈ freqBox n j, c ξ • UnitAddTorus.mFourierLp (d := Fin n) 2 ξ
  let H : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) := F - P
  have hF_ae : (F : UnitAddTorus (Fin n) → ℂ) =ᵐ[volume] torusLift f := hmem.coeFn_toLp
  have hP_ae : (P : UnitAddTorus (Fin n) → ℂ) =ᵐ[volume]
      fun t ↦ ∑ ξ ∈ freqBox n j, c ξ * UnitAddTorus.mFourier ξ t :=
    lp_coeFn_finset_sum_mFourierLp (freqBox n j) c
  have hH_ae : (H : UnitAddTorus (Fin n) → ℂ) =ᵐ[volume]
      fun t ↦ torusLift f t - ∑ ξ ∈ freqBox n j, c ξ * UnitAddTorus.mFourier ξ t := by
    filter_upwards [Lp.coeFn_sub F P, hF_ae, hP_ae] with t ht h1 h2
    change (F - P : Lp ℂ 2 volume) t = _
    rw [ht, Pi.sub_apply, h1, h2]
  have hcoeff_H : ∀ ξ : Fin n → ℤ,
      UnitAddTorus.mFourierCoeff H ξ = if ξ ∈ freqBox n j then 0 else c ξ := by
    intro ξ
    rw [← UnitAddTorus.mFourierBasis_repr, map_sub, lp.coeFn_sub, Pi.sub_apply,
      UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierBasis_repr]
    have hP_c : UnitAddTorus.mFourierCoeff P ξ = if ξ ∈ freqBox n j then c ξ else 0 :=
      mFourierCoeff_finset_sum_mFourierLp (freqBox n j) c ξ
    have hF_c : UnitAddTorus.mFourierCoeff F ξ = c ξ :=
      integral_congr_ae (hF_ae.mono fun t ht ↦ by simp [ht])
    rw [hF_c, hP_c]
    split_ifs <;> simp
  have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff H
  have htsum : ∫ t : UnitAddTorus (Fin n), ‖H t‖ ^ 2 =
      ∑' ξ : Fin n → ℤ, if ξ ∈ freqBox n j then 0 else ‖c ξ‖ ^ 2 := by
    rw [← hparseval.tsum_eq]
    congr 1; funext ξ
    rw [hcoeff_H ξ]
    split_ifs <;> simp
  rw [← htsum]
  have hint_ae : ∫ t : UnitAddTorus (Fin n), ‖H t‖ ^ 2 =
      ∫ t : UnitAddTorus (Fin n),
        ‖torusLift f t - ∑ ξ ∈ freqBox n j, c ξ * UnitAddTorus.mFourier ξ t‖ ^ 2 :=
    integral_congr_ae (hH_ae.mono fun t ht ↦ by simp [ht])
  rw [hint_ae, UnitAddTorus.integral_preimage _ (0 : Fin n → ℝ)]
  have hset : {x : Fin n → ℝ | ∀ l, x l ∈ Set.Ioc ((0 : Fin n → ℝ) l) ((0 : Fin n → ℝ) l + 1)} =
      unitIocCube n := by
    ext x; simp [mem_unitIocCube_iff]
  rw [hset]
  refine setIntegral_congr_fun (measurableSet_unitIocCube n) fun x _ ↦ ?_
  rw [torusLift_mk_eq_periodicExt hf_supp x]
  congr 3
  simp only [trigPoly]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [mFourier_mk_eq_exp]

lemma integral_trigPolyHessNormSq (n j : ℕ) (c : (Fin n → ℤ) → ℂ) :
    ∫ x in unitIocCube n, trigPolyHessNormSq n j c x =
      ∑ ξ ∈ freqBox n j, (2 * Real.pi) ^ 4 * (kappaSq ξ) ^ 2 * ‖c ξ‖ ^ 2 := by
  have hint : ∀ l m : Fin n,
      IntegrableOn (fun x ↦ ‖trigPolyHess n j c l m x‖ ^ 2) (unitIocCube n) volume := by
    intro l m
    exact ((continuous_trigPolyHess n j c l m).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1))
      |>.mono_set fun x hx r _ ↦ Set.Ioc_subset_Icc_self ((mem_unitIocCube_iff.mp hx) r)
  simp only [trigPolyHessNormSq]
  rw [integral_finsetSum _ fun l _ ↦
    integrable_finsetSum _ fun m _ ↦ hint l m]
  have hinner : ∀ l : Fin n,
      ∫ x in unitIocCube n, ∑ m : Fin n, ‖trigPolyHess n j c l m x‖ ^ 2 =
        ∑ m : Fin n, ∑ ξ ∈ freqBox n j,
          (2 * Real.pi) ^ 4 * (ξ l : ℝ) ^ 2 * (ξ m : ℝ) ^ 2 * ‖c ξ‖ ^ 2 := by
    intro l
    rw [integral_finsetSum _ fun m _ ↦ hint l m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h := integral_trigPoly_finset_sq (freqBox n j)
      (fun ξ ↦ (-(2 * Real.pi) ^ 2 * (ξ l : ℂ) * (ξ m : ℂ)) * c ξ)
    have hcongr : ∫ x in unitIocCube n, ‖trigPolyHess n j c l m x‖ ^ 2 =
        ∑ ξ ∈ freqBox n j,
          ‖(-(2 * Real.pi) ^ 2 * (ξ l : ℂ) * (ξ m : ℂ)) * c ξ‖ ^ 2 := by
      simpa only [trigPolyHess] using h
    rw [hcongr]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast,
      Complex.norm_intCast]
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, sq_abs, sq_abs]
  simp_rw [hinner]
  calc ∑ l : Fin n, ∑ m : Fin n, ∑ ξ ∈ freqBox n j,
        (2 * Real.pi) ^ 4 * (ξ l : ℝ) ^ 2 * (ξ m : ℝ) ^ 2 * ‖c ξ‖ ^ 2
      = ∑ l : Fin n, ∑ ξ ∈ freqBox n j, ∑ m : Fin n,
          (2 * Real.pi) ^ 4 * (ξ l : ℝ) ^ 2 * (ξ m : ℝ) ^ 2 * ‖c ξ‖ ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ ξ ∈ freqBox n j, ∑ l : Fin n, ∑ m : Fin n,
          (2 * Real.pi) ^ 4 * (ξ l : ℝ) ^ 2 * (ξ m : ℝ) ^ 2 * ‖c ξ‖ ^ 2 :=
        Finset.sum_comm
    _ = ∑ ξ ∈ freqBox n j, (2 * Real.pi) ^ 4 * (kappaSq ξ) ^ 2 * ‖c ξ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        simp only [kappaSq, sq, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        ring

lemma norm_trigPoly_sub_taylor_sq_le {j : ℕ} {k : Fin n → ℤ} (c : (Fin n → ℤ) → ℂ)
    {x y : Fin n → ℝ} (hx : x ∈ dyadicDilate11 n j k) (hy : y ∈ dyadicDilate11 n j k) :
    ‖trigPoly n j c x - trigPolyTaylor n j c y x‖ ^ 2 ≤
      (n : ℝ) ^ 2 * (11 * dyadicScale j) ^ 4 *
        ∫ t in (0 : ℝ)..1, trigPolyHessNormSq n j c (y + t • (x - y)) := by
  let h : ℝ → ℂ := fun t ↦ trigPoly n j c (y + t • (x - y))
  let h' : ℝ → ℂ := fun t ↦
    ∑ m : Fin n, ((x m - y m : ℝ) : ℂ) * trigPolyGrad n j c m (y + t • (x - y))
  let h'' : ℝ → ℂ := fun t ↦
    ∑ l : Fin n, ∑ m : Fin n,
      ((x l - y l : ℝ) : ℂ) * ((x m - y m : ℝ) : ℂ) *
        trigPolyHess n j c l m (y + t • (x - y))
  have hexp_deriv : ∀ (ξ : Fin n → ℤ) (t : ℝ),
      HasDerivAt
        (fun s : ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ r : Fin n, (ξ r : ℂ) * ((y + s • (x - y)) r : ℂ)))
        ((2 * Real.pi * Complex.I * ∑ r : Fin n, (ξ r : ℂ) * ((x r - y r : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ r : Fin n, (ξ r : ℂ) * ((y + t • (x - y)) r : ℂ))) t := by
    intro ξ t
    let α : ℂ := 2 * Real.pi * Complex.I * ∑ r : Fin n, (ξ r : ℂ) * (y r : ℂ)
    let β : ℂ := 2 * Real.pi * Complex.I * ∑ r : Fin n, (ξ r : ℂ) * ((x r - y r : ℝ) : ℂ)
    have harg : ∀ s : ℝ, 2 * Real.pi * Complex.I *
        ∑ r : Fin n, (ξ r : ℂ) * ((y + s • (x - y)) r : ℂ) = α + (s : ℂ) * β := by
      intro s
      simp only [α, β, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    simp_rw [harg]
    have hlin : HasDerivAt (fun s : ℝ ↦ α + (s : ℂ) * β) β t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 := (hasDerivAt_const t α).add (h1.mul_const β)
      convert h2 using 1
      ring
    convert hlin.cexp using 1
    simp only [β]
    ring
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := by
    intro t
    have hsum : HasDerivAt h
        (∑ ξ ∈ freqBox n j, c ξ *
          ((2 * Real.pi * Complex.I * ∑ r : Fin n, (ξ r : ℂ) * ((x r - y r : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ∑ r : Fin n, (ξ r : ℂ) * ((y + t • (x - y)) r : ℂ)))) t :=
      HasDerivAt.fun_sum fun ξ _ ↦ (hexp_deriv ξ t).const_mul (c ξ)
    convert hsum using 1
    simp only [h', trigPolyGrad, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hh'_deriv : ∀ t : ℝ, HasDerivAt h' (h'' t) t := by
    intro t
    have hgrad_d : ∀ m : Fin n, HasDerivAt (fun s ↦ trigPolyGrad n j c m (y + s • (x - y)))
        (∑ l : Fin n, ((x l - y l : ℝ) : ℂ) * trigPolyHess n j c l m (y + t • (x - y))) t := by
      intro m
      have h1 : HasDerivAt (fun s ↦ trigPolyGrad n j c m (y + s • (x - y)))
          (∑ ξ ∈ freqBox n j, ((2 * Real.pi * Complex.I * (ξ m : ℂ)) * c ξ) *
            ((2 * Real.pi * Complex.I * ∑ l : Fin n, (ξ l : ℂ) * ((x l - y l : ℝ) : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I *
                ∑ r : Fin n, (ξ r : ℂ) * ((y + t • (x - y)) r : ℂ)))) t :=
        HasDerivAt.fun_sum fun ξ _ ↦ (hexp_deriv ξ t).const_mul _
      convert h1 using 1
      let E : (Fin n → ℤ) → ℂ := fun ξ ↦
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ r : Fin n, (ξ r : ℂ) * ((y + t • (x - y)) r : ℂ))
      calc ∑ l : Fin n, ((x l - y l : ℝ) : ℂ) * trigPolyHess n j c l m (y + t • (x - y))
          = ∑ l : Fin n, ∑ ξ ∈ freqBox n j,
              ((x l - y l : ℝ) : ℂ) *
                ((-(2 * Real.pi) ^ 2 * (ξ l : ℂ) * (ξ m : ℂ)) * c ξ * E ξ) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp only [trigPolyHess, E, Finset.mul_sum]
        _ = ∑ ξ ∈ freqBox n j, ∑ l : Fin n,
              ((x l - y l : ℝ) : ℂ) *
                ((-(2 * Real.pi) ^ 2 * (ξ l : ℂ) * (ξ m : ℂ)) * c ξ * E ξ) :=
            Finset.sum_comm
        _ = ∑ ξ ∈ freqBox n j, ((2 * Real.pi * Complex.I * (ξ m : ℂ)) * c ξ) *
              ((2 * Real.pi * Complex.I * ∑ l : Fin n, (ξ l : ℂ) * ((x l - y l : ℝ) : ℂ)) *
                E ξ) := by
            refine Finset.sum_congr rfl fun ξ _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            have hI : Complex.I ^ 2 = -1 := Complex.I_sq
            calc ((x l - y l : ℝ) : ℂ) *
                  ((-(2 * Real.pi) ^ 2 * (ξ l : ℂ) * (ξ m : ℂ)) * c ξ * E ξ)
                = ((x l - y l : ℝ) : ℂ) *
                    (((2 * Real.pi) ^ 2 * Complex.I ^ 2 * (ξ l : ℂ) * (ξ m : ℂ)) * c ξ * E ξ) := by
                  rw [hI]; ring
              _ = _ := by ring
    have h2 : HasDerivAt h'
        (∑ m : Fin n, ((x m - y m : ℝ) : ℂ) *
          ∑ l : Fin n, ((x l - y l : ℝ) : ℂ) * trigPolyHess n j c l m (y + t • (x - y))) t :=
      HasDerivAt.fun_sum fun m _ ↦ (hgrad_d m).const_mul _
    convert h2 using 1
    simp only [h'']
    trans ∑ m : Fin n, ∑ l : Fin n,
        ((x m - y m : ℝ) : ℂ) * (((x l - y l : ℝ) : ℂ) *
          trigPolyHess n j c l m (y + t • (x - y)))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
  let F : ℝ → ℂ := fun t ↦ h t + ((1 - t : ℝ) : ℂ) * h' t
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (((1 - t : ℝ) : ℂ) * h'' t) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ)) (-1 : ℂ) t := by
      have heq : (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ)) = fun s : ℝ ↦ (1 : ℂ) - (s : ℂ) := by
        funext s; push_cast; rfl
      rw [heq]
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      convert (hasDerivAt_const t (1 : ℂ)).sub h1 using 1
      ring
    have hprod := hlin.mul (hh'_deriv t)
    convert (hh_deriv t).add hprod using 1
    ring
  have hh''_cont_c : Continuous h'' := by
    have hterm : ∀ l m : Fin n, Continuous (fun t : ℝ ↦
        ((x l - y l : ℝ) : ℂ) * ((x m - y m : ℝ) : ℂ) *
          trigPolyHess n j c l m (y + t • (x - y))) := fun l m ↦ by
      have hH := continuous_trigPolyHess n j c l m
      fun_prop
    unfold h''
    fun_prop
  have hcont_int : Continuous (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) * h'' t) := by
    fun_prop
  have hftc : ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) * h'' t = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_deriv t)
      (hcont_int.intervalIntegrable 0 1)
  have hF_diff : F 1 - F 0 = trigPoly n j c x - trigPolyTaylor n j c y x := by
    simp only [F, h, h', trigPolyTaylor, sub_self, Complex.ofReal_zero, zero_mul, add_zero,
      one_smul, add_sub_cancel, zero_smul, sub_zero, Complex.ofReal_one, one_mul]
  have hnorm_le : ‖trigPoly n j c x - trigPolyTaylor n j c y x‖ ≤
      ∫ t in (0 : ℝ)..1, ‖h'' t‖ := by
    rw [← hF_diff, ← hftc]
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) * h'' t) zero_le_one
    refine h1.trans (intervalIntegral.integral_mono_on zero_le_one
      (hcont_int.norm.intervalIntegrable 0 1) (hh''_cont_c.norm.intervalIntegrable 0 1)
      fun t ht ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])
  have hpt : ∀ t : ℝ, ‖h'' t‖ ^ 2 ≤
      (n : ℝ) ^ 2 * (11 * dyadicScale j) ^ 4 * trigPolyHessNormSq n j c (y + t • (x - y)) := by
    intro t
    have hsum_le : ‖h'' t‖ ≤ (11 * dyadicScale j) ^ 2 *
        ∑ l : Fin n, ∑ m : Fin n, ‖trigPolyHess n j c l m (y + t • (x - y))‖ := by
      calc ‖h'' t‖
          ≤ ∑ l : Fin n, ∑ m : Fin n,
              ‖((x l - y l : ℝ) : ℂ) * ((x m - y m : ℝ) : ℂ) *
                trigPolyHess n j c l m (y + t • (x - y))‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ norm_sum_le _ _)
        _ ≤ ∑ l : Fin n, ∑ m : Fin n,
              (11 * dyadicScale j) ^ 2 * ‖trigPolyHess n j c l m (y + t • (x - y))‖ := by
            refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
            have hl := dyadicDilate11_coord_dist_le hx hy l
            have hm := dyadicDilate11_coord_dist_le hx hy m
            have hprod : |x l - y l| * |x m - y m| ≤ (11 * dyadicScale j) ^ 2 := by
              rw [sq]
              exact mul_le_mul hl hm (abs_nonneg _)
                (mul_nonneg (by norm_num) (dyadicScale_nonneg j))
            exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
        _ = (11 * dyadicScale j) ^ 2 *
              ∑ l : Fin n, ∑ m : Fin n, ‖trigPolyHess n j c l m (y + t • (x - y))‖ := by
            simp only [← Finset.mul_sum]
    have hcs : (∑ l : Fin n, ∑ m : Fin n, ‖trigPolyHess n j c l m (y + t • (x - y))‖) ^ 2 ≤
        (n : ℝ) ^ 2 * trigPolyHessNormSq n j c (y + t • (x - y)) := by
      have h1 := sq_sum_le_card_mul_sum_sq
        (s := (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)))
        (f := fun p : Fin n × Fin n ↦ ‖trigPolyHess n j c p.1 p.2 (y + t • (x - y))‖)
      rw [Finset.sum_product, Finset.sum_product, Finset.card_product,
        Finset.card_univ, Fintype.card_fin] at h1
      simpa [trigPolyHessNormSq, sq] using h1
    calc ‖h'' t‖ ^ 2
        ≤ ((11 * dyadicScale j) ^ 2 *
            ∑ l : Fin n, ∑ m : Fin n, ‖trigPolyHess n j c l m (y + t • (x - y))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
      _ = (11 * dyadicScale j) ^ 4 *
            (∑ l : Fin n, ∑ m : Fin n, ‖trigPolyHess n j c l m (y + t • (x - y))‖) ^ 2 := by
          ring
      _ ≤ (11 * dyadicScale j) ^ 4 *
            ((n : ℝ) ^ 2 * trigPolyHessNormSq n j c (y + t • (x - y))) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (n : ℝ) ^ 2 * (11 * dyadicScale j) ^ 4 *
            trigPolyHessNormSq n j c (y + t • (x - y)) := by ring
  have hjensen : (∫ t in (0 : ℝ)..1, ‖h'' t‖) ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖h'' t‖ ^ 2 := by
    let μ0 : ℝ := ∫ t in (0 : ℝ)..1, ‖h'' t‖
    have hh''_cont : Continuous (fun t ↦ ‖h'' t‖) := hh''_cont_c.norm
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (‖h'' t‖ - μ0) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ sq_nonneg _
    have hexpand : ∫ t in (0 : ℝ)..1, (‖h'' t‖ - μ0) ^ 2 =
        (∫ t in (0 : ℝ)..1, ‖h'' t‖ ^ 2) - μ0 ^ 2 := by
      have h1 : (fun t ↦ (‖h'' t‖ - μ0) ^ 2) =
          fun t ↦ (‖h'' t‖ ^ 2 - (2 * μ0) * ‖h'' t‖) + μ0 ^ 2 := by
        funext t; ring
      have hint1 : IntervalIntegrable (fun t ↦ ‖h'' t‖ ^ 2) volume 0 1 :=
        (hh''_cont.pow 2).intervalIntegrable 0 1
      have hint2 : IntervalIntegrable (fun t ↦ (2 * μ0) * ‖h'' t‖) volume 0 1 :=
        (continuous_const.mul hh''_cont).intervalIntegrable 0 1
      have hint12 : IntervalIntegrable (fun t ↦ ‖h'' t‖ ^ 2 - (2 * μ0) * ‖h'' t‖) volume 0 1 :=
        hint1.sub hint2
      have hint3 : IntervalIntegrable (fun _ : ℝ ↦ μ0 ^ 2) volume 0 1 :=
        continuous_const.intervalIntegrable 0 1
      rw [h1, intervalIntegral.integral_add hint12 hint3,
        intervalIntegral.integral_sub hint1 hint2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp only [sub_zero, one_smul, μ0]
      ring
    linarith
  have hcont_rhs : Continuous (fun t : ℝ ↦ trigPolyHessNormSq n j c (y + t • (x - y))) := by
    have hH := continuous_trigPolyHessNormSq n j c
    fun_prop
  calc ‖trigPoly n j c x - trigPolyTaylor n j c y x‖ ^ 2
      ≤ (∫ t in (0 : ℝ)..1, ‖h'' t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ ≤ ∫ t in (0 : ℝ)..1, ‖h'' t‖ ^ 2 := hjensen
    _ ≤ ∫ t in (0 : ℝ)..1, (n : ℝ) ^ 2 * (11 * dyadicScale j) ^ 4 *
          trigPolyHessNormSq n j c (y + t • (x - y)) :=
        intervalIntegral.integral_mono_on zero_le_one
          ((hh''_cont_c.norm.pow 2).intervalIntegrable 0 1)
          ((continuous_const.mul hcont_rhs).intervalIntegrable 0 1)
          fun t _ ↦ hpt t
    _ = (n : ℝ) ^ 2 * (11 * dyadicScale j) ^ 4 *
          ∫ t in (0 : ℝ)..1, trigPolyHessNormSq n j c (y + t • (x - y)) :=
        intervalIntegral.integral_const_mul _ _

lemma convex_dyadicDilate11 (n j : ℕ) (k : Fin n → ℤ) :
    Convex ℝ (dyadicDilate11 n j k) :=
  convex_pi fun _ _ ↦ convex_Ico _ _

lemma exists_taylorPoint_le (n j : ℕ) (k : Fin n → ℤ) (c : (Fin n → ℤ) → ℂ) :
    ∃ y ∈ dyadicDilate11 n j k,
      ∫ x in dyadicDilate11 n j k, ‖trigPoly n j c x - trigPolyTaylor n j c y x‖ ^ 2 ≤
        (n : ℝ) ^ 2 * (11 * dyadicScale j) ^ 4 * (2 : ℝ) ^ n *
          ∫ z in dyadicDilate11 n j k, trigPolyHessNormSq n j c z := by
  let D : Set (Fin n → ℝ) := dyadicDilate11 n j k
  let H : (Fin n → ℝ) → ℝ := trigPolyHessNormSq n j c
  have hD_meas : MeasurableSet D := measurableSet_dyadicDilate11 n j k
  have hD_conv : Convex ℝ D := convex_dyadicDilate11 n j k
  have hD_sub_compact : ∃ K : Set (Fin n → ℝ), IsCompact K ∧ D ⊆ K := by
    refine ⟨Set.univ.pi fun m ↦ Set.Icc (((k m : ℝ) - 5) * dyadicScale j)
      (((k m : ℝ) + 6) * dyadicScale j),
      isCompact_univ_pi fun _ ↦ isCompact_Icc, fun x hx m _ ↦ ?_⟩
    exact Set.Ico_subset_Icc_self ((mem_dyadicDilate11_iff.mp hx) m)
  rcases hD_sub_compact with ⟨K, hK_comp, hDK⟩
  have hH_cont : Continuous H := continuous_trigPolyHessNormSq n j c
  have hH_nonneg : ∀ z, 0 ≤ H z := fun z ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hH_intD : IntegrableOn H D volume :=
    (hH_cont.continuousOn.integrableOn_compact hK_comp).mono_set hDK
  have hslice_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∫ y in D, ∫ x in D, H (y + t • (x - y)) ≤
        (2 : ℝ) ^ n * volume.real D * ∫ z in D, H z := by
    intro t ht
    have hcomb : ∀ x y : Fin n → ℝ, y + t • (x - y) = t • x + (1 - t) • y := by
      intro x y; ext m; simp; ring
    have hinner_fixed : ∀ (a b : ℝ), 1 / 2 ≤ a → 0 < b → a + b = 1 →
        ∀ u ∈ D, ∫ v in D, H (a • v + b • u) ≤ (2 : ℝ) ^ n * ∫ z in D, H z := by
      intro a b ha hb hab u hu
      have ha_pos : 0 < a := by linarith
      have hshift : ∫ v in D, H (a • v + b • u) =
          (a ^ n)⁻¹ * ∫ z in (fun v ↦ v + b • u) '' (a • D), H z := by
        have h1 := Measure.setIntegral_comp_smul_of_pos (μ := volume)
          (fun w ↦ H (w + b • u)) D ha_pos
        rw [Module.finrank_fin_fun ℝ, smul_eq_mul] at h1
        rw [h1]
        congr 1
        have hmp := measurePreserving_add_right (volume : Measure (Fin n → ℝ)) (b • u)
        have h2 := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight (b • u)) H
          ((fun v ↦ v + b • u) '' (a • D))
        rw [Set.preimage_image_eq _ (add_left_injective _)] at h2
        exact h2
      rw [hshift]
      have himg_sub : (fun v ↦ v + b • u) '' (a • D) ⊆ D := by
        rintro z ⟨w, ⟨v, hv, rfl⟩, rfl⟩
        exact hD_conv hv hu ha_pos.le hb.le hab
      have hmono : ∫ z in (fun v ↦ v + b • u) '' (a • D), H z ≤ ∫ z in D, H z :=
        setIntegral_mono_set hH_intD (Eventually.of_forall hH_nonneg)
          (Eventually.of_forall himg_sub)
      have ha_inv : (a ^ n)⁻¹ ≤ (2 : ℝ) ^ n := by
        have h1 : (2 : ℝ)⁻¹ ≤ a := by linarith
        have h2 : ((2 : ℝ)⁻¹) ^ n ≤ a ^ n := pow_le_pow_left₀ (by norm_num) h1 n
        have h3 : (a ^ n)⁻¹ ≤ (((2 : ℝ)⁻¹) ^ n)⁻¹ := inv_anti₀ (by positivity) h2
        simpa [inv_pow] using h3
      exact mul_le_mul ha_inv hmono
        (setIntegral_nonneg (by
          have hmeas_smul : MeasurableSet (a • D) :=
            (Homeomorph.smul (Units.mk0 a ha_pos.ne')).measurableEmbedding.measurableSet_image.mpr
              hD_meas
          exact (measurableEmbedding_addRight (b • u)).measurableSet_image.mpr hmeas_smul)
          fun z _ ↦ hH_nonneg z)
        (by positivity)
    have hcont_xy : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        H (t • p.2 + (1 - t) • p.1)) := by
      fun_prop
    have hint_xy : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        H (t • p.2 + (1 - t) • p.1)) ((volume.restrict D).prod (volume.restrict D)) := by
      have h1 : IntegrableOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
          H (t • p.2 + (1 - t) • p.1)) (K ×ˢ K) volume :=
        hcont_xy.continuousOn.integrableOn_compact (hK_comp.prod hK_comp)
      have h2 := h1.mono_set (Set.prod_mono hDK hDK)
      simpa [IntegrableOn, Measure.prod_restrict, Measure.volume_eq_prod] using h2
    simp_rw [hcomb]
    by_cases ht_half : 1 / 2 ≤ t
    · calc ∫ y in D, ∫ x in D, H (t • x + (1 - t) • y)
          ≤ ∫ _y in D, ((2 : ℝ) ^ n * ∫ z in D, H z) := by
            refine setIntegral_mono_on hint_xy.integral_prod_left
              (integrableOn_const (by rw [volume_dyadicDilate11]; exact ENNReal.ofReal_ne_top))
              hD_meas fun y hy ↦ ?_
            exact hinner_fixed t (1 - t) ht_half (by linarith [ht.2]) (by ring) y hy
        _ = (2 : ℝ) ^ n * volume.real D * ∫ z in D, H z := by
            rw [setIntegral_const, smul_eq_mul]; ring
    · rw [integral_integral_swap hint_xy]
      calc ∫ x in D, ∫ y in D, H (t • x + (1 - t) • y)
          ≤ ∫ _x in D, ((2 : ℝ) ^ n * ∫ z in D, H z) := by
            refine setIntegral_mono_on hint_xy.integral_prod_right
              (integrableOn_const (by rw [volume_dyadicDilate11]; exact ENNReal.ofReal_ne_top))
              hD_meas fun x hx ↦ ?_
            have hswap : (fun y ↦ H (t • x + (1 - t) • y)) =
                fun y ↦ H ((1 - t) • y + t • x) := by
              funext y; rw [add_comm]
            rw [hswap]
            exact hinner_fixed (1 - t) t (by linarith) ht.1 (by ring) x hx
        _ = (2 : ℝ) ^ n * volume.real D * ∫ z in D, H z := by
            rw [setIntegral_const, smul_eq_mul]; ring
  let Φ : (Fin n → ℝ) → ℝ := fun y ↦
    ∫ x in D, ‖trigPoly n j c x - trigPolyTaylor n j c y x‖ ^ 2
  have hΦ_cont : Continuous Φ := by
    have hcont_f : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ‖trigPoly n j c p.2 - trigPolyTaylor n j c p.1 p.2‖ ^ 2) := by
      have hp := continuous_trigPoly n j c
      have hg := fun m ↦ continuous_trigPolyGrad n j c m
      unfold trigPolyTaylor
      fun_prop
    refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
    let U : Set (Fin n → ℝ) := Metric.closedBall y₀ 1
    have hU_comp : IsCompact U := isCompact_closedBall y₀ 1
    rcases (hU_comp.prod hK_comp).exists_bound_of_continuousOn hcont_f.continuousOn with ⟨B, hB⟩
    refine continuousAt_of_dominated (μ := volume.restrict D)
      (bound := fun _ ↦ B) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun y ↦
        (hcont_f.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [Metric.closedBall_mem_nhds y₀ zero_lt_one] with y hy
      filter_upwards [ae_restrict_mem hD_meas] with x hx
      exact hB (y, x) ⟨hy, hDK hx⟩
    · exact integrableOn_const (by rw [volume_dyadicDilate11]; exact ENNReal.ofReal_ne_top)
    · exact Eventually.of_forall fun x ↦
        (hcont_f.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hΦ_int : IntegrableOn Φ D volume :=
    (hΦ_cont.continuousOn.integrableOn_compact hK_comp).mono_set hDK
  let Ψ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun y x ↦
    ∫ t in Set.Ioo (0 : ℝ) 1, H (y + t • (x - y))
  have hH3_int_t : Integrable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦
      H (p.1.1 + p.2 • (p.1.2 - p.1.1)))
      (((volume.restrict D).prod (volume.restrict D)).prod
        (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    have hcomp3 : IsCompact ((K ×ˢ K) ×ˢ Set.Icc (0 : ℝ) 1) :=
      (hK_comp.prod hK_comp).prod isCompact_Icc
    have hsub3 : (D ×ˢ D) ×ˢ Set.Ioo (0 : ℝ) 1 ⊆ (K ×ˢ K) ×ˢ Set.Icc (0 : ℝ) 1 :=
      Set.prod_mono (Set.prod_mono hDK hDK) Set.Ioo_subset_Icc_self
    have hcont3 : Continuous (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦
        H (p.1.1 + p.2 • (p.1.2 - p.1.1))) := by
      fun_prop
    have h1 := (hcont3.continuousOn.integrableOn_compact (μ := volume) hcomp3).mono_set hsub3
    simpa [IntegrableOn, Measure.prod_restrict, Measure.volume_eq_prod] using h1
  have hdouble : ∫ y in D, ∫ x in D, Ψ y x ≤
      (2 : ℝ) ^ n * volume.real D * ∫ z in D, H z := by
    have hprod_eq : ∫ y in D, ∫ x in D, Ψ y x =
        ∫ p : (Fin n → ℝ) × (Fin n → ℝ), Ψ p.1 p.2
          ∂((volume.restrict D).prod (volume.restrict D)) :=
      (integral_prod (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ Ψ p.1 p.2)
        hH3_int_t.integral_prod_left).symm
    rw [hprod_eq, integral_integral_swap hH3_int_t]
    have hinner_eq : ∀ t : ℝ,
        ∫ p : (Fin n → ℝ) × (Fin n → ℝ), H (p.1 + t • (p.2 - p.1))
          ∂((volume.restrict D).prod (volume.restrict D)) =
          ∫ y in D, ∫ x in D, H (y + t • (x - y)) := by
      intro t
      have hcont_t : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
          H (p.1 + t • (p.2 - p.1))) := by
        fun_prop
      have hint_t : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ H (p.1 + t • (p.2 - p.1)))
          ((volume.restrict D).prod (volume.restrict D)) := by
        have h1 := (hcont_t.continuousOn.integrableOn_compact (μ := volume)
          (hK_comp.prod hK_comp)).mono_set (Set.prod_mono hDK hDK)
        simpa [IntegrableOn, Measure.prod_restrict, Measure.volume_eq_prod] using h1
      exact integral_prod (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ H (p.1 + t • (p.2 - p.1))) hint_t
    simp_rw [hinner_eq]
    calc ∫ t in Set.Ioo (0 : ℝ) 1, ∫ y in D, ∫ x in D, H (y + t • (x - y))
        ≤ ∫ _t in Set.Ioo (0 : ℝ) 1, ((2 : ℝ) ^ n * volume.real D * ∫ z in D, H z) := by
          refine setIntegral_mono_on ?_
            (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ioo fun t ht ↦ hslice_le t ht
          have h1 := hH3_int_t.integral_prod_right
          simpa only [IntegrableOn, hinner_eq] using h1
      _ = (2 : ℝ) ^ n * volume.real D * ∫ z in D, H z := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo]
          simp
  let B : ℝ := (n : ℝ) ^ 2 * (11 * dyadicScale j) ^ 4 * (2 : ℝ) ^ n * ∫ z in D, H z
  have havg_le : ∫ y in D, Φ y ≤ volume.real D * B := by
    have hpt_y : ∀ y ∈ D, Φ y ≤ (n : ℝ) ^ 2 * (11 * dyadicScale j) ^ 4 * ∫ x in D, Ψ y x := by
      intro y hy
      rw [← integral_const_mul]
      refine setIntegral_mono_on ?_ ?_ hD_meas fun x hx ↦ ?_
      · have hcont_x : Continuous (fun x ↦
            ‖trigPoly n j c x - trigPolyTaylor n j c y x‖ ^ 2) := by
          have hp := continuous_trigPoly n j c
          unfold trigPolyTaylor
          fun_prop
        exact (hcont_x.continuousOn.integrableOn_compact hK_comp).mono_set hDK
      · have hcont_xt : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ H (y + p.2 • (p.1 - y))) := by
          fun_prop
        have hint_xt : Integrable (fun p : (Fin n → ℝ) × ℝ ↦ H (y + p.2 • (p.1 - y)))
            ((volume.restrict D).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
          have h1 := (hcont_xt.continuousOn.integrableOn_compact (μ := volume)
            (hK_comp.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).mono_set
            (Set.prod_mono hDK Set.Ioo_subset_Icc_self)
          simpa [IntegrableOn, Measure.prod_restrict, Measure.volume_eq_prod] using h1
        exact hint_xt.integral_prod_left.const_mul _
      · have hIoo : ∫ t in (0 : ℝ)..1, H (y + t • (x - y)) = Ψ y x := by
          rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        rw [← hIoo]
        exact norm_trigPoly_sub_taylor_sq_le c hx hy
    calc ∫ y in D, Φ y
        ≤ ∫ y in D, (n : ℝ) ^ 2 * (11 * dyadicScale j) ^ 4 * ∫ x in D, Ψ y x := by
          refine setIntegral_mono_on hΦ_int ?_ hD_meas hpt_y
          have h1 := hH3_int_t.integral_prod_left
          exact (h1.integral_prod_left).const_mul _
      _ = (n : ℝ) ^ 2 * (11 * dyadicScale j) ^ 4 * ∫ y in D, ∫ x in D, Ψ y x :=
          integral_const_mul _ _
      _ ≤ (n : ℝ) ^ 2 * (11 * dyadicScale j) ^ 4 *
            ((2 : ℝ) ^ n * volume.real D * ∫ z in D, H z) :=
          mul_le_mul_of_nonneg_left hdouble (by positivity)
      _ = volume.real D * B := by simp only [B]; ring
  by_contra hcontra
  push Not at hcontra
  have hpos_int : 0 < ∫ y in D, (Φ y - B) := by
    have hint_diff : Integrable (fun y ↦ Φ y - B) (volume.restrict D) :=
      hΦ_int.sub (integrableOn_const (by rw [volume_dyadicDilate11]; exact ENNReal.ofReal_ne_top))
    rw [integral_pos_iff_support_of_nonneg_ae
      (by
        filter_upwards [ae_restrict_mem hD_meas] with y hy
        simp only [Pi.zero_apply]
        linarith [hcontra y hy])
      hint_diff]
    have hsub_supp : D ⊆ Function.support (fun y ↦ Φ y - B) := by
      intro y hy
      exact ne_of_gt (sub_pos.mpr (hcontra y hy))
    have hvol_pos : 0 < volume D := by
      rw [volume_dyadicDilate11, ENNReal.ofReal_pos]
      exact pow_pos (mul_pos (by norm_num) (dyadicScale_pos j)) n
    have hrestr : volume.restrict D (Function.support (fun y ↦ Φ y - B)) = volume D := by
      rw [Measure.restrict_apply' hD_meas, Set.inter_eq_right.mpr hsub_supp]
    rw [hrestr]
    exact hvol_pos
  have hcalc : ∫ y in D, (Φ y - B) = (∫ y in D, Φ y) - volume.real D * B := by
    rw [integral_sub hΦ_int
      (integrableOn_const (by rw [volume_dyadicDilate11]; exact ENNReal.ofReal_ne_top)),
      setIntegral_const, smul_eq_mul]
  linarith


/-- Chosen Taylor basepoint inside `dyadicDilate11 n j k` minimizing the low-frequency `L^2`
approximation error for Fourier coefficients `c`. -/
def dorronsoroTaylorPoint (n j : ℕ) (k : Fin n → ℤ) (c : (Fin n → ℤ) → ℂ) : Fin n → ℝ :=
  Classical.choose (exists_taylorPoint_le n j k c)

lemma dorronsoroTaylorPoint_spec (n j : ℕ) (k : Fin n → ℤ) (c : (Fin n → ℤ) → ℂ) :
    dorronsoroTaylorPoint n j k c ∈ dyadicDilate11 n j k ∧
      ∫ x in dyadicDilate11 n j k,
        ‖trigPoly n j c x - trigPolyTaylor n j c (dorronsoroTaylorPoint n j k c) x‖ ^ 2 ≤
        (n : ℝ) ^ 2 * (11 * dyadicScale j) ^ 4 * (2 : ℝ) ^ n *
          ∫ z in dyadicDilate11 n j k, trigPolyHessNormSq n j c z :=
  Classical.choose_spec (exists_taylorPoint_le n j k c)

/-- Real scalar affine constant for Dorronsoro approximation of `f` on `11 Q`. -/
def scalarDorronsoroConst (f : (Fin n → ℝ) → ℝ) (j : ℕ) (k : Fin n → ℤ) : ℝ :=
  let c := UnitAddTorus.mFourierCoeff (torusLift f)
  let y := dorronsoroTaylorPoint n j k c
  (trigPoly n j c y - ∑ m : Fin n, (y m : ℂ) * trigPolyGrad n j c m y).re

/-- Real scalar affine slope vector for Dorronsoro approximation of `f` on `11 Q`. -/
def scalarDorronsoroSlope (f : (Fin n → ℝ) → ℝ) (j : ℕ) (k : Fin n → ℤ) (m : Fin n) : ℝ :=
  let c := UnitAddTorus.mFourierCoeff (torusLift f)
  let y := dorronsoroTaylorPoint n j k c
  (trigPolyGrad n j c m y).re

lemma scalarDorronsoro_eq_taylor_re (f : (Fin n → ℝ) → ℝ) (j : ℕ) (k : Fin n → ℤ)
    (x : Fin n → ℝ) :
    scalarDorronsoroConst f j k + ∑ m : Fin n, scalarDorronsoroSlope f j k m * x m =
      (trigPolyTaylor n j (UnitAddTorus.mFourierCoeff (torusLift f))
        (dorronsoroTaylorPoint n j k (UnitAddTorus.mFourierCoeff (torusLift f))) x).re := by
  let c := UnitAddTorus.mFourierCoeff (torusLift f)
  let y := dorronsoroTaylorPoint n j k c
  change (trigPoly n j c y - ∑ m : Fin n, (y m : ℂ) * trigPolyGrad n j c m y).re +
      ∑ m : Fin n, (trigPolyGrad n j c m y).re * x m =
    (trigPoly n j c y + ∑ m : Fin n, ((x m - y m : ℝ) : ℂ) * trigPolyGrad n j c m y).re
  rw [Complex.sub_re, Complex.add_re, Complex.re_sum, Complex.re_sum]
  have h1 : ∀ m : Fin n, (((x m - y m : ℝ) : ℂ) * trigPolyGrad n j c m y).re =
      (trigPolyGrad n j c m y).re * x m - ((y m : ℂ) * trigPolyGrad n j c m y).re := by
    intro m
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  simp_rw [h1, Finset.sum_sub_distrib]
  ring

end TrigPolyAndTaylor

end MeasureTheory
