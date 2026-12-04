module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.TestFunction

import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic

/-!
# Sebastião e Silva Test Spaces of Exponential and Power-Exponential Decay

This module defines Sebastião e Silva's Banach spaces `Distribution.PowerExpBanach` (`𝒦_{p,β}`)
and countably normed spaces `Distribution.PowerExpTest` (`𝒦_β`) of smooth test functions on `ℝ`
with exponential (`β = 1`, `Distribution.ExpBanach` and `Distribution.ExpTest`) and
power-exponential (`β > 0`) decay of all derivatives, establishes their locally convex and
Fréchet/Banach completeness structures, constructs continuous differentiation and canonical
embeddings between `𝓓(ℝ, F)`, `PowerExpTest β F`, and `𝓢(ℝ, F)` with density for `0 < β`, and
records concrete non-vacuity and separation witnesses on `ℝ`.

## Main declarations

* `Distribution.PowerExpBanach`, `Distribution.ExpBanach`: Banach spaces of `C^p(ℝ, F)` functions
  with finite `‖φ‖ = max_{q ≤ p} sup_x exp(p |x|^β) ‖φ^(q)(x)‖`, with `weightDerivNorm`,
  `NormedAddCommGroup`, `NormedSpace 𝕜`, and `CompleteSpace`.
* `Distribution.PowerExpTest`, `Distribution.ExpTest`: countably normed spaces of `C^∞(ℝ, F)`
  functions belonging to `PowerExpBanach β p F` for all `p : ℕ`.
* `Distribution.PowerExpTest.seminorm`, `Distribution.powerExpTestSeminormFamily`,
  `Distribution.PowerExpTest.withSeminorms`, `Distribution.PowerExpTest.seminorm_mono`:
  generating monotone countable seminorm family, locally convex, first-countable, Hausdorff, and
  complete uniform structures.
* `Distribution.PowerExpTest.toBanachCLM`, `Distribution.PowerExpTest.derivCLM`,
  `Distribution.PowerExpTest.seminorm_derivCLM_le`: injective Banach projections and continuous
  differentiation.
* `TestFunction.toPowerExpTestCLM`, `TestFunction.denseRange_toPowerExpTestCLM`,
  `Distribution.PowerExpTest.toSchwartzCLM`, `Distribution.PowerExpTest.denseRange_toSchwartzCLM`,
  `Distribution.PowerExpTest.ofLeCLM`: continuous injective embeddings `𝓓(ℝ, F) ↪ 𝒦_β ↪ 𝓢(ℝ, F)`
  (with dense range for `0 < β`) and parameter-monotonicity inclusions `𝒦_{β₂} ↪ 𝒦_{β₁}` for
  `0 < β₁ ≤ β₂`.
* `Distribution.PowerExpTest.ofContDiffBump`, `Distribution.PowerExpTest.instNontrivial`,
  `Distribution.ExpTest.gaussian`,
  `Distribution.PowerExpTest.not_exists_powerExpTest_three_eq_gaussian`: non-vacuity and strict
  separation witnesses (`exp (-x²)` belongs to `ExpTest ℝ` yet not to `PowerExpTest 3 ℝ`).
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set TopologicalSpace
open scoped ContDiff Distributions NNReal SchwartzMap Topology Uniformity

namespace Distribution

/-! ### Sebastião e Silva Banach spaces `PowerExpBanach β p F` -/

section PowerExpBanach

variable (β : ℝ) (p : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Sebastião e Silva's Banach space `𝒦_{p,β}` of `C^p(ℝ, F)` functions `φ : ℝ → F` whose
derivatives up to order `p` decay faster than `exp (-p * |x| ^ β)`. -/
structure PowerExpBanach where
  /-- The underlying function. Use coercion instead. -/
  protected toFun : ℝ → F
  protected contDiff' : ContDiff ℝ p toFun
  protected decay' : ∀ q ≤ p, ∃ C : ℝ,
    ∀ x : ℝ, Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv q toFun x‖ ≤ C

/-- Exponential-decay Banach space `𝒦_p` (`β = 1`) of Sebastião e Silva. -/
abbrev ExpBanach := PowerExpBanach 1 p F

end PowerExpBanach

namespace PowerExpBanach

section Basic

variable {β : ℝ} {p : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

instance instFunLike : FunLike (PowerExpBanach β p F) ℝ F where
  coe φ := φ.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

/-- Every element of `PowerExpBanach β p F` is `p`-times continuously differentiable. -/
@[fun_prop] protected theorem contDiff (φ : PowerExpBanach β p F) : ContDiff ℝ p φ := φ.contDiff'

/-- Every element of `PowerExpBanach β p F` is `C^p` at every point. -/
@[fun_prop] protected theorem contDiffAt (φ : PowerExpBanach β p F) {x : ℝ} :
    ContDiffAt ℝ p φ x := φ.contDiff.contDiffAt

/-- Every element of `PowerExpBanach β p F` is continuous. -/
@[continuity, fun_prop] protected theorem continuous (φ : PowerExpBanach β p F) :
    Continuous φ := φ.contDiff.continuous

instance instContinuousMapClass : ContinuousMapClass (PowerExpBanach β p F) ℝ F where
  map_continuous := PowerExpBanach.continuous

@[simp] theorem toFun_eq_coe {φ : PowerExpBanach β p F} : φ.toFun = (φ : ℝ → F) := rfl

@[simp] theorem coe_mk {f : ℝ → F} (hf : ContDiff ℝ p f)
    (hd : ∀ q ≤ p, ∃ C : ℝ,
      ∀ x : ℝ, Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv q f x‖ ≤ C) :
    ((PowerExpBanach.mk f hf hd : PowerExpBanach β p F) : ℝ → F) = f := rfl

@[ext] theorem ext {φ ψ : PowerExpBanach β p F} (h : ∀ x : ℝ, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Positive exponential-weighted derivative bound for `φ : PowerExpBanach β p F` and `q ≤ p`. -/
theorem decay (φ : PowerExpBanach β p F) {q : ℕ} (hq : q ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv q φ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := φ.decay' q hq
  exact ⟨max C 1, by positivity, fun x ↦ (hC x).trans (le_max_left _ _)⟩

/-- The `q`-th weighted derivative seminorm on `PowerExpBanach β p F`, equal to
`sup_x Real.exp (p * |x| ^ β) * ‖iteratedDeriv q φ x‖` for `q ≤ p` and `0` otherwise. -/
def weightDerivNorm (φ : PowerExpBanach β p F) (q : ℕ) : ℝ :=
  if _hq : q ≤ p then
    sInf { c : ℝ | 0 ≤ c ∧
      ∀ x : ℝ, Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv q φ x‖ ≤ c }
  else 0

/-- Definitional unfolding of `PowerExpBanach.weightDerivNorm`. -/
theorem weightDerivNorm_def (φ : PowerExpBanach β p F) (q : ℕ) :
    φ.weightDerivNorm q =
      if _hq : q ≤ p then
        sInf { c : ℝ | 0 ≤ c ∧
          ∀ x : ℝ, Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv q φ x‖ ≤ c }
      else 0 := rfl

private theorem weightDerivNorm_bounds_nonempty (φ : PowerExpBanach β p F) {q : ℕ} (hq : q ≤ p) :
    { c : ℝ | 0 ≤ c ∧
      ∀ x : ℝ, Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv q φ x‖ ≤ c }.Nonempty := by
  obtain ⟨C, hCpos, hC⟩ := φ.decay hq; exact ⟨C, hCpos.le, hC⟩

/-- For `q > p`, `φ.weightDerivNorm q` is `0`. -/
theorem weightDerivNorm_eq_zero_of_gt (φ : PowerExpBanach β p F) {q : ℕ} (hq : p < q) :
    φ.weightDerivNorm q = 0 := by
  rw [weightDerivNorm_def, dite_eq_right]; exact fun h ↦ absurd h (not_le_of_gt hq)
/-- Every weighted derivative norm is nonnegative. -/
theorem weightDerivNorm_nonneg (φ : PowerExpBanach β p F) (q : ℕ) :
    0 ≤ φ.weightDerivNorm q := by
  rw [weightDerivNorm_def]; split_ifs with hq
  · exact le_csInf (weightDerivNorm_bounds_nonempty φ hq) fun _ ⟨h, _⟩ ↦ h
  · exact le_rfl
/-- Pointwise weighted derivative bound by `φ.weightDerivNorm q` for `q ≤ p`. -/
theorem exp_mul_norm_iteratedDeriv_le_weightDerivNorm (φ : PowerExpBanach β p F)
    {q : ℕ} (hq : q ≤ p) (x : ℝ) :
    Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv q φ x‖ ≤ φ.weightDerivNorm q := by
  rw [weightDerivNorm_def, dite_eq_left hq]
  exact le_csInf (weightDerivNorm_bounds_nonempty φ hq) fun _ ⟨_, h⟩ ↦ h x
/-- Controlling the pointwise weighted `q`-th derivative controls `φ.weightDerivNorm q`. -/
theorem weightDerivNorm_le_bound (φ : PowerExpBanach β p F) (q : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x : ℝ, Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv q φ x‖ ≤ M) :
    φ.weightDerivNorm q ≤ M := by
  rw [weightDerivNorm_def]; split_ifs with hq
  · exact csInf_le ⟨0, fun _ ⟨hc, _⟩ ↦ hc⟩ ⟨hM, h⟩
  · exact hM
end Basic

section NormedAndAlgebra
variable {β : ℝ} {p : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

protected theorem decay_add_le_aux {f g : ℝ → F} {q : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ q f x) (hg : ContDiffAt ℝ q g x) :
    Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv q (f + g) x‖ ≤
      Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv q f x‖ +
        Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv q g x‖ := by
  rw [← mul_add, iteratedDeriv_add hf hg]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le

/-- Zero function in `PowerExpBanach β p F`. -/
protected def zeroFn : PowerExpBanach β p F where
  toFun := 0
  contDiff' := contDiff_zero_fun
  decay' _ _ := ⟨0, fun _ ↦ by simp⟩
/-- Pointwise negation in `PowerExpBanach β p F`. -/
protected def negFn (φ : PowerExpBanach β p F) : PowerExpBanach β p F where
  toFun := -(φ : ℝ → F)
  contDiff' := φ.contDiff.neg
  decay' q hq := ⟨φ.weightDerivNorm q, fun x ↦ by
    simpa [iteratedDeriv_neg] using φ.exp_mul_norm_iteratedDeriv_le_weightDerivNorm hq x⟩
/-- Pointwise sum in `PowerExpBanach β p F`. -/
protected def addFn (φ ψ : PowerExpBanach β p F) : PowerExpBanach β p F where
  toFun := (φ : ℝ → F) + (ψ : ℝ → F)
  contDiff' := φ.contDiff.add ψ.contDiff
  decay' q hq := ⟨φ.weightDerivNorm q + ψ.weightDerivNorm q, fun x ↦
    (PowerExpBanach.decay_add_le_aux (φ.contDiff.of_le (mod_cast hq)).contDiffAt
      (ψ.contDiff.of_le (mod_cast hq)).contDiffAt).trans (add_le_add
        (φ.exp_mul_norm_iteratedDeriv_le_weightDerivNorm hq x)
        (ψ.exp_mul_norm_iteratedDeriv_le_weightDerivNorm hq x))⟩
/-- Pointwise difference in `PowerExpBanach β p F`. -/
protected def subFn (φ ψ : PowerExpBanach β p F) : PowerExpBanach β p F where
  toFun := (φ : ℝ → F) - (ψ : ℝ → F)
  contDiff' := φ.contDiff.sub ψ.contDiff
  decay' q hq := ⟨φ.weightDerivNorm q + ψ.weightDerivNorm q, fun x ↦ by
    have hadd := PowerExpBanach.decay_add_le_aux (β := β) (p := p)
      (φ.contDiff.of_le (mod_cast hq)).contDiffAt
      ((PowerExpBanach.negFn ψ).contDiff.of_le (mod_cast hq)).contDiffAt (x := x)
    have hneg : (PowerExpBanach.negFn ψ : ℝ → F) = -(ψ : ℝ → F) := rfl
    rw [hneg, ← sub_eq_add_neg] at hadd
    simp only [iteratedDeriv_neg, norm_neg] at hadd
    exact hadd.trans (add_le_add
      (φ.exp_mul_norm_iteratedDeriv_le_weightDerivNorm hq x)
      (ψ.exp_mul_norm_iteratedDeriv_le_weightDerivNorm hq x))⟩
/-- Pointwise scalar multiplication in `PowerExpBanach β p F`. -/
protected def smulFn {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (c : 𝕜) (φ : PowerExpBanach β p F) : PowerExpBanach β p F where
  toFun := c • (φ : ℝ → F)
  contDiff' := φ.contDiff.const_smul c
  decay' q hq := ⟨‖c‖ * φ.weightDerivNorm q, fun x ↦ by
    rw [iteratedDeriv_const_smul (φ.contDiff.of_le (mod_cast hq)).contDiffAt c, norm_smul,
      mul_left_comm]
    exact mul_le_mul_of_nonneg_left (φ.exp_mul_norm_iteratedDeriv_le_weightDerivNorm hq x)
      (norm_nonneg c)⟩
/-- Underlying norm `max_{q ≤ p} φ.weightDerivNorm q` on `PowerExpBanach β p F`. -/
protected def normFn (φ : PowerExpBanach β p F) : ℝ :=
  (Finset.Iic p).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le p)⟩ (fun q ↦ φ.weightDerivNorm q)

protected theorem weightDerivNorm_addFn_le (φ ψ : PowerExpBanach β p F) (q : ℕ) :
    (PowerExpBanach.addFn φ ψ).weightDerivNorm q ≤
      φ.weightDerivNorm q + ψ.weightDerivNorm q := by
  by_cases hq : q ≤ p
  · refine weightDerivNorm_le_bound _ q
      (add_nonneg (weightDerivNorm_nonneg φ q) (weightDerivNorm_nonneg ψ q)) fun x ↦ ?_
    change Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv q ((φ : ℝ → F) + (ψ : ℝ → F)) x‖ ≤ _
    exact (PowerExpBanach.decay_add_le_aux (φ.contDiff.of_le (mod_cast hq)).contDiffAt
      (ψ.contDiff.of_le (mod_cast hq)).contDiffAt).trans (add_le_add
        (φ.exp_mul_norm_iteratedDeriv_le_weightDerivNorm hq x)
        (ψ.exp_mul_norm_iteratedDeriv_le_weightDerivNorm hq x))
  · simp [weightDerivNorm_eq_zero_of_gt _ (lt_of_not_ge hq)]

protected theorem weightDerivNorm_smulFn {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (c : 𝕜) (φ : PowerExpBanach β p F) (q : ℕ) :
    (PowerExpBanach.smulFn c φ).weightDerivNorm q = ‖c‖ * φ.weightDerivNorm q := by
  by_cases hq : q ≤ p
  · have hle : ∀ (a : 𝕜) (ψ : PowerExpBanach β p F),
        (PowerExpBanach.smulFn a ψ).weightDerivNorm q ≤ ‖a‖ * ψ.weightDerivNorm q := fun a ψ ↦
      weightDerivNorm_le_bound _ q (mul_nonneg (norm_nonneg a) (weightDerivNorm_nonneg ψ q))
        fun x ↦ by
          change Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv q (a • (ψ : ℝ → F)) x‖ ≤ _
          rw [iteratedDeriv_const_smul (ψ.contDiff.of_le (mod_cast hq)).contDiffAt a, norm_smul,
            mul_left_comm]
          exact mul_le_mul_of_nonneg_left (ψ.exp_mul_norm_iteratedDeriv_le_weightDerivNorm hq x)
            (norm_nonneg a)
    refine le_antisymm (hle c φ) ?_
    by_cases hc : c = 0
    · simp only [hc, norm_zero, zero_mul]; exact weightDerivNorm_nonneg _ q
    · have hinv := hle c⁻¹ (PowerExpBanach.smulFn c φ)
      have heq : PowerExpBanach.smulFn c⁻¹ (PowerExpBanach.smulFn c φ) = φ :=
        ext fun x ↦ inv_smul_smul₀ hc (φ x)
      rw [heq, norm_inv] at hinv
      calc ‖c‖ * φ.weightDerivNorm q
          ≤ ‖c‖ * (‖c‖⁻¹ * (PowerExpBanach.smulFn c φ).weightDerivNorm q) :=
            mul_le_mul_of_nonneg_left hinv (norm_nonneg c)
        _ = (PowerExpBanach.smulFn c φ).weightDerivNorm q := by
            rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]
  · simp [weightDerivNorm_eq_zero_of_gt _ (lt_of_not_ge hq)]

protected theorem normFn_nonneg (φ : PowerExpBanach β p F) : 0 ≤ PowerExpBanach.normFn φ :=
  (φ.weightDerivNorm_nonneg 0).trans
    (Finset.le_sup' (fun q ↦ φ.weightDerivNorm q) (Finset.mem_Iic.mpr (Nat.zero_le p)))

protected theorem normFn_add_le (φ ψ : PowerExpBanach β p F) :
    PowerExpBanach.normFn (PowerExpBanach.addFn φ ψ) ≤
      PowerExpBanach.normFn φ + PowerExpBanach.normFn ψ :=
  Finset.sup'_le _ _ fun q hq ↦
    (PowerExpBanach.weightDerivNorm_addFn_le φ ψ q).trans
      (add_le_add (Finset.le_sup' (fun q ↦ φ.weightDerivNorm q) hq)
        (Finset.le_sup' (fun q ↦ ψ.weightDerivNorm q) hq))

protected theorem normFn_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (c : 𝕜) (φ : PowerExpBanach β p F) :
    PowerExpBanach.normFn (PowerExpBanach.smulFn c φ) = ‖c‖ * PowerExpBanach.normFn φ := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun q hq ↦ ?_
    rw [PowerExpBanach.weightDerivNorm_smulFn]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun q ↦ φ.weightDerivNorm q) hq)
      (norm_nonneg c)
  · by_cases hc : c = 0
    · simp only [hc, norm_zero, zero_mul]
      exact (PowerExpBanach.normFn_nonneg (PowerExpBanach.smulFn (0 : 𝕜) φ))
    · rw [← le_div_iff₀' (norm_pos_iff.mpr hc)]
      refine Finset.sup'_le _ _ fun q hq ↦ ?_
      rw [le_div_iff₀' (norm_pos_iff.mpr hc), ← PowerExpBanach.weightDerivNorm_smulFn c φ q]
      exact Finset.le_sup' (fun q ↦ (PowerExpBanach.smulFn c φ).weightDerivNorm q) hq

protected theorem normFn_eq_zero_iff (φ : PowerExpBanach β p F) :
    PowerExpBanach.normFn φ = 0 ↔ φ = PowerExpBanach.zeroFn := by
  refine ⟨fun h ↦ ext fun x ↦ ?_, fun h ↦ ?_⟩
  · have h0 : φ.weightDerivNorm 0 ≤ 0 :=
      h ▸ Finset.le_sup' (fun q ↦ φ.weightDerivNorm q) (Finset.mem_Iic.mpr (Nat.zero_le p))
    have hexp : 1 ≤ Real.exp ((p : ℝ) * |x| ^ β) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg p) (Real.rpow_nonneg (abs_nonneg x) β))
    exact norm_le_zero_iff.mp ((le_mul_of_one_le_left (norm_nonneg (φ x)) hexp).trans
      (by simpa [iteratedDeriv_zero] using
        (φ.exp_mul_norm_iteratedDeriv_le_weightDerivNorm (Nat.zero_le p) x).trans h0))
  · rw [h]
    have hle : PowerExpBanach.normFn (PowerExpBanach.zeroFn : PowerExpBanach β p F) ≤ 0 :=
      Finset.sup'_le _ _ fun q _ ↦ weightDerivNorm_le_bound _ q le_rfl fun _ ↦ by
        have hz : (PowerExpBanach.zeroFn (β := β) (p := p) (F := F) : ℝ → F) = 0 := rfl
        simp [hz]
    exact le_antisymm hle (PowerExpBanach.normFn_nonneg _)

instance instNormedAddCommGroup : NormedAddCommGroup (PowerExpBanach β p F) :=
  let addCG : AddCommGroup (PowerExpBanach β p F) :=
    { add := PowerExpBanach.addFn, zero := PowerExpBanach.zeroFn
      neg := PowerExpBanach.negFn, sub := PowerExpBanach.subFn
      nsmul := fun n φ ↦ PowerExpBanach.smulFn (n : ℝ) φ
      zsmul := fun z φ ↦ PowerExpBanach.smulFn (z : ℝ) φ
      add_assoc := fun _ _ _ ↦ ext fun _ ↦ add_assoc _ _ _
      zero_add := fun _ ↦ ext fun _ ↦ zero_add _
      add_zero := fun _ ↦ ext fun _ ↦ add_zero _
      nsmul_zero := fun φ ↦ ext fun x ↦ by change ((0 : ℕ) : ℝ) • φ x = (0 : F); simp
      nsmul_succ := fun n φ ↦ ext fun x ↦ by
        change ((n + 1 : ℕ) : ℝ) • φ x = ((n : ℝ) • φ x) + φ x
        rw [Nat.cast_succ, add_smul, one_smul]
      zsmul_zero' := fun φ ↦ ext fun x ↦ by change ((0 : ℤ) : ℝ) • φ x = (0 : F); simp
      zsmul_succ' := fun n φ ↦ ext fun x ↦ by
        change ((n.succ : ℤ) : ℝ) • φ x = ((n : ℤ) : ℝ) • φ x + φ x
        push_cast; rw [add_smul, one_smul]
      zsmul_neg' := fun n φ ↦ ext fun x ↦ by
        change ((Int.negSucc n : ℤ) : ℝ) • φ x = -(((n + 1 : ℕ) : ℝ) • φ x)
        rw [Int.cast_negSucc, neg_smul]
      neg_add_cancel := fun _ ↦ ext fun _ ↦ neg_add_cancel _
      add_comm := fun _ _ ↦ ext fun _ ↦ add_comm _ _
      sub_eq_add_neg := fun _ _ ↦ ext fun _ ↦ sub_eq_add_neg _ _ }
  let _ : AddCommGroup (PowerExpBanach β p F) := addCG
  let _ : SMul ℝ (PowerExpBanach β p F) := ⟨PowerExpBanach.smulFn⟩
  let _ : Module ℝ (PowerExpBanach β p F) :=
    { one_smul := fun _ ↦ ext fun _ ↦ one_smul _ _
      mul_smul := fun _ _ _ ↦ ext fun _ ↦ mul_smul _ _ _
      smul_zero := fun _ ↦ ext fun _ ↦ smul_zero _
      smul_add := fun _ _ _ ↦ ext fun _ ↦ smul_add _ _ _
      add_smul := fun _ _ _ ↦ ext fun _ ↦ add_smul _ _ _
      zero_smul := fun _ ↦ ext fun _ ↦ zero_smul _ _ }
  let _ : Norm (PowerExpBanach β p F) := ⟨PowerExpBanach.normFn⟩
  fast_instance% NormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg := PowerExpBanach.normFn_nonneg
      norm_smul := PowerExpBanach.normFn_smul
      norm_triangle := PowerExpBanach.normFn_add_le
      norm_eq_zero_iff := PowerExpBanach.normFn_eq_zero_iff }

instance : IsZeroApply (PowerExpBanach β p F) where zero_apply _ := rfl
instance : IsNegApply (PowerExpBanach β p F) where neg_apply _ _ := rfl
instance : IsAddApply (PowerExpBanach β p F) where add_apply _ _ _ := rfl
instance : IsSubApply (PowerExpBanach β p F) where sub_apply _ _ _ := rfl
instance instInhabited : Inhabited (PowerExpBanach β p F) := ⟨0⟩

section ScalarAction
variable {𝕜 𝕜' : Type*}
  [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
  [NormedField 𝕜'] [NormedSpace 𝕜' F] [SMulCommClass ℝ 𝕜' F]

instance instSMul : SMul 𝕜 (PowerExpBanach β p F) where smul := PowerExpBanach.smulFn
instance : IsSMulApply 𝕜 (PowerExpBanach β p F) where smul_apply _ _ _ := rfl
instance instIsScalarTower [SMul 𝕜 𝕜'] [IsScalarTower 𝕜 𝕜' F] :
    IsScalarTower 𝕜 𝕜' (PowerExpBanach β p F) := FunLike.isScalarTower
instance instSMulCommClass [SMulCommClass 𝕜 𝕜' F] :
    SMulCommClass 𝕜 𝕜' (PowerExpBanach β p F) := FunLike.smulCommClass
instance instModule : Module 𝕜 (PowerExpBanach β p F) := fast_instance% FunLike.module
instance instNormedSpace : NormedSpace 𝕜 (PowerExpBanach β p F) :=
  ⟨fun c φ ↦ (PowerExpBanach.normFn_smul c φ).le⟩
end ScalarAction

@[simp] theorem weightDerivNorm_zero (q : ℕ) : (0 : PowerExpBanach β p F).weightDerivNorm q = 0 :=
  le_antisymm (weightDerivNorm_le_bound _ q le_rfl fun _ ↦ by simp) (weightDerivNorm_nonneg _ q)

@[simp] theorem weightDerivNorm_neg (φ : PowerExpBanach β p F) (q : ℕ) :
    (-φ).weightDerivNorm q = φ.weightDerivNorm q := by
  rw [weightDerivNorm_def, weightDerivNorm_def]; split_ifs with hq
  · congr 1; ext c; simp [iteratedDeriv_neg]
  · rfl

theorem weightDerivNorm_add_le (φ ψ : PowerExpBanach β p F) (q : ℕ) :
    (φ + ψ).weightDerivNorm q ≤ φ.weightDerivNorm q + ψ.weightDerivNorm q :=
  PowerExpBanach.weightDerivNorm_addFn_le φ ψ q

theorem weightDerivNorm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (c : 𝕜) (φ : PowerExpBanach β p F) (q : ℕ) :
    (c • φ).weightDerivNorm q = ‖c‖ * φ.weightDerivNorm q :=
  PowerExpBanach.weightDerivNorm_smulFn c φ q

/-- Definitional unfolding of the norm on `PowerExpBanach β p F`. -/
theorem norm_def (φ : PowerExpBanach β p F) :
    ‖φ‖ = (Finset.Iic p).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le p)⟩
      (fun q ↦ φ.weightDerivNorm q) := rfl
/-- Each weighted derivative norm of order `q ≤ p` is bounded by `‖φ‖`. -/
theorem weightDerivNorm_le_norm (φ : PowerExpBanach β p F) {q : ℕ} (hq : q ≤ p) :
    φ.weightDerivNorm q ≤ ‖φ‖ :=
  Finset.le_sup' (fun q ↦ φ.weightDerivNorm q) (Finset.mem_Iic.mpr hq)
/-- If `M ≥ 0` bounds `Real.exp (p * |x| ^ β) * ‖iteratedDeriv q φ x‖` for all `q ≤ p` and `x`,
then `‖φ‖ ≤ M`. -/
theorem norm_le_bound (φ : PowerExpBanach β p F) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ q ≤ p, ∀ x : ℝ, Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv q φ x‖ ≤ M) :
    ‖φ‖ ≤ M := by
  rw [norm_def]
  exact Finset.sup'_le _ _ fun q hq ↦ φ.weightDerivNorm_le_bound q hM (h q (Finset.mem_Iic.mp hq))
/-- Pointwise weighted derivative bound by `‖φ‖` for any `q ≤ p` and `x : ℝ`. -/
theorem exp_mul_norm_iteratedDeriv_le_norm (φ : PowerExpBanach β p F)
    {q : ℕ} (hq : q ≤ p) (x : ℝ) :
    Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv q φ x‖ ≤ ‖φ‖ :=
  (φ.exp_mul_norm_iteratedDeriv_le_weightDerivNorm hq x).trans (φ.weightDerivNorm_le_norm hq)
/-- Every `q`-th derivative (`q ≤ p`) of `φ : PowerExpBanach β p F` is bounded in norm by `‖φ‖`. -/
theorem norm_iteratedDeriv_le_norm (φ : PowerExpBanach β p F) {q : ℕ} (hq : q ≤ p) (x : ℝ) :
    ‖iteratedDeriv q φ x‖ ≤ ‖φ‖ := by
  have hexp : 1 ≤ Real.exp ((p : ℝ) * |x| ^ β) :=
    Real.one_le_exp (mul_nonneg (Nat.cast_nonneg p) (Real.rpow_nonneg (abs_nonneg x) β))
  exact (le_mul_of_one_le_left (norm_nonneg _) hexp).trans
    (φ.exp_mul_norm_iteratedDeriv_le_norm hq x)
/-- Pointwise evaluation on `PowerExpBanach β p F` is bounded by `‖φ‖`. -/
theorem norm_apply_le_norm (φ : PowerExpBanach β p F) (x : ℝ) : ‖φ x‖ ≤ ‖φ‖ := by
  simpa [iteratedDeriv_zero] using φ.norm_iteratedDeriv_le_norm (Nat.zero_le p) x
end NormedAndAlgebra

section Complete

variable {β : ℝ} {p : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every Sebastião e Silva Banach space `PowerExpBanach β p F` is complete when `F` is. -/
instance instCompleteSpace [CompleteSpace F] : CompleteSpace (PowerExpBanach β p F) := by
  refine Metric.complete_of_cauchySeq_tendsto fun φ hφ ↦ ?_
  have hcauchy_pt (q : ℕ) (hq : q ≤ p) (x : ℝ) :
      CauchySeq (fun n ↦ iteratedDeriv q (φ n) x) := by
    rw [Metric.cauchySeq_iff] at hφ ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hφ ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← iteratedDeriv_sub ((φ m).contDiff.of_le (mod_cast hq)).contDiffAt
      ((φ n).contDiff.of_le (mod_cast hq)).contDiffAt,
      show (φ m : ℝ → F) - (φ n : ℝ → F) = (φ m - φ n : ℝ → F) from rfl]
    have hlt := hN m hm n hn; rw [dist_eq_norm] at hlt
    exact ((φ m - φ n).norm_iteratedDeriv_le_norm hq x).trans_lt hlt
  choose g hg_lim using fun q hq x ↦ cauchySeq_tendsto_of_complete (hcauchy_pt q hq x)
  have hbound_unif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ q (hq : q ≤ p) (x : ℝ),
      Real.exp ((p : ℝ) * |x| ^ β) * ‖g q hq x - iteratedDeriv q (φ n) x‖ ≤ ε := by
    intro ε hε; obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ ε hε
    refine ⟨N, fun n hn q hq x ↦ le_of_tendsto (((hg_lim q hq x).sub_const _).norm.const_mul _)
      (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)⟩
    rw [← iteratedDeriv_sub ((φ m).contDiff.of_le (mod_cast hq)).contDiffAt
      ((φ n).contDiff.of_le (mod_cast hq)).contDiffAt]
    have hle := (hN m hm n hn).le; rw [dist_eq_norm] at hle
    exact ((φ m - φ n).exp_mul_norm_iteratedDeriv_le_norm hq x).trans hle
  let G : ℕ → ℝ → FormalMultilinearSeries ℝ ℝ F := fun q x m ↦
    if hm : m ≤ p then ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) F (g m hm x) else 0
  have hunif (m : ℕ) (hm : (m : WithTop ℕ∞) ≤ (p : WithTop ℕ∞)) :
      TendstoLocallyUniformly (fun n x ↦ ftaylorSeries ℝ (φ n) x m)
        (fun x ↦ G m x m) atTop := by
    have hm_nat : m ≤ p := by exact_mod_cast hm
    refine TendstoUniformly.tendstoLocallyUniformly (Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := hbound_unif (ε / 2) (half_pos hε)
    refine eventually_atTop.mpr ⟨N, fun n hn x ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hft : ftaylorSeries ℝ (φ n) x m =
        ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) F (iteratedDeriv m (φ n) x) := by
      change iteratedFDeriv ℝ m (φ n) x = _; rw [iteratedFDeriv_eq_equiv_comp, Function.comp_apply]
    rw [hft, show G m x m = ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) F (g m hm_nat x) from
      dite_eq_left hm_nat, ← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev]
    have hexp : 1 ≤ Real.exp ((p : ℝ) * |x| ^ β) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg p) (Real.rpow_nonneg (abs_nonneg x) β))
    exact ((le_mul_of_one_le_left (norm_nonneg _) hexp).trans (hN n hn m hm_nat x)).trans_lt
      (half_lt_self hε)
  let h : ℝ → F := fun x ↦ g 0 (Nat.zero_le p) x
  have hp : HasFTaylorSeriesUpTo p h (fun x m ↦ G m x m) :=
    HasFTaylorSeriesUpTo.of_tendstoLocallyUniformly (fun n ↦ (φ n).contDiff.ftaylorSeries)
      (fun m hm ↦ hunif m hm)
      (fun x ↦ by simpa [h, iteratedDeriv_zero] using hg_lim 0 (Nat.zero_le p) x)
  have hderiv_eq (q : ℕ) (hq : q ≤ p) (x : ℝ) : iteratedDeriv q h x = g q hq x := by
    rw [iteratedDeriv_eq_equiv_comp, Function.comp_apply,
      ← hp.eq_iteratedFDeriv (by exact_mod_cast hq) x,
      show G q x q = ContinuousMultilinearMap.piFieldEquiv ℝ (Fin q) F (g q hq x) from
        dite_eq_left hq, LinearIsometryEquiv.symm_apply_apply]
  obtain ⟨N₀, hN₀⟩ := hbound_unif 1 one_pos
  let ψ : PowerExpBanach β p F :=
    { toFun := h, contDiff' := hp.contDiff
      decay' q hq := ⟨1 + ‖φ N₀‖, fun x ↦ by
        rw [hderiv_eq q hq x]
        calc Real.exp ((p : ℝ) * |x| ^ β) * ‖g q hq x‖
            ≤ Real.exp ((p : ℝ) * |x| ^ β) *
                (‖g q hq x - iteratedDeriv q (φ N₀) x‖ + ‖iteratedDeriv q (φ N₀) x‖) := by
              gcongr; exact norm_le_norm_sub_add _ _
          _ = Real.exp ((p : ℝ) * |x| ^ β) * ‖g q hq x - iteratedDeriv q (φ N₀) x‖ +
                Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv q (φ N₀) x‖ := by ring
          _ ≤ 1 + ‖φ N₀‖ :=
              add_le_add (hN₀ N₀ le_rfl q hq x) ((φ N₀).exp_mul_norm_iteratedDeriv_le_norm hq x)⟩ }
  refine ⟨ψ, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hbound_unif (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((φ n - ψ).norm_le_bound (half_pos hε).le fun q hq x ↦ ?_)
    (half_lt_self hε)
  have hsub : (⇑(φ n - ψ) : ℝ → F) = (φ n : ℝ → F) - ⇑ψ := rfl
  have hψcoe : (⇑ψ : ℝ → F) = h := rfl
  rw [hsub, iteratedDeriv_sub ((φ n).contDiff.of_le (mod_cast hq)).contDiffAt
    (ψ.contDiff.of_le (mod_cast hq)).contDiffAt, hψcoe, hderiv_eq q hq x, norm_sub_rev]
  exact hN n hn q hq x

end Complete

end PowerExpBanach

/-! ### Sebastião e Silva countably normed test spaces `PowerExpTest β F` -/

section PowerExpTest

variable (β : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Sebastião e Silva's countably normed test space `𝒦_β` of `C^∞(ℝ, F)` functions whose
derivatives of every order `q ≤ p` satisfy `exp (p * |x| ^ β) * ‖φ^(q)(x)‖ ≤ C` for every
`p : ℕ`. -/
structure PowerExpTest where
  /-- The underlying function. Use coercion instead. -/
  protected toFun : ℝ → F
  protected smooth' : ContDiff ℝ ∞ toFun
  protected decay' : ∀ p q : ℕ, q ≤ p → ∃ C : ℝ,
    ∀ x : ℝ, Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv q toFun x‖ ≤ C

/-- Sebastião e Silva's test space `𝒦 = 𝒦_1` of smooth functions of exponential decay. -/
abbrev ExpTest := PowerExpTest 1 F

end PowerExpTest

namespace PowerExpTest

section Basic

variable {β : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

instance instFunLike : FunLike (PowerExpTest β F) ℝ F where
  coe φ := φ.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

/-- Every function in `PowerExpTest β F` is `C^n` for any `n : ℕ∞`. -/
@[fun_prop] theorem smooth (φ : PowerExpTest β F) (n : ℕ∞) : ContDiff ℝ n φ :=
  φ.smooth'.of_le (mod_cast le_top)

/-- Every function in `PowerExpTest β F` is `C^n` at every point. -/
@[fun_prop] theorem contDiffAt (φ : PowerExpTest β F) (n : ℕ∞) {x : ℝ} : ContDiffAt ℝ n φ x :=
  (φ.smooth n).contDiffAt

/-- Every function in `PowerExpTest β F` is continuous. -/
@[continuity, fun_prop] protected theorem continuous (φ : PowerExpTest β F) : Continuous φ :=
  (φ.smooth 0).continuous

instance instContinuousMapClass : ContinuousMapClass (PowerExpTest β F) ℝ F where
  map_continuous := PowerExpTest.continuous
/-- Every function in `PowerExpTest β F` is differentiable. -/
@[fun_prop] protected theorem differentiable (φ : PowerExpTest β F) : Differentiable ℝ φ :=
  (φ.smooth 1).differentiable one_ne_zero
/-- Every function in `PowerExpTest β F` is differentiable at every point. -/
@[fun_prop] protected theorem differentiableAt (φ : PowerExpTest β F) {x : ℝ} :
    DifferentiableAt ℝ φ x := φ.differentiable.differentiableAt
@[simp] theorem toFun_eq_coe {φ : PowerExpTest β F} : φ.toFun = (φ : ℝ → F) := rfl
@[simp] theorem coe_mk {f : ℝ → F} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ p q : ℕ, q ≤ p → ∃ C : ℝ,
      ∀ x : ℝ, Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv q f x‖ ≤ C) :
    ((PowerExpTest.mk f hf hd : PowerExpTest β F) : ℝ → F) = f := rfl
@[ext] theorem ext {φ ψ : PowerExpTest β F} (h : ∀ x : ℝ, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h
/-- Positive weighted derivative bound for `φ : PowerExpTest β F` and `q ≤ p`. -/
theorem decay (φ : PowerExpTest β F) {p q : ℕ} (hq : q ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv q φ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := φ.decay' p q hq
  exact ⟨max C 1, by positivity, fun x ↦ (hC x).trans (le_max_left _ _)⟩
/-- Canonical projection from `PowerExpTest β F` into `PowerExpBanach β p F`. -/
def toBanach (φ : PowerExpTest β F) (p : ℕ) : PowerExpBanach β p F where
  toFun := φ
  contDiff' := φ.smooth p
  decay' q hq := φ.decay' p q hq
/-- Definitional unfolding of `PowerExpTest.toBanach`. -/
theorem toBanach_def (φ : PowerExpTest β F) (p : ℕ) : (φ.toBanach p : ℝ → F) = φ := rfl
@[simp, grind =] theorem toBanach_apply (φ : PowerExpTest β F) (p : ℕ) (x : ℝ) :
    φ.toBanach p x = φ x := rfl
end Basic

section Algebra

variable {β : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

instance instAddCommGroup : AddCommGroup (PowerExpTest β F) :=
  let zeroFn : PowerExpTest β F :=
    { toFun := 0, smooth' := contDiff_zero_fun, decay' := fun _ _ _ ↦ ⟨0, fun _ ↦ by simp⟩ }
  let negFn (φ : PowerExpTest β F) : PowerExpTest β F :=
    { toFun := -(φ : ℝ → F), smooth' := (φ.smooth ⊤).neg
      decay' p q hq := ⟨(φ.toBanach p).weightDerivNorm q, fun x ↦ by
        have hle := (φ.toBanach p).exp_mul_norm_iteratedDeriv_le_weightDerivNorm hq x
        rw [toBanach_def] at hle
        simpa [iteratedDeriv_neg] using hle⟩ }
  let addFn (φ ψ : PowerExpTest β F) : PowerExpTest β F :=
    { toFun := (φ : ℝ → F) + (ψ : ℝ → F), smooth' := (φ.smooth ⊤).add (ψ.smooth ⊤)
      decay' p q hq := ⟨(φ.toBanach p).weightDerivNorm q + (ψ.toBanach p).weightDerivNorm q,
        fun x ↦ by
          have hφ := (φ.toBanach p).exp_mul_norm_iteratedDeriv_le_weightDerivNorm hq x
          have hψ := (ψ.toBanach p).exp_mul_norm_iteratedDeriv_le_weightDerivNorm hq x
          rw [toBanach_def] at hφ hψ
          exact (PowerExpBanach.decay_add_le_aux (φ.contDiffAt q) (ψ.contDiffAt q)).trans
            (add_le_add hφ hψ)⟩ }
  let subFn (φ ψ : PowerExpTest β F) : PowerExpTest β F :=
    { toFun := (φ : ℝ → F) - (ψ : ℝ → F), smooth' := (φ.smooth ⊤).sub (ψ.smooth ⊤)
      decay' p q hq := ⟨(φ.toBanach p).weightDerivNorm q + (ψ.toBanach p).weightDerivNorm q,
        fun x ↦ by
          have hφ := (φ.toBanach p).exp_mul_norm_iteratedDeriv_le_weightDerivNorm hq x
          have hψ := (ψ.toBanach p).exp_mul_norm_iteratedDeriv_le_weightDerivNorm hq x
          rw [toBanach_def] at hφ hψ
          have hadd := PowerExpBanach.decay_add_le_aux (β := β) (p := p)
            (φ.contDiffAt q) ((negFn ψ).contDiffAt q) (x := x)
          have hneg : (negFn ψ : ℝ → F) = -(ψ : ℝ → F) := rfl
          rw [hneg, ← sub_eq_add_neg] at hadd
          simp only [iteratedDeriv_neg, norm_neg] at hadd
          exact hadd.trans (add_le_add hφ hψ)⟩ }
  let smulReal (c : ℝ) (φ : PowerExpTest β F) : PowerExpTest β F :=
    { toFun := c • (φ : ℝ → F), smooth' := (φ.smooth ⊤).const_smul c
      decay' p q hq := ⟨‖c‖ * (φ.toBanach p).weightDerivNorm q, fun x ↦ by
        rw [iteratedDeriv_const_smul (φ.contDiffAt (q : ℕ∞)) c, norm_smul, mul_left_comm]
        have hle := (φ.toBanach p).exp_mul_norm_iteratedDeriv_le_weightDerivNorm hq x
        rw [toBanach_def] at hle
        exact mul_le_mul_of_nonneg_left hle (norm_nonneg c)⟩ }
  { add := addFn, zero := zeroFn, neg := negFn, sub := subFn
    nsmul := fun n φ ↦ smulReal (n : ℝ) φ, zsmul := fun z φ ↦ smulReal (z : ℝ) φ
    add_assoc := fun _ _ _ ↦ ext fun _ ↦ add_assoc _ _ _
    zero_add := fun _ ↦ ext fun _ ↦ zero_add _
    add_zero := fun _ ↦ ext fun _ ↦ add_zero _
    nsmul_zero := fun φ ↦ ext fun x ↦ by change ((0 : ℕ) : ℝ) • φ x = (0 : F); simp
    nsmul_succ := fun n φ ↦ ext fun x ↦ by
      change ((n + 1 : ℕ) : ℝ) • φ x = ((n : ℝ) • φ x) + φ x
      rw [Nat.cast_succ, add_smul, one_smul]
    zsmul_zero' := fun φ ↦ ext fun x ↦ by change ((0 : ℤ) : ℝ) • φ x = (0 : F); simp
    zsmul_succ' := fun n φ ↦ ext fun x ↦ by
      change ((n.succ : ℤ) : ℝ) • φ x = ((n : ℤ) : ℝ) • φ x + φ x
      push_cast; rw [add_smul, one_smul]
    zsmul_neg' := fun n φ ↦ ext fun x ↦ by
      change ((Int.negSucc n : ℤ) : ℝ) • φ x = -(((n + 1 : ℕ) : ℝ) • φ x)
      rw [Int.cast_negSucc, neg_smul]
    neg_add_cancel := fun _ ↦ ext fun _ ↦ neg_add_cancel _
    add_comm := fun _ _ ↦ ext fun _ ↦ add_comm _ _
    sub_eq_add_neg := fun _ _ ↦ ext fun _ ↦ sub_eq_add_neg _ _ }

instance instInhabited : Inhabited (PowerExpTest β F) := ⟨0⟩
instance : IsZeroApply (PowerExpTest β F) where zero_apply _ := rfl
instance : IsNegApply (PowerExpTest β F) where neg_apply _ _ := rfl
instance : IsAddApply (PowerExpTest β F) where add_apply _ _ _ := rfl
instance : IsSubApply (PowerExpTest β F) where sub_apply _ _ _ := rfl

section SMul

variable {𝕜 𝕜' : Type*}
  [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
  [NormedField 𝕜'] [NormedSpace 𝕜' F] [SMulCommClass ℝ 𝕜' F]

instance instSMul : SMul 𝕜 (PowerExpTest β F) where
  smul c φ :=
    { toFun := c • (φ : ℝ → F), smooth' := (φ.smooth ⊤).const_smul c
      decay' p q hq := ⟨‖c‖ * (φ.toBanach p).weightDerivNorm q, fun x ↦ by
        rw [iteratedDeriv_const_smul (φ.contDiffAt (q : ℕ∞)) c, norm_smul, mul_left_comm]
        have hle := (φ.toBanach p).exp_mul_norm_iteratedDeriv_le_weightDerivNorm hq x
        rw [toBanach_def] at hle
        exact mul_le_mul_of_nonneg_left hle (norm_nonneg c)⟩ }

instance : IsSMulApply 𝕜 (PowerExpTest β F) where smul_apply _ _ _ := rfl
instance instIsScalarTower [SMul 𝕜 𝕜'] [IsScalarTower 𝕜 𝕜' F] :
    IsScalarTower 𝕜 𝕜' (PowerExpTest β F) := FunLike.isScalarTower
instance instSMulCommClass [SMulCommClass 𝕜 𝕜' F] :
    SMulCommClass 𝕜 𝕜' (PowerExpTest β F) := FunLike.smulCommClass
instance instModule : Module 𝕜 (PowerExpTest β F) := fast_instance% FunLike.module

end SMul

end Algebra

section Seminorms

section ToBanachOps
variable {β : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
@[simp] theorem toBanach_zero (p : ℕ) : (0 : PowerExpTest β F).toBanach p = 0 :=
  PowerExpBanach.ext fun _ ↦ rfl
@[simp] theorem toBanach_add (φ ψ : PowerExpTest β F) (p : ℕ) :
    (φ + ψ).toBanach p = φ.toBanach p + ψ.toBanach p := PowerExpBanach.ext fun _ ↦ rfl
@[simp] theorem toBanach_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (c : 𝕜) (φ : PowerExpTest β F) (p : ℕ) : (c • φ).toBanach p = c • φ.toBanach p :=
  PowerExpBanach.ext fun _ ↦ rfl
end ToBanachOps
variable (𝕜 : Type*) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
/-- The `𝕜`-linear projection from `PowerExpTest β F` into `PowerExpBanach β p F`. -/
def toBanachLM (β : ℝ) (p : ℕ) : PowerExpTest β F →ₗ[𝕜] PowerExpBanach β p F where
  toFun φ := φ.toBanach p
  map_add' φ ψ := PowerExpBanach.ext fun x ↦ by simp
  map_smul' c φ := PowerExpBanach.ext fun x ↦ by simp
@[simp, grind =] theorem toBanachLM_apply {β : ℝ} (p : ℕ) (φ : PowerExpTest β F) :
    toBanachLM 𝕜 β p φ = φ.toBanach p := rfl
/-- The `p`-th Sebastião e Silva seminorm on `PowerExpTest β F`, given by `‖φ.toBanach p‖`. -/
def seminorm (β : ℝ) (p : ℕ) : Seminorm 𝕜 (PowerExpTest β F) where
  toFun φ := ‖φ.toBanach p‖
  map_zero' := by rw [toBanach_zero, norm_zero]
  add_le' φ ψ := by rw [toBanach_add]; exact norm_add_le _ _
  neg' φ := by
    have hn : (-φ).toBanach p = -(φ.toBanach p) := PowerExpBanach.ext fun _ ↦ rfl
    rw [hn, norm_neg]
  smul' c φ := by rw [toBanach_smul, norm_smul]
/-- Definitional unfolding of `PowerExpTest.seminorm`. -/
theorem seminorm_def {β : ℝ} (p : ℕ) (φ : PowerExpTest β F) :
    PowerExpTest.seminorm 𝕜 β p φ = ‖φ.toBanach p‖ := rfl
/-- Controlling `Real.exp (p * |x| ^ β) * ‖iteratedDeriv q φ x‖` for all `q ≤ p` and `x`
controls `PowerExpTest.seminorm 𝕜 β p φ`. -/
theorem seminorm_le_bound {β : ℝ} (p : ℕ) (φ : PowerExpTest β F) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ q ≤ p, ∀ x : ℝ, Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv q φ x‖ ≤ M) :
    PowerExpTest.seminorm 𝕜 β p φ ≤ M := (φ.toBanach p).norm_le_bound hM h
/-- Pointwise weighted derivative bound by `PowerExpTest.seminorm 𝕜 β p φ`. -/
theorem exp_mul_norm_iteratedDeriv_le_seminorm {β : ℝ} (p : ℕ) (φ : PowerExpTest β F)
    {q : ℕ} (hq : q ≤ p) (x : ℝ) :
    Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv q φ x‖ ≤ PowerExpTest.seminorm 𝕜 β p φ :=
  (φ.toBanach p).exp_mul_norm_iteratedDeriv_le_norm hq x
end Seminorms

section SeminormMono
variable {𝕜 : Type*} {β : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
/-- Monotonicity of the Sebastião e Silva seminorms in the index `p`. -/
theorem seminorm_mono {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) (φ : PowerExpTest β F) :
    PowerExpTest.seminorm 𝕜 β p₁ φ ≤ PowerExpTest.seminorm 𝕜 β p₂ φ := by
  refine seminorm_le_bound 𝕜 p₁ φ (apply_nonneg _ _) fun q hq x ↦ ?_
  have hexp : Real.exp ((p₁ : ℝ) * |x| ^ β) ≤ Real.exp ((p₂ : ℝ) * |x| ^ β) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) (Real.rpow_nonneg (abs_nonneg x) β))
  exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans
    (exp_mul_norm_iteratedDeriv_le_seminorm 𝕜 p₂ φ (hq.trans hp) x)
end SeminormMono
end PowerExpTest
/-- The countable family of Sebastião e Silva seminorms on `PowerExpTest β F`. -/
def powerExpTestSeminormFamily (𝕜 : Type*) (β : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    SeminormFamily 𝕜 (PowerExpTest β F) ℕ :=
  fun p ↦ PowerExpTest.seminorm 𝕜 β p
@[simp, grind =]
theorem powerExpTestSeminormFamily_apply {β : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (p : ℕ) :
    powerExpTestSeminormFamily 𝕜 β F p = PowerExpTest.seminorm 𝕜 β p := rfl
namespace PowerExpTest
section Topology
variable {β : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

instance instTopologicalSpace : TopologicalSpace (PowerExpTest β F) :=
  (powerExpTestSeminormFamily ℝ β F).moduleFilterBasis.topology'

/-- The topology on `PowerExpTest β F` is generated by `powerExpTestSeminormFamily 𝕜 β F`. -/
theorem withSeminorms : WithSeminorms (powerExpTestSeminormFamily 𝕜 β F) := by
  have h : WithSeminorms (powerExpTestSeminormFamily ℝ β F) := ⟨rfl⟩
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf] at h ⊢
  rw [h]
  rfl

instance instContinuousSMul : ContinuousSMul 𝕜 (PowerExpTest β F) := by
  rw [(withSeminorms (𝕜 := 𝕜)).withSeminorms_eq]
  exact (powerExpTestSeminormFamily 𝕜 β F).moduleFilterBasis.continuousSMul

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (PowerExpTest β F) :=
  (powerExpTestSeminormFamily ℝ β F).addGroupFilterBasis.isTopologicalAddGroup

instance instUniformSpace : UniformSpace (PowerExpTest β F) :=
  fast_instance% (powerExpTestSeminormFamily ℝ β F).addGroupFilterBasis.uniformSpace

instance instIsUniformAddGroup : IsUniformAddGroup (PowerExpTest β F) :=
  (powerExpTestSeminormFamily ℝ β F).addGroupFilterBasis.isUniformAddGroup

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (PowerExpTest β F) :=
  (withSeminorms (𝕜 := ℝ) (β := β) (F := F)).toLocallyConvexSpace

instance instFirstCountableTopology : FirstCountableTopology (PowerExpTest β F) :=
  (withSeminorms (𝕜 := ℝ) (β := β) (F := F)).firstCountableTopology

end Topology

section BanachProjection

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous `𝕜`-linear projection from `PowerExpTest β F` into `PowerExpBanach β p F`. -/
def toBanachCLM (𝕜 : Type*) (β : ℝ) (p : ℕ)
    [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    PowerExpTest β F →L[𝕜] PowerExpBanach β p F where
  toLinearMap := toBanachLM 𝕜 β p
  cont := WithSeminorms.continuous_normedSpace_rng (PowerExpBanach β p F)
    (withSeminorms (𝕜 := 𝕜)) (toBanachLM 𝕜 β p)
    ⟨{p}, 1, fun φ ↦ by simp [Seminorm.comp_apply, seminorm_def]⟩

section Lemmas

variable {𝕜 : Type*} {β : ℝ} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

/-- Definitional unfolding of `PowerExpTest.toBanachCLM`. -/
theorem toBanachCLM_def (p : ℕ) :
    (toBanachCLM 𝕜 β p : PowerExpTest β F → PowerExpBanach β p F) = toBanachLM 𝕜 β p := rfl

@[simp, grind =] theorem toBanachCLM_apply (p : ℕ) (φ : PowerExpTest β F) :
    toBanachCLM 𝕜 β p φ = φ.toBanach p := rfl

/-- Each projection `toBanachCLM 𝕜 β p` is injective, witnessing
`𝒦_β = ⋂_{p=0}^∞ 𝒦_{p,β}`. -/
theorem toBanachCLM_injective (p : ℕ) :
    Function.Injective (toBanachCLM 𝕜 β p (F := F)) := fun _ _ h ↦
  ext fun x ↦ DFunLike.congr_fun h x

end Lemmas
end BanachProjection

section Completeness
variable {β : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

instance instT2Space : T2Space (PowerExpTest β F) :=
  .of_injective_continuous (toBanachCLM_injective (𝕜 := ℝ) (β := β) (F := F) 0)
    (toBanachCLM ℝ β 0).continuous

private theorem isUniformInducing_toBanachPiLM :
    IsUniformInducing (LinearMap.pi fun p : ℕ ↦ toBanachLM ℝ β p (F := F)) := by
  let piLM : PowerExpTest β F →ₗ[ℝ] ∀ p : ℕ, PowerExpBanach β p F :=
    LinearMap.pi fun p ↦ toBanachLM ℝ β p
  have hpi : WithSeminorms (fun p : ℕ ↦
      (normSeminorm ℝ (PowerExpBanach β p F)).comp (LinearMap.proj p)) :=
    (withSeminorms_pi (𝕜 := ℝ) (E := fun p : ℕ ↦ PowerExpBanach β p F)
      fun p ↦ norm_withSeminorms ℝ _).congr_equiv (Equiv.sigmaPUnit ℕ).symm
  have hnhds : 𝓝 (0 : PowerExpTest β F) =
      (𝓝 (0 : ∀ p : ℕ, PowerExpBanach β p F)).comap piLM := by
    rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 (withSeminorms (𝕜 := ℝ)),
      (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 hpi, Filter.comap_iInf]
    exact iInf_congr fun p ↦ by rw [Filter.comap_comap]; congr 1
  rw [isUniformInducing_iff_uniformSpace]
  apply UniformSpace.ext
  change Filter.comap (Prod.map piLM piLM) (𝓤 _) = 𝓤 (PowerExpTest β F)
  rw [_root_.uniformity_eq_comap_nhds_zero, _root_.uniformity_eq_comap_nhds_zero,
    Filter.comap_comap, hnhds, Filter.comap_comap]
  congr 1

/-- Every Sebastião e Silva test space `PowerExpTest β F` is complete when `F` is. -/
instance instCompleteSpace [CompleteSpace F] : CompleteSpace (PowerExpTest β F) := by
  refine ⟨fun {l} hl ↦ ?_⟩
  have := hl.1
  let piLM : PowerExpTest β F →ₗ[ℝ] ∀ p : ℕ, PowerExpBanach β p F :=
    LinearMap.pi fun p ↦ toBanachLM ℝ β p
  have huni := isUniformInducing_toBanachPiLM (β := β) (F := F)
  obtain ⟨g, hg⟩ := CompleteSpace.complete (hl.map huni.uniformContinuous)
  have hcoord (p : ℕ) : Tendsto (fun φ : PowerExpTest β F ↦ φ.toBanach p) l (𝓝 (g p)) :=
    tendsto_pi_nhds.1 hg p
  have heval_cont (p : ℕ) (x : ℝ) : Continuous (fun ψ : PowerExpBanach β p F ↦ ψ x) :=
    Metric.continuous_iff.2 fun ψ ε hε ↦ ⟨ε, hε, fun ψ' hdist ↦ by
      rw [dist_eq_norm] at hdist ⊢
      have hsub : (ψ' - ψ : PowerExpBanach β p F) x = ψ' x - ψ x := rfl
      exact hsub ▸ ((ψ' - ψ).norm_apply_le_norm x).trans_lt hdist⟩
  have hagree (p : ℕ) (x : ℝ) : g p x = g 0 x :=
    tendsto_nhds_unique ((heval_cont p x).continuousAt.tendsto.comp (hcoord p))
      (by simpa [Function.comp_def] using (heval_cont 0 x).continuousAt.tendsto.comp (hcoord 0))
  let h : ℝ → F := fun x ↦ g 0 x
  let φ₀ : PowerExpTest β F :=
    { toFun := h
      smooth' := contDiff_infty.2 fun p ↦ (funext (hagree p) : (g p : ℝ → F) = h) ▸ (g p).contDiff
      decay' p q hq := by
        simpa [(funext (hagree p) : (g p : ℝ → F) = h)] using (g p).decay' q hq }
  have hφ₀ : piLM φ₀ = g := funext fun p ↦ PowerExpBanach.ext fun x ↦ (hagree p x).symm
  exact ⟨φ₀, huni.isInducing.tendsto_nhds_iff.2 (hφ₀ ▸ hg)⟩

end Completeness

section Deriv

protected theorem deriv_exp_mul_norm_iteratedDeriv_le {β : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : PowerExpTest β F) {p q : ℕ} (hq : q ≤ p)
    (x : ℝ) :
    Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv q (deriv φ) x‖ ≤
      PowerExpTest.seminorm ℝ β (p + 1) φ := by
  have hexp : Real.exp ((p : ℝ) * |x| ^ β) ≤ Real.exp (((p + 1 : ℕ) : ℝ) * |x| ^ β) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ p))
        (Real.rpow_nonneg (abs_nonneg x) β))
  rw [← iteratedDeriv_succ']
  exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans
    (exp_mul_norm_iteratedDeriv_le_seminorm ℝ (p + 1) φ (Nat.add_le_add_right hq 1) x)

/-- Differentiation `φ ↦ deriv φ` as a continuous `𝕜`-linear operator on `PowerExpTest β F`. -/
def derivCLM (𝕜 : Type*) (β : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    PowerExpTest β F →L[𝕜] PowerExpTest β F :=
  let L : PowerExpTest β F →ₗ[𝕜] PowerExpTest β F :=
    { toFun φ :=
        { toFun := deriv φ, smooth' := (contDiff_succ_iff_deriv.mp (φ.smooth ⊤)).2.2
          decay' p q hq := ⟨PowerExpTest.seminorm ℝ β (p + 1) φ,
            fun x ↦ PowerExpTest.deriv_exp_mul_norm_iteratedDeriv_le φ hq x⟩ }
      map_add' φ ψ := ext fun x ↦ by
        have ha : (⇑(φ + ψ) : ℝ → F) = ⇑φ + ⇑ψ := rfl
        change deriv (⇑(φ + ψ)) x = deriv (⇑φ) x + deriv (⇑ψ) x
        rw [ha]; exact deriv_add φ.differentiableAt ψ.differentiableAt
      map_smul' c φ := ext fun x ↦ by
        have hs : (⇑(c • φ) : ℝ → F) = c • ⇑φ := rfl
        change deriv (⇑(c • φ)) x = c • deriv (⇑φ) x
        rw [hs]; exact deriv_const_smul c φ.differentiableAt }
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded (withSeminorms (𝕜 := 𝕜))
      (withSeminorms (𝕜 := 𝕜)) L (.of_real fun p ↦ ⟨{p + 1}, 1, fun φ ↦ by
        rw [Finset.sup_singleton, one_mul, powerExpTestSeminormFamily_apply]
        exact seminorm_le_bound 𝕜 p (L φ) (apply_nonneg _ _) fun q hq x ↦
          (PowerExpTest.deriv_exp_mul_norm_iteratedDeriv_le φ hq x).trans_eq rfl⟩) }

section DerivLemmas
variable {𝕜 : Type*} {β : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

/-- Definitional unfolding of `PowerExpTest.derivCLM`. -/
theorem derivCLM_def (φ : PowerExpTest β F) : (derivCLM 𝕜 β F φ : ℝ → F) = deriv φ := rfl

@[simp, grind =] theorem derivCLM_apply (φ : PowerExpTest β F) (x : ℝ) :
    derivCLM 𝕜 β F φ x = deriv φ x := rfl

/-- Seminorm bound for differentiation: `p`-th seminorm of `deriv φ` is bounded by the
`(p + 1)`-th seminorm of `φ`. -/
theorem seminorm_derivCLM_le (φ : PowerExpTest β F) (p : ℕ) :
    PowerExpTest.seminorm 𝕜 β p (derivCLM 𝕜 β F φ) ≤ PowerExpTest.seminorm 𝕜 β (p + 1) φ :=
  seminorm_le_bound 𝕜 p _ (apply_nonneg _ _) fun _ hq x ↦
    (PowerExpTest.deriv_exp_mul_norm_iteratedDeriv_le φ hq x).trans_eq rfl

end DerivLemmas
end Deriv
end PowerExpTest
end Distribution

/-! ### Continuous embeddings and density between `𝓓(ℝ, F)`, `𝒦_β`, and `𝓢(ℝ, F)` -/

namespace TestFunction

section ToPowerExpTest

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

protected theorem exp_mul_norm_iteratedDeriv_le_of_tsupport_subset {β : ℝ} (hβ : 0 ≤ β)
    {f : ℝ → F} {K : Set ℝ} (hK : tsupport f ⊆ K) {R : ℝ} (hR : K ⊆ Metric.closedBall 0 R)
    (p q : ℕ) {B : ℝ} (hB : 0 ≤ B) (hderiv : ∀ x ∈ K, ‖iteratedDeriv q f x‖ ≤ B) (x : ℝ) :
    Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv q f x‖ ≤
      Real.exp ((p : ℝ) * max 0 R ^ β) * B := by
  by_cases hx : x ∈ K
  · have hxR : |x| ≤ max 0 R :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx : |x| ≤ R).trans
        (le_max_right 0 R)
    have hexp : Real.exp ((p : ℝ) * |x| ^ β) ≤ Real.exp ((p : ℝ) * max 0 R ^ β) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg x) hxR hβ) (Nat.cast_nonneg p))
    exact mul_le_mul hexp (hderiv x hx) (norm_nonneg _) (Real.exp_pos _).le
  · have hzero : iteratedFDeriv ℝ q f x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦
        hx (hK (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) q hmem))
    rw [iteratedDeriv_eq_iteratedFDeriv, hzero, zero_apply, norm_zero, mul_zero]
    exact mul_nonneg (Real.exp_pos _).le hB

/-- Continuous `ℝ`-linear embedding `𝓓((⊤ : Opens ℝ), F) →L[ℝ] PowerExpTest β F` for `0 ≤ β`. -/
def toPowerExpTestCLM (β : ℝ) (hβ : 0 ≤ β) :
    𝓓((⊤ : Opens ℝ), F) →L[ℝ] Distribution.PowerExpTest β F :=
  TestFunction.mkCLM ℝ
    (fun φ ↦
      { toFun := φ, smooth' := φ.contDiff
        decay' p q _ := by
          obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
          have hcont : Continuous (fun x : ℝ ↦ ‖iteratedFDeriv ℝ q (φ : ℝ → F) x‖) :=
            (φ.contDiff.continuous_iteratedFDeriv (mod_cast le_top)).norm
          obtain ⟨B, hB⟩ := hcont.bddAbove_range_of_hasCompactSupport
            ((φ.hasCompactSupport.iteratedFDeriv q).comp_left norm_zero)
          refine ⟨Real.exp ((p : ℝ) * max 0 R ^ β) * max 0 B, fun x ↦
            TestFunction.exp_mul_norm_iteratedDeriv_le_of_tsupport_subset hβ Subset.rfl hR p q
              (le_max_left 0 B) (fun y _ ↦ by
                rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
                exact (hB (mem_range_self y)).trans (le_max_right 0 B)) x⟩ })
    (fun _ _ ↦ Distribution.PowerExpTest.ext fun _ ↦ rfl)
    (fun _ _ ↦ Distribution.PowerExpTest.ext fun _ ↦ rfl)
    (fun K _ ↦ by
      let P : 𝓓^{⊤}_{K}(ℝ, F) →ₗ[ℝ] Distribution.PowerExpTest β F :=
        { toFun f :=
            { toFun := f, smooth' := f.contDiff
              decay' p q _ := by
                obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℝ)
                obtain ⟨B, hB⟩ := f.bounded_iteratedFDeriv (le_top)
                refine ⟨Real.exp ((p : ℝ) * max 0 R ^ β) * max 0 B, fun x ↦
                  TestFunction.exp_mul_norm_iteratedDeriv_le_of_tsupport_subset hβ
                    f.tsupport_subset hR p q (le_max_left 0 B) (fun y _ ↦ by
                      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
                      exact (hB y).trans (le_max_right 0 B)) x⟩ }
          map_add' _ _ := Distribution.PowerExpTest.ext fun _ ↦ rfl
          map_smul' _ _ := Distribution.PowerExpTest.ext fun _ ↦ rfl }
      refine WithSeminorms.continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ℝ ℝ F ⊤ K)
        (Distribution.PowerExpTest.withSeminorms (𝕜 := ℝ)) P (.of_real fun p ↦ ?_)
      obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℝ)
      refine ⟨Finset.Iic p, Real.exp ((p : ℝ) * max 0 R ^ β), fun f ↦ ?_⟩
      rw [Distribution.powerExpTestSeminormFamily_apply]
      refine Distribution.PowerExpTest.seminorm_le_bound ℝ p (P f)
        (mul_nonneg (Real.exp_pos _).le (apply_nonneg _ _)) fun q hq x ↦
          TestFunction.exp_mul_norm_iteratedDeriv_le_of_tsupport_subset hβ f.tsupport_subset hR
            p q (apply_nonneg _ _) (fun y _ ↦ by
              rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
              exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℝ le_top).trans
                (Seminorm.le_def.mp (Finset.le_sup (Finset.mem_Iic.mpr hq)) f)) x)

/-- Definitional unfolding of `TestFunction.toPowerExpTestCLM`. -/
theorem toPowerExpTestCLM_def (β : ℝ) (hβ : 0 ≤ β) (φ : 𝓓((⊤ : Opens ℝ), F)) (x : ℝ) :
    toPowerExpTestCLM β hβ φ x = φ x := rfl

@[simp, grind =] theorem toPowerExpTestCLM_apply (β : ℝ) (hβ : 0 ≤ β)
    (φ : 𝓓((⊤ : Opens ℝ), F)) (x : ℝ) : toPowerExpTestCLM β hβ φ x = φ x := rfl

/-- `TestFunction.toPowerExpTestCLM` is injective. -/
theorem toPowerExpTestCLM_injective (β : ℝ) (hβ : 0 ≤ β) :
    Function.Injective (toPowerExpTestCLM (F := F) β hβ) := fun _ _ h ↦
  TestFunction.ext fun x ↦ DFunLike.congr_fun h x

private lemma cutoff_seminorm_sub_le {β : ℝ} (hβ : 0 < β) (χ : ContDiffBump (0 : ℝ))
    (hχ : χ.rIn = 1) (φ : Distribution.PowerExpTest β F) (p : ℕ) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ i ≤ p, ∀ y : ℝ, ‖iteratedFDeriv ℝ i (χ : ℝ → ℝ) y‖ ≤ A) (N : ℕ) :
    Distribution.PowerExpTest.seminorm ℝ β p
        (toPowerExpTestCLM β hβ.le
          ⟨fun x ↦ χ (((N + 1 : ℕ) : ℝ)⁻¹ • x) • φ x,
            (χ.contDiff.comp (contDiff_const.mul contDiff_id)).smul (φ.smooth ⊤),
            (χ.hasCompactSupport.comp_smul (by positivity)).smul_right,
            fun _ _ ↦ trivial⟩ - φ) ≤
      (Distribution.PowerExpTest.seminorm ℝ β (p + 1) φ *
        ∑ q ∈ Finset.Iic p, ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * (A + 1)) *
        Real.exp (-(((N + 1 : ℕ) : ℝ) ^ β)) := by
  let R : ℝ := ((N + 1 : ℕ) : ℝ)
  have hR_pos : 0 < R := by positivity
  let cutoff : 𝓓((⊤ : Opens ℝ), F) :=
    ⟨fun x ↦ χ (R⁻¹ • x) • φ x,
      (χ.contDiff.comp (contDiff_const.mul contDiff_id)).smul (φ.smooth ⊤),
      (χ.hasCompactSupport.comp_smul (inv_ne_zero hR_pos.ne')).smul_right, fun _ _ ↦ trivial⟩
  let M : ℝ := Distribution.PowerExpTest.seminorm ℝ β (p + 1) φ *
    ∑ q ∈ Finset.Iic p, ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * (A + 1)
  have hM : 0 ≤ M := mul_nonneg (apply_nonneg _ _)
    (Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Nat.cast_nonneg _) (by positivity))
  refine Distribution.PowerExpTest.seminorm_le_bound ℝ p _
    (mul_nonneg hM (Real.exp_pos _).le) fun q hq x ↦ ?_
  have hdiff_coe : (⇑(toPowerExpTestCLM β hβ.le cutoff - φ) : ℝ → F) =
      fun y ↦ (χ (R⁻¹ * y) - 1) • φ y := by ext y; simp [cutoff, sub_smul]
  rw [hdiff_coe]
  by_cases hx : |x| < R
  · have hzero : (fun y ↦ (χ (R⁻¹ * y) - 1) • φ y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
      have hy' : R⁻¹ * y ∈ closedBall (0 : ℝ) χ.rIn := by
        rw [hχ, mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul,
          abs_of_pos (inv_pos.mpr hR_pos), inv_mul_le_iff₀ hR_pos, mul_one]
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy; exact hy.le
      rw [χ.one_of_mem_closedBall hy', sub_self, zero_smul]; rfl
    rw [(hzero.iteratedDeriv q).eq_of_nhds, iteratedDeriv_const_zero, norm_zero, mul_zero]
    exact mul_nonneg hM (Real.exp_pos _).le
  · push Not at hx
    have hχ_sub_le : ∀ i ≤ q, ‖iteratedDeriv i (fun y ↦ χ (R⁻¹ * y) - 1) x‖ ≤ A + 1 :=
      fun i hi ↦ by
        have hsub : iteratedDeriv i (fun y ↦ χ (R⁻¹ * y) - 1) x =
            iteratedDeriv i (fun y ↦ χ (R⁻¹ * y)) x - iteratedDeriv i (fun _ : ℝ ↦ (1 : ℝ)) x :=
          iteratedDeriv_sub
            ((χ.contDiff.comp (contDiff_const.mul contDiff_id)).of_le (mod_cast le_top)).contDiffAt
            contDiffAt_const
        rw [hsub, iteratedDeriv_comp_const_mul (χ.contDiff.of_le (mod_cast le_top)) R⁻¹]
        have h1 : ‖(R⁻¹) ^ i * iteratedDeriv i χ (R⁻¹ * x)‖ ≤ A := by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hR_pos)]
          have hinv : (R⁻¹) ^ i ≤ 1 := pow_le_one₀ (by positivity)
            (inv_le_one_of_one_le₀ (by dsimp [R]; norm_cast; omega))
          have hAi : |iteratedDeriv i χ (R⁻¹ * x)| ≤ A := by
            rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
            exact hA i (hi.trans hq) _
          exact (mul_le_mul hinv hAi (abs_nonneg _) zero_le_one).trans (one_mul A).le
        have h2 : ‖iteratedDeriv i (fun _ : ℝ ↦ (1 : ℝ)) x‖ ≤ 1 := by
          rw [iteratedDeriv_const]; split_ifs <;> simp
        exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    have hleib : ‖iteratedDeriv q (fun y ↦ (χ (R⁻¹ * y) - 1) • φ y) x‖ ≤
        ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) *
          ‖iteratedDeriv i (fun y ↦ χ (R⁻¹ * y) - 1) x‖ * ‖iteratedDeriv (q - i) φ x‖ := by
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact (norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (𝕜' := ℝ) (n := q)
        ((χ.contDiff.comp (contDiff_const.mul contDiff_id)).sub contDiff_const)
        (φ.smooth ⊤) x (mod_cast le_top)).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
          simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; rfl)
    have hexp_dec : Real.exp (-|x| ^ β) ≤ Real.exp (-(R ^ β)) :=
      Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow (by positivity) hx hβ.le))
    have hterm : ∀ i ∈ Finset.range (q + 1),
        Real.exp ((p : ℝ) * |x| ^ β) *
          ((q.choose i : ℝ) * ‖iteratedDeriv i (fun y ↦ χ (R⁻¹ * y) - 1) x‖ *
            ‖iteratedDeriv (q - i) φ x‖) ≤
        (q.choose i : ℝ) * (A + 1) *
          (Distribution.PowerExpTest.seminorm ℝ β (p + 1) φ * Real.exp (-(R ^ β))) :=
      fun i hi ↦ by
        have hi_le : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hexp_split : Real.exp ((p : ℝ) * |x| ^ β) =
            Real.exp (-|x| ^ β) * Real.exp (((p + 1 : ℕ) : ℝ) * |x| ^ β) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        have h1 : (q.choose i : ℝ) * ‖iteratedDeriv i (fun y ↦ χ (R⁻¹ * y) - 1) x‖ ≤
            (q.choose i : ℝ) * (A + 1) :=
          mul_le_mul_of_nonneg_left (hχ_sub_le i hi_le) (Nat.cast_nonneg _)
        have h2 : Real.exp (-|x| ^ β) *
              (Real.exp (((p + 1 : ℕ) : ℝ) * |x| ^ β) * ‖iteratedDeriv (q - i) φ x‖) ≤
            Real.exp (-(R ^ β)) * Distribution.PowerExpTest.seminorm ℝ β (p + 1) φ :=
          mul_le_mul hexp_dec (Distribution.PowerExpTest.exp_mul_norm_iteratedDeriv_le_seminorm
            ℝ (p + 1) φ ((Nat.sub_le q i).trans (hq.trans (Nat.le_succ p))) x)
            (by positivity) (Real.exp_pos _).le
        have hmul := mul_le_mul h1 h2 (by positivity) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
        calc Real.exp ((p : ℝ) * |x| ^ β) *
              ((q.choose i : ℝ) * ‖iteratedDeriv i (fun y ↦ χ (R⁻¹ * y) - 1) x‖ *
                ‖iteratedDeriv (q - i) φ x‖)
            = (q.choose i : ℝ) * ‖iteratedDeriv i (fun y ↦ χ (R⁻¹ * y) - 1) x‖ *
                (Real.exp (-|x| ^ β) *
                  (Real.exp (((p + 1 : ℕ) : ℝ) * |x| ^ β) * ‖iteratedDeriv (q - i) φ x‖)) := by
              rw [hexp_split]; ring
          _ ≤ (q.choose i : ℝ) * (A + 1) *
                (Real.exp (-(R ^ β)) * Distribution.PowerExpTest.seminorm ℝ β (p + 1) φ) := hmul
          _ = _ := by ring
    have hsub_sum : ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * (A + 1) ≤
        ∑ r ∈ Finset.Iic p, ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * (A + 1) :=
      Finset.single_le_sum (f := fun r ↦ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * (A + 1))
        (fun r _ ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (by positivity))
        (Finset.mem_Iic.mpr hq)
    calc Real.exp ((p : ℝ) * |x| ^ β) *
          ‖iteratedDeriv q (fun y ↦ (χ (R⁻¹ * y) - 1) • φ y) x‖
        ≤ ∑ i ∈ Finset.range (q + 1), Real.exp ((p : ℝ) * |x| ^ β) *
            ((q.choose i : ℝ) * ‖iteratedDeriv i (fun y ↦ χ (R⁻¹ * y) - 1) x‖ *
              ‖iteratedDeriv (q - i) φ x‖) := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hleib (Real.exp_pos _).le
      _ ≤ (∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * (A + 1)) *
            (Distribution.PowerExpTest.seminorm ℝ β (p + 1) φ * Real.exp (-(R ^ β))) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
      _ ≤ M * Real.exp (-(R ^ β)) := by
          have hnonneg : 0 ≤ Distribution.PowerExpTest.seminorm ℝ β (p + 1) φ *
              Real.exp (-(R ^ β)) := mul_nonneg (apply_nonneg _ _) (Real.exp_pos _).le
          exact (mul_le_mul_of_nonneg_right hsub_sum hnonneg).trans_eq (by simp only [M]; ring)

/-- Compactly supported smooth test functions `𝓓(ℝ, F)` have dense range in `PowerExpTest β F`
for every `0 < β`. -/
theorem denseRange_toPowerExpTestCLM {β : ℝ} (hβ : 0 < β) :
    DenseRange (toPowerExpTestCLM (F := F) β hβ.le) := by
  intro φ
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let cutoff : ℕ → 𝓓((⊤ : Opens ℝ), F) := fun N ↦
    ⟨fun x ↦ χ (((N + 1 : ℕ) : ℝ)⁻¹ • x) • φ x,
      (χ.contDiff.comp (contDiff_const.mul contDiff_id)).smul (φ.smooth ⊤),
      (χ.hasCompactSupport.comp_smul (inv_ne_zero (by positivity))).smul_right,
      fun _ _ ↦ trivial⟩
  refine mem_closure_of_tendsto (b := atTop) ?_ (Eventually.of_forall fun N ↦ ⟨cutoff N, rfl⟩)
  rw [(Distribution.PowerExpTest.withSeminorms (𝕜 := ℝ)).tendsto_nhds]
  intro p ε hε
  obtain ⟨A, hA0, hA⟩ := χ.hasCompactSupport.exists_bound_iteratedFDeriv χ.contDiff p
  let M : ℝ := Distribution.PowerExpTest.seminorm ℝ β (p + 1) φ *
    ∑ q ∈ Finset.Iic p, ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * (A + 1)
  have htend : Tendsto (fun N : ℕ ↦ M * Real.exp (-(((N + 1 : ℕ) : ℝ) ^ β))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ) ^ β)) atTop atTop :=
      (tendsto_rpow_atTop hβ).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using (tendsto_const_nhds (x := M)).mul
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpow))
  filter_upwards [htend.eventually (gt_mem_nhds hε)] with N hN
  exact (cutoff_seminorm_sub_le hβ χ rfl φ p hA0 hA N).trans_lt hN

end ToPowerExpTest

end TestFunction

namespace Distribution

namespace PowerExpTest

section Embeddings

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

protected theorem rpow_mul_exp_neg_rpow_le {β : ℝ} (hβ : 0 < β) (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    r ^ k * Real.exp (-(r ^ β)) ≤ (Nat.factorial ⌈(k : ℝ) / β⌉₊ : ℝ) := by
  let m : ℕ := ⌈(k : ℝ) / β⌉₊
  have hm_ge_one : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rcases le_or_gt r 1 with hr1 | hr1
  · exact (mul_le_mul (pow_le_one₀ hr hr1)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hr β)))
      (Real.exp_pos _).le zero_le_one).trans ((one_mul 1).le.trans hm_ge_one)
  · have hk_le : (k : ℝ) ≤ (m : ℝ) * β := (div_le_iff₀ hβ).mp (Nat.le_ceil ((k : ℝ) / β))
    have hrpow : r ^ k ≤ (r ^ β) ^ m := by
      calc r ^ k = r ^ (k : ℝ) := (Real.rpow_natCast r k).symm
        _ ≤ r ^ ((m : ℝ) * β) := Real.rpow_le_rpow_of_exponent_le hr1.le hk_le
        _ = (r ^ β) ^ (m : ℝ) := by rw [mul_comm, Real.rpow_mul hr]
        _ = (r ^ β) ^ m := Real.rpow_natCast _ m
    have hexp : (r ^ β) ^ m * Real.exp (-(r ^ β)) ≤ (Nat.factorial m : ℝ) := by
      have hfac := Real.pow_div_factorial_le_exp (r ^ β) (Real.rpow_nonneg hr β) m
      rw [div_le_iff₀ (by positivity)] at hfac
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm]
      exact hfac
    exact (mul_le_mul_of_nonneg_right hrpow (Real.exp_pos _).le).trans hexp

protected theorem pow_mul_norm_iteratedDeriv_le_seminorm {β : ℝ} (hβ : 0 < β)
    (φ : PowerExpTest β F) (k n : ℕ) (x : ℝ) :
    |x| ^ k * ‖iteratedDeriv n φ x‖ ≤
      (Nat.factorial ⌈(k : ℝ) / β⌉₊ : ℝ) * PowerExpTest.seminorm ℝ β (max n 1) φ := by
  let p : ℕ := max n 1
  have hexp : Real.exp (|x| ^ β) ≤ Real.exp ((p : ℝ) * |x| ^ β) :=
    Real.exp_le_exp.mpr (le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg x) β)
      (by exact_mod_cast le_max_right n 1))
  calc |x| ^ k * ‖iteratedDeriv n φ x‖
      = (|x| ^ k * Real.exp (-(|x| ^ β))) * (Real.exp (|x| ^ β) * ‖iteratedDeriv n φ x‖) := by
        rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
    _ ≤ (Nat.factorial ⌈(k : ℝ) / β⌉₊ : ℝ) *
          (Real.exp ((p : ℝ) * |x| ^ β) * ‖iteratedDeriv n φ x‖) := by
        gcongr; exact PowerExpTest.rpow_mul_exp_neg_rpow_le hβ k (abs_nonneg x)
    _ ≤ (Nat.factorial ⌈(k : ℝ) / β⌉₊ : ℝ) * PowerExpTest.seminorm ℝ β p φ := by
        gcongr; exact exp_mul_norm_iteratedDeriv_le_seminorm ℝ p φ (le_max_left n 1) x

/-- Continuous `ℝ`-linear embedding `PowerExpTest β F →L[ℝ] 𝓢(ℝ, F)` for `0 < β`. -/
def toSchwartzCLM {β : ℝ} (hβ : 0 < β) : PowerExpTest β F →L[ℝ] 𝓢(ℝ, F) :=
  let L : PowerExpTest β F →ₗ[ℝ] 𝓢(ℝ, F) :=
    { toFun φ :=
        { toFun := φ, smooth' := φ.smooth ⊤
          decay' k n :=
            ⟨(Nat.factorial ⌈(k : ℝ) / β⌉₊ : ℝ) * PowerExpTest.seminorm ℝ β (max n 1) φ,
              fun x ↦ by
                rw [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
                exact PowerExpTest.pow_mul_norm_iteratedDeriv_le_seminorm hβ φ k n x⟩ }
      map_add' _ _ := SchwartzMap.ext fun _ ↦ rfl
      map_smul' _ _ := SchwartzMap.ext fun _ ↦ rfl }
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded (withSeminorms (𝕜 := ℝ))
      (schwartz_withSeminorms ℝ ℝ F) L (.of_real fun ⟨k, n⟩ ↦
        ⟨{max n 1}, (Nat.factorial ⌈(k : ℝ) / β⌉₊ : ℝ), fun φ ↦ by
          rw [Finset.sup_singleton, powerExpTestSeminormFamily_apply,
            SchwartzMap.schwartzSeminormFamily_apply]
          exact SchwartzMap.seminorm_le_bound' ℝ k n (L φ) (by positivity) fun x ↦
            PowerExpTest.pow_mul_norm_iteratedDeriv_le_seminorm hβ φ k n x⟩) }

/-- Definitional unfolding of `PowerExpTest.toSchwartzCLM`. -/
theorem toSchwartzCLM_def {β : ℝ} (hβ : 0 < β) (φ : PowerExpTest β F) (x : ℝ) :
    toSchwartzCLM hβ φ x = φ x := rfl

@[simp, grind =] theorem toSchwartzCLM_apply {β : ℝ} (hβ : 0 < β) (φ : PowerExpTest β F)
    (x : ℝ) : toSchwartzCLM hβ φ x = φ x := rfl

/-- `PowerExpTest.toSchwartzCLM` is injective. -/
theorem toSchwartzCLM_injective {β : ℝ} (hβ : 0 < β) :
    Function.Injective (toSchwartzCLM (F := F) hβ) := fun _ _ h ↦
  ext fun x ↦ DFunLike.congr_fun h x

/-- For any `0 < β`, `PowerExpTest β F` has dense range in the Schwartz space `𝓢(ℝ, F)`. -/
theorem denseRange_toSchwartzCLM {β : ℝ} (hβ : 0 < β) :
    DenseRange (toSchwartzCLM (F := F) hβ) := by
  refine SchwartzMap.dense_hasCompactSupport.mono fun f hf ↦ ?_
  let ψ : 𝓓((⊤ : Opens ℝ), F) := ⟨f, f.smooth ⊤, hf, fun _ _ ↦ trivial⟩
  exact ⟨TestFunction.toPowerExpTestCLM β hβ.le ψ, SchwartzMap.ext fun _ ↦ rfl⟩

protected theorem exp_mul_norm_iteratedDeriv_le_of_le_exp {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hβ : β₁ ≤ β₂) (φ : PowerExpTest β₂ F) {p q : ℕ} (hq : q ≤ p) (x : ℝ) :
    Real.exp ((p : ℝ) * |x| ^ β₁) * ‖iteratedDeriv q φ x‖ ≤
      Real.exp (p : ℝ) * PowerExpTest.seminorm ℝ β₂ p φ := by
  have hexp : Real.exp ((p : ℝ) * |x| ^ β₁) ≤
      Real.exp (p : ℝ) * Real.exp ((p : ℝ) * |x| ^ β₂) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    rcases le_or_gt |x| 1 with hx1 | hx1
    · have hpow : |x| ^ β₁ ≤ 1 := Real.rpow_le_one (abs_nonneg x) hx1 hβ₁.le
      have h0 : 0 ≤ (p : ℝ) * |x| ^ β₂ :=
        mul_nonneg (Nat.cast_nonneg p) (Real.rpow_nonneg (abs_nonneg x) β₂)
      linarith [mul_le_of_le_one_right (Nat.cast_nonneg p) hpow]
    · have hpow : |x| ^ β₁ ≤ |x| ^ β₂ := Real.rpow_le_rpow_of_exponent_le hx1.le hβ
      have h1 : (p : ℝ) * |x| ^ β₁ ≤ (p : ℝ) * |x| ^ β₂ :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg p)
      linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  calc Real.exp ((p : ℝ) * |x| ^ β₁) * ‖iteratedDeriv q φ x‖
      ≤ (Real.exp (p : ℝ) * Real.exp ((p : ℝ) * |x| ^ β₂)) * ‖iteratedDeriv q φ x‖ :=
        mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
    _ = Real.exp (p : ℝ) * (Real.exp ((p : ℝ) * |x| ^ β₂) * ‖iteratedDeriv q φ x‖) := by ring
    _ ≤ Real.exp (p : ℝ) * PowerExpTest.seminorm ℝ β₂ p φ := by
        gcongr; exact exp_mul_norm_iteratedDeriv_le_seminorm ℝ p φ hq x

/-- Continuous `ℝ`-linear inclusion `PowerExpTest β₂ F →L[ℝ] PowerExpTest β₁ F` for
`0 < β₁ ≤ β₂`. -/
def ofLeCLM {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) :
    PowerExpTest β₂ F →L[ℝ] PowerExpTest β₁ F :=
  let L : PowerExpTest β₂ F →ₗ[ℝ] PowerExpTest β₁ F :=
    { toFun φ :=
        { toFun := φ, smooth' := φ.smooth ⊤
          decay' p q hq := ⟨Real.exp (p : ℝ) * PowerExpTest.seminorm ℝ β₂ p φ,
            fun x ↦ PowerExpTest.exp_mul_norm_iteratedDeriv_le_of_le_exp hβ₁ hβ φ hq x⟩ }
      map_add' _ _ := ext fun _ ↦ rfl
      map_smul' _ _ := ext fun _ ↦ rfl }
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded (withSeminorms (𝕜 := ℝ))
      (withSeminorms (𝕜 := ℝ)) L (.of_real fun p ↦ ⟨{p}, Real.exp (p : ℝ), fun φ ↦ by
        rw [Finset.sup_singleton, powerExpTestSeminormFamily_apply,
          powerExpTestSeminormFamily_apply]
        exact seminorm_le_bound ℝ p (L φ)
          (mul_nonneg (Real.exp_pos _).le (apply_nonneg _ _)) fun q hq x ↦
          PowerExpTest.exp_mul_norm_iteratedDeriv_le_of_le_exp hβ₁ hβ φ hq x⟩) }

/-- Definitional unfolding of `PowerExpTest.ofLeCLM`. -/
theorem ofLeCLM_def {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (φ : PowerExpTest β₂ F) (x : ℝ) : ofLeCLM hβ₁ hβ φ x = φ x := rfl

@[simp, grind =] theorem ofLeCLM_apply {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (φ : PowerExpTest β₂ F) (x : ℝ) : ofLeCLM hβ₁ hβ φ x = φ x := rfl

/-- `PowerExpTest.ofLeCLM` is injective. -/
theorem ofLeCLM_injective {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) :
    Function.Injective (ofLeCLM (F := F) hβ₁ hβ) := fun _ _ h ↦
  ext fun x ↦ DFunLike.congr_fun h x

end Embeddings

/-! ### Non-vacuity and separation witnesses on `ℝ` -/

section Witnesses

/-- Every smooth compactly supported bump `b : ContDiffBump c` belongs to `PowerExpTest β ℝ`
for any `0 ≤ β`. -/
def ofContDiffBump {β : ℝ} (hβ : 0 ≤ β) {c : ℝ} (b : ContDiffBump c) : PowerExpTest β ℝ :=
  TestFunction.toPowerExpTestCLM β hβ ⟨b, b.contDiff, b.hasCompactSupport, fun _ _ ↦ trivial⟩

/-- Definitional unfolding of `PowerExpTest.ofContDiffBump`. -/
theorem ofContDiffBump_def {β : ℝ} (hβ : 0 ≤ β) {c : ℝ} (b : ContDiffBump c) (x : ℝ) :
    ofContDiffBump hβ b x = b x := rfl

@[simp, grind =] theorem ofContDiffBump_apply {β : ℝ} (hβ : 0 ≤ β) {c : ℝ} (b : ContDiffBump c)
    (x : ℝ) : ofContDiffBump hβ b x = b x := rfl

/-- For every `β : ℝ` and nontrivial `F`, `PowerExpTest β F` is nontrivial (witnessed by a smooth
bump supported away from `0`). -/
instance instNontrivial {β : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Nontrivial F] : Nontrivial (PowerExpTest β F) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  let b : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : PowerExpTest β F :=
    { toFun x := b x • v, smooth' := b.contDiff.smul contDiff_const
      decay' p q _ := by
        have hcont : Continuous (fun x : ℝ ↦ ‖iteratedFDeriv ℝ q (fun y ↦ b y • v) x‖) :=
          ((b.contDiff.smul contDiff_const).continuous_iteratedFDeriv (mod_cast le_top)).norm
        obtain ⟨B, hB⟩ := hcont.bddAbove_range_of_hasCompactSupport
          (((b.hasCompactSupport.smul_right (f' := fun _ ↦ v)).iteratedFDeriv q).comp_left
            norm_zero)
        let M : ℝ := max ((3 / 2 : ℝ) ^ β) ((1 / 2 : ℝ) ^ β)
        refine ⟨Real.exp ((p : ℝ) * M) * max 0 B, fun x ↦ ?_⟩
        by_cases hx : x ∈ tsupport (fun y : ℝ ↦ b y • v)
        · have hxb : x ∈ Metric.closedBall (1 : ℝ) (1 / 2) := b.tsupport_eq ▸ closure_minimal
            ((Function.support_smul_subset_left (b : ℝ → ℝ) (fun _ ↦ v)).trans subset_closure)
            (isClosed_tsupport _) hx
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hxb
          have hrpow : |x| ^ β ≤ M := by
            rcases le_or_gt 0 β with hβ0 | hβ0
            · exact (Real.rpow_le_rpow (abs_nonneg x)
                (abs_le.mpr ⟨by linarith, by linarith⟩) hβ0).trans (le_max_left _ _)
            · exact (Real.rpow_le_rpow_of_nonpos (by norm_num)
                (((by linarith [hxb.1] : (1 / 2 : ℝ) ≤ x)).trans (le_abs_self x)) hβ0.le).trans
                (le_max_right _ _)
          have hderiv : ‖iteratedDeriv q (fun y ↦ b y • v) x‖ ≤ max 0 B := by
            rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
            exact (hB (mem_range_self x)).trans (le_max_right 0 B)
          exact mul_le_mul (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg p))) hderiv (norm_nonneg _)
            (Real.exp_pos _).le
        · have hzero : iteratedFDeriv ℝ q (fun y ↦ b y • v) x = 0 :=
            image_eq_zero_of_notMem_tsupport fun hmem ↦
              hx (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) q hmem)
          rw [iteratedDeriv_eq_iteratedFDeriv, hzero, zero_apply, norm_zero, mul_zero]
          exact mul_nonneg (Real.exp_pos _).le (le_max_left 0 B) }
  refine ⟨⟨φ, 0, fun h0 ↦ hv ?_⟩⟩
  simpa [φ, b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 4))]
    using DFunLike.congr_fun h0 1

/-- Strict separation witness: `x ↦ Real.exp (-x ^ 2)` belongs to `ExpTest ℝ` (`β = 1`) yet does
not belong to `PowerExpTest 3 ℝ`. -/
theorem not_exists_powerExpTest_three_eq_gaussian :
    ¬ ∃ φ : PowerExpTest 3 ℝ, ∀ x : ℝ, φ x = Real.exp (-x ^ 2) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨C, hC⟩ := φ.decay' 1 0 (Nat.zero_le 1)
  let x : ℝ := max 2 (C + 1)
  have hx2 : 2 ≤ x := le_max_left 2 (C + 1)
  have hxC : C + 1 ≤ x := le_max_right 2 (C + 1)
  have hx0 : 0 ≤ x := by linarith
  have h1 := hC x
  rw [Nat.cast_one, one_mul, iteratedDeriv_zero, toFun_eq_coe, hφ x, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg hx0, ← Real.exp_add,
    show x ^ (3 : ℝ) + -x ^ 2 = x ^ 3 - x ^ 2 by norm_cast] at h1
  have hcube : x ≤ x ^ 3 - x ^ 2 := by nlinarith
  have hlt : C < Real.exp (x ^ 3 - x ^ 2) := by
    calc C < x + 1 := by linarith
      _ ≤ Real.exp x := Real.add_one_le_exp x
      _ ≤ Real.exp (x ^ 3 - x ^ 2) := Real.exp_le_exp.mpr hcube
  linarith

end Witnesses

end PowerExpTest

namespace ExpTest

open PowerExpTest

/-- Non-vacuity witness: the real Gaussian `x ↦ Real.exp (-x ^ 2)` belongs to `ExpTest ℝ`. -/
def gaussian : ExpTest ℝ where
  toFun x := Real.exp (-x ^ 2)
  smooth' := Real.contDiff_exp.comp (contDiff_id.pow 2).neg
  decay' p q _ := by
    have hpoly : ∀ n : ℕ, ∃ P : Polynomial ℝ, ∀ x : ℝ,
        iteratedDeriv n (fun t : ℝ ↦ Real.exp (-t ^ 2)) x = P.eval x * Real.exp (-x ^ 2) := by
      intro n
      induction n with
      | zero => exact ⟨1, fun x ↦ by simp⟩
      | succ n ih =>
        obtain ⟨P, hP⟩ := ih
        refine ⟨P.derivative - 2 * Polynomial.X * P, fun x ↦ ?_⟩
        rw [iteratedDeriv_succ, show iteratedDeriv n (fun t : ℝ ↦ Real.exp (-t ^ 2)) =
            fun t ↦ P.eval t * Real.exp (-t ^ 2) from funext hP]
        have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2))
            (-(2 * x) * Real.exp (-x ^ 2)) x :=
          ((((hasDerivAt_id x).fun_pow 2).fun_neg).exp).congr_deriv (by simp; ring)
        rw [((P.hasDerivAt x).fun_mul hexp).deriv]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_X]
        ring
    obtain ⟨P, hP⟩ := hpoly q
    let B : ℝ := ∑ i ∈ P.support, |P.coeff i|
    let m : ℕ := P.natDegree
    refine ⟨B * Real.exp ((p : ℝ) ^ 2 / 2) *
      ((Nat.factorial m : ℝ) / ((1 / 2 : ℝ) / 2) ^ m * Real.exp (1 / 2)), fun x ↦ ?_⟩
    rw [hP x, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_one]
    have hsq : (p : ℝ) * |x| - x ^ 2 ≤ (p : ℝ) ^ 2 / 2 - (1 / 2 : ℝ) * |x| ^ 2 := by
      rw [← sq_abs x]; nlinarith [sq_nonneg (|x| - (p : ℝ))]
    have hexp : Real.exp ((p : ℝ) * |x|) * Real.exp (-x ^ 2) ≤
        Real.exp ((p : ℝ) ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * |x| ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hpoly_le : |P.eval x| ≤ B * (1 + |x|) ^ m := by
      rw [Polynomial.eval_eq_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp only [abs_mul, abs_pow]
      have hx1 : |x| ≤ 1 + |x| := by linarith
      have hx2 : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
      refine (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (abs_nonneg x) hx1 i).trans
          (pow_le_pow_right₀ hx2 (Polynomial.le_natDegree_of_mem_supp i hi)))
        (abs_nonneg _)).trans_eq ?_
      exact (Finset.sum_mul _ _ _).symm
    have hgauss :=
      TauCeti.one_add_pow_mul_exp_neg_mul_sq_le (by norm_num : (0 : ℝ) < 1 / 2) m (r := |x|)
    calc Real.exp ((p : ℝ) * |x|) * (|P.eval x| * Real.exp (-x ^ 2))
        ≤ Real.exp ((p : ℝ) * |x|) * ((B * (1 + |x|) ^ m) * Real.exp (-x ^ 2)) := by gcongr
      _ = B * (Real.exp ((p : ℝ) * |x|) * Real.exp (-x ^ 2)) * (1 + |x|) ^ m := by ring
      _ ≤ B * (Real.exp ((p : ℝ) ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * |x| ^ 2)) *
            (1 + |x|) ^ m := by gcongr
      _ = B * Real.exp ((p : ℝ) ^ 2 / 2) * ((1 + |x|) ^ m * Real.exp (-(1 / 2 : ℝ) * |x| ^ 2)) :=
          by ring
      _ ≤ B * Real.exp ((p : ℝ) ^ 2 / 2) *
            ((Nat.factorial m : ℝ) / ((1 / 2 : ℝ) / 2) ^ m * Real.exp (1 / 2)) := by gcongr

/-- Definitional unfolding of `Distribution.ExpTest.gaussian`. -/
theorem gaussian_def (x : ℝ) : gaussian x = Real.exp (-x ^ 2) := rfl

@[simp, grind =] theorem gaussian_apply (x : ℝ) : gaussian x = Real.exp (-x ^ 2) := rfl

end ExpTest

end Distribution

end
