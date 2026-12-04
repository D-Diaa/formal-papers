module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Real inner product and complex gradient calculus on `EuclideanSpace ℂ (Fin n)`. -/

public section

namespace TauCeti

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate InnerProductSpace

section RealInnerComplex

variable {n : ℕ}

/-- The real inner product $\langle u, v \rangle_{\mathbb{R}} = \mathrm{Re}\langle u,. -/
noncomputable def realInnerC (u v : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (inner ℂ u v).re

lemma realInnerC_eq_sum (u v : EuclideanSpace ℂ (Fin n)) :
    realInnerC u v = ∑ j : Fin n, ((u j).re * (v j).re + (u j).im * (v j).im) := by
  simp only [realInnerC, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum,
    Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

@[simp]
lemma realInnerC_self (u : EuclideanSpace ℂ (Fin n)) : realInnerC u u = ‖u‖ ^ 2 := by
  rw [realInnerC, inner_self_eq_norm_sq_to_K]
  norm_cast

@[simp]
lemma realInnerC_zero_left (v : EuclideanSpace ℂ (Fin n)) : realInnerC 0 v = 0 := by
  simp [realInnerC]

@[simp]
lemma realInnerC_zero_right (u : EuclideanSpace ℂ (Fin n)) : realInnerC u 0 = 0 := by
  simp [realInnerC]

lemma realInnerC_comm (u v : EuclideanSpace ℂ (Fin n)) : realInnerC u v = realInnerC v u := by
  simp only [realInnerC_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

@[simp]
lemma realInnerC_add_left (u₁ u₂ v : EuclideanSpace ℂ (Fin n)) :
    realInnerC (u₁ + u₂) v = realInnerC u₁ v + realInnerC u₂ v := by
  simp [realInnerC, inner_add_left]

@[simp]
lemma realInnerC_add_right (u v₁ v₂ : EuclideanSpace ℂ (Fin n)) :
    realInnerC u (v₁ + v₂) = realInnerC u v₁ + realInnerC u v₂ := by
  simp [realInnerC, inner_add_right]

@[simp]
lemma realInnerC_sub_left (u₁ u₂ v : EuclideanSpace ℂ (Fin n)) :
    realInnerC (u₁ - u₂) v = realInnerC u₁ v - realInnerC u₂ v := by
  simp [realInnerC, inner_sub_left]

@[simp]
lemma realInnerC_sub_right (u v₁ v₂ : EuclideanSpace ℂ (Fin n)) :
    realInnerC u (v₁ - v₂) = realInnerC u v₁ - realInnerC u v₂ := by
  simp [realInnerC, inner_sub_right]

@[simp]
lemma realInnerC_neg_left (u v : EuclideanSpace ℂ (Fin n)) :
    realInnerC (-u) v = -realInnerC u v := by
  simp [realInnerC, inner_neg_left]

@[simp]
lemma realInnerC_neg_right (u v : EuclideanSpace ℂ (Fin n)) :
    realInnerC u (-v) = -realInnerC u v := by
  simp [realInnerC, inner_neg_right]

@[simp]
lemma realInnerC_real_smul_left (a : ℝ) (u v : EuclideanSpace ℂ (Fin n)) :
    realInnerC (a • u) v = a * realInnerC u v := by
  have h : (a • u : EuclideanSpace ℂ (Fin n)) = (a : ℂ) • u := (Complex.coe_smul a u).symm
  rw [realInnerC, h, inner_smul_left]
  simp [realInnerC]

@[simp]
lemma realInnerC_real_smul_right (a : ℝ) (u v : EuclideanSpace ℂ (Fin n)) :
    realInnerC u (a • v) = a * realInnerC u v := by
  have h : (a • v : EuclideanSpace ℂ (Fin n)) = (a : ℂ) • v := (Complex.coe_smul a v).symm
  rw [realInnerC, h, inner_smul_right]
  simp [realInnerC]

lemma realInnerC_sum_right {ι : Type*} (s : Finset ι)
    (u : EuclideanSpace ℂ (Fin n)) (v : ι → EuclideanSpace ℂ (Fin n)) :
    realInnerC u (∑ i ∈ s, v i) = ∑ i ∈ s, realInnerC u (v i) := by
  simp [realInnerC, inner_sum]

lemma abs_realInnerC_le (u v : EuclideanSpace ℂ (Fin n)) :
    |realInnerC u v| ≤ ‖u‖ * ‖v‖ :=
  (Complex.abs_re_le_norm (inner ℂ u v)).trans (norm_inner_le_norm u v)

@[simp]
lemma realInnerC_I_smul_self (u : EuclideanSpace ℂ (Fin n)) :
    realInnerC (Complex.I • u) u = 0 := by
  rw [realInnerC, inner_smul_left, inner_self_eq_norm_sq_to_K]
  simp [sq]

lemma realInnerC_smul_unit (c : ℂ) (u v : EuclideanSpace ℂ (Fin n)) :
    realInnerC u (c • v) = realInnerC (star c • u) v := by
  rw [realInnerC, realInnerC, inner_smul_right, inner_smul_left, starRingEnd_apply, star_star]

lemma norm_sq_add_realInnerC (u v : EuclideanSpace ℂ (Fin n)) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * realInnerC u v + ‖v‖ ^ 2 := by
  have h := norm_add_sq (𝕜 := ℂ) u v
  simpa [realInnerC] using h

lemma norm_sq_sub_realInnerC (u v : EuclideanSpace ℂ (Fin n)) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * realInnerC u v + ‖v‖ ^ 2 := by
  have h := norm_sub_sq (𝕜 := ℂ) u v
  simpa [realInnerC] using h

/-- The continuous $\mathbb{R}$-linear functional $v \mapsto \langle u, v. -/
noncomputable def realInnerCLM (u : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ realInnerC u v
      map_add' := fun v₁ v₂ ↦ realInnerC_add_right u v₁ v₂
      map_smul' := fun a v ↦ realInnerC_real_smul_right a u v }
    ‖u‖
    fun v ↦ by simpa [Real.norm_eq_abs] using abs_realInnerC_le u v

@[simp]
lemma realInnerCLM_apply (u v : EuclideanSpace ℂ (Fin n)) :
    realInnerCLM u v = realInnerC u v := by
  simp [realInnerCLM]

lemma realInnerCLM_injective : Function.Injective (realInnerCLM (n := n)) := by
  intro u₁ u₂ h
  have h0 : realInnerC (u₁ - u₂) (u₁ - u₂) = 0 := by
    rw [realInnerC_sub_left]
    have h1 := congrArg (fun L : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ ↦ L (u₁ - u₂)) h
    simp only [realInnerCLM_apply] at h1
    linarith
  rw [realInnerC_self, sq_eq_zero_iff, norm_eq_zero] at h0
  exact sub_eq_zero.mp h0

/-- The real gradient $\nabla F(z) \in \mathbb{C}^n$ of a function $F \colon. -/
noncomputable def gradC (F : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦
    ⟨fderiv ℝ F z (EuclideanSpace.single j (1 : ℂ)),
     fderiv ℝ F z (EuclideanSpace.single j Complex.I)⟩

lemma euclideanSpace_complex_decomp (v : EuclideanSpace ℂ (Fin n)) :
    v = ∑ j : Fin n, ((v j).re • EuclideanSpace.single j (1 : ℂ) +
      (v j).im • EuclideanSpace.single j Complex.I) := by
  ext j
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_add, Pi.add_apply,
    WithLp.ofLp_smul, Pi.smul_apply, PiLp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp [Complex.real_smul, Complex.re_add_im]
  · intro i _ hij
    simp [hij.symm]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

lemma realInnerC_gradC_eq_fderiv {F : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (v : EuclideanSpace ℂ (Fin n)) :
    realInnerC (gradC F z) v = fderiv ℝ F z v := by
  rw [realInnerC_eq_sum]
  conv_rhs => rw [euclideanSpace_complex_decomp v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_add, map_smul, map_smul]
  simp only [gradC, WithLp.ofLp_toLp, smul_eq_mul]
  ring

lemma hasFDerivAt_gradC {F : EuclideanSpace ℂ (Fin n) → ℝ} {z : EuclideanSpace ℂ (Fin n)}
    (hF : DifferentiableAt ℝ F z) :
    HasFDerivAt F (realInnerCLM (gradC F z)) z := by
  have heq : realInnerCLM (gradC F z) = fderiv ℝ F z := by
    ext v
    exact realInnerC_gradC_eq_fderiv v
  rw [heq]
  exact hF.hasFDerivAt

lemma gradC_eq_of_hasFDerivAt {F : EuclideanSpace ℂ (Fin n) → ℝ}
    {z g : EuclideanSpace ℂ (Fin n)} (hF : HasFDerivAt F (realInnerCLM g) z) :
    gradC F z = g := by
  apply realInnerCLM_injective
  ext v
  rw [realInnerCLM_apply, realInnerCLM_apply, realInnerC_gradC_eq_fderiv, hF.fderiv,
    realInnerCLM_apply]

lemma contDiff_gradC {F : EuclideanSpace ℂ (Fin n) → ℝ} {k : ℕ∞}
    (hF : ContDiff ℝ (k + 1) F) :
    ContDiff ℝ k (gradC F) := by
  have hfderiv : ContDiff ℝ k (fderiv ℝ F) := hF.fderiv_right le_rfl
  have hre : ∀ j : Fin n, ContDiff ℝ k (fun z ↦ fderiv ℝ F z (EuclideanSpace.single j (1 : ℂ))) :=
    fun j ↦ (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℂ))).contDiff.comp hfderiv
  have him : ∀ j : Fin n, ContDiff ℝ k (fun z ↦ fderiv ℝ F z (EuclideanSpace.single j Complex.I)) :=
    fun j ↦ (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j Complex.I)).contDiff.comp
      hfderiv
  have hcoord : ∀ j : Fin n, ContDiff ℝ k (fun z ↦ (gradC F z : Fin n → ℂ) j) := by
    intro j
    have heq : (fun z ↦ (gradC F z : Fin n → ℂ) j) =
        fun z ↦ (fderiv ℝ F z (EuclideanSpace.single j (1 : ℂ)) : ℂ) +
          (fderiv ℝ F z (EuclideanSpace.single j Complex.I) : ℂ) * Complex.I := by
      ext z
      simp [gradC, Complex.ext_iff]
    rw [heq]
    exact (Complex.ofRealCLM.contDiff.comp (hre j)).add
      ((Complex.ofRealCLM.contDiff.comp (him j)).mul contDiff_const)
  have hpi : ContDiff ℝ k (fun z ↦ (gradC F z : Fin n → ℂ)) := contDiff_pi.mpr hcoord
  exact (WithLp.linearEquiv 2 ℝ (Fin n → ℂ)).symm.toContinuousLinearEquiv.contDiff.comp hpi

lemma contDiff_realInnerCLM :
    ContDiff ℝ (⊤ : ℕ∞) (realInnerCLM (n := n)) := by
  let L : EuclideanSpace ℂ (Fin n) →ₗ[ℝ] (EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ) :=
    { toFun := realInnerCLM
      map_add' := fun u₁ u₂ ↦ by ext v; simp
      map_smul' := fun a u ↦ by ext v; simp }
  exact (L.toContinuousLinearMap).contDiff

end RealInnerComplex

section FourierExponentials

/-- The 1-periodic Fourier character $t \mapsto e^{2\pi i k t}$. -/
noncomputable def fourierExp (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))

lemma fourierExp_def (k : ℤ) (t : ℝ) :
    fourierExp k t = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) := by
  simp [fourierExp]

@[simp]
lemma fourierExp_zero_freq (t : ℝ) : fourierExp 0 t = 1 := by
  simp [fourierExp]

@[simp]
lemma fourierExp_zero_time (k : ℤ) : fourierExp k 0 = 1 := by
  simp [fourierExp]

@[simp]
lemma norm_fourierExp (k : ℤ) (t : ℝ) : ‖fourierExp k t‖ = 1 := by
  rw [fourierExp]
  have h : (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) =
      ((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma fourierExp_add_time (k : ℤ) (s t : ℝ) :
    fourierExp k (s + t) = fourierExp k s * fourierExp k t := by
  simp only [fourierExp, Complex.ofReal_add]
  rw [← Complex.exp_add]
  congr 1
  ring

@[simp]
lemma fourierExp_add_one (k : ℤ) (t : ℝ) : fourierExp k (t + 1) = fourierExp k t := by
  rw [fourierExp_add_time]
  have h1 : fourierExp k 1 = 1 := by
    simp only [fourierExp, Complex.ofReal_one, mul_one]
    have h : (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      ring
    rw [h, Complex.exp_int_mul_two_pi_mul_I]
  rw [h1, mul_one]

lemma fourierExp_one (k : ℤ) : fourierExp k 1 = 1 := by
  simpa using fourierExp_add_one k 0

lemma fourierExp_mul_fourierExp (k l : ℤ) (t : ℝ) :
    fourierExp k t * fourierExp l t = fourierExp (k + l) t := by
  simp only [fourierExp, Int.cast_add, ← Complex.exp_add]
  congr 1
  ring

@[simp]
lemma star_fourierExp (k : ℤ) (t : ℝ) : star (fourierExp k t) = fourierExp (-k) t := by
  simp only [fourierExp, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat, map_intCast, Int.cast_neg]
  congr 1
  ring

lemma continuous_fourierExp (k : ℤ) : Continuous (fourierExp k) := by
  unfold fourierExp
  fun_prop

lemma hasDerivAt_fourierExp (k : ℤ) (t : ℝ) :
    HasDerivAt (fourierExp k) (2 * Real.pi * Complex.I * (k : ℂ) * fourierExp k t) t := by
  unfold fourierExp
  have h1 : HasDerivAt (fun s : ℝ ↦ (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))
      ((2 : ℂ) * Real.pi * Complex.I * (k : ℂ)) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
      ((2 : ℂ) * Real.pi * Complex.I * (k : ℂ))
  simpa [mul_comm] using h1.cexp

lemma integral_fourierExp (k : ℤ) :
    ∫ t in (0 : ℝ)..1, fourierExp k t = if k = 0 then (1 : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hk]
    have hEq : (fun t : ℝ ↦ fourierExp k t) = fun t : ℝ ↦ Complex.exp (c * t) := by
      ext t
      rfl
    rw [hEq, integral_exp_mul_complex hc]
    have h1 : Complex.exp (c * (1 : ℝ)) = 1 := fourierExp_one k
    have h0 : Complex.exp (c * (0 : ℝ)) = 1 := by simp
    rw [h1, h0, sub_self, zero_div]

lemma integral_fourierExp_mul_conj (k l : ℤ) :
    ∫ t in (0 : ℝ)..1, fourierExp k t * star (fourierExp l t) = if k = l then (1 : ℂ) else 0 := by
  have h : (fun t : ℝ ↦ fourierExp k t * star (fourierExp l t)) =
      fun t : ℝ ↦ fourierExp (k - l) t := by
    ext t
    rw [star_fourierExp, fourierExp_mul_fourierExp, sub_eq_add_neg]
  rw [h, integral_fourierExp]
  simp [sub_eq_zero]

lemma integral_fourierExp_smul_const {n : ℕ} (k : ℤ) (v : EuclideanSpace ℂ (Fin n)) :
    ∫ t in (0 : ℝ)..1, fourierExp k t • v = if k = 0 then v else 0 := by
  rw [intervalIntegral.integral_smul_const, integral_fourierExp]
  split_ifs <;> simp

lemma integral_norm_sq_coord_trigPoly (S : Finset ℤ) (a : ℤ → ℂ) :
    ∫ t in (0 : ℝ)..1, ‖∑ k ∈ S, fourierExp k t * a k‖ ^ 2 = ∑ k ∈ S, ‖a k‖ ^ 2 := by
  have hpt : ∀ t : ℝ,
      ((‖∑ k ∈ S, fourierExp k t * a k‖ ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ S, ∑ l ∈ S, (a k * star (a l)) * (fourierExp k t * star (fourierExp l t)) := by
    intro t
    have hnorm : ((‖∑ k ∈ S, fourierExp k t * a k‖ ^ 2 : ℝ) : ℂ) =
        (∑ k ∈ S, fourierExp k t * a k) * star (∑ l ∈ S, fourierExp l t * a l) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', RCLike.star_def]
    rw [hnorm, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [star_mul']
    ring
  have hcast :
      ((∫ t in (0 : ℝ)..1, ‖∑ k ∈ S, fourierExp k t * a k‖ ^ 2 : ℝ) : ℂ) =
        ((∑ k ∈ S, ‖a k‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum]
    · trans ∑ k ∈ S, ∑ l ∈ S, (a k * star (a l)) *
          ∫ t in (0 : ℝ)..1, fourierExp k t * star (fourierExp l t)
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun l _ ↦ ?_
          exact intervalIntegral.integral_const_mul _ _
        · intro l _
          exact ((continuous_const.mul
            ((continuous_fourierExp k).mul (continuous_fourierExp l).star)).intervalIntegrable 0 1)
      · push_cast
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp_rw [integral_fourierExp_mul_conj]
        rw [Finset.sum_eq_single k]
        · simp [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · intro l _ hlk
          simp [Ne.symm hlk]
        · intro hkn
          exact absurd hk hkn
    · intro k _
      refine Continuous.intervalIntegrable ?_ 0 1
      refine continuous_finsetSum S fun l _ ↦ ?_
      exact continuous_const.mul ((continuous_fourierExp k).mul (continuous_fourierExp l).star)
  exact Complex.ofReal_injective hcast

lemma integral_norm_sq_trigPoly {n : ℕ} (S : Finset ℤ)
    (c : ℤ → EuclideanSpace ℂ (Fin n)) :
    ∫ t in (0 : ℝ)..1, ‖∑ k ∈ S, fourierExp k t • c k‖ ^ 2 = ∑ k ∈ S, ‖c k‖ ^ 2 := by
  have hpt : ∀ t : ℝ,
      ‖∑ k ∈ S, fourierExp k t • c k‖ ^ 2 =
        ∑ j : Fin n, ‖∑ k ∈ S, fourierExp k t * (c k j)‖ ^ 2 := by
    intro t
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [WithLp.ofLp_sum, Finset.sum_apply]
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [integral_norm_sq_coord_trigPoly, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_comm
  · intro j _
    refine Continuous.intervalIntegrable ?_ 0 1
    exact (continuous_norm.comp
      (continuous_finsetSum S fun k _ ↦ (continuous_fourierExp k).mul continuous_const)).pow 2

lemma bessel_ineq_finset {n : ℕ} (S : Finset ℤ)
    {f : ℝ → EuclideanSpace ℂ (Fin n)} (hf : Continuous f) :
    ∑ k ∈ S, ‖∫ t in (0 : ℝ)..1, fourierExp (-k) t • f t‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2 := by
  let a : ℤ → EuclideanSpace ℂ (Fin n) := fun k ↦ ∫ t in (0 : ℝ)..1, fourierExp (-k) t • f t
  let g : ℝ → EuclideanSpace ℂ (Fin n) := fun t ↦ ∑ k ∈ S, fourierExp k t • a k
  have hg_cont : Continuous g :=
    continuous_finsetSum S fun k _ ↦ (continuous_fourierExp k).smul continuous_const
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, ‖f t - g t‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ sq_nonneg _
  have hexpand : ∀ t : ℝ, ‖f t - g t‖ ^ 2 = ‖f t‖ ^ 2 - 2 * realInnerC (f t) (g t) + ‖g t‖ ^ 2 :=
    fun t ↦ norm_sq_sub_realInnerC (f t) (g t)
  have hcross : ∫ t in (0 : ℝ)..1, realInnerC (f t) (g t) = ∑ k ∈ S, ‖a k‖ ^ 2 := by
    have hpt : ∀ t : ℝ,
        realInnerC (f t) (g t) = ∑ k ∈ S, realInnerC (fourierExp (-k) t • f t) (a k) := by
      intro t
      rw [realInnerC_sum_right]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [realInnerC_smul_unit, star_fourierExp]
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hint : IntervalIntegrable (fun t ↦ fourierExp (-k) t • f t) volume 0 1 :=
        ((continuous_fourierExp (-k)).smul hf).intervalIntegrable 0 1
      have hcomm : ∫ t in (0 : ℝ)..1, realInnerC (fourierExp (-k) t • f t) (a k) =
          realInnerC (∫ t in (0 : ℝ)..1, fourierExp (-k) t • f t) (a k) := by
        have h' := (realInnerCLM (a k)).intervalIntegral_comp_comm hint
        simpa [realInnerCLM_apply, realInnerC_comm] using h'
      rw [hcomm, realInnerC_self]
    · intro k _
      refine Continuous.intervalIntegrable ?_ 0 1
      exact (realInnerCLM (a k)).continuous.comp
        ((continuous_fourierExp (-k)).smul hf) |>.congr fun t ↦ realInnerC_comm _ _
  have hgnorm : ∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2 = ∑ k ∈ S, ‖a k‖ ^ 2 :=
    integral_norm_sq_trigPoly S a
  have hint1 : IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2) volume 0 1 :=
    (continuous_norm.comp hf |>.pow 2).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun t ↦ 2 * realInnerC (f t) (g t)) volume 0 1 := by
    refine (continuous_const.mul ?_).intervalIntegrable 0 1
    exact Complex.continuous_re.comp (Continuous.inner hf hg_cont)
  have hint3 : IntervalIntegrable (fun t ↦ ‖g t‖ ^ 2) volume 0 1 :=
    (continuous_norm.comp hg_cont |>.pow 2).intervalIntegrable 0 1
  simp_rw [hexpand] at hnonneg
  rw [intervalIntegral.integral_add (hint1.sub hint2) hint3,
    intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, hcross, hgnorm] at hnonneg
  linarith

end FourierExponentials

end TauCeti
