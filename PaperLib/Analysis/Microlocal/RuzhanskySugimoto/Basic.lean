module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import PaperLib.Analysis.Microlocal.NonstationaryPhase
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Oscillatory FIO Slice, Quantitative Integration by Parts, and Slice Decay

This module defines the oscillatory $y$-slice integral `Microlocal.fioFourierSlice` and the
$(2\pi)^{-n}$-normalized Fourier integral operator `Microlocal.fioOscillatoryOp` on $\mathbb{R}^n$,
develops quantitative non-stationary phase integration by parts and coordinate-derivative slice
estimates, and proves rapid decay $(1 + \|\xi\|)^{-(2n+1)}$ and global frequency integrability of
`fioFourierSlice φ A u` on smooth compactly supported test functions `u`.

## Main declarations

* `Microlocal.fioFourierSlice`, `Microlocal.fioOscillatoryOp`: oscillatory $y$-slice integral
  and Fourier integral operator with $x$-independent amplitude $A(y, \xi)$ and real phase
  $\phi(y, \xi)$.
* `Microlocal.exists_norm_integral_cexp_phase_mul_le`: quantitative $N$-fold non-stationary phase
  integration-by-parts bound on `CoordinateSpace n`.
* `Microlocal.exists_one_add_norm_pow_mul_norm_fioFourierSlice_le`: rapid decay of
  `fioFourierSlice φ A u` of order $(1 + \|\xi\|)^{-(2n+1)}$.
* `Microlocal.integrable_fioFourierSlice`: global frequency integrability of
  `fioFourierSlice φ A u`.
-/

public section

open scoped RealInnerProductSpace InnerProductSpace ContDiff Gradient Distributions
open MeasureTheory Real Finset Metric Filter TauCeti TopologicalSpace

noncomputable section

namespace Microlocal

/-! ### Oscillatory FIO operator and Fourier slice -/

section OscillatoryFIO

variable {n : ℕ}

/-- The oscillatory $y$-slice integral
$\int_{\mathbb{R}^n} e^{i \phi(y, \xi)} A(y, \xi) u(y)\,dy$ associated with a real phase
$\phi$, complex amplitude $A$, and function $u$. -/
@[expose] def fioFourierSlice (φ : CoordinateSpace n × CoordinateSpace n → ℝ)
    (A : CoordinateSpace n × CoordinateSpace n → ℂ) (u : CoordinateSpace n → ℂ)
    (ξ : CoordinateSpace n) : ℂ :=
  ∫ y, Complex.exp (φ (y, ξ) * Complex.I) * A (y, ξ) * u y

/-- The Fourier integral operator
$T u(x) = (2\pi)^{-n} \int_{\mathbb{R}^n} e^{i \langle x, \xi \rangle}
  \bigl(\int_{\mathbb{R}^n} e^{i \phi(y, \xi)} A(y, \xi) u(y)\,dy\bigr)\,d\xi$. -/
@[expose] def fioOscillatoryOp (φ : CoordinateSpace n × CoordinateSpace n → ℝ)
    (A : CoordinateSpace n × CoordinateSpace n → ℂ) (u : CoordinateSpace n → ℂ)
    (x : CoordinateSpace n) : ℂ :=
  ((2 * π) ^ n)⁻¹ • ∫ ξ, Complex.exp (⟪x, ξ⟫_ℝ * Complex.I) * fioFourierSlice φ A u ξ

/-- Definitional expansion of `fioFourierSlice`. -/
lemma fioFourierSlice_def (φ : CoordinateSpace n × CoordinateSpace n → ℝ)
    (A : CoordinateSpace n × CoordinateSpace n → ℂ) (u : CoordinateSpace n → ℂ)
    (ξ : CoordinateSpace n) :
    fioFourierSlice φ A u ξ = ∫ y, Complex.exp (φ (y, ξ) * Complex.I) * A (y, ξ) * u y := rfl

/-- Definitional expansion of `fioOscillatoryOp`. -/
lemma fioOscillatoryOp_def (φ : CoordinateSpace n × CoordinateSpace n → ℝ)
    (A : CoordinateSpace n × CoordinateSpace n → ℂ) (u : CoordinateSpace n → ℂ)
    (x : CoordinateSpace n) :
    fioOscillatoryOp φ A u x =
      ((2 * π) ^ n)⁻¹ • ∫ ξ, Complex.exp (⟪x, ξ⟫_ℝ * Complex.I) * fioFourierSlice φ A u ξ := rfl

@[simp, grind =]
lemma fioFourierSlice_zero_amp (φ : CoordinateSpace n × CoordinateSpace n → ℝ)
    (u : CoordinateSpace n → ℂ) (ξ : CoordinateSpace n) :
    fioFourierSlice φ 0 u ξ = 0 := by simp [fioFourierSlice_def]

@[simp, grind =]
lemma fioFourierSlice_zero_right (φ : CoordinateSpace n × CoordinateSpace n → ℝ)
    (A : CoordinateSpace n × CoordinateSpace n → ℂ) (ξ : CoordinateSpace n) :
    fioFourierSlice φ A 0 ξ = 0 := by simp [fioFourierSlice_def]

@[simp, grind =]
lemma fioFourierSlice_const_smul (φ : CoordinateSpace n × CoordinateSpace n → ℝ)
    (A : CoordinateSpace n × CoordinateSpace n → ℂ) (c : ℂ) (u : CoordinateSpace n → ℂ)
    (ξ : CoordinateSpace n) :
    fioFourierSlice φ A (c • u) ξ = c • fioFourierSlice φ A u ξ := by
  simp only [fioFourierSlice_def, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1 with y; ring

@[simp, grind =]
lemma fioFourierSlice_smul_left (φ : CoordinateSpace n × CoordinateSpace n → ℝ)
    (c : ℂ) (A : CoordinateSpace n × CoordinateSpace n → ℂ) (u : CoordinateSpace n → ℂ)
    (ξ : CoordinateSpace n) :
    fioFourierSlice φ (c • A) u ξ = c • fioFourierSlice φ A u ξ := by
  simp only [fioFourierSlice_def, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1 with y; ring

/-- Subtractivity of `fioFourierSlice` in the amplitude under integrability of each slice
integrand. -/
lemma fioFourierSlice_sub_amp {φ : CoordinateSpace n × CoordinateSpace n → ℝ}
    {A₁ A₂ : CoordinateSpace n × CoordinateSpace n → ℂ} {u : CoordinateSpace n → ℂ}
    {ξ : CoordinateSpace n}
    (h₁ : Integrable (fun y ↦ Complex.exp (φ (y, ξ) * Complex.I) * A₁ (y, ξ) * u y))
    (h₂ : Integrable (fun y ↦ Complex.exp (φ (y, ξ) * Complex.I) * A₂ (y, ξ) * u y)) :
    fioFourierSlice φ (A₁ - A₂) u ξ =
      fioFourierSlice φ A₁ u ξ - fioFourierSlice φ A₂ u ξ := by
  simp only [fioFourierSlice_def, Pi.sub_apply]
  rw [← integral_sub h₁ h₂]
  congr 1 with y; ring

@[simp, grind =]
lemma fioOscillatoryOp_zero_amp (φ : CoordinateSpace n × CoordinateSpace n → ℝ)
    (u : CoordinateSpace n → ℂ) (x : CoordinateSpace n) :
    fioOscillatoryOp φ 0 u x = 0 := by simp [fioOscillatoryOp_def]

@[simp, grind =]
lemma fioOscillatoryOp_zero_right (φ : CoordinateSpace n × CoordinateSpace n → ℝ)
    (A : CoordinateSpace n × CoordinateSpace n → ℂ) (x : CoordinateSpace n) :
    fioOscillatoryOp φ A 0 x = 0 := by simp [fioOscillatoryOp_def]

@[simp, grind =]
lemma fioOscillatoryOp_const_smul (φ : CoordinateSpace n × CoordinateSpace n → ℝ)
    (A : CoordinateSpace n × CoordinateSpace n → ℂ) (c : ℂ) (u : CoordinateSpace n → ℂ)
    (x : CoordinateSpace n) :
    fioOscillatoryOp φ A (c • u) x = c • fioOscillatoryOp φ A u x := by
  simp only [fioOscillatoryOp_def, fioFourierSlice_const_smul, smul_eq_mul]
  rw [show (fun ξ ↦ Complex.exp (⟪x, ξ⟫_ℝ * Complex.I) * (c * fioFourierSlice φ A u ξ)) =
      fun ξ ↦ c * (Complex.exp (⟪x, ξ⟫_ℝ * Complex.I) * fioFourierSlice φ A u ξ) by
    funext ξ; ring, integral_const_mul]
  simp only [Complex.real_smul]
  ring

@[simp, grind =]
lemma fioOscillatoryOp_smul_left (φ : CoordinateSpace n × CoordinateSpace n → ℝ)
    (c : ℂ) (A : CoordinateSpace n × CoordinateSpace n → ℂ) (u : CoordinateSpace n → ℂ)
    (x : CoordinateSpace n) :
    fioOscillatoryOp φ (c • A) u x = c • fioOscillatoryOp φ A u x := by
  simp only [fioOscillatoryOp_def, fioFourierSlice_smul_left, smul_eq_mul]
  rw [show (fun ξ ↦ Complex.exp (⟪x, ξ⟫_ℝ * Complex.I) * (c * fioFourierSlice φ A u ξ)) =
      fun ξ ↦ c * (Complex.exp (⟪x, ξ⟫_ℝ * Complex.I) * fioFourierSlice φ A u ξ) by
    funext ξ; ring, integral_const_mul]
  simp only [Complex.real_smul]
  ring

/-- Subtractivity of `fioOscillatoryOp` in the amplitude on test functions when the slices are
integrable. -/
lemma fioOscillatoryOp_sub_amp {φ : CoordinateSpace n × CoordinateSpace n → ℝ}
    {A₁ A₂ : CoordinateSpace n × CoordinateSpace n → ℂ}
    (hA₁ : Continuous A₁) (hA₂ : Continuous A₂) (hφ : Continuous φ)
    {u : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)}
    (hi₁ : Integrable (fioFourierSlice φ A₁ u))
    (hi₂ : Integrable (fioFourierSlice φ A₂ u)) (x : CoordinateSpace n) :
    fioOscillatoryOp φ (A₁ - A₂) u x =
      fioOscillatoryOp φ A₁ u x - fioOscillatoryOp φ A₂ u x := by
  have hslice_int (A : CoordinateSpace n × CoordinateSpace n → ℂ) (hA : Continuous A)
      (ξ : CoordinateSpace n) :
      Integrable (fun y ↦ Complex.exp (φ (y, ξ) * Complex.I) * A (y, ξ) * u y) :=
    (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (hφ.comp (continuous_id.prodMk continuous_const))).mul continuous_const)).mul
      (hA.comp (continuous_id.prodMk continuous_const))).mul
      u.continuous).integrable_of_hasCompactSupport u.hasCompactSupport.mul_left
  have hsub_eq (ξ : CoordinateSpace n) :
      fioFourierSlice φ (A₁ - A₂) u ξ = fioFourierSlice φ A₁ u ξ - fioFourierSlice φ A₂ u ξ :=
    fioFourierSlice_sub_amp (hslice_int A₁ hA₁ ξ) (hslice_int A₂ hA₂ ξ)
  have hmul_int {f : CoordinateSpace n → ℂ} (hf : Integrable f) :
      Integrable (fun ξ ↦ Complex.exp (⟪x, ξ⟫_ℝ * Complex.I) * f ξ) := by
    refine hf.norm.mono'
      (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)).mul continuous_const)).aestronglyMeasurable).mul
        hf.aestronglyMeasurable)
      (.of_forall fun ξ ↦ ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp only [fioOscillatoryOp_def, hsub_eq]
  rw [show (fun ξ ↦ Complex.exp (⟪x, ξ⟫_ℝ * Complex.I) *
        (fioFourierSlice φ A₁ u ξ - fioFourierSlice φ A₂ u ξ)) =
      fun ξ ↦ Complex.exp (⟪x, ξ⟫_ℝ * Complex.I) * fioFourierSlice φ A₁ u ξ -
        Complex.exp (⟪x, ξ⟫_ℝ * Complex.I) * fioFourierSlice φ A₂ u ξ by
    funext ξ; ring, integral_sub (hmul_int hi₁) (hmul_int hi₂), smul_sub]

/-- Uniform $L^1$ amplitude bound for `fioFourierSlice`. -/
theorem norm_fioFourierSlice_le_of_norm_le {φ : CoordinateSpace n × CoordinateSpace n → ℝ}
    {A : CoordinateSpace n × CoordinateSpace n → ℂ} {M_A : ℝ}
    (hMA : ∀ y ξ, ‖A (y, ξ)‖ ≤ M_A) {u : CoordinateSpace n → ℂ} (hu : Integrable u)
    (ξ : CoordinateSpace n) :
    ‖fioFourierSlice φ A u ξ‖ ≤ M_A * ∫ y, ‖u y‖ := by
  have hM0 : 0 ≤ M_A := (norm_nonneg (A (0, 0))).trans (hMA 0 0)
  rw [fioFourierSlice_def, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hu.norm.const_mul M_A) (.of_forall fun y ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact mul_le_mul_of_nonneg_right (hMA y ξ) (norm_nonneg _)

end OscillatoryFIO

/-! ### Quantitative non-stationary phase integration by parts -/

section QuantitativeIBP

/-- Equality between the Euclidean norm of a gradient difference and the operator norm of the
Fréchet derivative difference. -/
lemma norm_gradient_sub_eq_norm_fderiv_sub {n : ℕ} (f g : CoordinateSpace n → ℝ)
    (x : CoordinateSpace n) :
    ‖∇ f x - ∇ g x‖ = ‖fderiv ℝ f x - fderiv ℝ g x‖ := by
  have h : (InnerProductSpace.toDual ℝ (CoordinateSpace n)) (∇ f x - ∇ g x) =
      fderiv ℝ f x - fderiv ℝ g x := by
    rw [map_sub, toDual_gradient, toDual_gradient]
  rw [← h, LinearIsometryEquiv.norm_map]

private lemma norm_iteratedFDerivWithin_le_two_pow_mul_of_bilinear {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : F →L[ℝ] G →L[ℝ] H) (hB : ‖B‖ ≤ 1) {U : Set E} (hU : IsOpen U) {N : ℕ}
    {f : E → F} {g : E → G} (hf : ContDiffOn ℝ N f U) (hg : ContDiffOn ℝ N g U) {C D : ℝ}
    (hfC : ∀ p ≤ N, ∀ x ∈ U, ‖iteratedFDeriv ℝ p f x‖ ≤ C)
    (hgD : ∀ p ≤ N, ∀ x ∈ U, ‖iteratedFDeriv ℝ p g x‖ ≤ D) {p : ℕ} (hp : p ≤ N)
    {x : E} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ p (fun y ↦ B (f y) (g y)) x‖ ≤ 2 ^ p * (C * D) := by
  have h1 := B.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    (hf.of_le (by exact_mod_cast hp)) (hg.of_le (by exact_mod_cast hp))
    hU.uniqueDiffOn hx le_rfl hB
  rw [iteratedFDerivWithin_of_isOpen p hU hx] at h1
  refine h1.trans ?_
  calc ∑ i ∈ range (p + 1), (p.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f U x‖ *
        ‖iteratedFDerivWithin ℝ (p - i) g U x‖
      ≤ ∑ i ∈ range (p + 1), (p.choose i : ℝ) * C * D := by
        refine sum_le_sum fun i hi ↦ ?_
        have hi' : i ≤ p := Nat.lt_succ_iff.1 (mem_range.1 hi)
        rw [iteratedFDerivWithin_of_isOpen i hU hx,
          iteratedFDerivWithin_of_isOpen (p - i) hU hx]
        have hC : 0 ≤ C := (norm_nonneg _).trans (hfC 0 (Nat.zero_le _) x hx)
        gcongr
        exacts [hfC i (hi'.trans hp) x hx, hgD (p - i) ((Nat.sub_le p i).trans hp) x hx]
    _ = 2 ^ p * (C * D) := by
        rw [← sum_mul, ← sum_mul]
        push_cast [← Nat.cast_sum, Nat.sum_range_choose]
        ring

private lemma norm_iteratedFDeriv_inv_comp_on_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) {p : E → ℝ} {k : ℕ}
    (hp : ContDiffOn ℝ k p U) {x : E} (hxU : x ∈ U) {ε C : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hx : ε ≤ p x) (hC : 1 ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i p x‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (fun y ↦ (p y)⁻¹) x‖ ≤
      (Nat.factorial k : ℝ) ^ 2 * C ^ k / ε ^ (k + 1) := by
  set s : Set E := U ∩ p ⁻¹' Set.Ioi 0
  have hsopen : IsOpen s := hp.continuousOn.isOpen_inter_preimage hU isOpen_Ioi
  have hxs : x ∈ s := ⟨hxU, lt_of_lt_of_le hε hx⟩
  have hinv : ContDiffOn ℝ k (fun y : ℝ ↦ y⁻¹) (Set.Ioi 0) :=
    contDiffOn_id.inv fun y hy ↦ (Set.mem_Ioi.mp hy).ne'
  have hbound : ∀ i, i ≤ k →
      ‖iteratedFDerivWithin ℝ i (fun y : ℝ ↦ y⁻¹) (Set.Ioi 0) (p x)‖ ≤
        (Nat.factorial k : ℝ) / ε ^ (k + 1) := by
    intro i hi
    rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi hxs.2, TauCeti.norm_iteratedFDeriv_inv,
      Real.norm_of_nonneg (le_of_lt hxs.2)]
    calc (Nat.factorial i : ℝ) / p x ^ (i + 1) ≤ (Nat.factorial i : ℝ) / ε ^ (i + 1) := by gcongr
      _ ≤ (Nat.factorial k : ℝ) / ε ^ (i + 1) := by gcongr
      _ ≤ (Nat.factorial k : ℝ) / ε ^ (k + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_of_le_one hε.le hε₁ (by omega))
  have hpow : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDerivWithin ℝ i p s x‖ ≤ C ^ i := fun i hi₁ hi ↦ by
    rw [iteratedFDerivWithin_of_isOpen i hsopen hxs]
    exact (hD i hi₁ hi).trans (le_self_pow₀ hC (by omega))
  have h := norm_iteratedFDerivWithin_comp_le hinv (hp.mono Set.inter_subset_left) le_rfl
    (uniqueDiffOn_Ioi 0) hsopen.uniqueDiffOn (fun _ hy ↦ hy.2) hxs hbound hpow
  rw [iteratedFDerivWithin_of_isOpen k hsopen hxs] at h
  calc ‖iteratedFDeriv ℝ k (fun y ↦ (p y)⁻¹) x‖ ≤
        (Nat.factorial k : ℝ) * ((Nat.factorial k : ℝ) / ε ^ (k + 1)) * C ^ k := h
    _ = (Nat.factorial k : ℝ) ^ 2 * C ^ k / ε ^ (k + 1) := by ring

private def phaseFieldConst (N : ℕ) (c C₀ : ℝ) : ℝ :=
  2 ^ N * ((Nat.factorial N : ℝ) ^ 2 * (max 1 (2 ^ N * max 1 C₀ ^ 2)) ^ N /
    (min 1 (c ^ 2)) ^ (N + 1)) * max 1 C₀

private lemma phaseFieldConst_nonneg (N : ℕ) (c C₀ : ℝ) : 0 ≤ phaseFieldConst N c C₀ := by
  dsimp only [phaseFieldConst]
  have h1 : 0 ≤ min 1 (c ^ 2) := le_min zero_le_one (sq_nonneg c)
  positivity

private lemma norm_iteratedFDeriv_phaseVectorField_le {n : ℕ} {U : Set (CoordinateSpace n)}
    (hU : IsOpen U) {Φ : CoordinateSpace n → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ U) (N : ℕ)
    {c r C₀ : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hgrad : ∀ z ∈ U, c * r ≤ ‖∇ Φ z‖)
    (hderiv : ∀ k ≤ N, ∀ z ∈ U, ‖iteratedFDeriv ℝ k (∇ Φ) z‖ ≤ C₀ * r)
    {k : ℕ} (hk : k ≤ N) {z : CoordinateSpace n} (hz : z ∈ U) :
    ‖iteratedFDeriv ℝ k (phaseVectorField Φ) z‖ ≤ phaseFieldConst N c C₀ * r⁻¹ := by
  let v : CoordinateSpace n → CoordinateSpace n := fun y ↦ r⁻¹ • ∇ Φ y
  have hg : ContDiffOn ℝ ∞ (∇ Φ) U := fun _ hx ↦
    ((hΦ.contDiffAt (hU.mem_nhds hx)).gradient_right (by simp)).contDiffWithinAt
  have hv_smooth : ContDiffOn ℝ ∞ v U := (contDiffOn_const (c := r⁻¹)).smul hg
  have hv_low : ∀ y ∈ U, c ≤ ‖v y‖ := fun y hy ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    calc c = r⁻¹ * (c * r) := by field_simp
      _ ≤ r⁻¹ * ‖∇ Φ y‖ := mul_le_mul_of_nonneg_left (hgrad y hy) (inv_nonneg.2 hr.le)
  set D₀ : ℝ := max 1 C₀
  have hD₀ : 1 ≤ D₀ := le_max_left _ _
  have hv_up : ∀ j ≤ N, ∀ y ∈ U, ‖iteratedFDeriv ℝ j v y‖ ≤ D₀ := fun j hj y hy ↦ by
    have hsm : iteratedFDeriv ℝ j v y = r⁻¹ • iteratedFDeriv ℝ j (∇ Φ) y := by
      simpa [v] using iteratedFDeriv_const_smul_apply' (a := r⁻¹)
        ((hg.contDiffAt (hU.mem_nhds hy)).of_le (mod_cast le_top))
    rw [hsm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    calc r⁻¹ * ‖iteratedFDeriv ℝ j (∇ Φ) y‖ ≤ r⁻¹ * (C₀ * r) :=
          mul_le_mul_of_nonneg_left (hderiv j hj y hy) (inv_nonneg.2 hr.le)
      _ = C₀ := by field_simp
      _ ≤ D₀ := le_max_right _ _
  let p : CoordinateSpace n → ℝ := fun y ↦ ‖v y‖ ^ 2
  have hp_eq : p = fun y ↦ innerSL ℝ (v y) (v y) := funext fun y ↦ by simp [p]
  have hp_smooth : ContDiffOn ℝ ∞ p U := hv_smooth.norm_sq ℝ
  have hp_up : ∀ j ≤ N, ∀ y ∈ U, ‖iteratedFDeriv ℝ j p y‖ ≤ 2 ^ N * D₀ ^ 2 := fun j hj y hy ↦ by
    rw [hp_eq]
    have hB : ‖(innerSL ℝ : CoordinateSpace n →L[ℝ] CoordinateSpace n →L[ℝ] ℝ)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
      simp
    exact (norm_iteratedFDerivWithin_le_two_pow_mul_of_bilinear (innerSL ℝ) hB hU
      (hv_smooth.of_le (mod_cast le_top)) (hv_smooth.of_le (mod_cast le_top))
      hv_up hv_up hj hy).trans (by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) (mul_self_nonneg D₀))
  set ε : ℝ := min 1 (c ^ 2)
  have hε : 0 < ε := lt_min zero_lt_one (sq_pos_of_pos hc)
  have hε₁ : ε ≤ 1 := min_le_left _ _
  set C₁ : ℝ := max 1 (2 ^ N * D₀ ^ 2)
  have hC₁ : 1 ≤ C₁ := le_max_left _ _
  have hpinv_up : ∀ j ≤ k, ∀ y ∈ U, ‖iteratedFDeriv ℝ j (fun z ↦ (p z)⁻¹) y‖ ≤
      (Nat.factorial N : ℝ) ^ 2 * C₁ ^ N / ε ^ (N + 1) := fun j hj y hy ↦ by
    have hpy : ε ≤ p y := (min_le_right _ _).trans (pow_le_pow_left₀ hc.le (hv_low y hy) 2)
    refine (norm_iteratedFDeriv_inv_comp_on_le hU (hp_smooth.of_le (mod_cast le_top)) hy hε hε₁
      hpy hC₁ fun i _ hi ↦
        (hp_up i (hi.trans (hj.trans hk)) y hy).trans (le_max_right _ _)).trans ?_
    have hjN : j ≤ N := hj.trans hk
    have hfac : (Nat.factorial j : ℝ) ≤ (Nat.factorial N : ℝ) :=
      Nat.cast_le.2 (Nat.factorial_le hjN)
    have hpowC : C₁ ^ j ≤ C₁ ^ N := pow_le_pow_right₀ hC₁ hjN
    have hpowε : ε ^ (N + 1) ≤ ε ^ (j + 1) :=
      pow_le_pow_of_le_one hε.le hε₁ (Nat.succ_le_succ hjN)
    exact div_le_div₀ (mul_nonneg (sq_nonneg _) (pow_nonneg (by positivity) _))
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hfac 2) hpowC (by positivity) (by positivity))
      (by positivity) hpowε
  let Xtilde : CoordinateSpace n → CoordinateSpace n := fun y ↦ (p y)⁻¹ • v y
  have hXtilde_up : ‖iteratedFDeriv ℝ k Xtilde z‖ ≤ phaseFieldConst N c C₀ := by
    have hpinv_smooth : ContDiffOn ℝ k (fun y ↦ (p y)⁻¹) U :=
      (hp_smooth.of_le (mod_cast le_top)).inv fun y hy ↦
        pow_ne_zero 2 (hc.trans_le (hv_low y hy)).ne'
    have h1 := norm_iteratedFDerivWithin_le_two_pow_mul_of_bilinear
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] CoordinateSpace n →L[ℝ] CoordinateSpace n)
      ContinuousLinearMap.opNorm_lsmul_le hU hpinv_smooth (hv_smooth.of_le (mod_cast le_top))
      hpinv_up (fun j hj y hy ↦ hv_up j (hj.trans hk) y hy) le_rfl hz
    refine h1.trans ?_
    simp only [phaseFieldConst, D₀, C₁, ε]
    have hpow2 : (2 : ℝ) ^ k ≤ 2 ^ N := pow_le_pow_right₀ one_le_two hk
    rw [mul_assoc (2 ^ N)]
    exact mul_le_mul_of_nonneg_right hpow2 (by positivity)
  have hXeq : ∀ y ∈ U, phaseVectorField Φ y = r⁻¹ • Xtilde y := fun y hy ↦ by
    simp only [phaseVectorField_apply, Xtilde, p, v, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hr.le), mul_pow, mul_inv, smul_smul]
    have hne : r ≠ 0 := hr.ne'
    congr 1
    field_simp
  have hXeq_nhds : phaseVectorField Φ =ᶠ[nhds z] fun y ↦ r⁻¹ • Xtilde y :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hz) hXeq
  have hXt_diff : ContDiffOn ℝ ∞ Xtilde U :=
    (hp_smooth.inv fun y hy ↦ pow_ne_zero 2 (hc.trans_le (hv_low y hy)).ne').smul hv_smooth
  rw [(hXeq_nhds.iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_const_smul_apply' (a := r⁻¹)
      ((hXt_diff.contDiffAt (hU.mem_nhds hz)).of_le (mod_cast le_top)),
    norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), mul_comm]
  exact mul_le_mul_of_nonneg_right hXtilde_up (inv_nonneg.2 hr.le)

private def ibpStepFactor (n : ℕ) (m : ℕ) (B : ℝ) : ℝ :=
  2 ^ m * (‖TauCeti.traceCLM ℝ (CoordinateSpace n)‖ + 1) * B

private def ibpConst (N n : ℕ) (c C₀ : ℝ) : ℝ :=
  ∏ j ∈ range N, ibpStepFactor n (N - 1 - j) (phaseFieldConst N c C₀)

private lemma ibpConst_nonneg (N n : ℕ) (c C₀ : ℝ) : 0 ≤ ibpConst N n c C₀ :=
  prod_nonneg fun _ _ ↦ by
    dsimp [ibpStepFactor]; have := phaseFieldConst_nonneg N c C₀; positivity

private lemma norm_iteratedFDeriv_nonstationaryPhaseOp_le {n : ℕ} {U : Set (CoordinateSpace n)}
    (hU : IsOpen U) {Φ : CoordinateSpace n → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ U)
    {X_bd : ℝ} (hX_bd : 0 ≤ X_bd) (N : ℕ)
    (hX : ∀ k ≤ N, ∀ z ∈ U, ‖iteratedFDeriv ℝ k (phaseVectorField Φ) z‖ ≤ X_bd)
    (hgrad : ∀ z ∈ U, ∇ Φ z ≠ 0) :
    ∀ (j : ℕ), j ≤ N → ∀ (w : CoordinateSpace n → ℂ), ContDiff ℝ ∞ w → tsupport w ⊆ U →
      ∀ (M_w : ℝ), (∀ k ≤ N, ∀ z, ‖iteratedFDeriv ℝ k w z‖ ≤ M_w) →
      ∀ k ≤ N - j, ∀ z,
        ‖iteratedFDeriv ℝ k ((nonstationaryPhaseOp Φ)^[j] w) z‖ ≤
          (∏ i ∈ range j, ibpStepFactor n (N - 1 - i) X_bd) * M_w := by
  intro j
  have hX_smooth : ContDiffOn ℝ ∞ (phaseVectorField Φ) U :=
    contDiffOn_phaseVectorField hU hΦ hgrad
  have htr_smooth : ContDiffOn ℝ ∞
      (fun x ↦ -(LinearMap.trace ℝ (CoordinateSpace n)
        (fderiv ℝ (phaseVectorField Φ) x : CoordinateSpace n →ₗ[ℝ] CoordinateSpace n))) U := by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (phaseVectorField Φ)) U :=
      hX_smooth.fderiv_of_isOpen hU (m := ∞) (by simp)
    simpa only [Function.comp_def, TauCeti.traceCLM_apply] using
      ((TauCeti.traceCLM ℝ (CoordinateSpace n)).contDiff.comp_contDiffOn hfd).neg
  induction j with
  | zero =>
    intro hj w _ _ M_w hMw k hk z
    simpa using hMw k (hk.trans (by omega)) z
  | succ j ih =>
    intro hj w hw hsupp M_w hMw k hk z
    rw [Function.iterate_succ_apply']
    let v := (nonstationaryPhaseOp Φ)^[j] w
    have hv_smooth : ContDiff ℝ ∞ v :=
      contDiff_iterate_nonstationaryPhaseOp hU hΦ hgrad hw hsupp j
    have hv_supp : tsupport v ⊆ U :=
      (tsupport_iterate_nonstationaryPhaseOp_subset Φ w j).trans hsupp
    have hM0 : 0 ≤ M_w := (norm_nonneg _).trans (hMw 0 (Nat.zero_le _) 0)
    have hprod0 : 0 ≤ ∏ i ∈ range j, ibpStepFactor n (N - 1 - i) X_bd :=
      prod_nonneg fun _ _ ↦ by dsimp [ibpStepFactor]; positivity
    let M_v := (∏ i ∈ range j, ibpStepFactor n (N - 1 - i) X_bd) * M_w
    have hv_bd : ∀ q ≤ N - j, ∀ y, ‖iteratedFDeriv ℝ q v y‖ ≤ M_v :=
      fun q hq y ↦ ih (by omega) w hw hsupp M_w hMw q hq y
    have hstep_on : ∀ y ∈ U, ‖iteratedFDeriv ℝ k (nonstationaryPhaseOp Φ v) y‖ ≤
        ibpStepFactor n (N - 1 - j) X_bd * M_v := fun y hy ↦ by
      have htr_bd : ∀ q ≤ N - (j + 1), ∀ x ∈ U,
          ‖iteratedFDeriv ℝ q (fun x ↦ -(LinearMap.trace ℝ (CoordinateSpace n)
            (fderiv ℝ (phaseVectorField Φ) x : CoordinateSpace n →ₗ[ℝ] CoordinateSpace n))) x‖ ≤
            ‖TauCeti.traceCLM ℝ (CoordinateSpace n)‖ * X_bd := fun q hq x hx ↦ by
        have h1 : (fun x ↦ -(LinearMap.trace ℝ (CoordinateSpace n)
            (fderiv ℝ (phaseVectorField Φ) x : CoordinateSpace n →ₗ[ℝ] CoordinateSpace n))) =
            (-(TauCeti.traceCLM ℝ (CoordinateSpace n))) ∘ (fderiv ℝ (phaseVectorField Φ)) := by
          ext x; simp [TauCeti.traceCLM_apply]
        rw [h1]
        have hfd_smooth : ContDiffOn ℝ q (fderiv ℝ (phaseVectorField Φ)) U :=
          (hX_smooth.fderiv_of_isOpen hU (m := ∞) (by simp)).of_le (WithTop.coe_le_coe.2 le_top)
        have hcomp :=
          (-(TauCeti.traceCLM ℝ (CoordinateSpace n))).norm_iteratedFDerivWithin_comp_left
            (hfd_smooth x hx) hU.uniqueDiffOn hx le_rfl
        rw [iteratedFDerivWithin_of_isOpen q hU hx, norm_neg] at hcomp
        refine hcomp.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        rw [iteratedFDerivWithin_of_isOpen q hU hx, norm_iteratedFDeriv_fderiv]
        exact hX (q + 1) (by have : q + (j + 1) ≤ N := Nat.add_le_of_le_sub hj hq; omega) x hx
      have ht1 := norm_iteratedFDerivWithin_le_two_pow_mul_of_bilinear
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
        ContinuousLinearMap.opNorm_lsmul_le hU
        (htr_smooth.of_le (WithTop.coe_le_coe.2 le_top))
        (hv_smooth.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top)) htr_bd
        (fun q hq x _ ↦ hv_bd q (hq.trans (Nat.sub_le_sub_left (Nat.le_succ j) N)) x) hk hy
      have hfdv_smooth : ContDiff ℝ ∞ (fderiv ℝ v) :=
        hv_smooth.fderiv_right (m := ∞) (by simp)
      have hfdv_bd : ∀ q ≤ N - (j + 1), ∀ x ∈ U,
          ‖iteratedFDeriv ℝ q (fderiv ℝ v) x‖ ≤ M_v := fun q hq x _ ↦ by
        rw [norm_iteratedFDeriv_fderiv]
        exact hv_bd (q + 1) (by have : q + (j + 1) ≤ N := Nat.add_le_of_le_sub hj hq; omega) x
      have ht2 := norm_iteratedFDerivWithin_le_two_pow_mul_of_bilinear
        (ContinuousLinearMap.apply ℝ ℂ :
          CoordinateSpace n →L[ℝ] (CoordinateSpace n →L[ℝ] ℂ) →L[ℝ] ℂ)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun L ↦ ?_
          simpa using (L.le_opNorm a).trans_eq (mul_comm _ _))
        hU (hX_smooth.of_le (WithTop.coe_le_coe.2 le_top))
        (hfdv_smooth.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top))
        (fun q hq x hx ↦ hX q (hq.trans (Nat.sub_le N (j + 1))) x hx) hfdv_bd hk hy
      have hns_sm : ContDiff ℝ k (fun x ↦ transposeVecFieldOp (phaseVectorField Φ) v x) :=
        (contDiff_transposeVecFieldOp hU
          (hX_smooth.of_le (WithTop.coe_le_coe.2 le_top))
          (hv_smooth.of_le (WithTop.coe_le_coe.2 le_top)) hv_supp).of_le le_rfl
      have hsub_eq : transposeVecFieldOp (phaseVectorField Φ) v =
          (fun x ↦ (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
            (-(LinearMap.trace ℝ (CoordinateSpace n)
              (fderiv ℝ (phaseVectorField Φ) x : CoordinateSpace n →ₗ[ℝ] CoordinateSpace n)))
            (v x)) -
          (fun x ↦ (ContinuousLinearMap.apply ℝ ℂ :
            CoordinateSpace n →L[ℝ] (CoordinateSpace n →L[ℝ] ℂ) →L[ℝ] ℂ)
            (phaseVectorField Φ x) (fderiv ℝ v x)) := by
        ext x; simp [transposeVecFieldOp_apply]
      have hf1 : ContDiffAt ℝ k (fun x ↦ (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
          (-(LinearMap.trace ℝ (CoordinateSpace n)
            (fderiv ℝ (phaseVectorField Φ) x : CoordinateSpace n →ₗ[ℝ] CoordinateSpace n)))
          (v x)) y :=
        ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp y
          ((htr_smooth.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
            (hU.mem_nhds hy))).clm_apply
          ((hv_smooth.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt)
      have hf2 : ContDiffAt ℝ k (fun x ↦ (ContinuousLinearMap.apply ℝ ℂ :
          CoordinateSpace n →L[ℝ] (CoordinateSpace n →L[ℝ] ℂ) →L[ℝ] ℂ)
          (phaseVectorField Φ x) (fderiv ℝ v x)) y :=
        ((ContinuousLinearMap.apply ℝ ℂ :
          CoordinateSpace n →L[ℝ] (CoordinateSpace n →L[ℝ] ℂ) →L[ℝ] ℂ).contDiff.contDiffAt.comp y
          ((hX_smooth.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
            (hU.mem_nhds hy))).clm_apply
          ((hfdv_smooth.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt)
      rw [nonstationaryPhaseOp_def, iteratedFDeriv_const_smul_apply
        (by exact_mod_cast hns_sm.contDiffAt), norm_smul, norm_neg, Complex.norm_I, one_mul,
        hsub_eq, iteratedFDeriv_sub_apply hf1 hf2]
      refine (norm_sub_le _ _).trans ?_
      have hpow2 : (2 : ℝ) ^ k ≤ 2 ^ (N - 1 - j) := by
        refine pow_le_pow_right₀ one_le_two ?_
        have : k + (j + 1) ≤ N := Nat.add_le_of_le_sub hj hk
        omega
      calc ‖iteratedFDeriv ℝ k _ y‖ + ‖iteratedFDeriv ℝ k _ y‖
          ≤ 2 ^ k * (‖TauCeti.traceCLM ℝ (CoordinateSpace n)‖ * X_bd * M_v) +
              2 ^ k * (X_bd * M_v) := add_le_add ht1 ht2
        _ = 2 ^ k * (‖TauCeti.traceCLM ℝ (CoordinateSpace n)‖ + 1) * X_bd * M_v := by ring
        _ ≤ 2 ^ (N - 1 - j) * (‖TauCeti.traceCLM ℝ (CoordinateSpace n)‖ + 1) * X_bd * M_v :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hpow2 (by positivity)) hX_bd) (mul_nonneg hprod0 hM0)
        _ = ibpStepFactor n (N - 1 - j) X_bd * M_v := rfl
    have hfinal : ‖iteratedFDeriv ℝ k (nonstationaryPhaseOp Φ v) z‖ ≤
        ibpStepFactor n (N - 1 - j) X_bd * M_v := by
      by_cases hz : z ∈ U
      · exact hstep_on z hz
      · have hnot : z ∉ tsupport (nonstationaryPhaseOp Φ v) := fun hmem ↦
          hz (hv_supp ((tsupport_nonstationaryPhaseOp_subset Φ v) hmem))
        have hzero : nonstationaryPhaseOp Φ v =ᶠ[nhds z] 0 :=
          notMem_tsupport_iff_eventuallyEq.1 hnot
        rw [(hzero.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
        dsimp [ibpStepFactor]
        exact mul_nonneg (by positivity) (mul_nonneg hprod0 hM0)
    refine hfinal.trans_eq ?_
    rw [Finset.prod_range_succ]
    dsimp only [M_v]
    ring

/-- Quantitative $N$-fold non-stationary phase integration-by-parts estimate on `CoordinateSpace n`:
if `c * r ≤ ‖∇ Φ‖` and `‖iteratedFDeriv ℝ k (∇ Φ)‖ ≤ C₀ * r` on an open set `U ⊇ tsupport u`
with `tsupport u ⊆ S`, then `‖∫ e^{i Φ(z)} u(z) dz‖ ≤ ibpConst N n c C₀ * M_u * vol(S) * r^{-N}`. -/
private theorem norm_integral_cexp_phase_mul_le {n : ℕ} {U S : Set (CoordinateSpace n)}
    (hU : IsOpen U) (hS : MeasurableSet S) (hSvol : volume S ≠ ⊤)
    {Φ : CoordinateSpace n → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ U)
    {u : CoordinateSpace n → ℂ} (hu : ContDiff ℝ ∞ u) (hcpt : HasCompactSupport u)
    (hsuppU : tsupport u ⊆ U) (hsuppS : tsupport u ⊆ S) (N : ℕ)
    {c r C₀ M_u : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hgrad : ∀ z ∈ U, c * r ≤ ‖∇ Φ z‖)
    (hderiv : ∀ k ≤ N, ∀ z ∈ U, ‖iteratedFDeriv ℝ k (∇ Φ) z‖ ≤ C₀ * r)
    (hMu : ∀ k ≤ N, ∀ z, ‖iteratedFDeriv ℝ k u z‖ ≤ M_u) :
    ‖∫ z, Complex.exp (Φ z * Complex.I) * u z‖ ≤
      ibpConst N n c C₀ * M_u * volume.real S * r⁻¹ ^ N := by
  have hgrad_ne : ∀ z ∈ U, ∇ Φ z ≠ 0 := fun z hz ↦
    norm_pos_iff.1 ((mul_pos hc hr).trans_le (hgrad z hz))
  have hibp := abs_pow_mul_norm_oscillatoryPhaseIntegral_le hU hΦ hgrad_ne hu hcpt hsuppU N
    one_ne_zero
  simp only [abs_one, one_pow, one_mul, oscillatoryPhaseIntegral_def, Complex.ofReal_one,
    smul_eq_mul, mul_comm Complex.I] at hibp
  have hX_bd : ∀ k ≤ N, ∀ z ∈ U,
      ‖iteratedFDeriv ℝ k (phaseVectorField Φ) z‖ ≤ phaseFieldConst N c C₀ * r⁻¹ :=
    fun k hk z hz ↦ norm_iteratedFDeriv_phaseVectorField_le hU hΦ N hc hr hgrad hderiv hk hz
  have hL : ∀ z, ‖((nonstationaryPhaseOp Φ)^[N] u) z‖ ≤
      S.indicator (fun _ ↦ ibpConst N n c C₀ * M_u * r⁻¹ ^ N) z := fun z ↦ by
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      have h0 := norm_iteratedFDeriv_nonstationaryPhaseOp_le hU hΦ
        (mul_nonneg (phaseFieldConst_nonneg N c C₀) (inv_nonneg.2 hr.le)) N hX_bd hgrad_ne
        N le_rfl u hu hsuppU M_u hMu 0 (Nat.zero_le _) z
      rw [norm_iteratedFDeriv_zero] at h0
      refine h0.trans_eq ?_
      have hprod : ∏ i ∈ range N, ibpStepFactor n (N - 1 - i) (phaseFieldConst N c C₀ * r⁻¹) =
          ibpConst N n c C₀ * r⁻¹ ^ N := by
        simp only [ibpStepFactor, ibpConst, mul_assoc, prod_mul_distrib, prod_const, card_range]
      rw [hprod]
      ring
    · have hnot : z ∉ tsupport ((nonstationaryPhaseOp Φ)^[N] u) := fun hmem ↦
        hz (hsuppS ((tsupport_iterate_nonstationaryPhaseOp_subset Φ u N) hmem))
      rw [Set.indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hnot, norm_zero]
  have hind : Integrable (S.indicator fun _ ↦ ibpConst N n c C₀ * M_u * r⁻¹ ^ N) :=
    (integrable_indicator_iff hS).2 (integrableOn_const hSvol)
  have hcont_L : Continuous ((nonstationaryPhaseOp Φ)^[N] u) :=
    (contDiff_iterate_nonstationaryPhaseOp hU hΦ hgrad_ne hu hsuppU N).continuous
  have hint_L : Integrable (fun z ↦ ‖((nonstationaryPhaseOp Φ)^[N] u) z‖) :=
    (hcont_L.integrable_of_hasCompactSupport
      (hasCompactSupport_iterate_nonstationaryPhaseOp Φ hcpt N)).norm
  refine hibp.trans ((integral_mono hint_L hind hL).trans_eq ?_)
  rw [integral_indicator_const _ hS, smul_eq_mul]
  ring

/-- Quantitative $N$-fold non-stationary phase integration-by-parts estimate on
`CoordinateSpace n`: there exists `B ≥ 0` depending only on `N, n, c, C₀` such that whenever
`c * r ≤ ‖∇ Φ‖` and `‖iteratedFDeriv ℝ k (∇ Φ)‖ ≤ C₀ * r` on an open set `U ⊇ tsupport u`
with `tsupport u ⊆ S`, `‖∫ e^{i Φ(z)} u(z) dz‖ ≤ B * M_u * vol(S) * r^{-N}`. -/
theorem exists_norm_integral_cexp_phase_mul_le (N n : ℕ) {c C₀ : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {U S : Set (CoordinateSpace n)},
        IsOpen U → MeasurableSet S → volume S ≠ ⊤ →
        ∀ {Φ : CoordinateSpace n → ℝ}, ContDiffOn ℝ ∞ Φ U →
        ∀ {u : CoordinateSpace n → ℂ}, ContDiff ℝ ∞ u → HasCompactSupport u →
        tsupport u ⊆ U → tsupport u ⊆ S →
        ∀ {r M_u : ℝ}, 0 < r →
        (∀ z ∈ U, c * r ≤ ‖∇ Φ z‖) →
        (∀ k ≤ N, ∀ z ∈ U, ‖iteratedFDeriv ℝ k (∇ Φ) z‖ ≤ C₀ * r) →
        (∀ k ≤ N, ∀ z, ‖iteratedFDeriv ℝ k u z‖ ≤ M_u) →
        ‖∫ z, Complex.exp (Φ z * Complex.I) * u z‖ ≤ B * M_u * volume.real S * r⁻¹ ^ N :=
  ⟨ibpConst N n c C₀, ibpConst_nonneg N n c C₀,
    fun {_ _} hU hS hSvol {_} hΦ {_} hu hcpt hsuppU hsuppS {_ _} hr hgrad hderiv hMu ↦
      norm_integral_cexp_phase_mul_le hU hS hSvol hΦ hu hcpt hsuppU hsuppS N hc hr hgrad hderiv
        hMu⟩

end QuantitativeIBP

/-! ### Phase and amplitude derivative bounds -/

section DerivativeHelpers

private lemma gradient_eq_sum_coordinateDeriv {n : ℕ} {f : CoordinateSpace n → ℝ}
    (hf : Differentiable ℝ f) (x : CoordinateSpace n) :
    ∇ f x = ∑ j : Fin n, coordinateDeriv [j] f x • EuclideanSpace.single j 1 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  conv_lhs => rw [← b.sum_repr' (∇ f x)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm, ← (hf x).hasGradientAt.fderiv_apply, coordinateDeriv_cons,
    coordinateDeriv_nil]
  simp [b]

/-- Iterated Fréchet derivative bound on a first-variable slice `z ↦ f (z, ξ)` from uniform
bounds on `mixedDeriv α [] f`. -/
lemma norm_iteratedFDeriv_slice_fst_le {n : ℕ} {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {f : CoordinateSpace n × CoordinateSpace n → A} (hf : ContDiff ℝ ∞ f)
    {M : ℝ} (N : ℕ)
    (hbd : ∀ α : List (Fin n), α.length ≤ N → ∀ y ξ, ‖mixedDeriv α [] f y ξ‖ ≤ M)
    {k : ℕ} (hk : k ≤ N) (y ξ : CoordinateSpace n) :
    ‖iteratedFDeriv ℝ k (fun z ↦ f (z, ξ)) y‖ ≤ (n : ℝ) ^ k * M := by
  have hfs : ContDiff ℝ k (fun z ↦ f (z, ξ)) :=
    (hf.comp (contDiff_id.prodMk contDiff_const)).of_le (mod_cast le_top)
  refine (TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv hfs y).trans ?_
  calc ∑ r : Fin k → Fin n, ‖coordinateDeriv (List.ofFn r) (fun z ↦ f (z, ξ)) y‖
      ≤ ∑ _r : Fin k → Fin n, M := sum_le_sum fun r _ ↦ by
        simpa [TauCeti.mixedDeriv_def] using hbd (List.ofFn r) (by simpa using hk) y ξ
    _ = (n : ℝ) ^ k * M := by simp

/-- Iterated Fréchet derivative bound on a second-variable slice `η ↦ f (y, η)` from uniform
bounds on `mixedDeriv [] β f`. -/
lemma norm_iteratedFDeriv_slice_snd_le {n : ℕ} {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {f : CoordinateSpace n × CoordinateSpace n → A} (hf : ContDiff ℝ ∞ f)
    {M : ℝ} (N : ℕ)
    (hbd : ∀ β : List (Fin n), β.length ≤ N → ∀ y ξ, ‖mixedDeriv [] β f y ξ‖ ≤ M)
    {k : ℕ} (hk : k ≤ N) (y ξ : CoordinateSpace n) :
    ‖iteratedFDeriv ℝ k (fun η ↦ f (y, η)) ξ‖ ≤ (n : ℝ) ^ k * M := by
  have hfs : ContDiff ℝ k (fun η ↦ f (y, η)) :=
    (hf.comp (contDiff_const.prodMk contDiff_id)).of_le (mod_cast le_top)
  refine (TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv hfs ξ).trans ?_
  calc ∑ r : Fin k → Fin n, ‖coordinateDeriv (List.ofFn r) (fun η ↦ f (y, η)) ξ‖
      ≤ ∑ _r : Fin k → Fin n, M := sum_le_sum fun r _ ↦ by
        simpa [TauCeti.mixedDeriv_def] using hbd (List.ofFn r) (by simpa using hk) y ξ
    _ = (n : ℝ) ^ k * M := by simp

/-- Mean-value bound on coordinate derivatives of phase differences `z ↦ φ (z, ξ) - φ (z, ξ')`
from mixed derivative bounds `‖mixedDeriv α [j] φ‖ ≤ C_φ`. -/
lemma norm_coordinateDeriv_phase_sub_snd_le {n : ℕ}
    {φ : CoordinateSpace n × CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) {C_φ : ℝ}
    (hCφ : ∀ (α : List (Fin n)) (j : Fin n) (y ξ : CoordinateSpace n),
      1 ≤ α.length → α.length ≤ 2 * n + 2 → ‖TauCeti.mixedDeriv α [j] φ y ξ‖ ≤ C_φ)
    (α : List (Fin n)) (hα1 : 1 ≤ α.length) (hα2 : α.length ≤ 2 * n + 2)
    (y ξ ξ' : CoordinateSpace n) :
    ‖TauCeti.coordinateDeriv α (fun z ↦ φ (z, ξ) - φ (z, ξ')) y‖ ≤
      (n : ℝ) * C_φ * ‖ξ - ξ'‖ := by
  let g : CoordinateSpace n → ℝ := fun η ↦ TauCeti.coordinateDeriv α (fun z ↦ φ (z, η)) y
  have hg_smooth : ContDiff ℝ ∞ g :=
    (hφ.coordinateDeriv_fst α).comp (contDiff_const.prodMk contDiff_id)
  have hdiff : ∀ η, DifferentiableAt ℝ g η := fun η ↦ (hg_smooth.differentiable (by simp)) η
  have hderiv_le : ∀ η, ‖fderiv ℝ g η‖ ≤ (n : ℝ) * C_φ := fun η ↦ by
    have h1 := TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv (k := 1)
      (hg_smooth.of_le (mod_cast le_top)) η
    rw [norm_iteratedFDeriv_one] at h1
    refine h1.trans ?_
    calc ∑ r : Fin 1 → Fin n, ‖TauCeti.coordinateDeriv (List.ofFn r) g η‖
        ≤ ∑ _r : Fin 1 → Fin n, C_φ := sum_le_sum fun r _ ↦ by
          have hr : List.ofFn r = [r 0] := by simp [List.ofFn_succ]
          rw [hr]
          have hcomm : TauCeti.coordinateDeriv [r 0] g η = TauCeti.mixedDeriv α [r 0] φ y η := by
            dsimp [g]
            rw [TauCeti.mixedDeriv_def]
            exact TauCeti.coordinateDeriv_coordinateDeriv_comm hφ α [r 0] y η
          rw [hcomm]
          exact hCφ α (r 0) y η hα1 hα2
      _ = (n : ℝ) * C_φ := by simp
  have heq : TauCeti.coordinateDeriv α (fun z ↦ φ (z, ξ) - φ (z, ξ')) y = g ξ - g ξ' := by
    have hsub : (fun z ↦ φ (z, ξ) - φ (z, ξ')) =
        (fun z ↦ φ (z, ξ)) + (fun z ↦ -φ (z, ξ')) := rfl
    have hf1 : ContDiff ℝ α.length (fun z ↦ φ (z, ξ)) :=
      (hφ.comp (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.2 le_top)
    have hf2 : ContDiff ℝ α.length (fun z ↦ -φ (z, ξ')) :=
      ((hφ.comp (contDiff_id.prodMk contDiff_const)).neg).of_le (WithTop.coe_le_coe.2 le_top)
    rw [hsub, TauCeti.coordinateDeriv_add α hf1 hf2]
    have hneg : TauCeti.coordinateDeriv α (fun z ↦ -φ (z, ξ')) y = -g ξ' := by
      have hnegf : (fun z ↦ -φ (z, ξ')) = -(fun z ↦ φ (z, ξ')) := rfl
      rw [hnegf, TauCeti.coordinateDeriv_neg]
      rfl
    rw [Pi.add_apply, hneg, ← sub_eq_add_neg]
  rw [heq]
  exact (convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun η _ ↦ hdiff η)
    (fun η _ ↦ hderiv_le η) (Set.mem_univ ξ') (Set.mem_univ ξ)).trans_eq (by ring)

/-- Mean-value bound on coordinate derivatives of phase differences `η ↦ φ (y', η) - φ (y, η)`
from mixed derivative bounds `‖mixedDeriv [j] β φ‖ ≤ C_φ`. -/
lemma norm_coordinateDeriv_phase_sub_fst_le {n : ℕ}
    {φ : CoordinateSpace n × CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) {C_φ : ℝ}
    (hCφ : ∀ (β : List (Fin n)) (j : Fin n) (y ξ : CoordinateSpace n),
      1 ≤ β.length → β.length ≤ 2 * n + 2 → ‖TauCeti.mixedDeriv [j] β φ y ξ‖ ≤ C_φ)
    (β : List (Fin n)) (hβ1 : 1 ≤ β.length) (hβ2 : β.length ≤ 2 * n + 2)
    (y y' ξ : CoordinateSpace n) :
    ‖TauCeti.coordinateDeriv β (fun η ↦ φ (y', η) - φ (y, η)) ξ‖ ≤
      (n : ℝ) * C_φ * ‖y' - y‖ := by
  let g : CoordinateSpace n → ℝ := fun z ↦ TauCeti.coordinateDeriv β (fun η ↦ φ (z, η)) ξ
  have hg_smooth : ContDiff ℝ ∞ g :=
    (TauCeti.contDiff_coordinateDeriv_slice hφ β ξ).of_le (by simp)
  have hdiff : ∀ z, DifferentiableAt ℝ g z := fun z ↦ (hg_smooth.differentiable (by simp)) z
  have hderiv_le : ∀ z, ‖fderiv ℝ g z‖ ≤ (n : ℝ) * C_φ := fun z ↦ by
    have h1 := TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv (k := 1)
      (hg_smooth.of_le (by simp)) z
    rw [norm_iteratedFDeriv_one] at h1
    refine h1.trans ?_
    calc ∑ r : Fin 1 → Fin n, ‖TauCeti.coordinateDeriv (List.ofFn r) g z‖
        ≤ ∑ _r : Fin 1 → Fin n, C_φ := sum_le_sum fun r _ ↦ by
          have hr : List.ofFn r = [r 0] := by simp [List.ofFn_succ]
          rw [hr]
          have hdef : TauCeti.coordinateDeriv [r 0] g z = TauCeti.mixedDeriv [r 0] β φ z ξ := by
            dsimp [g]; rw [TauCeti.mixedDeriv_def]
          rw [hdef]
          exact hCφ β (r 0) z ξ hβ1 hβ2
      _ = (n : ℝ) * C_φ := by simp
  have heq : TauCeti.coordinateDeriv β (fun η ↦ φ (y', η) - φ (y, η)) ξ = g y' - g y := by
    have hsub : (fun η ↦ φ (y', η) - φ (y, η)) =
        (fun η ↦ φ (y', η)) + (fun η ↦ -φ (y, η)) := rfl
    have hf1 : ContDiff ℝ β.length (fun η ↦ φ (y', η)) :=
      (hφ.comp (contDiff_const.prodMk contDiff_id)).of_le (WithTop.coe_le_coe.2 le_top)
    have hf2 : ContDiff ℝ β.length (fun η ↦ -φ (y, η)) :=
      ((hφ.comp (contDiff_const.prodMk contDiff_id)).neg).of_le (WithTop.coe_le_coe.2 le_top)
    rw [hsub, TauCeti.coordinateDeriv_add β hf1 hf2]
    have hneg : TauCeti.coordinateDeriv β (fun η ↦ -φ (y, η)) ξ = -g y := by
      have hnegf : (fun η ↦ -φ (y, η)) = -(fun η ↦ φ (y, η)) := rfl
      rw [hnegf, TauCeti.coordinateDeriv_neg]
      rfl
    rw [Pi.add_apply, hneg, ← sub_eq_add_neg]
  rw [heq]
  exact (convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z)
    (fun z _ ↦ hderiv_le z) (Set.mem_univ y) (Set.mem_univ y')).trans_eq (by ring)

/-- Bound on iterated Fréchet derivatives of `∇ f` in terms of coordinate derivatives of order at
most `N + 1`. -/
lemma norm_iteratedFDeriv_gradient_le {n : ℕ} {f : CoordinateSpace n → ℝ}
    (hf : ContDiff ℝ ∞ f) (N : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ (α : List (Fin n)) (j : Fin n) (x : CoordinateSpace n),
      α.length ≤ N → ‖TauCeti.coordinateDeriv (α ++ [j]) f x‖ ≤ M)
    {k : ℕ} (hk : k ≤ N) (x : CoordinateSpace n) :
    ‖iteratedFDeriv ℝ k (∇ f) x‖ ≤ max 1 (n : ℝ) ^ (N + 1) * M := by
  let L : Fin n → ℝ →L[ℝ] CoordinateSpace n := fun j ↦
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single j (1 : ℝ))
  have hrep : ∇ f = ∑ j : Fin n, (L j) ∘ TauCeti.coordinateDeriv [j] f := by
    ext z i; rw [gradient_eq_sum_coordinateDeriv (hf.differentiable (by simp)) z]; simp [L]
  rw [hrep, iteratedFDeriv_sum_apply fun j _ ↦
    ((L j).contDiff.comp (hf.coordinateDeriv [j])).contDiffAt.of_le (by simp)]
  refine (norm_sum_le _ _).trans ?_
  have hterm (j : Fin n) :
      ‖iteratedFDeriv ℝ k ((L j) ∘ TauCeti.coordinateDeriv [j] f) x‖ ≤ (n : ℝ) ^ k * M := by
    have hL : ‖L j‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
      simp [L, norm_smul, PiLp.norm_single]
    have hj : ContDiff ℝ k (TauCeti.coordinateDeriv [j] f) :=
      (hf.coordinateDeriv [j]).of_le (mod_cast le_top)
    refine ((L j).norm_iteratedFDeriv_comp_left hj.contDiffAt le_rfl).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hL).trans
        ((TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv hj x).trans ?_))
    calc ∑ r : Fin k → Fin n,
          ‖TauCeti.coordinateDeriv (List.ofFn r) (TauCeti.coordinateDeriv [j] f) x‖
        ≤ ∑ _r : Fin k → Fin n, M := sum_le_sum fun r _ ↦ by
          rw [← TauCeti.coordinateDeriv_append]; exact hbd _ j x (by simpa using hk)
      _ = (n : ℝ) ^ k * M := by simp
  refine (sum_le_sum fun j _ ↦ hterm j).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ← pow_succ']
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (Nat.cast_nonneg n) (le_max_right _ _) (k + 1)).trans
      (pow_le_pow_right₀ (le_max_left _ _) (Nat.succ_le_succ hk))) hM

end DerivativeHelpers

/-! ### Frequency decay and integrability of `fioFourierSlice` on test functions -/

section SliceDecay

/-- Under Ruzhansky–Sugimoto's phase non-degeneracy and mixed-derivative bounds, the oscillatory
$y$-slice `fioFourierSlice φ A u ξ` of any smooth compactly supported test function `u` decays
like `(1 + ‖ξ‖)^{-(2n + 1)}`. -/
theorem exists_one_add_norm_pow_mul_norm_fioFourierSlice_le {n : ℕ}
    {φ : CoordinateSpace n × CoordinateSpace n → ℝ}
    {A : CoordinateSpace n × CoordinateSpace n → ℂ} {C C_φ M_A : ℝ}
    (hC : 0 < C) (hCφ : 0 ≤ C_φ) (hMA : 0 ≤ M_A)
    (hφ : ContDiff ℝ ∞ φ) (hA : ContDiff ℝ ∞ A)
    (hnondeg : ∀ y ξ η, C * ‖ξ - η‖ ≤
      ‖fderiv ℝ (fun z ↦ φ (z, ξ)) y - fderiv ℝ (fun z ↦ φ (z, η)) y‖)
    (hA_bd : ∀ (α : List (Fin n)) (y ξ : CoordinateSpace n),
      α.length ≤ 2 * n + 1 → ‖TauCeti.mixedDeriv α [] A y ξ‖ ≤ M_A)
    (hφ_bd : ∀ (α : List (Fin n)) (j : Fin n) (y ξ : CoordinateSpace n),
      1 ≤ α.length → α.length ≤ 2 * n + 2 → ‖TauCeti.mixedDeriv α [j] φ y ξ‖ ≤ C_φ)
    (u : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    ∃ C_u : ℝ, 0 ≤ C_u ∧ ∀ ξ : CoordinateSpace n,
      (1 + ‖ξ‖) ^ (2 * n + 1) * ‖fioFourierSlice φ A u ξ‖ ≤ C_u := by
  let K : Set (CoordinateSpace n) := tsupport u
  have hK : IsCompact K := u.hasCompactSupport.isCompact
  by_cases hne : K.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hu0 : (u : CoordinateSpace n → ℂ) = 0 := by
      ext y; by_contra hy; exact absurd (hne ▸ subset_tsupport _ hy) (Set.notMem_empty y)
    exact ⟨0, le_rfl, fun ξ ↦ by simp [fioFourierSlice_def, hu0]⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  let R₀ : ℝ := max 1 R
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_ball : K ⊆ ball 0 R₀ := hR.trans (ball_subset_ball (le_max_right _ _))
  have hgrad0_sm : ContDiff ℝ ∞ fun y ↦ ∇ (fun z ↦ φ (z, 0)) y :=
    (hφ.comp (contDiff_id.prodMk contDiff_const)).gradient_right (by simp)
  have hgrad0_on : ContDiffOn ℝ (2 * n + 1) (fun y ↦ ∇ (fun z ↦ φ (z, 0)) y) Set.univ :=
    hgrad0_sm.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨M₀, hM₀_nn, hM₀_le⟩ :=
    hgrad0_on.exists_nonneg_bound_iteratedFDeriv_of_isOpen isOpen_univ
      (isCompact_closedBall 0 R₀) (Set.subset_univ _)
  obtain ⟨M_u, hMu_nn, hMu_bd⟩ := u.hasCompactSupport.exists_bound_iteratedFDeriv u.contDiff
    (2 * n + 1)
  let R_ξ : ℝ := max 1 (3 * M₀ / C)
  have hu_int : Integrable (u : CoordinateSpace n → ℂ) :=
    u.continuous.integrable_of_hasCompactSupport u.hasCompactSupport
  let C_low : ℝ := (1 + R_ξ) ^ (2 * n + 1) * (M_A * ∫ y, ‖u y‖)
  let C₀ : ℝ := max 1 (n : ℝ) ^ (2 * n + 3) * C_φ + C / 3
  let M_w : ℝ := 2 ^ (2 * n + 1) * ((max 1 (n : ℝ) ^ (2 * n + 1) * M_A) * M_u)
  let C_high : ℝ := 2 ^ (2 * n + 1) * (ibpConst (2 * n + 1) n (2 * C / 3) C₀ *
    M_w * volume.real (closedBall (0 : CoordinateSpace n) R₀))
  refine ⟨max C_low C_high, le_trans (by positivity) (le_max_left _ _), fun ξ ↦ ?_⟩
  by_cases hξ : ‖ξ‖ ≤ R_ξ
  · refine le_trans ?_ (le_max_left C_low C_high)
    have h1 := norm_fioFourierSlice_le_of_norm_le (φ := φ) (fun y η ↦ by
      simpa using hA_bd [] y η (by simp)) hu_int ξ
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_right hξ 1) _) h1
      (norm_nonneg _) (by positivity)
  · rw [not_le] at hξ
    refine le_trans ?_ (le_max_right C_low C_high)
    have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hξ.le
    have hM₀_bound : M₀ ≤ (C / 3) * ‖ξ‖ := by
      have h1 : 3 * M₀ / C ≤ ‖ξ‖ := (le_max_right _ _).trans hξ.le
      rw [div_le_iff₀ hC] at h1; linarith
    have hgrad_low : ∀ y ∈ ball (0 : CoordinateSpace n) R₀, (2 * C / 3) * ‖ξ‖ ≤
        ‖∇ (fun z ↦ φ (z, ξ)) y‖ := fun y hy ↦ by
      have h1 : C * ‖ξ‖ ≤ ‖∇ (fun z ↦ φ (z, ξ)) y - ∇ (fun z ↦ φ (z, 0)) y‖ := by
        simpa [norm_gradient_sub_eq_norm_fderiv_sub] using hnondeg y ξ 0
      have h2 : ‖∇ (fun z ↦ φ (z, 0)) y‖ ≤ M₀ := by
        simpa only [norm_iteratedFDeriv_zero] using
          hM₀_le 0 (Nat.zero_le _) y (ball_subset_closedBall hy)
      linarith [norm_sub_le (∇ (fun z ↦ φ (z, ξ)) y) (∇ (fun z ↦ φ (z, 0)) y)]
    have hgrad_up : ∀ k ≤ 2 * n + 1, ∀ y ∈ ball (0 : CoordinateSpace n) R₀,
        ‖iteratedFDeriv ℝ k (∇ fun z ↦ φ (z, ξ)) y‖ ≤ C₀ * ‖ξ‖ := fun k hk y hy ↦ by
      let ψ : CoordinateSpace n → ℝ := fun z ↦ φ (z, ξ) - φ (z, 0)
      have hφξ : ContDiff ℝ ∞ fun z ↦ φ (z, ξ) := hφ.comp (contDiff_id.prodMk contDiff_const)
      have hφ0 : ContDiff ℝ ∞ fun z ↦ φ (z, 0) := hφ.comp (contDiff_id.prodMk contDiff_const)
      have hψ_sm : ContDiff ℝ ∞ ψ := hφξ.sub hφ0
      have hgeq : ∇ (fun z ↦ φ (z, ξ)) = ∇ ψ + ∇ (fun z ↦ φ (z, 0)) := by
        funext z
        apply (InnerProductSpace.toDual ℝ (CoordinateSpace n)).injective
        simp only [Pi.add_apply, map_add, toDual_gradient]
        have hsub : fderiv ℝ ψ z =
            fderiv ℝ (fun w ↦ φ (w, ξ)) z - fderiv ℝ (fun w ↦ φ (w, 0)) z :=
          fderiv_sub ((hφξ.differentiable (by simp)) z) ((hφ0.differentiable (by simp)) z)
        rw [hsub, sub_add_cancel]
      rw [hgeq, iteratedFDeriv_add_apply
        ((hψ_sm.gradient_right (by simp)).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
        (hgrad0_sm.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))]
      have h1 := (norm_iteratedFDeriv_gradient_le hψ_sm (2 * n + 1) (M := (n : ℝ) * C_φ * ‖ξ‖)
        (by positivity) (fun α j w hα ↦ by
          simpa [ψ] using norm_coordinateDeriv_phase_sub_snd_le hφ hφ_bd
            (α ++ [j]) (by simp) (by simp; omega) w ξ 0) hk y).trans (by
        have hle : (n : ℝ) ≤ max 1 (n : ℝ) := le_max_right _ _
        calc max 1 (n : ℝ) ^ (2 * n + 2) * ((n : ℝ) * C_φ * ‖ξ‖)
            ≤ max 1 (n : ℝ) ^ (2 * n + 2) * (max 1 (n : ℝ) * C_φ * ‖ξ‖) := by gcongr
          _ = max 1 (n : ℝ) ^ (2 * n + 3) * C_φ * ‖ξ‖ := by ring)
      have h2 : ‖iteratedFDeriv ℝ k (∇ fun z ↦ φ (z, 0)) y‖ ≤ (C / 3) * ‖ξ‖ :=
        (hM₀_le k hk y (ball_subset_closedBall hy)).trans hM₀_bound
      exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by dsimp [C₀]; ring)
    have hA_slice : ∀ k ≤ 2 * n + 1, ∀ y,
        ‖iteratedFDeriv ℝ k (fun z ↦ A (z, ξ)) y‖ ≤ max 1 (n : ℝ) ^ (2 * n + 1) * M_A :=
      fun k hk y ↦ (norm_iteratedFDeriv_slice_fst_le hA (2 * n + 1)
        (fun α hα z η ↦ hA_bd α z η hα) hk y ξ).trans
        (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (Nat.cast_nonneg n)
          (le_max_right 1 (n : ℝ)) k).trans (pow_le_pow_right₀ (le_max_left 1 (n : ℝ)) hk)) hMA)
    have hw_bd : ∀ k ≤ 2 * n + 1, ∀ y,
        ‖iteratedFDeriv ℝ k (fun z ↦ A (z, ξ) * u z) y‖ ≤ M_w := fun k hk y ↦
      ((ContinuousLinearMap.mul ℝ ℂ).norm_iteratedFDeriv_le_two_pow_mul_of_bilinear
        (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
        ((hA.comp (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.2 le_top))
        (u.contDiff.of_le (WithTop.coe_le_coe.2 le_top))
        hA_slice hMu_bd hk y).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk) (by positivity))
    have hw_sm : ContDiff ℝ ∞ fun z ↦ A (z, ξ) * u z :=
      (hA.comp (contDiff_id.prodMk contDiff_const)).mul u.contDiff
    have hw_suppU : tsupport (fun z ↦ A (z, ξ) * u z) ⊆ ball 0 R₀ :=
      Set.Subset.trans (tsupport_mul_subset_right (f := fun z ↦ A (z, ξ))
        (g := (u : CoordinateSpace n → ℂ))) hK_ball
    have hibp := norm_integral_cexp_phase_mul_le (isOpen_ball (x := (0 : CoordinateSpace n))
      (ε := R₀)) isClosed_closedBall.measurableSet (isCompact_closedBall 0 R₀).measure_lt_top.ne
      ((hφ.comp (contDiff_id.prodMk contDiff_const)).contDiffOn) hw_sm u.hasCompactSupport.mul_left
      hw_suppU (hw_suppU.trans ball_subset_closedBall)
      (2 * n + 1) (by positivity) hξ_pos hgrad_low hgrad_up hw_bd
    simp only [fioFourierSlice_def]
    simp_rw [mul_assoc]
    have hpow : (1 + ‖ξ‖) ^ (2 * n + 1) * ‖ξ‖⁻¹ ^ (2 * n + 1) ≤ 2 ^ (2 * n + 1) := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      calc (1 + ‖ξ‖) * ‖ξ‖⁻¹ ≤ (‖ξ‖ + ‖ξ‖) * ‖ξ‖⁻¹ := by
            gcongr; exact (le_max_left _ _).trans hξ.le
        _ = 2 := by field_simp; norm_num
    calc (1 + ‖ξ‖) ^ (2 * n + 1) * ‖∫ z, Complex.exp (φ (z, ξ) * Complex.I) * (A (z, ξ) * u z)‖
        ≤ (1 + ‖ξ‖) ^ (2 * n + 1) * (ibpConst (2 * n + 1) n (2 * C / 3) C₀ *
            M_w * volume.real (closedBall (0 : CoordinateSpace n) R₀) * ‖ξ‖⁻¹ ^ (2 * n + 1)) :=
          mul_le_mul_of_nonneg_left hibp (by positivity)
      _ = ((1 + ‖ξ‖) ^ (2 * n + 1) * ‖ξ‖⁻¹ ^ (2 * n + 1)) *
            (ibpConst (2 * n + 1) n (2 * C / 3) C₀ *
              M_w * volume.real (closedBall (0 : CoordinateSpace n) R₀)) := by ring
      _ ≤ C_high := mul_le_mul_of_nonneg_right hpow (by
          have := ibpConst_nonneg (2 * n + 1) n (2 * C / 3) C₀; positivity)

/-- Global frequency integrability of `fioFourierSlice φ A u` for compactly supported smooth
test functions `u`. -/
theorem integrable_fioFourierSlice {n : ℕ}
    {φ : CoordinateSpace n × CoordinateSpace n → ℝ}
    {A : CoordinateSpace n × CoordinateSpace n → ℂ} {C C_φ M_A : ℝ}
    (hC : 0 < C) (hCφ : 0 ≤ C_φ) (hMA : 0 ≤ M_A)
    (hφ : ContDiff ℝ ∞ φ) (hA : ContDiff ℝ ∞ A)
    (hnondeg : ∀ y ξ η, C * ‖ξ - η‖ ≤
      ‖fderiv ℝ (fun z ↦ φ (z, ξ)) y - fderiv ℝ (fun z ↦ φ (z, η)) y‖)
    (hA_bd : ∀ (α : List (Fin n)) (y ξ : CoordinateSpace n),
      α.length ≤ 2 * n + 1 → ‖TauCeti.mixedDeriv α [] A y ξ‖ ≤ M_A)
    (hφ_bd : ∀ (α : List (Fin n)) (j : Fin n) (y ξ : CoordinateSpace n),
      1 ≤ α.length → α.length ≤ 2 * n + 2 → ‖TauCeti.mixedDeriv α [j] φ y ξ‖ ≤ C_φ)
    (u : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    Integrable (fioFourierSlice φ A u) := by
  obtain ⟨C_u, hCu0, hCu⟩ := exists_one_add_norm_pow_mul_norm_fioFourierSlice_le
    hC hCφ hMA hφ hA hnondeg hA_bd hφ_bd u
  have hcont : Continuous (fioFourierSlice φ A u) := by
    let F : CoordinateSpace n × CoordinateSpace n → ℂ := fun p ↦
      Complex.exp (φ (p.2, p.1) * Complex.I) * A (p.2, p.1) * u p.2
    have hF_cont : Continuous F :=
      ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (hφ.continuous.comp (continuous_snd.prodMk continuous_fst))).mul continuous_const)).mul
        (hA.continuous.comp (continuous_snd.prodMk continuous_fst))).mul
        (u.continuous.comp continuous_snd)
    have hF_bound : ∀ ξ y, ‖F (ξ, y)‖ ≤ M_A * ‖u y‖ := fun ξ y ↦ by
      simp only [F, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact mul_le_mul_of_nonneg_right (by simpa using hA_bd [] y ξ (by simp)) (norm_nonneg _)
    have hint_u : Integrable (fun y ↦ M_A * ‖u y‖) :=
      (u.continuous.integrable_of_hasCompactSupport u.hasCompactSupport).norm.const_mul M_A
    exact continuous_of_dominated
      (fun ξ ↦ (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun ξ ↦ .of_forall fun y ↦ hF_bound ξ y) hint_u
      (.of_forall fun y ↦ hF_cont.comp (continuous_id.prodMk continuous_const))
  have hpow : Integrable (fun ξ : CoordinateSpace n ↦
      C_u * (1 + ‖ξ‖) ^ (-((2 * n + 1 : ℕ) : ℝ))) := by
    have h1 : Integrable (fun ξ : CoordinateSpace n ↦ (1 + ‖ξ‖) ^ (-((n + 1 : ℕ) : ℝ))) :=
      integrable_one_add_norm (E := CoordinateSpace n) (r := (n + 1 : ℕ)) (by simp)
    have hmeas : AEStronglyMeasurable
        (fun ξ : CoordinateSpace n ↦ C_u * (1 + ‖ξ‖) ^ (-((2 * n + 1 : ℕ) : ℝ))) :=
      (Continuous.rpow_const (by fun_prop)
        (fun ξ ↦ Or.inl (by positivity : (1 + ‖ξ‖) ≠ 0))).const_mul C_u
        |>.aestronglyMeasurable
    refine (h1.const_mul C_u).mono' hmeas (.of_forall fun ξ ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg hCu0,
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg ξ]) _)]
    have hle : (1 + ‖ξ‖) ^ (-((2 * n + 1 : ℕ) : ℝ)) ≤ (1 + ‖ξ‖) ^ (-((n + 1 : ℕ) : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ξ]) ?_
      push_cast; linarith
    exact mul_le_mul_of_nonneg_left hle hCu0
  refine hpow.mono' hcont.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
  have hpos : 0 < (1 + ‖ξ‖) ^ (2 * n + 1) := by positivity
  calc ‖fioFourierSlice φ A u ξ‖ = ((1 + ‖ξ‖) ^ (2 * n + 1) * ‖fioFourierSlice φ A u ξ‖) *
        (1 + ‖ξ‖) ^ (-((2 * n + 1 : ℕ) : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
          field_simp
    _ ≤ C_u * (1 + ‖ξ‖) ^ (-((2 * n + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (hCu ξ) (by positivity)

end SliceDecay

end Microlocal

end
