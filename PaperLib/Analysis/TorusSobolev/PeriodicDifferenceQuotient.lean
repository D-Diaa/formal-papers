module

public import PaperLib.Analysis.TorusSobolev.Fractional
public import PaperLib.Analysis.TorusSobolev.FractionalEmbedding
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Periodic Sine Difference-Quotient Kernels and Chebyshev Bounds on the Unit Torus

Trigonometric Chebyshev polynomials `chebUCos j θ = U_{j-1}(cos θ)`, uniform derivative bounds
`|iteratedDeriv k (chebUCos j) θ| ≤ C_k * j^(k + 1)`, and regularity, multiplier symbols,
Sobolev `H^r` bounds, and slice identification for `sinDiffQuot` on `UnitAddTorus (ι ⊕ Unit)`.

## Main declarations

* Chebyshev: `chebUCos`, `chebUCos_def`, `chebUCos_apply`, `chebUCos_zero`, `chebUCos_one`,
  `chebUCos_neg`, `chebUCos_add_two_pi`, `chebUCos_add_int_mul_two_pi`, `chebUCos_pi_sub`,
  `chebUCos_mul_sin`, `chebUCos_zero_angle`, `chebUCos_pi`, `chebUCos_eq_sinc`,
  `contDiff_chebUCos`, `norm_iteratedDeriv_chebUCos_le`.
* Torus lift & kernel: `embedTorusAngle`, `embedTorusAngle_def`, `embedTorusAngle_apply_inl`,
  `embedTorusAngle_apply_inr`, `embedTorusAngle_add_two_pi`, `mFourier_embedTorusAngle`,
  `periodicSpaceLift`, `periodicSpaceLift_def`, `periodicSpaceLift_apply`,
  `periodicSpaceLift_add_two_pi`, `contDiff_periodicSpaceLift`, `deriv_periodicSpaceLift`,
  `sinDiffQuot`, `sinDiffQuot_def`, `sinDiffQuot_apply`, `sinDiffQuot_self`,
  `sinDiffQuot_of_sin_ne_zero`, `sinDiffQuot_eq_tsum`, `contDiff_sinDiffQuot`,
  `iteratedDeriv_sinDiffQuot`.
* Symbols & slices: `sinDiffQuotSymbol`, `sinDiffQuotSymbol_def`, `sinDiffQuotSymbol_apply`,
  `sinDiffQuotSymbol_zero_angle`, `exists_norm_sinDiffQuotSymbol_le`,
  `abs_inr_pow_le_torusBracketSq_rpow`, `sinDiffQuotSymbol_le_torusBracketSq`, `sinDiffQuotCoeff`,
  `sinDiffQuotCoeff_def`, `sinDiffQuotCoeff_apply`, `exists_norm_sinDiffQuotCoeff_le`,
  `angleDerivCLM`, `angleDerivCLM_def`, `mFourierCoeff_angleDerivCLM`, `norm_angleDerivCLM_le`,
  `sinDiffQuotSliceCLM`, `sinDiffQuotSliceCLM_def`, `mFourierCoeff_sinDiffQuotSliceCLM`,
  `sinDiffQuotSlice`, `sinDiffQuotSlice_def`, `sinDiffQuotSlice_apply`,
  `mFourierCoeff_sinDiffQuotSlice`, `exists_norm_sinDiffQuotSlice_le`,
  `exists_norm_sinDiffQuotSlice_le_angleDeriv`, `sobolevRep_sinDiffQuotSlice_eq`,
  `sobolevRep_sinDiffQuotSlice_unit_eq`, `sinDiffQuotSlice_singleMode_eq`,
  `exists_sinDiffQuotSlice_witness`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval Real

namespace UnitAddTorus

/-! ### 1. Chebyshev Second-Kind Trigonometric Bounds -/

section ChebyshevTrig

/-- Trigonometric Chebyshev polynomial of the second kind `U_{j-1}(cos θ)` (`0` at `j = 0`). -/
def chebUCos (j : ℕ) (θ : ℝ) : ℝ := (Polynomial.Chebyshev.U ℝ ((j : ℤ) - 1)).eval (Real.cos θ)

theorem chebUCos_def (j : ℕ) : chebUCos j =
    fun θ ↦ (Polynomial.Chebyshev.U ℝ ((j : ℤ) - 1)).eval (Real.cos θ) := by rfl

@[simp, grind =] theorem chebUCos_apply (j : ℕ) (θ : ℝ) : chebUCos j θ =
    (Polynomial.Chebyshev.U ℝ ((j : ℤ) - 1)).eval (Real.cos θ) := by rfl

/-- At `j = 0`, `chebUCos 0 θ = 0`. -/
theorem chebUCos_zero (θ : ℝ) : chebUCos 0 θ = 0 := by simp [chebUCos_apply]

/-- At `j = 1`, `chebUCos 1 θ = 1`. -/
theorem chebUCos_one (θ : ℝ) : chebUCos 1 θ = 1 := by simp [chebUCos_apply]

/-- `chebUCos j` is even. -/
theorem chebUCos_neg (j : ℕ) (θ : ℝ) : chebUCos j (-θ) = chebUCos j θ := by simp

/-- `chebUCos j` is `2 * π`-periodic. -/
theorem chebUCos_add_two_pi (j : ℕ) (θ : ℝ) :
    chebUCos j (θ + 2 * Real.pi) = chebUCos j θ := by simp [Real.cos_add_two_pi]

/-- Integer period shift for `chebUCos j`. -/
theorem chebUCos_add_int_mul_two_pi (j : ℕ) (θ : ℝ) (m : ℤ) :
    chebUCos j (θ + m * (2 * Real.pi)) = chebUCos j θ := by
  rw [chebUCos_apply, Real.cos_periodic.int_mul m θ, chebUCos_apply]

/-- Half-period reflection `chebUCos j (π - θ) = (-1) ^ (j - 1) * chebUCos j θ`. -/
theorem chebUCos_pi_sub (j : ℕ) (θ : ℝ) :
    chebUCos j (Real.pi - θ) = (-1 : ℝ) ^ (j - 1) * chebUCos j θ := by
  cases j with
  | zero => simp [chebUCos_apply]
  | succ n => simp only [chebUCos_apply, Real.cos_pi_sub, Nat.cast_succ, add_sub_cancel_right,
      Nat.add_sub_cancel, Polynomial.Chebyshev.U_eval_neg, Int.cast_negOnePow, zpow_natCast]

/-- Sine-product identity `chebUCos j θ * Real.sin θ = Real.sin (j * θ)`. -/
theorem chebUCos_mul_sin (j : ℕ) (θ : ℝ) :
    chebUCos j θ * Real.sin θ = Real.sin ((j : ℝ) * θ) := by
  have h := Polynomial.Chebyshev.U_real_cos θ ((j : ℤ) - 1)
  rw [chebUCos_apply]; rwa [Int.cast_sub, Int.cast_natCast, Int.cast_one, sub_add_cancel] at h

/-- Value at zero angle: `chebUCos j 0 = j`. -/
theorem chebUCos_zero_angle (j : ℕ) : chebUCos j 0 = (j : ℝ) := by simp [chebUCos_apply]

/-- Value at `π`: `chebUCos j π = (-1) ^ (j - 1) * j`. -/
theorem chebUCos_pi (j : ℕ) : chebUCos j Real.pi = (-1 : ℝ) ^ (j - 1) * (j : ℝ) := by
  simpa only [sub_zero, chebUCos_zero_angle] using chebUCos_pi_sub j 0

/-- Sinc quotient representation `chebUCos j θ = j * Real.sinc (j * θ) / Real.sinc θ`. -/
theorem chebUCos_eq_sinc (j : ℕ) {θ : ℝ} (hθ : |θ| < Real.pi) :
    chebUCos j θ = (j : ℝ) * Real.sinc ((j : ℝ) * θ) / Real.sinc θ := by
  by_cases hj : j = 0; · subst hj; simp [chebUCos_apply]
  by_cases h0 : θ = 0; · subst h0; simp
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hj
  rw [eq_div_iff (Real.sinc_pos hθ).ne', Real.sinc_of_ne_zero h0, ← mul_div_assoc,
    chebUCos_mul_sin, Real.sinc_of_ne_zero (mul_ne_zero hj0 h0), ← mul_div_assoc,
    mul_div_mul_left _ _ hj0]

private theorem polynomial_contDiff_eval (p : Polynomial ℝ) : ContDiff ℝ ⊤ (p.eval ·) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simpa only [Polynomial.eval_add] using hf.add hg
  | monomial n a =>
    convert (contDiff_const (c := a)).mul (contDiff_id.pow n) using 1
    ext x; exact Polynomial.eval_monomial

/-- Smoothness of `chebUCos j` on `ℝ`. -/
@[fun_prop] theorem contDiff_chebUCos (j : ℕ) : ContDiff ℝ ⊤ (chebUCos j) := by
  rw [chebUCos_def]; exact (polynomial_contDiff_eval _).comp Real.contDiff_cos

private theorem norm_exp_I_int (k : ℤ) (b : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show Complex.I * (k : ℂ) * (b : ℂ) = (((k : ℝ) * b : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I ((k : ℝ) * b)

private theorem iteratedDeriv_cexp_real_mul (m : ℕ) (c : ℂ) (t : ℝ) :
    iteratedDeriv m (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) t =
      c ^ m * Complex.exp (c * (t : ℂ)) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    have hd : HasDerivAt (fun x : ℝ ↦ c ^ m * Complex.exp (c * (x : ℂ)))
        (c ^ m * (Complex.exp (c * (t : ℂ)) * c)) t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
        (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c).cexp).const_mul (c ^ m)
    rw [iteratedDeriv_succ, show iteratedDeriv m (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) =
      fun x : ℝ ↦ c ^ m * Complex.exp (c * (x : ℂ)) from funext ih, hd.deriv]; ring

private theorem iteratedDeriv_ofReal_comp (m : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) (t : ℝ) :
    iteratedDeriv m (fun x : ℝ ↦ (g x : ℂ)) t = ((iteratedDeriv m g t : ℝ) : ℂ) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, show iteratedDeriv m (fun x : ℝ ↦ (g x : ℂ)) =
      fun x : ℝ ↦ ((iteratedDeriv m g x : ℝ) : ℂ) from funext ih]
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (hg.differentiable_iteratedDeriv m (by simp)).differentiableAt.hasDerivAt).deriv

private def chebExpMode (m r : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((m : ℤ) - 1 - 2 * (r : ℤ) : ℤ) : ℂ) * (t : ℂ))

private theorem chebUCos_ofReal_eq_sum (j : ℕ) (θ : ℝ) :
    (chebUCos j θ : ℂ) = ∑ r ∈ Finset.range j, chebExpMode j r θ := by
  induction j using Nat.strong_induction_on with
  | ind j ih => match j with
    | 0 | 1 => simp [chebExpMode]
    | j + 2 =>
      have hrec : chebUCos (j + 2) θ = 2 * Real.cos θ * chebUCos (j + 1) θ - chebUCos j θ := by
        simp only [chebUCos_apply]
        rw [show ((j + 2 : ℕ) : ℤ) - 1 = (j : ℤ) - 1 + 2 by push_cast; ring,
          Polynomial.Chebyshev.U_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
          show (j : ℤ) - 1 + 1 = ((j + 1 : ℕ) : ℤ) - 1 by push_cast; ring]
      have hc : (chebUCos (j + 2) θ : ℂ) = (Complex.exp ((θ : ℂ) * Complex.I) +
          Complex.exp (-(θ : ℂ) * Complex.I)) * (chebUCos (j + 1) θ : ℂ) -
          (chebUCos j θ : ℂ) := by rw [hrec]; push_cast; rw [Complex.two_cos]
      have h1 : ∀ r ∈ Finset.range (j + 1), Complex.exp ((θ : ℂ) * Complex.I) *
          chebExpMode (j + 1) r θ = chebExpMode (j + 2) r θ := fun r _ ↦ by
        simp only [chebExpMode, ← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : ∀ r ∈ Finset.range (j + 1), Complex.exp (-(θ : ℂ) * Complex.I) *
          chebExpMode (j + 1) r θ = chebExpMode j r θ := fun r _ ↦ by
        simp only [chebExpMode, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hc, ih (j + 1) (by omega), ih j (by omega), add_mul, Finset.mul_sum, Finset.mul_sum,
        Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
        Finset.sum_range_succ (f := fun r ↦ chebExpMode j r θ) j,
        Finset.sum_range_succ (f := fun r ↦ chebExpMode (j + 2) r θ) (j + 1),
        show chebExpMode j j θ = chebExpMode (j + 2) (j + 1) θ by
          simp only [chebExpMode]; congr 2; push_cast; ring]; ring

/-- **Uniform derivative bound for trigonometric Chebyshev polynomials**: for every `k : ℕ`,
there exists `C ≥ 0` independent of `j` and `θ` with
`|iteratedDeriv k (chebUCos j) θ| ≤ C * j ^ (k + 1)`. -/
theorem norm_iteratedDeriv_chebUCos_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (θ : ℝ), 1 ≤ j →
      |iteratedDeriv k (chebUCos j) θ| ≤ C * (j : ℝ) ^ (k + 1) := by
  refine ⟨1, zero_le_one, fun j θ _ ↦ ?_⟩
  have hf_sum : (fun t : ℝ ↦ (chebUCos j t : ℂ)) = ∑ r ∈ Finset.range j, chebExpMode j r :=
    funext fun t ↦ by rw [chebUCos_ofReal_eq_sum j t, Finset.sum_apply]
  have hf_cd (r : ℕ) : ContDiff ℝ ⊤ (chebExpMode j r) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← iteratedDeriv_ofReal_comp k (contDiff_chebUCos j),
    hf_sum, iteratedDeriv_sum fun r _ ↦ ((hf_cd r).of_le (mod_cast le_top)).contDiffAt]
  have hterm : ∀ r ∈ Finset.range j, ‖iteratedDeriv k (chebExpMode j r) θ‖ ≤ (j : ℝ) ^ k := by
    intro r hr
    rw [show chebExpMode j r = fun t : ℝ ↦ Complex.exp ((Complex.I *
        (((j : ℤ) - 1 - 2 * (r : ℤ) : ℤ) : ℂ)) * (t : ℂ)) from rfl,
      iteratedDeriv_cexp_real_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_intCast, norm_exp_I_int, mul_one]
    have hr1 : (r : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Finset.mem_range.1 hr
    have habs : |(j : ℝ) - 1 - 2 * (r : ℝ)| ≤ (j : ℝ) :=
      abs_le.2 ⟨by linarith [Nat.cast_nonneg (α := ℝ) r], by linarith⟩
    exact pow_le_pow_left₀ (abs_nonneg _) (by push_cast; exact habs) k
  exact (norm_sum_le _ _).trans <| (Finset.sum_le_card_nsmul _ _ _ hterm).trans_eq <| by
    rw [Finset.card_range, nsmul_eq_mul, pow_succ']; ring

end ChebyshevTrig

/-! ### 2. Periodic Sine Difference Quotient on `UnitAddTorus (ι ⊕ Unit)` -/

section PeriodicLift
variable {ι : Type*}

/-- Embed `(φ, θ) ∈ UnitAddTorus ι × ℝ` into `UnitAddTorus (ι ⊕ Unit)` (`2π`-periodic in `θ`). -/
def embedTorusAngle (φ : UnitAddTorus ι) (θ : ℝ) : UnitAddTorus (ι ⊕ Unit) :=
  Sum.elim φ fun _ ↦ ((θ / (2 * Real.pi) : ℝ) : UnitAddCircle)

theorem embedTorusAngle_def (φ : UnitAddTorus ι) : embedTorusAngle φ =
    fun θ ↦ Sum.elim φ fun _ ↦ ((θ / (2 * Real.pi) : ℝ) : UnitAddCircle) := by rfl

@[simp, grind =] theorem embedTorusAngle_apply_inl (φ : UnitAddTorus ι) (θ : ℝ) (i : ι) :
    embedTorusAngle φ θ (.inl i) = φ i := by rfl

@[simp, grind =] theorem embedTorusAngle_apply_inr (φ : UnitAddTorus ι) (θ : ℝ) :
    embedTorusAngle φ θ (.inr ()) = ((θ / (2 * Real.pi) : ℝ) : UnitAddCircle) := by rfl

/-- `embedTorusAngle` is `2 * π`-periodic in `θ`. -/
theorem embedTorusAngle_add_two_pi (φ : UnitAddTorus ι) (θ : ℝ) :
    embedTorusAngle φ (θ + 2 * Real.pi) = embedTorusAngle φ θ := by
  ext a; rcases a with i | ⟨⟩; · rfl
  rw [embedTorusAngle_apply_inr, embedTorusAngle_apply_inr, add_div,
    div_self (by positivity : 2 * Real.pi ≠ 0), QuotientAddGroup.eq_iff_sub_mem]; simp

/-- Multivariate Fourier character evaluated at `embedTorusAngle φ θ`. -/
theorem mFourier_embedTorusAngle [Fintype ι] (p : ι ⊕ Unit → ℤ) (φ : UnitAddTorus ι) (θ : ℝ) :
    mFourier p (embedTorusAngle φ θ) = mFourier (fun i ↦ p (.inl i)) φ *
      Complex.exp (Complex.I * (p (.inr ()) : ℂ) * (θ : ℂ)) := by
  rw [mFourier, ContinuousMap.coe_mk, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit),
    show (default : Unit) = () from rfl]
  simp only [embedTorusAngle_apply_inl, embedTorusAngle_apply_inr, mFourier,
    ContinuousMap.coe_mk, fourier_coe_apply]
  congr 2; have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast; field_simp [hpi]

/-- Evaluation of `sobolevRep f.val` along `embedTorusAngle φ θ`. -/
def periodicSpaceLift [Fintype ι] {s : ℝ} (f : FracSobolev (ι ⊕ Unit) s) (φ : UnitAddTorus ι)
    (θ : ℝ) : ℂ := sobolevRep f.val (embedTorusAngle φ θ)

theorem periodicSpaceLift_def [Fintype ι] {s : ℝ} (f : FracSobolev (ι ⊕ Unit) s)
    (φ : UnitAddTorus ι) :
    periodicSpaceLift f φ = fun θ ↦ sobolevRep f.val (embedTorusAngle φ θ) := by rfl

@[simp, grind =] theorem periodicSpaceLift_apply [Fintype ι] {s : ℝ}
    (f : FracSobolev (ι ⊕ Unit) s) (φ : UnitAddTorus ι) (θ : ℝ) :
    periodicSpaceLift f φ θ = sobolevRep f.val (embedTorusAngle φ θ) := by rfl

/-- `periodicSpaceLift f φ` is `2 * π`-periodic in `θ`. -/
theorem periodicSpaceLift_add_two_pi [Fintype ι] {s : ℝ} (f : FracSobolev (ι ⊕ Unit) s)
    (φ : UnitAddTorus ι) (θ : ℝ) :
    periodicSpaceLift f φ (θ + 2 * Real.pi) = periodicSpaceLift f φ θ := by
  simp only [periodicSpaceLift_apply, embedTorusAngle_add_two_pi]

/-- Supercritical `C^k` regularity of `θ ↦ periodicSpaceLift f φ θ`. -/
theorem contDiff_periodicSpaceLift [Fintype ι] {s : ℝ} {k : ℕ}
    (hs : (k : ℝ) + ((Fintype.card ι : ℝ) + 1) / 2 < s) (f : FracSobolev (ι ⊕ Unit) s)
    (φ : UnitAddTorus ι) : ContDiff ℝ k (periodicSpaceLift f φ) := by
  have hlift := contDiff_sobolevRep_lift (k := k) (by simpa [Fintype.card_sum]) f.mem
  obtain ⟨x, hx⟩ := TauCeti.UnitAddTorus.surjective_coe (d := ι ⊕ Unit)
    (Sum.elim φ fun _ : Unit ↦ (0 : UnitAddCircle))
  let path : ℝ → (ι ⊕ Unit → ℝ) := fun θ ↦ Sum.elim (fun i ↦ x (.inl i)) fun _ ↦ θ / (2 * Real.pi)
  have hpath : ContDiff ℝ ⊤ path := contDiff_pi.2 fun a ↦ by
    rcases a with i | ⟨⟩ <;> [exact contDiff_const; exact contDiff_id.div_const (2 * Real.pi)]
  have hcomp : periodicSpaceLift f φ =
      (fun y : ι ⊕ Unit → ℝ ↦ sobolevRep f.val fun a ↦ (y a : UnitAddCircle)) ∘ path := by
    ext θ; simp only [Function.comp_apply, periodicSpaceLift_apply]; congr 1
    ext a; rcases a with i | ⟨⟩; exacts [(congr_fun hx (.inl i)).symm, rfl]
  rw [hcomp]; exact hlift.comp (hpath.of_le (mod_cast le_top))

private def freqEquiv (ι : Type*) : (ι → ℤ) × ℤ ≃ (ι ⊕ Unit → ℤ) where
  toFun p := Sum.elim p.1 fun _ ↦ p.2
  invFun q := (fun i ↦ q (.inl i), q (.inr ()))
  left_inv _ := by ext <;> rfl
  right_inv q := by ext a; rcases a with i | ⟨⟩ <;> rfl

private theorem summable_freqEquiv_mFourier [Fintype ι] {s : ℝ} {k : ℕ}
    (hs : ((Fintype.card ι : ℝ) + 1) / 2 + k < s) (f : FracSobolev (ι ⊕ Unit) s) :
    Summable fun p : (ι → ℤ) × ℤ ↦
      (1 + ‖freqEquiv ι p‖) ^ k * ‖mFourierCoeff f.val (freqEquiv ι p)‖ :=
  (freqEquiv ι).summable_iff.2 <| summable_one_add_norm_pow_mul_norm_mFourierCoeff (k := k)
    (by simp only [Fintype.card_sum, Fintype.card_unit]; push_cast; linarith) f.mem

private theorem periodicSpaceLift_eq_tsum [Fintype ι] {s : ℝ} (f : FracSobolev (ι ⊕ Unit) s)
    (φ : UnitAddTorus ι) (t : ℝ) :
    periodicSpaceLift f φ t = ∑' p : (ι → ℤ) × ℤ, mFourierCoeff f.val (Sum.elim p.1 fun _ ↦ p.2) *
      mFourier p.1 φ * Complex.exp (Complex.I * (p.2 : ℂ) * (t : ℂ)) := by
  rw [periodicSpaceLift_apply, sobolevRep_apply, ← (freqEquiv ι).tsum_eq]
  exact tsum_congr fun p ↦ by
    simp only [freqEquiv, Equiv.coe_fn_mk, mFourier_embedTorusAngle, Sum.elim_inl, Sum.elim_inr]
    ring

/-- Termwise derivative formula for `periodicSpaceLift f φ` when `(card ι + 1)/2 + 1 < s`. -/
theorem deriv_periodicSpaceLift [Fintype ι] {s : ℝ}
    (hs : ((Fintype.card ι : ℝ) + 1) / 2 + 1 < s) (f : FracSobolev (ι ⊕ Unit) s)
    (φ : UnitAddTorus ι) (θ : ℝ) :
    deriv (periodicSpaceLift f φ) θ = ∑' p : (ι → ℤ) × ℤ, Complex.I * (p.2 : ℂ) *
      mFourierCoeff f.val (Sum.elim p.1 fun _ ↦ p.2) * mFourier p.1 φ *
        Complex.exp (Complex.I * (p.2 : ℂ) * (θ : ℂ)) := by
  have hsum := summable_freqEquiv_mFourier (k := 1) (by push_cast; exact hs) f
  let g : (ι → ℤ) × ℤ → ℝ → ℂ := fun p t ↦ mFourierCoeff f.val (Sum.elim p.1 fun _ ↦ p.2) *
    mFourier p.1 φ * Complex.exp (Complex.I * (p.2 : ℂ) * (t : ℂ))
  have hderiv (p : (ι → ℤ) × ℤ) (t : ℝ) : HasDerivAt (g p) (Complex.I * (p.2 : ℂ) * g p t) t := by
    simpa [g, mul_assoc, mul_comm, mul_left_comm] using
      ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (p.2 : ℂ))).cexp.const_mul
        (mFourierCoeff f.val (Sum.elim p.1 fun _ ↦ p.2) * mFourier p.1 φ)
  have hbd (p : (ι → ℤ) × ℤ) (t : ℝ) :
      ‖deriv (g p) t‖ ≤ (1 + ‖freqEquiv ι p‖) ^ 1 * ‖mFourierCoeff f.val (freqEquiv ι p)‖ := by
    rw [(hderiv p t).deriv, pow_one]
    have hp := norm_le_pi_norm (freqEquiv ι p) (.inr ())
    simp only [freqEquiv, Equiv.coe_fn_mk, Sum.elim_inr, Int.norm_eq_abs] at hp
    simp only [g, freqEquiv, Equiv.coe_fn_mk, norm_mul, Complex.norm_I, Complex.norm_intCast,
      one_mul, norm_mFourier_apply, mul_one, norm_exp_I_int]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hg0 : Summable fun p ↦ g p 0 := (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun p ↦ by
      simp only [g, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, norm_mul,
        norm_mFourier_apply, pow_one]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg (freqEquiv ι p)]))
    hsum).of_norm
  rw [funext (periodicSpaceLift_eq_tsum f φ),
    deriv_tsum_apply hsum (fun p t ↦ (hderiv p t).differentiableAt) hbd hg0 θ]
  refine tsum_congr fun p ↦ ?_; rw [(hderiv p θ).deriv]; dsimp only [g]; ring
end PeriodicLift

section SinDiffQuotSymbolDefs
variable {ι : Type*}

private theorem natAbs_cast_eq_abs (j : ℤ) : (j.natAbs : ℝ) = |(j : ℝ)| := by
  rcases le_total 0 j with h | h
  · rw [abs_of_nonneg (by exact_mod_cast h), ← Int.cast_natCast, Int.natAbs_of_nonneg h]
  · rw [abs_of_nonpos (by exact_mod_cast h), ← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos h,
      Int.cast_neg]

private theorem sgn_mul_natAbs_real {j : ℤ} (hj : j ≠ 0) :
    (j : ℝ) / |(j : ℝ)| * (j.natAbs : ℝ) = (j : ℝ) := by
  rw [natAbs_cast_eq_abs]; field_simp [(abs_pos.2 (Int.cast_ne_zero (α := ℝ).2 hj)).ne']

private theorem norm_sgn_div_abs {j : ℤ} (hj : j ≠ 0) : ‖((j : ℝ) / |(j : ℝ)| : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_abs, div_self (abs_pos.2 (Int.cast_ne_zero (α := ℝ).2 hj)).ne']

private def chebExpFactor (m : ℕ) (j : ℤ) (α : ℝ) : ℂ :=
  ∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) * (Complex.I * (j : ℂ) / 2) ^ i *
    ((2⁻¹ : ℝ) ^ (m - i) * iteratedDeriv (m - i) (chebUCos j.natAbs) α : ℝ)

private theorem norm_chebExpFactor_le (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (j : ℤ) (α : ℝ), j ≠ 0 →
      ‖chebExpFactor m j α‖ ≤ B * |(j : ℝ)| ^ (m + 1) := by
  choose C hC0 hC using norm_iteratedDeriv_chebUCos_le
  refine ⟨∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (2⁻¹ : ℝ) ^ m * C (m - i),
    Finset.sum_nonneg fun i _ ↦ (by have := hC0 (m - i); positivity),
    fun j α hj ↦ (norm_sum_le _ _).trans ?_⟩
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_le : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  simp only [norm_mul, norm_pow, Complex.norm_natCast, norm_div, Complex.norm_ofNat,
    Complex.norm_I, one_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
  have hci := hC (m - i) j.natAbs α (Int.natAbs_pos.2 hj); rw [natAbs_cast_eq_abs] at hci
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hci (by positivity))
    (by positivity)).trans_eq ?_
  rw [div_eq_mul_inv, mul_pow, show (m.choose i : ℝ) * (|(j : ℝ)| ^ i * (2⁻¹ : ℝ) ^ i) *
      ((2⁻¹ : ℝ) ^ (m - i) * (C (m - i) * |(j : ℝ)| ^ (m - i + 1))) = (m.choose i : ℝ) *
      ((2⁻¹ : ℝ) ^ i * (2⁻¹ : ℝ) ^ (m - i)) * C (m - i) *
      (|(j : ℝ)| ^ i * |(j : ℝ)| ^ (m - i + 1)) by ring,
    ← pow_add, Nat.add_sub_of_le hi_le, ← pow_add, show i + (m - i + 1) = m + 1 by omega]

/-- Fourier multiplier symbol of the `k`-th `θ`-derivative of `sinDiffQuot` along `y = θ + η`. -/
def sinDiffQuotSymbol (k : ℕ) (η : ℝ) (p : ι ⊕ Unit → ℤ) : ℂ :=
  if p (.inr ()) = 0 then 0 else 2 * Complex.I * ((p (.inr ()) : ℝ) / |(p (.inr ()) : ℝ)| : ℂ) *
    Complex.exp (Complex.I * (p (.inr ()) : ℂ) * (η : ℂ) / 2) * ∑ i ∈ Finset.range (k + 1),
      (Nat.choose k i : ℂ) * (Complex.I * (p (.inr ()) : ℂ) / 2) ^ i * ((2⁻¹ : ℝ) ^ (k - i) *
        iteratedDeriv (k - i) (chebUCos (p (.inr ())).natAbs) (-(η / 2)) : ℝ)

theorem sinDiffQuotSymbol_def (k : ℕ) (η : ℝ) : sinDiffQuotSymbol (ι := ι) k η = fun p ↦
    if p (.inr ()) = 0 then 0 else 2 * Complex.I * ((p (.inr ()) : ℝ) / |(p (.inr ()) : ℝ)| : ℂ) *
      Complex.exp (Complex.I * (p (.inr ()) : ℂ) * (η : ℂ) / 2) * ∑ i ∈ Finset.range (k + 1),
        (Nat.choose k i : ℂ) * (Complex.I * (p (.inr ()) : ℂ) / 2) ^ i * ((2⁻¹ : ℝ) ^ (k - i) *
          iteratedDeriv (k - i) (chebUCos (p (.inr ())).natAbs) (-(η / 2)) : ℝ) := by rfl

@[simp, grind =] theorem sinDiffQuotSymbol_apply (k : ℕ) (η : ℝ) (p : ι ⊕ Unit → ℤ) :
    sinDiffQuotSymbol k η p = if p (.inr ()) = 0 then 0 else
      2 * Complex.I * ((p (.inr ()) : ℝ) / |(p (.inr ()) : ℝ)| : ℂ) *
        Complex.exp (Complex.I * (p (.inr ()) : ℂ) * (η : ℂ) / 2) * ∑ i ∈ Finset.range (k + 1),
          (Nat.choose k i : ℂ) * (Complex.I * (p (.inr ()) : ℂ) / 2) ^ i * ((2⁻¹ : ℝ) ^ (k - i) *
            iteratedDeriv (k - i) (chebUCos (p (.inr ())).natAbs) (-(η / 2)) : ℝ) := by rfl

/-- Diagonal `k = 0, η = 0` symbol equals `2 * I * p (.inr ())`. -/
theorem sinDiffQuotSymbol_zero_angle (p : ι ⊕ Unit → ℤ) :
    sinDiffQuotSymbol 0 0 p = 2 * Complex.I * (p (.inr ()) : ℂ) := by
  by_cases hp : p (.inr ()) = 0; · simp [sinDiffQuotSymbol_apply, hp]
  simp only [sinDiffQuotSymbol_apply, hp, ↓reduceIte, Complex.ofReal_zero, mul_zero, zero_div,
    Complex.exp_zero, mul_one, zero_add, Finset.range_one, Finset.sum_singleton, tsub_zero,
    Nat.choose_self, Nat.cast_one, pow_zero, one_mul, iteratedDeriv_zero, neg_zero,
    chebUCos_zero_angle]
  have hjc : ((p (.inr ()) : ℝ) / |(p (.inr ()) : ℝ)| : ℂ) * ((p (.inr ())).natAbs : ℂ) =
      (p (.inr ()) : ℂ) := by exact_mod_cast sgn_mul_natAbs_real hp
  linear_combination (2 * Complex.I) * hjc

/-- Uniform symbol bound `‖sinDiffQuotSymbol k η p‖ ≤ C * |p (.inr ())| ^ (k + 1)`. -/
theorem exists_norm_sinDiffQuotSymbol_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : ℝ) (p : ι ⊕ Unit → ℤ),
      ‖sinDiffQuotSymbol k η p‖ ≤ C * |(p (.inr ()) : ℝ)| ^ (k + 1) := by
  obtain ⟨B, hB0, hB⟩ := norm_chebExpFactor_le k
  refine ⟨2 * B, by positivity, fun η p ↦ ?_⟩
  by_cases hp : p (.inr ()) = 0; · simp [sinDiffQuotSymbol_apply, hp]
  rw [sinDiffQuotSymbol_apply, ite_eq_right_iff.2 (fun h ↦ absurd h hp),
    show (∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℂ) *
      (Complex.I * (p (.inr ()) : ℂ) / 2) ^ i * ((2⁻¹ : ℝ) ^ (k - i) *
      iteratedDeriv (k - i) (chebUCos (p (.inr ())).natAbs) (-(η / 2)) : ℝ)) =
      chebExpFactor k (p (.inr ())) (-(η / 2)) from rfl,
    norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    norm_sgn_div_abs hp, show Complex.I * (p (.inr ()) : ℂ) * (η : ℂ) / 2 =
      Complex.I * (p (.inr ()) : ℂ) * ((η / 2 : ℝ) : ℂ) by push_cast; ring,
    norm_exp_I_int, mul_one, mul_one]
  exact (mul_le_mul_of_nonneg_left (hB (p (.inr ())) (-(η / 2)) hp) (by norm_num)).trans_eq
    (by ring)
end SinDiffQuotSymbolDefs

section SinDiffQuotKernel
variable {ι : Type*} [Fintype ι]

/-- Periodic sine difference-quotient kernel on `UnitAddTorus (ι ⊕ Unit)`, using `±2 * ∂_θ f`
along `sin ((η - θ) / 2) = 0`. -/
def sinDiffQuot {s : ℝ} (f : FracSobolev (ι ⊕ Unit) s) (φ : UnitAddTorus ι) (θ η : ℝ) : ℂ :=
  if Real.sin ((η - θ) / 2) = 0 then (if 0 ≤ Real.cos ((η - θ) / 2) then (2 : ℂ) else (-2 : ℂ)) *
    deriv (fun u ↦ periodicSpaceLift f φ u) θ
  else (periodicSpaceLift f φ η - periodicSpaceLift f φ θ) / (Real.sin ((η - θ) / 2) : ℂ)

theorem sinDiffQuot_def {s : ℝ} (f : FracSobolev (ι ⊕ Unit) s) (φ : UnitAddTorus ι) (θ η : ℝ) :
    sinDiffQuot f φ θ η = if Real.sin ((η - θ) / 2) = 0 then
      (if 0 ≤ Real.cos ((η - θ) / 2) then (2 : ℂ) else (-2 : ℂ)) *
        deriv (fun u ↦ periodicSpaceLift f φ u) θ
    else (periodicSpaceLift f φ η - periodicSpaceLift f φ θ) /
      (Real.sin ((η - θ) / 2) : ℂ) := by rfl

@[simp, grind =] theorem sinDiffQuot_apply {s : ℝ} (f : FracSobolev (ι ⊕ Unit) s)
    (φ : UnitAddTorus ι) (θ η : ℝ) : sinDiffQuot f φ θ η = if Real.sin ((η - θ) / 2) = 0 then
      (if 0 ≤ Real.cos ((η - θ) / 2) then (2 : ℂ) else (-2 : ℂ)) *
        deriv (fun u ↦ periodicSpaceLift f φ u) θ
    else (periodicSpaceLift f φ η - periodicSpaceLift f φ θ) /
      (Real.sin ((η - θ) / 2) : ℂ) := by rfl

/-- Diagonal evaluation `sinDiffQuot f φ θ θ = 2 * deriv (periodicSpaceLift f φ) θ`. -/
theorem sinDiffQuot_self {s : ℝ} (f : FracSobolev (ι ⊕ Unit) s) (φ : UnitAddTorus ι) (θ : ℝ) :
    sinDiffQuot f φ θ θ = 2 * deriv (fun u ↦ periodicSpaceLift f φ u) θ := by
  simp [sinDiffQuot_apply]

/-- Off-diagonal evaluation when `Real.sin ((η - θ) / 2) ≠ 0`. -/
theorem sinDiffQuot_of_sin_ne_zero {s : ℝ} (f : FracSobolev (ι ⊕ Unit) s) (φ : UnitAddTorus ι)
    {θ η : ℝ} (hsin : Real.sin ((η - θ) / 2) ≠ 0) : sinDiffQuot f φ θ η =
    (periodicSpaceLift f φ η - periodicSpaceLift f φ θ) / (Real.sin ((η - θ) / 2) : ℂ) := by
  simp [sinDiffQuot_apply, hsin]

private theorem sgn_mul_chebUCos_mul_sin (j : ℤ) (α : ℝ) :
    (if j = 0 then (0 : ℝ) else (j : ℝ) / |(j : ℝ)| * chebUCos j.natAbs α * Real.sin α) =
      Real.sin ((j : ℝ) * α) := by
  by_cases hj0 : j = 0; · subst hj0; simp
  simp only [hj0, ↓reduceIte, mul_assoc, chebUCos_mul_sin, ← natAbs_cast_eq_abs]
  rcases lt_or_gt_of_ne hj0 with h | h
  · rw [show (j.natAbs : ℝ) = -(j : ℝ) from by
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos h.le, Int.cast_neg],
      neg_mul, Real.sin_neg]
    field_simp [(Int.cast_ne_zero (α := ℝ).2 hj0)]
  · rw [show (j.natAbs : ℝ) = (j : ℝ) from by rw [← Int.cast_natCast, Int.natAbs_of_nonneg h.le],
      div_self (by exact_mod_cast h.ne'), one_mul]

private theorem exp_sub_exp_eq_cheb (j : ℤ) {θ η : ℝ} (hsin : Real.sin ((η - θ) / 2) ≠ 0) :
    (Complex.exp (Complex.I * (j : ℂ) * (η : ℂ)) -
        Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))) / (Real.sin ((η - θ) / 2) : ℂ) =
      2 * Complex.I * (if j = 0 then 0 else ((j : ℝ) / |(j : ℝ)| : ℂ) *
        Complex.exp (Complex.I * (j : ℂ) * ((θ : ℂ) + (η : ℂ)) / 2) *
        (chebUCos j.natAbs ((θ - η) / 2) : ℂ)) := by
  by_cases hj0 : j = 0; · subst hj0; simp
  simp only [hj0, ↓reduceIte]; let α : ℝ := (η - θ) / 2
  have h1 : Complex.I * (j : ℂ) * (η : ℂ) =
      Complex.I * (j : ℂ) * ((θ : ℂ) + (η : ℂ)) / 2 + ((j : ℝ) * α : ℝ) * Complex.I := by
    dsimp only [α]; push_cast; ring
  have h2 : Complex.I * (j : ℂ) * (θ : ℂ) =
      Complex.I * (j : ℂ) * ((θ : ℂ) + (η : ℂ)) / 2 + (-((j : ℝ) * α) : ℝ) * Complex.I := by
    dsimp only [α]; push_cast; ring
  have htrig : Real.sin ((j : ℝ) * α) =
      (j : ℝ) / |(j : ℝ)| * chebUCos j.natAbs ((θ - η) / 2) * Real.sin ((η - θ) / 2) := by
    rw [show (θ - η) / 2 = -((η - θ) / 2) by ring, chebUCos_neg]
    simpa only [hj0, ↓reduceIte, α] using (sgn_mul_chebUCos_mul_sin j α).symm
  have hdiv : (Real.sin ((j : ℝ) * α) : ℂ) / (Real.sin ((η - θ) / 2) : ℂ) =
      ((j : ℝ) / |(j : ℝ)| : ℂ) * (chebUCos j.natAbs ((θ - η) / 2) : ℂ) := by
    rw [← Complex.ofReal_div, htrig, mul_div_cancel_right₀ _ hsin, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_intCast]
  rw [h1, h2, Complex.exp_add, Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← mul_sub,
    show (Complex.cos ↑((j : ℝ) * α) + Complex.sin ↑((j : ℝ) * α) * Complex.I) -
      (Complex.cos ↑((j : ℝ) * α) + -Complex.sin ↑((j : ℝ) * α) * Complex.I) =
      2 * Complex.I * (Real.sin ((j : ℝ) * α) : ℂ) by rw [Complex.ofReal_sin]; ring,
    mul_div_assoc (Complex.exp _) _ (Real.sin ((η - θ) / 2) : ℂ),
    mul_div_assoc (2 * Complex.I) _ (Real.sin ((η - θ) / 2) : ℂ), hdiv]; ring

private theorem deriv_exp_eq_cheb (j : ℤ) {θ η : ℝ} (hsin : Real.sin ((η - θ) / 2) = 0) :
    (if 0 ≤ Real.cos ((η - θ) / 2) then (2 : ℂ) else (-2 : ℂ)) *
        (Complex.I * (j : ℂ) * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))) =
      2 * Complex.I * (if j = 0 then 0 else ((j : ℝ) / |(j : ℝ)| : ℂ) *
        Complex.exp (Complex.I * (j : ℂ) * ((θ : ℂ) + (η : ℂ)) / 2) *
        (chebUCos j.natAbs ((θ - η) / 2) : ℂ)) := by
  by_cases hj0 : j = 0; · subst hj0; simp
  simp only [hj0, ↓reduceIte]; obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hsin
  have hη : η = θ + 2 * (m : ℝ) * Real.pi := by linarith
  have hexp : Complex.exp (Complex.I * (j : ℂ) * ((θ : ℂ) + (η : ℂ)) / 2) =
      Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) * (-1 : ℂ) ^ (j * m) := by
    have hpi : Complex.exp (((j * m : ℤ) : ℝ) * Real.pi * Complex.I) = (-1 : ℂ) ^ (j * m) := by
      rw [show (((j * m : ℤ) : ℝ) * Real.pi : ℂ) * Complex.I =
          (((j * m : ℤ) * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.sin_int_mul_pi, Real.cos_int_mul_pi]
      simp
    rw [← hpi, ← Complex.exp_add]; congr 1; rw [hη]; push_cast; ring
  have hcheb : chebUCos j.natAbs ((θ - η) / 2) = chebUCos j.natAbs ((m : ℝ) * Real.pi) := by
    rw [show (θ - η) / 2 = -((m : ℝ) * Real.pi) by rw [hη]; ring, chebUCos_neg]
  have hcos : Real.cos ((η - θ) / 2) = (-1 : ℝ) ^ m := by rw [← hm, Real.cos_int_mul_pi]
  have hjc : ((j : ℝ) / |(j : ℝ)| : ℂ) * (j.natAbs : ℂ) = (j : ℂ) := by
    exact_mod_cast sgn_mul_natAbs_real hj0
  rw [hexp, hcheb, hcos]
  rcases Int.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hev : Even (q + q) := ⟨q, rfl⟩
    have hch : chebUCos j.natAbs (((q + q : ℤ) : ℝ) * Real.pi) = (j.natAbs : ℝ) := by
      rw [show ((q + q : ℤ) : ℝ) * Real.pi = 0 + (q : ℝ) * (2 * Real.pi) by push_cast; ring,
        chebUCos_add_int_mul_two_pi, chebUCos_zero_angle]
    rw [hev.neg_one_zpow, ite_eq_left_iff.2 fun h ↦ absurd zero_le_one h,
      (hev.mul_left j).neg_one_zpow, mul_one, hch]
    linear_combination (2 * Complex.I * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))) * hjc.symm
  · have hodd : Odd (2 * q + 1) := ⟨q, rfl⟩
    have hch : chebUCos j.natAbs (((2 * q + 1 : ℤ) : ℝ) * Real.pi) =
        (-1 : ℝ) ^ (j.natAbs - 1) * (j.natAbs : ℝ) := by
      rw [show ((2 * q + 1 : ℤ) : ℝ) * Real.pi = Real.pi + (q : ℝ) * (2 * Real.pi) by
        push_cast; ring, chebUCos_add_int_mul_two_pi, chebUCos_pi]
    have hpow2 : (-1 : ℂ) ^ (j * (2 * q + 1)) = (-1 : ℂ) ^ j := by
      rw [mul_add, mul_one, zpow_add₀ (by norm_num), ((even_two_mul q).mul_left j).neg_one_zpow,
        one_mul]
    have hsign : (-1 : ℂ) ^ j * (-1 : ℂ) ^ (j.natAbs - 1) = -1 := by
      have hz : (-1 : ℂ) ^ j = (-1 : ℂ) ^ j.natAbs := by
        rcases Int.natAbs_eq j with h | h <;> conv_lhs => rw [h]
        · exact zpow_natCast _ _
        · rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
      rw [hz, ← pow_add, show j.natAbs + (j.natAbs - 1) = 2 * (j.natAbs - 1) + 1 by
        have := Int.natAbs_pos.2 hj0; omega, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hodd.neg_one_zpow, ite_eq_right_iff.2 fun h ↦ by norm_num at h, hpow2, hch]
    push_cast
    linear_combination (2 * Complex.I * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) *
      (j.natAbs : ℂ) * ((j : ℝ) / |(j : ℝ)| : ℂ)) * hsign.symm +
      (2 * Complex.I * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))) * hjc

/-- **Chebyshev Fourier series of `sinDiffQuot`**: for `(card ι + 1) / 2 + 1 < s`,
`sinDiffQuot f φ θ η` equals `2 * I` times the Chebyshev–Fourier series over `(ι → ℤ) × ℤ`. -/
theorem sinDiffQuot_eq_tsum {s : ℝ} (hs : ((Fintype.card ι : ℝ) + 1) / 2 + 1 < s)
    (f : FracSobolev (ι ⊕ Unit) s) (φ : UnitAddTorus ι) (θ η : ℝ) :
    sinDiffQuot f φ θ η = 2 * Complex.I * ∑' p : (ι → ℤ) × ℤ, if p.2 = 0 then 0 else
      ((p.2 : ℝ) / |(p.2 : ℝ)| : ℂ) * mFourierCoeff f.val (Sum.elim p.1 fun _ ↦ p.2) *
        Complex.exp (Complex.I * (p.2 : ℂ) * ((θ : ℂ) + (η : ℂ)) / 2) *
        (chebUCos p.2.natAbs ((θ - η) / 2) : ℂ) * mFourier p.1 φ := by
  have hsum_c := summable_freqEquiv_mFourier (k := 0) (by push_cast; linarith) f
  by_cases hsin : Real.sin ((η - θ) / 2) = 0
  · rw [sinDiffQuot_apply, ite_eq_left_iff.2 (fun h ↦ absurd hsin h),
      deriv_periodicSpaceLift hs f φ θ, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_; have hd := deriv_exp_eq_cheb p.2 (θ := θ) (η := η) hsin
    by_cases hp2 : p.2 = 0; · simp [hp2]
    simp only [hp2, ↓reduceIte] at hd ⊢
    linear_combination (mFourierCoeff f.val (Sum.elim p.1 fun _ ↦ p.2) * mFourier p.1 φ) * hd
  · rw [sinDiffQuot_of_sin_ne_zero f φ hsin]
    have hsum_t (t : ℝ) : Summable fun p : (ι → ℤ) × ℤ ↦ mFourierCoeff f.val
        (Sum.elim p.1 fun _ ↦ p.2) * mFourier p.1 φ *
        Complex.exp (Complex.I * (p.2 : ℂ) * (t : ℂ)) :=
      Summable.of_norm (hsum_c.congr fun p ↦ by
        simp only [freqEquiv, Equiv.coe_fn_mk, pow_zero, one_mul, norm_mul, norm_mFourier_apply,
          mul_one, norm_exp_I_int])
    rw [periodicSpaceLift_eq_tsum f φ η, periodicSpaceLift_eq_tsum f φ θ,
      ← (hsum_t η).tsum_sub (hsum_t θ), div_eq_mul_inv, ← tsum_mul_right, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    have he := exp_sub_exp_eq_cheb p.2 hsin; rw [div_eq_mul_inv] at he
    by_cases hp2 : p.2 = 0; · simp [hp2]
    simp only [hp2, ↓reduceIte] at he ⊢
    linear_combination (mFourierCoeff f.val (Sum.elim p.1 fun _ ↦ p.2) * mFourier p.1 φ) * he

private def sinDiffQuotTerm {s : ℝ} (f : FracSobolev (ι ⊕ Unit) s) (φ : UnitAddTorus ι)
    (η : ℝ) (p : (ι → ℤ) × ℤ) (t : ℝ) : ℂ :=
  if p.2 = 0 then 0 else 2 * Complex.I * ((p.2 : ℝ) / |(p.2 : ℝ)| : ℂ) *
    mFourierCoeff f.val (Sum.elim p.1 fun _ ↦ p.2) *
    Complex.exp (Complex.I * (p.2 : ℂ) * ((t : ℂ) + (η : ℂ)) / 2) *
    (chebUCos p.2.natAbs ((t - η) / 2) : ℂ) * mFourier p.1 φ

private theorem sinDiffQuot_eq_tsum_term {s : ℝ} {k : ℕ}
    (hs : ((Fintype.card ι : ℝ) + 1) / 2 + k + 1 < s) (f : FracSobolev (ι ⊕ Unit) s)
    (φ : UnitAddTorus ι) (η : ℝ) :
    (fun t ↦ sinDiffQuot f φ t η) = fun t ↦ ∑' p : (ι → ℤ) × ℤ, sinDiffQuotTerm f φ η p t :=
  funext fun t ↦ by
    rw [sinDiffQuot_eq_tsum (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) f φ t η,
      ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_; by_cases hp2 : p.2 = 0 <;> simp [sinDiffQuotTerm, hp2, mul_assoc]

private theorem termExp_contDiff (j : ℤ) (η : ℝ) :
    ContDiff ℝ ⊤ fun x : ℝ ↦ Complex.exp (Complex.I * (j : ℂ) * ((x : ℂ) + (η : ℂ)) / 2) :=
  ((contDiff_const.mul (Complex.ofRealCLM.contDiff.add contDiff_const)).div_const 2).cexp

private theorem termCheb_contDiff (j : ℤ) (η : ℝ) :
    ContDiff ℝ ⊤ fun x : ℝ ↦ (chebUCos j.natAbs ((x - η) / 2) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp
    ((contDiff_chebUCos j.natAbs).comp ((contDiff_id.sub contDiff_const).div_const 2))

private theorem iteratedDeriv_sinDiffQuotTerm {s : ℝ} (f : FracSobolev (ι ⊕ Unit) s)
    (φ : UnitAddTorus ι) (η : ℝ) (p : (ι → ℤ) × ℤ) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (sinDiffQuotTerm f φ η p) t = if p.2 = 0 then 0 else
      2 * Complex.I * ((p.2 : ℝ) / |(p.2 : ℝ)| : ℂ) *
        mFourierCoeff f.val (Sum.elim p.1 fun _ ↦ p.2) *
        Complex.exp (Complex.I * (p.2 : ℂ) * ((t : ℂ) + (η : ℂ)) / 2) *
        chebExpFactor m p.2 ((t - η) / 2) * mFourier p.1 φ := by
  by_cases hp2 : p.2 = 0
  · rw [show sinDiffQuotTerm f φ η p = 0 from funext fun _ ↦ (by simp [sinDiffQuotTerm, hp2]),
      iteratedDeriv_const_zero]; simp [hp2]
  simp only [hp2, ↓reduceIte]
  let c : ℂ := 2 * Complex.I * ((p.2 : ℝ) / |(p.2 : ℝ)| : ℂ) *
    mFourierCoeff f.val (Sum.elim p.1 fun _ ↦ p.2) * mFourier p.1 φ
  let u : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (p.2 : ℂ) * ((x : ℂ) + (η : ℂ)) / 2)
  let v : ℝ → ℂ := fun x ↦ (chebUCos p.2.natAbs ((x - η) / 2) : ℂ)
  have hu_deriv (i : ℕ) (x : ℝ) :
      iteratedDeriv i u x = (Complex.I * (p.2 : ℂ) / 2) ^ i * u x := by
    have hu_eq : u = fun y : ℝ ↦ Complex.exp (Complex.I * (p.2 : ℂ) * (η : ℂ) / 2) *
        Complex.exp ((Complex.I * (p.2 : ℂ) / 2) * (y : ℂ)) :=
      funext fun y ↦ by simp only [u, ← Complex.exp_add]; congr 1; ring
    rw [hu_eq, iteratedDeriv_const_mul_field, iteratedDeriv_cexp_real_mul]; dsimp only [u]
    rw [mul_left_comm (Complex.exp _) _ _, ← Complex.exp_add]
  have hv_deriv (n : ℕ) (x : ℝ) : iteratedDeriv n v x =
      ((2⁻¹ : ℝ) ^ n * iteratedDeriv n (chebUCos p.2.natAbs) ((x - η) / 2) : ℝ) := by
    rw [show v = fun y : ℝ ↦ ((fun z ↦ chebUCos p.2.natAbs ((z - η) / 2)) y : ℂ) from rfl,
      iteratedDeriv_ofReal_comp n (g := fun z ↦ chebUCos p.2.natAbs ((z - η) / 2))
        ((contDiff_chebUCos p.2.natAbs).comp ((contDiff_id.sub contDiff_const).div_const 2)) x,
      show (fun z : ℝ ↦ chebUCos p.2.natAbs ((z - η) / 2)) =
        fun z : ℝ ↦ chebUCos p.2.natAbs (2⁻¹ * (z + (-η))) from funext fun z ↦ by congr 1; ring,
      congrFun (iteratedDeriv_comp_add_const n (fun z ↦ chebUCos p.2.natAbs (2⁻¹ * z)) (-η)) x,
      congrFun (iteratedDeriv_comp_const_mul
        ((contDiff_chebUCos p.2.natAbs).of_le (mod_cast le_top)) (2⁻¹ : ℝ)) (x + -η),
      show 2⁻¹ * (x + -η) = (x - η) / 2 by ring]
  have hmul := iteratedDeriv_mul (n := m)
    ((termExp_contDiff p.2 η).of_le (mod_cast le_top)).contDiffAt
    ((termCheb_contDiff p.2 η).of_le (mod_cast le_top)).contDiffAt (x := t)
  rw [show sinDiffQuotTerm f φ η p = fun x ↦ c * (u * v) x from funext fun x ↦ by
      simp only [sinDiffQuotTerm, hp2, ↓reduceIte, Pi.mul_apply, c, u, v]; ring,
    iteratedDeriv_const_mul_field, hmul]
  simp only [c, chebExpFactor]; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hu_deriv, hv_deriv]; simp only [u]; ring

private theorem sinDiffQuotTerm_contDiff {s : ℝ} (f : FracSobolev (ι ⊕ Unit) s)
    (φ : UnitAddTorus ι) (η : ℝ) (p : (ι → ℤ) × ℤ) : ContDiff ℝ ⊤ (sinDiffQuotTerm f φ η p) := by
  by_cases hp2 : p.2 = 0
  · rw [show sinDiffQuotTerm f φ η p = 0 from funext fun _ ↦ (by simp [sinDiffQuotTerm, hp2])]
    exact contDiff_const
  rw [show sinDiffQuotTerm f φ η p = fun t : ℝ ↦ (2 * Complex.I * ((p.2 : ℝ) / |(p.2 : ℝ)| : ℂ) *
      mFourierCoeff f.val (Sum.elim p.1 fun _ ↦ p.2) *
      Complex.exp (Complex.I * (p.2 : ℂ) * ((t : ℂ) + (η : ℂ)) / 2) *
      (chebUCos p.2.natAbs ((t - η) / 2) : ℂ) * mFourier p.1 φ) from
    funext fun t ↦ (by simp [sinDiffQuotTerm, hp2])]
  exact ((contDiff_const.mul (termExp_contDiff p.2 η)).mul (termCheb_contDiff p.2 η)).mul
    contDiff_const

private theorem exists_sinDiffQuot_deriv_bound {s : ℝ} {k : ℕ}
    (hs : ((Fintype.card ι : ℝ) + 1) / 2 + k + 1 < s) (f : FracSobolev (ι ⊕ Unit) s)
    (φ : UnitAddTorus ι) (η : ℝ) :
    ∃ v : ℕ → (ι → ℤ) × ℤ → ℝ, (∀ m ≤ k, Summable (v m)) ∧
      (∀ (m : ℕ) (p : (ι → ℤ) × ℤ) (t : ℝ), m ≤ k →
        ‖iteratedFDeriv ℝ m (sinDiffQuotTerm f φ η p) t‖ ≤ v m p) := by
  have hsum_p := summable_freqEquiv_mFourier (k := k + 1) (by push_cast; linarith) f
  choose B hB0 hB using norm_chebExpFactor_le
  refine ⟨fun m p ↦ 2 * B m * ((1 + ‖Sum.elim p.1 fun _ : Unit ↦ p.2‖) ^ (k + 1) *
      ‖mFourierCoeff f.val (Sum.elim p.1 fun _ ↦ p.2)‖),
    fun m _ ↦ hsum_p.mul_left _, fun m p t hm ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_sinDiffQuotTerm]
  by_cases hp2 : p.2 = 0
  · simp only [hp2, ↓reduceIte, norm_zero]
    have hm0 := hB0 m; have hn := norm_nonneg (Sum.elim p.1 fun _ : Unit ↦ (0 : ℤ)); positivity
  simp only [hp2, ↓reduceIte, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    norm_mFourier_apply, norm_sgn_div_abs hp2, show Complex.I * (p.2 : ℂ) * ((t : ℂ) +
      (η : ℂ)) / 2 = Complex.I * (p.2 : ℂ) * (((t + η) / 2 : ℝ) : ℂ) by push_cast; ring,
    norm_exp_I_int, mul_one]
  have h1 := norm_le_pi_norm (Sum.elim p.1 fun _ : Unit ↦ p.2) (.inr ())
  rw [Sum.elim_inr, Int.norm_eq_abs] at h1
  have hpow : |(p.2 : ℝ)| ^ (m + 1) ≤ (1 + ‖Sum.elim p.1 fun _ : Unit ↦ p.2‖) ^ (k + 1) :=
    (pow_le_pow_left₀ (abs_nonneg _) (by linarith) (m + 1)).trans (pow_le_pow_right₀
      (by linarith [norm_nonneg (Sum.elim p.1 fun _ : Unit ↦ p.2)]) (Nat.succ_le_succ hm))
  exact (mul_le_mul_of_nonneg_left ((hB m p.2 ((t - η) / 2) hp2).trans
    (mul_le_mul_of_nonneg_left hpow (hB0 m))) (by positivity)).trans_eq (by ring)

/-- `C^k` regularity of `θ ↦ sinDiffQuot f φ θ η` when `(card ι + 1)/2 + k + 1 < s`. -/
theorem contDiff_sinDiffQuot {s : ℝ} {k : ℕ}
    (hs : ((Fintype.card ι : ℝ) + 1) / 2 + k + 1 < s) (f : FracSobolev (ι ⊕ Unit) s)
    (φ : UnitAddTorus ι) (η : ℝ) : ContDiff ℝ k (fun θ ↦ sinDiffQuot f φ θ η) := by
  rw [sinDiffQuot_eq_tsum_term hs f φ η]
  obtain ⟨v, hv_sum, hv_bd⟩ := exists_sinDiffQuot_deriv_bound hs f φ η
  exact contDiff_tsum (N := (k : ℕ∞)) (fun p ↦ (sinDiffQuotTerm_contDiff f φ η p).of_le
    (mod_cast le_top)) (fun m hm ↦ hv_sum m (WithTop.coe_le_coe.1 hm))
    fun m p t hm ↦ hv_bd m p t (WithTop.coe_le_coe.1 hm)

/-- Termwise `k`-th `θ`-derivative of `sinDiffQuot f φ θ y`. -/
theorem iteratedDeriv_sinDiffQuot {s : ℝ} {k : ℕ}
    (hs : ((Fintype.card ι : ℝ) + 1) / 2 + k + 1 < s) (f : FracSobolev (ι ⊕ Unit) s)
    (φ : UnitAddTorus ι) (θ y : ℝ) :
    iteratedDeriv k (fun t ↦ sinDiffQuot f φ t y) θ = ∑' p : (ι → ℤ) × ℤ, if p.2 = 0 then 0 else
      2 * Complex.I * ((p.2 : ℝ) / |(p.2 : ℝ)| : ℂ) *
        mFourierCoeff f.val (Sum.elim p.1 fun _ ↦ p.2) *
        Complex.exp (Complex.I * (p.2 : ℂ) * ((θ : ℂ) + (y : ℂ)) / 2) *
        (∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℂ) * (Complex.I * (p.2 : ℂ) / 2) ^ i *
          ((2⁻¹ : ℝ) ^ (k - i) *
            iteratedDeriv (k - i) (chebUCos p.2.natAbs) ((θ - y) / 2) : ℝ)) *
        mFourier p.1 φ := by
  obtain ⟨v, hv_sum, hv_bd⟩ := exists_sinDiffQuot_deriv_bound hs f φ y
  have hf_sum := iteratedFDeriv_tsum_apply (N := (k : ℕ∞))
    (fun p ↦ (sinDiffQuotTerm_contDiff f φ y p).of_le (mod_cast le_top))
    (fun m hm ↦ hv_sum m (WithTop.coe_le_coe.1 hm))
    (fun m p t hm ↦ hv_bd m p t (WithTop.coe_le_coe.1 hm)) (le_refl (k : ℕ∞)) θ
  let e := (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℂ).symm.toContinuousLinearEquiv
  rw [sinDiffQuot_eq_tsum_term hs f φ y, iteratedDeriv_eq_equiv_comp, Function.comp_apply, hf_sum]
  change e (∑' p, iteratedFDeriv ℝ k (sinDiffQuotTerm f φ y p) θ) = _
  rw [e.map_tsum]; refine tsum_congr fun p ↦ ?_
  change (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℂ).symm
      (iteratedFDeriv ℝ k (sinDiffQuotTerm f φ y p) θ) = _
  rw [← Function.comp_apply (f := ⇑(ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℂ).symm),
    ← iteratedDeriv_eq_equiv_comp, iteratedDeriv_sinDiffQuotTerm]; rfl

/-- Dominance `|p (.inr ())| ^ n ≤ torusBracketSq p ^ (n / 2)` on `ι ⊕ Unit → ℤ`. -/
theorem abs_inr_pow_le_torusBracketSq_rpow (n : ℕ) (p : ι ⊕ Unit → ℤ) :
    |(p (.inr ()) : ℝ)| ^ n ≤ torusBracketSq p ^ ((n : ℝ) / 2) := by
  have hsq : |(p (.inr ()) : ℝ)| ^ 2 ≤ torusBracketSq p := by
    rw [torusBracketSq_apply, sq_abs]
    linarith [Finset.single_le_sum (f := fun a : ι ⊕ Unit ↦ (p a : ℝ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (.inr () : ι ⊕ Unit))]
  calc |(p (.inr ()) : ℝ)| ^ n
      ≤ (torusBracketSq p ^ (1 / 2 : ℝ)) ^ n := pow_le_pow_left₀ (abs_nonneg _)
        (by rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le hsq) n
    _ = torusBracketSq p ^ ((n : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (torusBracketSq_pos p).le]; ring_nf

/-- Torus-bracket symbol bound for `sinDiffQuotSymbol`. -/
theorem sinDiffQuotSymbol_le_torusBracketSq (k : ℕ) (r : ℝ) (η : ℝ) (p : ι ⊕ Unit → ℤ) :
    ‖sinDiffQuotSymbol k η p‖ ≤ (exists_norm_sinDiffQuotSymbol_le (ι := ι) k).choose *
      torusBracketSq p ^ ((r + (k : ℝ) + 1 - r) / 2) := by
  obtain ⟨hC0, hC⟩ := (exists_norm_sinDiffQuotSymbol_le (ι := ι) k).choose_spec
  refine (hC η p).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  rw [show r + (k : ℝ) + 1 - r = ((k + 1 : ℕ) : ℝ) by push_cast; ring]
  exact abs_inr_pow_le_torusBracketSq_rpow (k + 1) p

/-- Explicit Fourier coefficient of the `k`-th shifted `sinDiffQuot` slice. -/
def sinDiffQuotCoeff {s : ℝ} (k : ℕ) (f : FracSobolev (ι ⊕ Unit) s) (η : ℝ)
    (p : ι ⊕ Unit → ℤ) : ℂ := sinDiffQuotSymbol k η p * mFourierCoeff f.val p

theorem sinDiffQuotCoeff_def {s : ℝ} (k : ℕ) (f : FracSobolev (ι ⊕ Unit) s) (η : ℝ) :
    sinDiffQuotCoeff k f η = fun p ↦ sinDiffQuotSymbol k η p * mFourierCoeff f.val p := by rfl

@[simp, grind =] theorem sinDiffQuotCoeff_apply {s : ℝ} (k : ℕ) (f : FracSobolev (ι ⊕ Unit) s)
    (η : ℝ) (p : ι ⊕ Unit → ℤ) :
    sinDiffQuotCoeff k f η p = sinDiffQuotSymbol k η p * mFourierCoeff f.val p := by rfl

/-- Uniform coefficient bound for `sinDiffQuotCoeff`. -/
theorem exists_norm_sinDiffQuotCoeff_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ} (f : FracSobolev (ι ⊕ Unit) s) (η : ℝ) (p : ι ⊕ Unit → ℤ),
      ‖sinDiffQuotCoeff k f η p‖ ≤
        C * |(p (.inr ()) : ℝ)| ^ (k + 1) * ‖mFourierCoeff f.val p‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_sinDiffQuotSymbol_le (ι := ι) k
  refine ⟨C, hC0, fun f η p ↦ ?_⟩
  rw [sinDiffQuotCoeff_apply, norm_mul]; exact mul_le_mul_of_nonneg_right (hC η p) (norm_nonneg _)

/-- Angular derivative operator `FracSobolev (ι ⊕ Unit) (r + 1) →L[ℂ] FracSobolev (ι ⊕ Unit) r`
with symbol `I * p (.inr ())`. -/
def angleDerivCLM {r : ℝ} (hr : 0 ≤ r) :
    FracSobolev (ι ⊕ Unit) (r + 1) →L[ℂ] FracSobolev (ι ⊕ Unit) r :=
  FracSobolev.fracMultiplierCLM hr (fun p : ι ⊕ Unit → ℤ ↦ Complex.I * (p (.inr ()) : ℂ))
    (C := 1) fun p ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, one_mul,
        show (r + 1 - r) / 2 = ((1 : ℕ) : ℝ) / 2 by norm_num, ← pow_one |(p (.inr ()) : ℝ)|]
      exact abs_inr_pow_le_torusBracketSq_rpow 1 p

theorem angleDerivCLM_def {r : ℝ} (hr : 0 ≤ r) : angleDerivCLM (ι := ι) hr =
    FracSobolev.fracMultiplierCLM hr (fun p : ι ⊕ Unit → ℤ ↦ Complex.I * (p (.inr ()) : ℂ))
      (C := 1) (fun p ↦ by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, one_mul,
          show (r + 1 - r) / 2 = ((1 : ℕ) : ℝ) / 2 by norm_num, ← pow_one |(p (.inr ()) : ℝ)|]
        exact abs_inr_pow_le_torusBracketSq_rpow 1 p) := by rfl

@[simp] theorem mFourierCoeff_angleDerivCLM {r : ℝ} (hr : 0 ≤ r)
    (f : FracSobolev (ι ⊕ Unit) (r + 1)) (p : ι ⊕ Unit → ℤ) :
    mFourierCoeff (angleDerivCLM hr f).val p =
      Complex.I * (p (.inr ()) : ℂ) * mFourierCoeff f.val p :=
  FracSobolev.mFourierCoeff_fracMultiplierCLM hr _ _ f p

/-- Operator-norm bound `‖angleDerivCLM hr‖ ≤ 1`. -/
theorem norm_angleDerivCLM_le {r : ℝ} (hr : 0 ≤ r) : ‖angleDerivCLM (ι := ι) hr‖ ≤ 1 :=
  FracSobolev.norm_fracMultiplierCLM_le hr _ _

/-- Continuous linear map `FracSobolev (ι ⊕ Unit) (r + k + 1) →L[ℂ] FracSobolev (ι ⊕ Unit) r`
realizing the shifted `k`-th derivative slice of `sinDiffQuot`. -/
def sinDiffQuotSliceCLM {r : ℝ} (k : ℕ) (hr : 0 ≤ r) (η : ℝ) :
    FracSobolev (ι ⊕ Unit) (r + k + 1) →L[ℂ] FracSobolev (ι ⊕ Unit) r :=
  FracSobolev.fracMultiplierCLM hr (sinDiffQuotSymbol k η)
    (sinDiffQuotSymbol_le_torusBracketSq k r η)

theorem sinDiffQuotSliceCLM_def {r : ℝ} (k : ℕ) (hr : 0 ≤ r) (η : ℝ) :
    sinDiffQuotSliceCLM (ι := ι) k hr η = FracSobolev.fracMultiplierCLM hr
      (sinDiffQuotSymbol k η) (sinDiffQuotSymbol_le_torusBracketSq k r η) := by rfl

@[simp] theorem mFourierCoeff_sinDiffQuotSliceCLM {r : ℝ} (k : ℕ) (hr : 0 ≤ r) (η : ℝ)
    (f : FracSobolev (ι ⊕ Unit) (r + k + 1)) (p : ι ⊕ Unit → ℤ) :
    mFourierCoeff (sinDiffQuotSliceCLM k hr η f).val p = sinDiffQuotCoeff k f η p :=
  FracSobolev.mFourierCoeff_fracMultiplierCLM hr _ _ f p

/-- Shifted `k`-th derivative slice of `sinDiffQuot` in `FracSobolev (ι ⊕ Unit) r`. -/
def sinDiffQuotSlice {r : ℝ} (k : ℕ) (hr : 0 ≤ r) (f : FracSobolev (ι ⊕ Unit) (r + k + 1))
    (η : ℝ) : FracSobolev (ι ⊕ Unit) r := sinDiffQuotSliceCLM k hr η f

theorem sinDiffQuotSlice_def {r : ℝ} (k : ℕ) (hr : 0 ≤ r)
    (f : FracSobolev (ι ⊕ Unit) (r + k + 1)) :
    sinDiffQuotSlice k hr f = fun η ↦ sinDiffQuotSliceCLM k hr η f := by rfl

@[simp, grind =] theorem sinDiffQuotSlice_apply {r : ℝ} (k : ℕ) (hr : 0 ≤ r)
    (f : FracSobolev (ι ⊕ Unit) (r + k + 1)) (η : ℝ) :
    sinDiffQuotSlice k hr f η = sinDiffQuotSliceCLM k hr η f := by rfl

/-- Fourier coefficients of `sinDiffQuotSlice k hr f η` equal `sinDiffQuotCoeff k f η`. -/
theorem mFourierCoeff_sinDiffQuotSlice {r : ℝ} (k : ℕ) (hr : 0 ≤ r)
    (f : FracSobolev (ι ⊕ Unit) (r + k + 1)) (η : ℝ) (p : ι ⊕ Unit → ℤ) :
    mFourierCoeff (sinDiffQuotSlice k hr f η).val p = sinDiffQuotCoeff k f η p :=
  mFourierCoeff_sinDiffQuotSliceCLM k hr η f p

/-- Uniform `H^r` Sobolev bound `‖sinDiffQuotSlice k hr f η‖ ≤ C * ‖f‖`. -/
theorem exists_norm_sinDiffQuotSlice_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 0 ≤ r) (f : FracSobolev (ι ⊕ Unit) (r + k + 1)) (η : ℝ),
      ‖sinDiffQuotSlice k hr f η‖ ≤ C * ‖f‖ := by
  let C := (exists_norm_sinDiffQuotSymbol_le (ι := ι) k).choose
  refine ⟨C, (exists_norm_sinDiffQuotSymbol_le (ι := ι) k).choose_spec.1, fun hr f η ↦ ?_⟩
  have hclm := FracSobolev.norm_fracMultiplierCLM_le hr (sinDiffQuotSymbol (ι := ι) k η)
    (sinDiffQuotSymbol_le_torusBracketSq k _ η)
  exact (ContinuousLinearMap.le_opNorm _ f).trans
    (mul_le_mul_of_nonneg_right hclm (norm_nonneg f))

/-- Uniform `H^r` Sobolev bound controlled by the angular derivative `‖angleDerivCLM _ f‖`. -/
theorem exists_norm_sinDiffQuotSlice_le_angleDeriv (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 0 ≤ r) (f : FracSobolev (ι ⊕ Unit) (r + k + 1)) (η : ℝ),
      ‖sinDiffQuotSlice k hr f η‖ ≤
        C * ‖angleDerivCLM (add_nonneg hr (Nat.cast_nonneg k)) f‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_sinDiffQuotSymbol_le (ι := ι) k
  refine ⟨C, hC0, fun {r} hr f η ↦ ?_⟩
  let df := angleDerivCLM (add_nonneg hr (Nat.cast_nonneg k)) f
  have hsq : ‖sinDiffQuotSlice k hr f η‖ ^ 2 ≤ (C * ‖df‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun p ↦ ?_) (FracSobolev.hasSum_norm_sq (sinDiffQuotSlice k hr f η))
      ((FracSobolev.hasSum_norm_sq df).mul_left (C ^ 2))
    rw [mFourierCoeff_sinDiffQuotSlice, sinDiffQuotCoeff_apply, norm_mul]
    by_cases hp : p (.inr ()) = 0
    · rw [sinDiffQuotSymbol_apply, ite_eq_left hp, norm_zero, zero_mul, sq, zero_mul, mul_zero]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (torusBracketSq_rpow_nonneg _ _) (sq_nonneg _))
    · have hdf : ‖mFourierCoeff df.val p‖ = |(p (.inr ()) : ℝ)| * ‖mFourierCoeff f.val p‖ := by
        simp only [df, mFourierCoeff_angleDerivCLM, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_intCast]
      have heq : C * |(p (.inr ()) : ℝ)| ^ (k + 1) * ‖mFourierCoeff f.val p‖ =
          C * (|(p (.inr ()) : ℝ)| ^ k * ‖mFourierCoeff df.val p‖) := by rw [pow_succ, hdf]; ring
      have hnorm_le : ‖sinDiffQuotSymbol k η p‖ * ‖mFourierCoeff f.val p‖ ≤
          C * (torusBracketSq p ^ ((k : ℝ) / 2) * ‖mFourierCoeff df.val p‖) :=
        (mul_le_mul_of_nonneg_right (hC η p) (norm_nonneg _)).trans <| heq.le.trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (abs_inr_pow_le_torusBracketSq_rpow k p) (norm_nonneg _)) hC0)
      have hk_sq : (torusBracketSq p ^ ((k : ℝ) / 2)) ^ 2 = torusBracketSq p ^ (k : ℝ) := by
        rw [← Real.rpow_two, ← Real.rpow_mul (torusBracketSq_pos p).le]; congr 1; ring
      calc torusBracketSq p ^ r * (‖sinDiffQuotSymbol k η p‖ * ‖mFourierCoeff f.val p‖) ^ 2
          ≤ torusBracketSq p ^ r *
              (C * (torusBracketSq p ^ ((k : ℝ) / 2) * ‖mFourierCoeff df.val p‖)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm_le 2)
              (torusBracketSq_rpow_nonneg r p)
        _ = C ^ 2 * (torusBracketSq p ^ (r + (k : ℝ)) * ‖mFourierCoeff df.val p‖ ^ 2) := by
            rw [mul_pow, mul_pow, hk_sq, torusBracketSq_rpow_add r (k : ℝ) p]; ring
  nlinarith [norm_nonneg (sinDiffQuotSlice k hr f η), mul_nonneg hC0 (norm_nonneg df)]

/-- Pointwise Sobolev identification on `embedTorusAngle φ θ` when `(card ι + 1)/2 < r`. -/
theorem sobolevRep_sinDiffQuotSlice_eq {r : ℝ} (k : ℕ) (hr : 0 ≤ r)
    (hr_emb : ((Fintype.card ι : ℝ) + 1) / 2 < r) (f : FracSobolev (ι ⊕ Unit) (r + k + 1))
    (φ : UnitAddTorus ι) (θ η : ℝ) :
    sobolevRep (sinDiffQuotSlice k hr f η).val (embedTorusAngle φ θ) =
      iteratedDeriv k (fun t ↦ sinDiffQuot f φ t (θ + η)) θ := by
  have hs : ((Fintype.card ι : ℝ) + 1) / 2 + k + 1 < r + k + 1 := by linarith
  rw [sobolevRep_apply, ← (freqEquiv ι).tsum_eq, iteratedDeriv_sinDiffQuot hs f φ θ (θ + η)]
  refine tsum_congr fun p ↦ ?_
  simp only [freqEquiv, Equiv.coe_fn_mk, mFourierCoeff_sinDiffQuotSlice, sinDiffQuotCoeff_apply,
    mFourier_embedTorusAngle, Sum.elim_inl]
  by_cases hp2 : p.2 = 0; · simp [sinDiffQuotSymbol_apply, Sum.elim_inr, hp2]
  simp only [sinDiffQuotSymbol_apply, Sum.elim_inr, hp2, ↓reduceIte]
  have hexp : Complex.exp (Complex.I * (p.2 : ℂ) * ((θ : ℂ) + ((θ + η : ℝ) : ℂ)) / 2) =
      Complex.exp (Complex.I * (p.2 : ℂ) * (η : ℂ) / 2) *
        Complex.exp (Complex.I * (p.2 : ℂ) * (θ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp, show (θ - (θ + η)) / 2 = -(η / 2) by ring]; ring

/-- Pointwise Sobolev identification on `UnitAddTorus (ι ⊕ Unit)` via an angle lift `t : ℝ`. -/
theorem sobolevRep_sinDiffQuotSlice_unit_eq {r : ℝ} (k : ℕ) (hr : 0 ≤ r)
    (hr_emb : ((Fintype.card ι : ℝ) + 1) / 2 < r) (f : FracSobolev (ι ⊕ Unit) (r + k + 1))
    (φ : UnitAddTorus ι) (θ_unit : UnitAddCircle) (t : ℝ) (ht : (t : UnitAddCircle) = θ_unit)
    (η : ℝ) :
    sobolevRep (sinDiffQuotSlice k hr f η).val (Sum.elim φ fun _ ↦ θ_unit) =
      iteratedDeriv k (fun u ↦ sinDiffQuot f φ u (2 * Real.pi * t + η)) (2 * Real.pi * t) := by
  have hemb : embedTorusAngle φ (2 * Real.pi * t) = Sum.elim φ fun _ ↦ θ_unit := by
    ext a; rcases a with i | ⟨⟩; · rfl
    rw [embedTorusAngle_apply_inr, mul_div_cancel_left₀ t (by positivity : 2 * Real.pi ≠ 0), ht]
    rfl
  rw [← hemb]; exact sobolevRep_sinDiffQuotSlice_eq k hr hr_emb f φ (2 * Real.pi * t) η

/-- Single-mode verification on `Fin 1 ⊕ Unit` at `k = 0, η = 0`:
`sinDiffQuotSlice` scales mode `(l, j)` by `2 * I * j`. -/
theorem sinDiffQuotSlice_singleMode_eq {r : ℝ} (hr : 0 ≤ r) (q : Fin 1 ⊕ Unit → ℤ) (c : ℂ) :
    sinDiffQuotSlice 0 hr (FracSobolev.singleMode (r + (0 : ℕ) + 1) q c) 0 =
      FracSobolev.singleMode r q (2 * Complex.I * (q (.inr ()) : ℂ) * c) := by
  apply FracSobolev.toSeq_injective; ext p
  rw [FracSobolev.toSeq_apply, mFourierCoeff_sinDiffQuotSlice, sinDiffQuotCoeff_apply,
    FracSobolev.mFourierCoeff_singleMode, FracSobolev.toSeq_apply,
    FracSobolev.mFourierCoeff_singleMode]
  by_cases hp : p = q; · subst hp; rw [sinDiffQuotSymbol_zero_angle]; simp
  simp [hp]

/-- Non-vacuity witness on `Fin 1 ⊕ Unit`: a nonzero `FracSobolev` mode `f` has nonzero
`sinDiffQuotSlice 0` at `η = 0` matching `2 * deriv (periodicSpaceLift f φ) θ`. -/
theorem exists_sinDiffQuotSlice_witness :
    ∃ f : FracSobolev (Fin 1 ⊕ Unit) ((2 : ℝ) + (0 : ℕ) + 1),
      f ≠ 0 ∧ sinDiffQuotSlice 0 (by norm_num : (0 : ℝ) ≤ 2) f 0 ≠ 0 ∧
      ∀ (φ : UnitAddTorus (Fin 1)) (θ : ℝ),
        sobolevRep (sinDiffQuotSlice 0 (by norm_num : (0 : ℝ) ≤ 2) f 0).val
          (embedTorusAngle φ θ) = 2 * deriv (periodicSpaceLift f φ) θ := by
  let q : Fin 1 ⊕ Unit → ℤ := fun _ ↦ 1
  let f : FracSobolev (Fin 1 ⊕ Unit) ((2 : ℝ) + (0 : ℕ) + 1) :=
    FracSobolev.singleMode ((2 : ℝ) + (0 : ℕ) + 1) q 1
  refine ⟨f, FracSobolev.singleMode_ne_zero _ q one_ne_zero, ?_, fun φ θ ↦ ?_⟩
  · rw [sinDiffQuotSlice_singleMode_eq (r := (2 : ℝ)) (by norm_num) q 1]
    exact FracSobolev.singleMode_ne_zero 2 q (by simp [q])
  · have h := sobolevRep_sinDiffQuotSlice_eq (r := (2 : ℝ)) 0 (by norm_num)
      (by norm_num : ((Fintype.card (Fin 1) : ℝ) + 1) / 2 < 2) f φ θ 0
    simpa only [add_zero, iteratedDeriv_zero, sinDiffQuot_self] using h
end SinDiffQuotKernel
end UnitAddTorus
