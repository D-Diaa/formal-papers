module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.RingTheory.MvPolynomial.Harmonic

import PaperLib.Analysis.Fourier.Uncertainty.Heisenberg
import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.PiSystem
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Digamma Half-Plane Monotonicity, Hecke's Identity, and 1D Mellin–Fourier Calculus

Supporting infrastructure for $d$-dimensional Beckner logarithmic uncertainty:
1. Vertical half-plane monotonicity of `(Complex.digamma ·).re`
   (`Complex.re_digamma_ge_re_digamma_of_pos`) and compatibility with
   `deriv Real.Gamma / Real.Gamma` (`Real.deriv_Gamma_div_Gamma_eq_re_digamma`).
2. Hecke's identity (`SchwartzMap.fourier_harmonic_mul_gaussian`) for homogeneous harmonic
   polynomials times Gaussians (`SchwartzMap.harmonicGaussian`).
3. 1D $L^2$ Mellin–Fourier calculus (`MeasureTheory.mellinL1`, `MeasureTheory.becknerPhaseDim`,
   `MeasureTheory.beckner_mode_L2_le`).

## Main declarations

* `Complex.re_digamma_ge_re_digamma_of_pos`, `Real.deriv_Gamma_div_Gamma_eq_re_digamma`
* `SchwartzMap.harmonicGaussian`, `SchwartzMap.fourier_harmonic_mul_gaussian`
* `MeasureTheory.integrable_of_memLp_two_mul`, `MeasureTheory.mellinL1`,
  `MeasureTheory.becknerPhaseDim`, `MeasureTheory.beckner_mode_L2_le`

## Source correspondence

* William Beckner, *Pitt's inequality and the uncertainty principle*, Proc. Amer. Math. Soc. 123
  (1995), no. 6, 1897–1905.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology Metric
open scoped Real ENNReal FourierTransform SchwartzMap RealInnerProductSpace ContDiff

/-! ### Section 1: General digamma half-plane monotonicity -/

namespace Complex

/-- Numbers in the open right half-plane avoid all nonpositive integers. -/
theorem nonpole_of_re_pos {s : ℂ} (hs : 0 < s.re) : ∀ m : ℕ, s ≠ -(m : ℂ) := by
  intro m hm
  have h := congrArg Complex.re hm
  simp only [neg_re, natCast_re] at h
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Monotonicity of the real part of the complex digamma function on vertical half-planes
`Re s ≥ a₀ > 0`: for all `a₀, a, b : ℝ` with `0 < a₀` and `a₀ ≤ a`,
`(Complex.digamma (a₀ : ℂ)).re ≤ (Complex.digamma ((a : ℂ) + (b : ℂ) * Complex.I)).re`. -/
theorem re_digamma_ge_re_digamma_of_pos {a₀ a b : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a) :
    (digamma (a₀ : ℂ)).re ≤ (digamma ((a : ℂ) + (b : ℂ) * I)).re := by
  set s : ℂ := (a : ℂ) + (b : ℂ) * I
  have hs_re : s.re = a := by simp [s]
  have hs_im : s.im = b := by simp [s]
  have hs_pos : 0 < s.re := by linarith
  have ha₀_pos : 0 < (a₀ : ℂ).re := by simpa using ha₀
  have hsum_s : Summable (fun n : ℕ ↦ (1 / ((n : ℂ) + 1) - 1 / (s + n)).re) :=
    Complex.reCLM.summable (summable_gaussSeries s)
  have hsum_0 : Summable (fun n : ℕ ↦ (1 / ((n : ℂ) + 1) - 1 / ((a₀ : ℂ) + n)).re) :=
    Complex.reCLM.summable (summable_gaussSeries (a₀ : ℂ))
  have hre_s : (digamma s).re = -Real.eulerMascheroniConstant +
      ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (s + n)).re := by
    rw [digamma_eq_gaussSeries (nonpole_of_re_pos hs_pos), add_re, neg_re, ofReal_re]
    congr 1
    exact Complex.reCLM.map_tsum (summable_gaussSeries s)
  have hre_0 : (digamma (a₀ : ℂ)).re = -Real.eulerMascheroniConstant +
      ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((a₀ : ℂ) + n)).re := by
    rw [digamma_eq_gaussSeries (nonpole_of_re_pos ha₀_pos), add_re, neg_re, ofReal_re]
    congr 1
    exact Complex.reCLM.map_tsum (summable_gaussSeries (a₀ : ℂ))
  rw [hre_s, hre_0]
  refine add_le_add_right (hsum_0.tsum_le_tsum (fun n ↦ ?_) hsum_s) _
  rw [sub_re, sub_re]
  refine sub_le_sub_left ?_ _
  have ha₀_eq : (1 / ((a₀ : ℂ) + (n : ℂ))).re = (a₀ + (n : ℝ))⁻¹ := by
    rw [show (a₀ : ℂ) + (n : ℂ) = ((a₀ + (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
      one_div, ← ofReal_inv, ofReal_re]
  rw [ha₀_eq, one_div, inv_re, normSq_apply, add_re, add_im, natCast_re, natCast_im, hs_re, hs_im,
    add_zero]
  have hn_a : 0 < a + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn_0 : 0 < a₀ + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc (a + (n : ℝ)) / ((a + (n : ℝ)) * (a + (n : ℝ)) + b * b)
      ≤ (a + (n : ℝ)) / ((a + (n : ℝ)) * (a + (n : ℝ))) := by gcongr; nlinarith
    _ = (a + (n : ℝ))⁻¹ := by field_simp
    _ ≤ (a₀ + (n : ℝ))⁻¹ := inv_anti₀ hn_0 (by linarith)

private lemma digamma_conj_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    digamma (star s) = star (digamma s) := by
  have hsc : 0 < (star s).re := by simpa using hs
  rw [digamma_eq_gaussSeries (nonpole_of_re_pos hsc),
    digamma_eq_gaussSeries (nonpole_of_re_pos hs)]
  have hmap : star (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (s + n))) =
      ∑' n : ℕ, star (1 / ((n : ℂ) + 1) - 1 / (s + n)) :=
    Complex.conjCLE.toContinuousLinearMap.map_tsum (summable_gaussSeries s)
  rw [star_add, star_neg, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hmap]
  congr 1
  refine tsum_congr fun n ↦ ?_
  simp

end Complex

namespace Real

/-- Compatibility between the real Gamma logarithmic derivative `deriv Real.Gamma x / Real.Gamma x`
and `(Complex.digamma (x : ℂ)).re` for every `x > 0`. -/
theorem deriv_Gamma_div_Gamma_eq_re_digamma {x : ℝ} (hx : 0 < x) :
    deriv Real.Gamma x / Real.Gamma x = (Complex.digamma (x : ℂ)).re := by
  have hne : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  have h := congrArg Complex.re (Complex.digamma_ofReal (x := x))
  rw [Complex.ofReal_re, Real.digamma_def, logDeriv_apply, eq_div_iff hne] at h
  exact (div_eq_iff hne).mpr h.symm

end Real

/-! ### Section 2: Hecke's identity via polynomial differential operators on Schwartz space -/

namespace SchwartzMap

section HeckeIdentity

open scoped LineDeriv

/-- The polynomial evaluation `x ↦ (P(x) : ℂ)` on `EuclideanSpace ℝ (Fin d)` has temperate
growth. -/
theorem hasTemperateGrowth_eval_real {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ (MvPolynomial.eval x P : ℂ)).HasTemperateGrowth := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hc : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (a : ℂ)).HasTemperateGrowth := by fun_prop
    simpa only [MvPolynomial.eval_C] using hc
  | add p q hp hq =>
    have hadd : ((fun x : EuclideanSpace ℝ (Fin d) ↦ (MvPolynomial.eval x p : ℂ)) +
        fun x : EuclideanSpace ℝ (Fin d) ↦ (MvPolynomial.eval x q : ℂ)).HasTemperateGrowth :=
      hp.add hq
    have hfn : ((fun x : EuclideanSpace ℝ (Fin d) ↦ (MvPolynomial.eval x p : ℂ)) +
        fun x : EuclideanSpace ℝ (Fin d) ↦ (MvPolynomial.eval x q : ℂ)) =
        fun x : EuclideanSpace ℝ (Fin d) ↦ (MvPolynomial.eval x (p + q) : ℂ) := by
      ext x; simp
    rwa [hfn] at hadd
  | mul_X p i hp =>
    have hX : (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ)).HasTemperateGrowth :=
      Complex.hasTemperateGrowth_ofReal.comp (EuclideanSpace.proj i).hasTemperateGrowth
    have hmul : ((fun x : EuclideanSpace ℝ (Fin d) ↦ (MvPolynomial.eval x p : ℂ)) *
        fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ)).HasTemperateGrowth :=
      hp.mul hX
    have hfn : ((fun x : EuclideanSpace ℝ (Fin d) ↦ (MvPolynomial.eval x p : ℂ)) *
        fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ)) =
        fun x : EuclideanSpace ℝ (Fin d) ↦
          (MvPolynomial.eval x (p * MvPolynomial.X i) : ℂ) := by
      ext x; simp
    rwa [hfn] at hmul

/-- The Schwartz function `x ↦ (P(x) : ℂ) * exp(-π * t * ‖x‖ ^ 2)` on `EuclideanSpace ℝ (Fin d)`
associated with a real polynomial `P : MvPolynomial (Fin d) ℝ` and scale `t > 0`. -/
@[expose]
def harmonicGaussian {d : ℕ} (P : MvPolynomial (Fin d) ℝ) {t : ℝ} (ht : 0 < t) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (MvPolynomial.eval x P : ℂ))
    (gaussian (V := EuclideanSpace ℝ (Fin d)) (b := ((π * t : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; positivity))

/-- Definitional unfolding of `harmonicGaussian`. -/
theorem harmonicGaussian_def {d : ℕ} (P : MvPolynomial (Fin d) ℝ) {t : ℝ} (ht : 0 < t) :
    harmonicGaussian P ht =
      smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (MvPolynomial.eval x P : ℂ))
        (gaussian (V := EuclideanSpace ℝ (Fin d)) (b := ((π * t : ℝ) : ℂ))
          (by rw [Complex.ofReal_re]; positivity)) := rfl

@[simp, grind =]
theorem harmonicGaussian_apply {d : ℕ} (P : MvPolynomial (Fin d) ℝ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    harmonicGaussian P ht x =
      (MvPolynomial.eval x P : ℂ) * Complex.exp (-((π * t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ)) := by
  rw [harmonicGaussian_def, smulLeftCLM_apply_apply (hasTemperateGrowth_eval_real P),
    gaussian_apply, smul_eq_mul]
  simp [Complex.ofReal_pow]

private lemma harmonicGaussian_add {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ) {t : ℝ} (ht : 0 < t) :
    harmonicGaussian (P + Q) ht = harmonicGaussian P ht + harmonicGaussian Q ht := by
  ext x; simp [harmonicGaussian_apply, add_mul]

private lemma harmonicGaussian_smul {d : ℕ} (c : ℝ) (P : MvPolynomial (Fin d) ℝ)
    {t : ℝ} (ht : 0 < t) :
    harmonicGaussian (c • P) ht = (c : ℂ) • harmonicGaussian P ht := by
  ext x; simp [harmonicGaussian_apply, mul_assoc]

private lemma lineDerivOp_harmonicGaussian_single {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    {t : ℝ} (ht : 0 < t) (i : Fin d) :
    ∂_{EuclideanSpace.single i (1 : ℝ)} (harmonicGaussian P ht) =
      harmonicGaussian (MvPolynomial.pderiv i P) ht -
        ((2 * π * t : ℝ) : ℂ) • harmonicGaussian (MvPolynomial.X i * P) ht := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  let g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    gaussian (V := EuclideanSpace ℝ (Fin d)) (b := ((π * t : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; positivity)
  ext x
  have hcurve : HasDerivAt (fun r : ℝ ↦ x + r • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hpt0 : x + (0 : ℝ) • e = x := by simp
  have hd1 : HasDerivAt (fun r : ℝ ↦ harmonicGaussian P ht (x + r • e))
      (∂_{e} (harmonicGaussian P ht) x) 0 := by
    rw [lineDerivOp_apply_eq_fderiv]
    have hf : HasFDerivAt (harmonicGaussian P ht : EuclideanSpace ℝ (Fin d) → ℂ)
        (fderiv ℝ (harmonicGaussian P ht : EuclideanSpace ℝ (Fin d) → ℂ) x) (x + (0 : ℝ) • e) := by
      rw [hpt0]
      exact (((harmonicGaussian P ht).smooth 1).differentiable one_ne_zero x).hasFDerivAt
    exact hf.comp_hasDerivAt (0 : ℝ) hcurve
  have hP_fderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y P)
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y P) x)
      (x + (0 : ℝ) • e) := by
    rw [hpt0]
    exact ((MvPolynomial.hasFDerivAt_eval P (EuclideanSpace.equiv (Fin d) ℝ x)).comp x
      (EuclideanSpace.equiv (Fin d) ℝ).hasFDerivAt).differentiableAt.hasFDerivAt
  have hP_d : HasDerivAt (fun r : ℝ ↦ (MvPolynomial.eval (x + r • e) P : ℂ))
      (MvPolynomial.eval x (MvPolynomial.pderiv i P) : ℂ) 0 := by
    have hr := hP_fderiv.comp_hasDerivAt (0 : ℝ) hcurve
    rw [MvPolynomial.fderiv_eval_euclidean_single P x i] at hr
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hr
  have hg_d : HasDerivAt (fun r : ℝ ↦ g (x + r • e))
      ((-(2 * (π * t) * ⟪x, e⟫ : ℝ) : ℂ) * g x) 0 := by
    have hg_f : HasFDerivAt (g : EuclideanSpace ℝ (Fin d) → ℂ)
        (fderiv ℝ (g : EuclideanSpace ℝ (Fin d) → ℂ) x) (x + (0 : ℝ) • e) := by
      rw [hpt0]; exact ((g.smooth 1).differentiable one_ne_zero x).hasFDerivAt
    have hdg := hg_f.comp_hasDerivAt (0 : ℝ) hcurve
    rw [← lineDerivOp_apply_eq_fderiv,
      lineDerivOp_gaussian_real_apply (mul_pos Real.pi_pos ht) e x] at hdg
    exact hdg
  have hfun : (fun r : ℝ ↦ harmonicGaussian P ht (x + r • e)) =
      fun r : ℝ ↦ (MvPolynomial.eval (x + r • e) P : ℂ) * g (x + r • e) := by
    ext r; rw [harmonicGaussian_apply, gaussian_apply]; simp [Complex.ofReal_pow]
  rw [hfun] at hd1
  have huniq := hd1.unique (hP_d.mul hg_d)
  rw [hpt0] at huniq
  have hie : ⟪x, e⟫ = x i := by simp [e, EuclideanSpace.inner_single_right]
  rw [huniq, hie]
  simp only [sub_apply, smul_apply, smul_eq_mul, harmonicGaussian_apply, map_mul,
    MvPolynomial.eval_X, g, gaussian_apply, Complex.ofReal_pow]
  push_cast
  ring

private noncomputable def finProd {A : Type*} [Monoid A] : ∀ {n : ℕ}, (Fin n → A) → A
  | 0, _ => 1
  | _ + 1, f => f 0 * finProd (fun i ↦ f i.succ)

private lemma finProd_one {A : Type*} [Monoid A] {n : ℕ} :
    finProd (fun _ : Fin n ↦ (1 : A)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finProd, ih]

private lemma finProd_mul {A : Type*} [Monoid A] :
    ∀ {n : ℕ} (f g : Fin n → A),
      (∀ i j, Commute (f i) (g j)) → finProd (fun i ↦ f i * g i) = finProd f * finProd g
  | 0, _, _, _ => by simp [finProd]
  | n + 1, f, g, hc => by
    have htail := finProd_mul (fun i ↦ f i.succ) (fun i ↦ g i.succ) (fun i j ↦ hc i.succ j.succ)
    have hcomm_tail : ∀ {m : ℕ} (a : A) (h : Fin m → A),
        (∀ j, Commute a (h j)) → Commute a (finProd h) := by
      intro m a h ha
      induction m with
      | zero => simp [finProd]
      | succ m ihm => exact (ha 0).mul_right (ihm (fun j ↦ h j.succ) (fun j ↦ ha j.succ))
    have hc0 := hcomm_tail (g 0) (fun i ↦ f i.succ) (fun j ↦ (hc j.succ 0).symm)
    simp only [finProd, htail]
    calc f 0 * g 0 * (finProd (fun i ↦ f i.succ) * finProd (fun i ↦ g i.succ))
        = f 0 * (g 0 * finProd (fun i ↦ f i.succ)) * finProd (fun i ↦ g i.succ) := by
            simp only [mul_assoc]
      _ = f 0 * (finProd (fun i ↦ f i.succ) * g 0) * finProd (fun i ↦ g i.succ) := by
            rw [hc0.eq]
      _ = f 0 * finProd (fun i ↦ f i.succ) * (g 0 * finProd (fun i ↦ g i.succ)) := by
            simp only [mul_assoc]

private lemma finProd_single {A : Type*} [Monoid A] :
    ∀ {n : ℕ} (T : Fin n → A) (i : Fin n),
      finProd (fun j ↦ T j ^ (Finsupp.single i 1 j)) = T i
  | n + 1, T, i => by
    cases i using Fin.cases with
    | zero =>
      have htail : (fun j : Fin n ↦ T j.succ ^ (Finsupp.single (0 : Fin (n + 1)) 1 j.succ)) =
          fun _ ↦ (1 : A) := by
        ext j; rw [Finsupp.single_eq_of_ne (Fin.succ_ne_zero j), pow_zero]
      rw [finProd, Finsupp.single_eq_same, pow_one, htail, finProd_one, mul_one]
    | succ k =>
      have h0 : Finsupp.single k.succ 1 (0 : Fin (n + 1)) = 0 :=
        Finsupp.single_eq_of_ne (Fin.succ_ne_zero k).symm
      have htail : (fun j : Fin n ↦ T j.succ ^ (Finsupp.single k.succ 1 j.succ)) =
          fun j ↦ T j.succ ^ (Finsupp.single k 1 j) := by
        ext j
        by_cases hjk : j = k
        · subst hjk; simp
        · rw [Finsupp.single_eq_of_ne (Fin.succ_inj.not.mpr hjk), Finsupp.single_eq_of_ne hjk]
      rw [finProd, h0, pow_zero, one_mul, htail, finProd_single (fun j ↦ T j.succ) k]

private noncomputable def commEndAlgHom {d : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    (T : Fin d → A) (hcomm : ∀ i j, Commute (T i) (T j)) : MvPolynomial (Fin d) ℝ →ₐ[ℝ] A :=
  let M : (Fin d →₀ ℕ) → A := fun α ↦ finProd (fun i : Fin d ↦ T i ^ α i)
  have hM0 : M 0 = 1 := by simp [M, finProd_one]
  have hMadd : ∀ α β : Fin d →₀ ℕ, M (α + β) = M α * M β := fun α β ↦ by
    have hpow : (fun i : Fin d ↦ T i ^ (α i + β i)) = fun i ↦ T i ^ α i * T i ^ β i := by
      ext i; exact pow_add (T i) (α i) (β i)
    dsimp only [M, Finsupp.add_apply]
    rw [hpow, finProd_mul _ _ (fun i j ↦ ((hcomm i j).pow_left (α i)).pow_right (β j))]
  let L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] A :=
    Finsupp.lsum ℝ (fun α ↦ LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (M α)) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap
  have hL : ∀ (α : Fin d →₀ ℕ) (r : ℝ), L (MvPolynomial.monomial α r) = r • M α :=
    fun α r ↦ by simp [L]
  AlgHom.ofLinearMap L (by rw [show (1 : MvPolynomial (Fin d) ℝ) = MvPolynomial.monomial 0 1
      from rfl, hL, one_smul, hM0])
    (fun p q ↦ by
      refine MvPolynomial.induction_on' p (fun α a ↦ ?_)
        (fun _ _ hp₁ hp₂ ↦ by simp [add_mul, hp₁, hp₂])
      refine MvPolynomial.induction_on' q (fun β b ↦ ?_)
        (fun _ _ hq₁ hq₂ ↦ by simp [mul_add, hq₁, hq₂])
      rw [MvPolynomial.monomial_mul_monomial, hL, hL, hL, hMadd, smul_mul_smul_comm])

private lemma commEndAlgHom_C {d : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    (T : Fin d → A) (hcomm : ∀ i j, Commute (T i) (T j)) (c : ℝ) :
    commEndAlgHom T hcomm (MvPolynomial.C c) = c • 1 := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]

private lemma commEndAlgHom_X {d : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    (T : Fin d → A) (hcomm : ∀ i j, Commute (T i) (T j)) (i : Fin d) :
    commEndAlgHom T hcomm (MvPolynomial.X i) = T i := by
  have hX : (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) =
      MvPolynomial.monomial (Finsupp.single i 1) 1 := rfl
  rw [hX]
  change ((Finsupp.lsum ℝ (fun α : Fin d →₀ ℕ ↦
      LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (finProd fun j ↦ T j ^ α j)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap)
      (MvPolynomial.monomial (Finsupp.single i 1) 1)) = T i
  simp [finProd_single]

private lemma pderiv_comm_single {d : ℕ} (i j : Fin d) (Q : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j Q) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [Derivation.leibniz, map_add, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul]
    rw [hp]
    by_cases hik : k = i <;> by_cases hjk : k = j
    · subst hik; subst hjk; ring
    · subst hik; simp [hjk]; ring
    · subst hjk; simp [hik]; ring
    · simp [hik, hjk]

private lemma pderiv_smul_real {d : ℕ} (j : Fin d) (c : ℝ) (Q : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.pderiv j (c • Q) = c • MvPolynomial.pderiv j Q :=
  (MvPolynomial.pderiv j).toLinearMap.map_smul c Q

private noncomputable def lineDerivEnd {d : ℕ} (i : Fin d) :
    Module.End ℝ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  ((SchwartzMap.evalCLM ℝ (EuclideanSpace ℝ (Fin d)) ℂ
      (EuclideanSpace.single i (1 : ℝ))).comp
    (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin d)) ℂ)).toLinearMap

private lemma commute_lineDerivEnd {d : ℕ} (i j : Fin d) :
    Commute (lineDerivEnd (d := d) i) (lineDerivEnd (d := d) j) := by
  rw [commute_iff_eq]
  refine LinearMap.ext fun u ↦ ?_
  apply (FourierTransform.fourierCLE ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)).injective
  ext ξ
  change 𝓕 (∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} u)) ξ =
    𝓕 (∂_{EuclideanSpace.single j (1 : ℝ)} (∂_{EuclideanSpace.single i (1 : ℝ)} u)) ξ
  rw [fourier_lineDerivOp_lineDerivOp_apply, fourier_lineDerivOp_lineDerivOp_apply,
    mul_comm ⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫]

private noncomputable def polyLineDeriv {d : ℕ} :
    MvPolynomial (Fin d) ℝ →ₐ[ℝ] Module.End ℝ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  commEndAlgHom lineDerivEnd commute_lineDerivEnd

private lemma polyLineDeriv_C {d : ℕ} (a : ℝ) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    polyLineDeriv (MvPolynomial.C a) u = (a : ℂ) • u := by
  rw [polyLineDeriv, commEndAlgHom_C, LinearMap.smul_apply, one_apply_eq_self, Complex.coe_smul]

private lemma polyLineDeriv_X {d : ℕ} (i : Fin d) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    polyLineDeriv (MvPolynomial.X i) u = ∂_{EuclideanSpace.single i (1 : ℝ)} u := by
  rw [polyLineDeriv, commEndAlgHom_X]; rfl

private lemma polyLineDeriv_mul {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ)
    (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    polyLineDeriv (P * Q) u = polyLineDeriv P (polyLineDeriv Q u) := by
  rw [map_mul, mul_apply_eq_comp]

private lemma fourier_polyLineDeriv_apply {d : ℕ} (P : MvPolynomial (Fin d) ℝ) {m : ℕ}
    (hP : P.IsHomogeneous m) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (polyLineDeriv P u) ξ =
      (2 * (π : ℂ) * Complex.I) ^ m * (MvPolynomial.eval ξ P : ℂ) * 𝓕 u ξ := by
  have hall : ∀ (Q : MvPolynomial (Fin d) ℝ) (ζ : EuclideanSpace ℝ (Fin d)),
      𝓕 (polyLineDeriv Q u) ζ =
        MvPolynomial.aeval (fun i : Fin d ↦ (2 * (π : ℂ) * Complex.I) * (ζ i : ℂ)) Q * 𝓕 u ζ := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a =>
      intro ζ
      rw [polyLineDeriv_C, FourierSMul.fourier_smul, smul_apply, smul_eq_mul,
        MvPolynomial.aeval_C, RCLike.algebraMap_eq_ofReal]; rfl
    | add p q hp hq =>
      intro ζ
      rw [map_add, LinearMap.add_apply, FourierAdd.fourier_add, add_apply, hp, hq, map_add,
        add_mul]
    | mul_X p i hp =>
      intro ζ
      rw [mul_comm, polyLineDeriv_mul, polyLineDeriv_X, fourier_lineDerivOp_apply,
        EuclideanSpace.inner_single_right, one_mul, hp, smul_eq_mul, map_mul,
        MvPolynomial.aeval_X, starRingEnd_apply, star_trivial]
      push_cast; ring
  rw [hall P ξ]; congr 1
  have haeval : MvPolynomial.aeval (fun i : Fin d ↦ (2 * (π : ℂ) * Complex.I) * (ξ i : ℂ)) P =
      MvPolynomial.eval (fun i : Fin d ↦ (2 * (π : ℂ) * Complex.I) * (ξ i : ℂ))
        (MvPolynomial.map (algebraMap ℝ ℂ) P) := by
    rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
  have hsmul : (fun i : Fin d ↦ (2 * (π : ℂ) * Complex.I) * (ξ i : ℂ)) =
      (2 * (π : ℂ) * Complex.I) • fun i : Fin d ↦ (ξ i : ℂ) := by
    ext i; simp [smul_eq_mul]
  have hPℂ : (MvPolynomial.map (algebraMap ℝ ℂ) P).IsHomogeneous m :=
    hP.map (algebraMap ℝ ℂ)
  rw [haeval, hsmul, MvPolynomial.IsHomogeneous.eval_smul hPℂ, MvPolynomial.eval_map]
  congr 1; rw [← MvPolynomial.aeval_def, MvPolynomial.aeval_eq_eval₂Hom]
  have hhom : ∀ Q : MvPolynomial (Fin d) ℝ,
      MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) (fun i : Fin d ↦ (ξ i : ℂ)) Q =
        (MvPolynomial.eval ξ Q : ℂ) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [RCLike.algebraMap_eq_ofReal]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => simp [map_mul, hp]
  exact hhom P

private noncomputable def hermiteStep {d : ℕ} (a : ℝ) (i : Fin d) :
    Module.End ℝ (MvPolynomial (Fin d) ℝ) :=
  (MvPolynomial.pderiv i).toLinearMap - a • LinearMap.mulLeft ℝ (MvPolynomial.X i)

private lemma commute_hermiteStep {d : ℕ} (a : ℝ) (i j : Fin d) :
    Commute (hermiteStep (d := d) a i) (hermiteStep (d := d) a j) := by
  rw [commute_iff_eq]; refine LinearMap.ext fun Q ↦ ?_
  change hermiteStep a i (hermiteStep a j Q) = hermiteStep a j (hermiteStep a i Q)
  dsimp only [hermiteStep, LinearMap.sub_apply, LinearMap.coe_mk, Derivation.coeFn_coe,
    LinearMap.smul_apply, LinearMap.mulLeft_apply]
  rw [map_sub, map_sub, pderiv_smul_real, pderiv_smul_real, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_mul, pderiv_comm_single i j Q]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := fun h ↦ hij h.symm
    simp only [MvPolynomial.pderiv_X, Pi.single_apply, hij, hji, ↓reduceIte, zero_mul, zero_add,
      Algebra.smul_def]
    ring

private noncomputable def hermiteOp {d : ℕ} (a : ℝ) :
    MvPolynomial (Fin d) ℝ →ₐ[ℝ] Module.End ℝ (MvPolynomial (Fin d) ℝ) :=
  commEndAlgHom (hermiteStep a) (commute_hermiteStep a)

private lemma hermiteOp_C {d : ℕ} (a c : ℝ) (Q : MvPolynomial (Fin d) ℝ) :
    hermiteOp a (MvPolynomial.C c) Q = c • Q := by
  rw [hermiteOp, commEndAlgHom_C, LinearMap.smul_apply, one_apply_eq_self]

private lemma hermiteOp_X {d : ℕ} (a : ℝ) (i : Fin d) (Q : MvPolynomial (Fin d) ℝ) :
    hermiteOp a (MvPolynomial.X i) Q = MvPolynomial.pderiv i Q - a • (MvPolynomial.X i * Q) := by
  rw [hermiteOp, commEndAlgHom_X, hermiteStep]; simp

private lemma hermiteOp_mul {d : ℕ} (a : ℝ) (P₁ P₂ Q : MvPolynomial (Fin d) ℝ) :
    hermiteOp a (P₁ * P₂) Q = hermiteOp a P₁ (hermiteOp a P₂ Q) := by
  rw [map_mul, mul_apply_eq_comp]

private lemma polyLineDeriv_harmonicGaussian {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ)
    {t : ℝ} (ht : 0 < t) :
    polyLineDeriv P (harmonicGaussian Q ht) =
      harmonicGaussian (hermiteOp (2 * π * t) P Q) ht := by
  induction P using MvPolynomial.induction_on generalizing Q with
  | C c => rw [polyLineDeriv_C, hermiteOp_C, harmonicGaussian_smul]
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, LinearMap.add_apply, hp₁, hp₂, map_add, LinearMap.add_apply, harmonicGaussian_add]
  | mul_X p i hp =>
    rw [mul_comm, polyLineDeriv_mul, hermiteOp_mul, hp, polyLineDeriv_X,
      lineDerivOp_harmonicGaussian_single, hermiteOp_X, sub_eq_add_neg, sub_eq_add_neg,
      harmonicGaussian_add]
    ext x; simp [harmonicGaussian_apply, mul_assoc]

private lemma hermiteOp_X_comm_pderiv {d : ℕ} (a : ℝ) (i j : Fin d)
    (Q : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.pderiv j (hermiteOp a (MvPolynomial.X i) Q) =
      hermiteOp a (MvPolynomial.X i) (MvPolynomial.pderiv j Q) -
        (if i = j then a else 0) • Q := by
  rw [hermiteOp_X, hermiteOp_X, map_sub, pderiv_smul_real, MvPolynomial.pderiv_mul,
    pderiv_comm_single, MvPolynomial.pderiv_X, Pi.single_apply]
  by_cases hij : i = j
  · subst hij; simp [smul_add]; abel
  · simp [hij]

private lemma hermiteOp_comm_pderiv {d : ℕ} (a : ℝ) (j : Fin d)
    (P Q : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.pderiv j (hermiteOp a P Q) =
      hermiteOp a P (MvPolynomial.pderiv j Q) -
        a • hermiteOp a (MvPolynomial.pderiv j P) Q := by
  induction P using MvPolynomial.induction_on generalizing Q with
  | C c =>
    rw [hermiteOp_C, hermiteOp_C, pderiv_smul_real, MvPolynomial.pderiv_C, map_zero,
      LinearMap.zero_apply, smul_zero, sub_zero]
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, LinearMap.add_apply, map_add, hp₁, hp₂, map_add, LinearMap.add_apply, map_add,
      LinearMap.add_apply, smul_add]
    abel
  | mul_X p i hp =>
    rw [hermiteOp_mul, hp, hermiteOp_X_comm_pderiv, map_sub, map_smul, hermiteOp_mul,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add,
      LinearMap.add_apply, hermiteOp_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_one, smul_add]; abel
    · simp only [hij, ↓reduceIte, zero_smul, sub_zero, mul_zero, add_zero, map_zero,
        LinearMap.zero_apply]

private lemma pderiv_mem_harmonicSubmodule {d m' : ℕ} (j : Fin d)
    {P : MvPolynomial (Fin d) ℝ} (hPm : P.IsHomogeneous (m' + 1))
    (hΔP : MvPolynomial.laplacian P = 0) :
    MvPolynomial.pderiv j P ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ m' := by
  refine MvPolynomial.mem_harmonicSubmodule_iff.mpr ⟨by simpa using hPm.pderiv, ?_⟩
  rw [MvPolynomial.laplacian_apply]
  have hcomm : (∑ i : Fin d, MvPolynomial.pderiv i
      (MvPolynomial.pderiv i (MvPolynomial.pderiv j P))) =
      MvPolynomial.pderiv j (MvPolynomial.laplacian P) := by
    rw [MvPolynomial.laplacian_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pderiv_comm_single i j P, pderiv_comm_single i j (MvPolynomial.pderiv i P)]
  rw [hcomm, hΔP, map_zero]

private lemma hermiteOp_one_eq_of_mem_harmonicSubmodule {d m : ℕ} (a : ℝ)
    {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ m) :
    hermiteOp a P 1 = (-a) ^ m • P := by
  induction m using Nat.strong_induction_on generalizing P with
  | _ m ih =>
    obtain ⟨hPm, hΔP⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hP
    have hdiff_zero (j : Fin d) :
        MvPolynomial.pderiv j (hermiteOp a P 1 - (-a) ^ m • P) = 0 := by
      rw [map_sub, pderiv_smul_real, hermiteOp_comm_pderiv, MvPolynomial.pderiv_one, map_zero,
        zero_sub]
      rcases m with _ | m'
      · have hP0 := hPm
        rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
          MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hP0
        conv_lhs => rw [hP0]; simp
      · have hpj := pderiv_mem_harmonicSubmodule j hPm hΔP
        rw [ih m' (Nat.lt_succ_self m') hpj, pow_succ', neg_mul, smul_smul]; simp
    rcases m with _ | m'
    · rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
        MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hPm
      conv_lhs => rw [hPm]
      conv_rhs => rw [hPm]
      rw [hermiteOp_C, pow_zero, one_smul, MvPolynomial.C_eq_smul_one]
    · set D := hermiteOp a P 1 - (-a) ^ (m' + 1) • P
      have hD_const : D = MvPolynomial.C (MvPolynomial.constantCoeff D) := by
        ext α
        rcases eq_or_ne α 0 with rfl | hα
        · rw [MvPolynomial.coeff_C, ite_eq_left rfl, MvPolynomial.constantCoeff_eq]
        · obtain ⟨j, hj⟩ : ∃ j : Fin d, α j ≠ 0 := by
            by_contra! hall; exact hα (Finsupp.ext hall)
          have hcoeff := congrArg
            (fun q : MvPolynomial (Fin d) ℝ ↦ q.coeff (α - Finsupp.single j 1))
            (hdiff_zero j)
          rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
            Finsupp.sub_add_single_one_cancel hj] at hcoeff
          have hpos : (0 : ℝ) < (((α - Finsupp.single j 1 : Fin d →₀ ℕ) j : ℕ) : ℝ) + 1 := by
            positivity
          rw [MvPolynomial.coeff_C, ite_eq_right hα.symm]
          rcases mul_eq_zero.mp hcoeff with hD0 | hj0
          · exact hD0
          · exact (hpos.ne' hj0).elim
      have heuler : ∑ j : Fin d, MvPolynomial.X j * MvPolynomial.pderiv j P =
          ((m' + 1 : ℕ) : ℝ) • P := by
        rw [hPm.sum_X_mul_pderiv, Nat.cast_smul_eq_nsmul]
      have hne_deg : ((m' + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m')
      have hP_sum : P = (((m' + 1 : ℕ) : ℝ)⁻¹) •
          ∑ j : Fin d, MvPolynomial.X j * MvPolynomial.pderiv j P := by
        rw [heuler, inv_smul_smul₀ hne_deg]
      have hconst_P : MvPolynomial.constantCoeff P = 0 := by
        rw [MvPolynomial.constantCoeff_eq, hPm.coeff_eq_zero (by simp)]
      have hconst_H : MvPolynomial.constantCoeff (hermiteOp a P 1) = 0 := by
        rw [hP_sum, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply,
          MvPolynomial.constantCoeff_smul, map_sum]
        have hterm (j : Fin d) :
            MvPolynomial.constantCoeff
                (hermiteOp a (MvPolynomial.X j * MvPolynomial.pderiv j P) 1) =
              (-a) ^ m' * MvPolynomial.constantCoeff
                (MvPolynomial.pderiv j (MvPolynomial.pderiv j P)) := by
          have hpj := pderiv_mem_harmonicSubmodule j hPm hΔP
          rw [hermiteOp_mul, ih m' (Nat.lt_succ_self m') hpj, hermiteOp_X, map_sub,
            MvPolynomial.constantCoeff_smul, map_mul, MvPolynomial.constantCoeff_X, zero_mul,
            smul_zero, sub_zero, pderiv_smul_real, MvPolynomial.constantCoeff_smul, smul_eq_mul]
        simp_rw [hterm]
        rw [← Finset.mul_sum, ← map_sum, ← MvPolynomial.laplacian_apply, hΔP, map_zero,
          mul_zero, smul_zero]
      have hconst_D : MvPolynomial.constantCoeff D = 0 := by
        dsimp [D]
        rw [map_sub, MvPolynomial.constantCoeff_smul, hconst_H, hconst_P, smul_zero, sub_zero]
      rw [hconst_D, map_zero] at hD_const
      exact sub_eq_zero.mp hD_const

/-- **Hecke's identity**: for every homogeneous harmonic polynomial
`P ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ m` and every `t > 0`,
`𝓕 (harmonicGaussian P ht) ξ = (-I)^m * t^{-(m + d / 2)} * P(ξ) * exp(-π * ‖ξ‖^2 / t)`. -/
theorem fourier_harmonic_mul_gaussian {d m : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ m) {t : ℝ} (ht : 0 < t)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (harmonicGaussian P ht) ξ =
      (-Complex.I) ^ m * (t : ℂ) ^ (-(((m : ℂ) + (d : ℂ) / 2))) *
        (MvPolynomial.eval ξ P : ℂ) * Complex.exp (-((π / t : ℝ) : ℂ) * (‖ξ‖ ^ 2 : ℝ)) := by
  obtain ⟨hPm, _⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hP
  have h1 : harmonicGaussian (1 : MvPolynomial (Fin d) ℝ) ht =
      gaussian (V := EuclideanSpace ℝ (Fin d)) (b := ((π * t : ℝ) : ℂ))
        (by rw [Complex.ofReal_re]; positivity) := by
    ext x
    rw [harmonicGaussian_apply, map_one, Complex.ofReal_one, one_mul, gaussian_apply]
    simp [Complex.ofReal_pow]
  have hop := polyLineDeriv_harmonicGaussian P 1 ht
  rw [hermiteOp_one_eq_of_mem_harmonicSubmodule (2 * π * t) hP, harmonicGaussian_smul] at hop
  have hF := congrArg (fun u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) ↦ 𝓕 u ξ) hop
  rw [fourier_polyLineDeriv_apply P hPm, FourierSMul.fourier_smul, smul_apply, smul_eq_mul,
    h1, fourier_gaussian_real_apply (mul_pos Real.pi_pos ht) ξ, gaussian_apply] at hF
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  have hdiv : π / (π * t) = t⁻¹ := by field_simp [Real.pi_ne_zero, ht.ne']
  have hdiv2 : π ^ 2 / (π * t) = π / t := by field_simp [Real.pi_ne_zero, ht.ne']
  rw [hfin, hdiv, hdiv2] at hF
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hcoef_ne : (((-(2 * π * t)) ^ m : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero m (neg_ne_zero.mpr (by positivity)))
  apply mul_left_cancel₀ hcoef_ne
  rw [← hF]
  have hpow_r : (((t⁻¹) ^ ((d : ℝ) / 2) : ℝ) : ℂ) = (t : ℂ) ^ (-((d : ℂ) / 2)) := by
    rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, Complex.ofReal_cpow ht.le]
    congr 1; push_cast; ring
  have hpow_m : ((t : ℂ) ^ m)⁻¹ * (t : ℂ) ^ (-((d : ℂ) / 2)) =
      (t : ℂ) ^ (-(((m : ℂ) + (d : ℂ) / 2))) := by
    rw [← Complex.cpow_natCast (t : ℂ) m, ← Complex.cpow_neg, ← Complex.cpow_add _ _ ht_ne]
    congr 1; ring
  rw [hpow_r]
  have h2piI : (2 * (π : ℂ) * Complex.I) ^ m =
      (((-(2 * π * t)) ^ m : ℝ) : ℂ) * ((-Complex.I) ^ m * ((t : ℂ) ^ m)⁻¹) := by
    rw [Complex.ofReal_pow, ← inv_pow, ← mul_pow, ← mul_pow]
    congr 1; push_cast; field_simp [ht_ne]
  rw [h2piI]
  have hnorm_sq : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = (‖ξ‖ : ℂ) ^ 2 := Complex.ofReal_pow ‖ξ‖ 2
  rw [hnorm_sq]
  calc (((-(2 * π * t)) ^ m : ℝ) : ℂ) * ((-Complex.I) ^ m * ((t : ℂ) ^ m)⁻¹) *
        (MvPolynomial.eval ξ P : ℂ) *
        ((t : ℂ) ^ (-((d : ℂ) / 2)) * Complex.exp (-((π / t : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2))
      = (((-(2 * π * t)) ^ m : ℝ) : ℂ) * ((-Complex.I) ^ m * (((t : ℂ) ^ m)⁻¹ *
          (t : ℂ) ^ (-((d : ℂ) / 2))) * (MvPolynomial.eval ξ P : ℂ) *
          Complex.exp (-((π / t : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2)) := by ring
    _ = (((-(2 * π * t)) ^ m : ℝ) : ℂ) *
          ((-Complex.I) ^ m * (t : ℂ) ^ (-(((m : ℂ) + (d : ℂ) / 2))) *
            (MvPolynomial.eval ξ P : ℂ) *
            Complex.exp (-((π / t : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2)) := by
        rw [hpow_m]

end HeckeIdentity

end SchwartzMap

/-! ### Section 3: 1D $L^2$ Mellin–Fourier calculus and Beckner phase multiplier -/

namespace MeasureTheory

section OneDimMellinL2

/-- Weighted $L^2$ control `(1 + u²)‖g u‖² ∈ L¹` implies `g ∈ L¹(ℝ)`. -/
theorem integrable_of_memLp_two_mul {g : ℝ → ℂ} (hg₂ : MemLp g 2 volume)
    (hug₂ : MemLp (fun u : ℝ ↦ (u : ℂ) * g u) 2 volume) :
    Integrable g volume := by
  have hw_meas : AEStronglyMeasurable (fun u : ℝ ↦ Real.sqrt ((1 + u ^ 2)⁻¹)) volume :=
    (Real.continuous_sqrt.comp ((continuous_const.add (continuous_id.pow 2)).inv₀
      fun u ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg u)))).aestronglyMeasurable
  have hw_L2 : MemLp (fun u : ℝ ↦ Real.sqrt ((1 + u ^ 2)⁻¹)) 2 volume := by
    have hw_int : Integrable (fun u : ℝ ↦ ((1 + u ^ 2)⁻¹ : ℝ)) volume := by
      simpa only [one_div] using integrable_inv_one_add_sq
    refine (memLp_two_iff_integrable_sq_norm hw_meas).mpr ?_
    refine hw_int.congr (ae_of_all _ fun u ↦ ?_)
    dsimp only; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have hprod_meas : AEStronglyMeasurable (fun u : ℝ ↦ Real.sqrt (1 + u ^ 2) * ‖g u‖) volume :=
    ((Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))).aestronglyMeasurable)
      |>.mul hg₂.aestronglyMeasurable.norm
  have hprod_L2 : MemLp (fun u : ℝ ↦ Real.sqrt (1 + u ^ 2) * ‖g u‖) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hprod_meas).mpr ?_
    refine ((hg₂.integrable_norm_pow two_ne_zero).add
      (hug₂.integrable_norm_pow two_ne_zero)).congr (ae_of_all _ fun u ↦ ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), mul_pow,
      Real.sq_sqrt (by positivity), norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  refine (hw_L2.integrable_mul hprod_L2).mono' hg₂.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  simp only [Pi.mul_apply]
  have hpos : 0 < 1 + u ^ 2 := by positivity
  rw [← mul_assoc, ← Real.sqrt_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne',
    Real.sqrt_one, one_mul]

/-- The 1D $L^1$ Mellin–Fourier integral `∫ u : ℝ, g u * exp (-i τ u)`. -/
def mellinL1 (g : ℝ → ℂ) (τ : ℝ) : ℂ :=
  ∫ u : ℝ, g u * Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ))

/-- Definitional evaluation of `mellinL1`. -/
@[simp] theorem mellinL1_apply (g : ℝ → ℂ) (τ : ℝ) :
    mellinL1 g τ = ∫ u : ℝ, g u * Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ)) := by
  unfold mellinL1; rfl

private lemma mellinL1_eq_fourier (g : ℝ → ℂ) (ξ : ℝ) :
    mellinL1 g (2 * π * ξ) = 𝓕 g ξ := by
  rw [mellinL1, Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only; rw [smul_eq_mul, mul_comm (g u)]
  congr 2; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring

private lemma continuous_mellinL1 {g : ℝ → ℂ} (hg₁ : Integrable g volume) :
    Continuous (mellinL1 g) := by
  have hfn : mellinL1 g = fun τ : ℝ ↦ 𝓕 g ((2 * π)⁻¹ * τ) := by
    ext τ; rw [← mellinL1_eq_fourier]; congr 1; field_simp [Real.two_pi_pos.ne']
  rw [hfn]; exact hg₁.continuous_fourier.comp (continuous_const.mul continuous_id)

private lemma memLp_comp_two_pi_inv (F : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun τ : ℝ ↦ ⇑F ((2 * π)⁻¹ * τ)) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦ ⇑F ((2 * π)⁻¹ * τ)) volume :=
    (Lp.aestronglyMeasurable F).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume (show (2 * π)⁻¹ ≠ (0 : ℝ) by positivity))
  exact (memLp_two_iff_integrable_sq_norm hmeas).mpr
    (((Lp.memLp F).integrable_norm_pow two_ne_zero).comp_mul_left' (by positivity))

private lemma mellinL1_sub_eq_setIntegral_Ioc {g : ℝ → ℂ} (hg₂ : MemLp g 2 volume)
    (hug₂ : MemLp (fun u : ℝ ↦ (u : ℂ) * g u) 2 volume) {a b : ℝ} (hab : a ≤ b) :
    let H' : ℝ → ℂ := fun τ ↦
      -Complex.I * ⇑(𝓕 (hug₂.toLp fun u : ℝ ↦ (u : ℂ) * g u) : Lp ℂ 2 (volume : Measure ℝ))
        ((2 * π)⁻¹ * τ)
    mellinL1 g b - mellinL1 g a = ∫ τ in Ioc a b, H' τ := by
  intro H'
  have hg₁ : Integrable g volume := integrable_of_memLp_two_mul hg₂ hug₂
  let ug : ℝ → ℂ := fun u ↦ (u : ℂ) * g u
  let S : ℕ → Set ℝ := fun n ↦ Icc (-(n : ℝ)) (n : ℝ)
  have hugn_mem (n : ℕ) : MemLp ((S n).indicator ug) 2 volume :=
    MemLp.indicator measurableSet_Icc.nullMeasurableSet hug₂
  have hug_ind_int (n : ℕ) : Integrable ((S n).indicator ug) volume := by
    refine (((hg₁.indicator (s := S n) measurableSet_Icc).norm.const_mul (n : ℝ))).mono'
      (hugn_mem n).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    by_cases hu : u ∈ S n
    · rw [indicator_of_mem hu, indicator_of_mem hu]
      dsimp only [ug]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr hu) (norm_nonneg _)
    · simp [hu]
  have htrunc_step (n : ℕ) :
      mellinL1 ((S n).indicator g) b - mellinL1 ((S n).indicator g) a =
        ∫ τ in Ioc a b, (-Complex.I * 𝓕 ((S n).indicator ug) ((2 * π)⁻¹ * τ)) := by
    have hg_ind : Integrable ((S n).indicator g) volume := hg₁.indicator measurableSet_Icc
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦
        (-Complex.I * (p.2 : ℂ)) * (S n).indicator g p.2 *
          Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ)))
        ((volume.restrict (Ioc a b)).prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * ‖(S n).indicator ug p.2‖)
          ((volume.restrict (Ioc a b)).prod volume) :=
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)).mul_prod (hug_ind_int n).norm
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
          (-Complex.I * (p.2 : ℂ)) * (S n).indicator g p.2 *
            Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ)))
          ((volume.restrict (Ioc a b)).prod volume) :=
        (((by fun_prop : Measurable fun p : ℝ × ℝ ↦ (-Complex.I * (p.2 : ℂ))).aestronglyMeasurable
          |>.mul hg_ind.aestronglyMeasurable.comp_snd).mul
          (by fun_prop : Measurable fun p : ℝ × ℝ ↦
            Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ))).aestronglyMeasurable)
      refine hdom.mono' hm (ae_of_all _ fun p ↦ ?_)
      rw [one_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        show -Complex.I * (p.1 : ℂ) * (p.2 : ℂ) = (((-(p.1 * p.2)) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      by_cases hu : p.2 ∈ S n
      · simp [indicator_of_mem hu, ug]
      · simp [indicator_of_notMem hu]
    have hrhs_eq : (∫ τ in Ioc a b, (-Complex.I * 𝓕 ((S n).indicator ug) ((2 * π)⁻¹ * τ))) =
        ∫ τ in Ioc a b, ∫ u : ℝ, (-Complex.I * (u : ℂ)) * (S n).indicator g u *
          Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
      have hm_eq : 𝓕 ((S n).indicator ug) ((2 * π)⁻¹ * τ) = mellinL1 ((S n).indicator ug) τ := by
        rw [← mellinL1_eq_fourier]; congr 1; field_simp [Real.two_pi_pos.ne']
      rw [hm_eq, mellinL1, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      by_cases hu : u ∈ S n <;> simp [indicator_of_mem, indicator_of_notMem, hu, ug]; ring
    rw [hrhs_eq, integral_integral_swap hprod_int]
    have h_exp (c : ℝ) : Integrable (fun u : ℝ ↦
        (S n).indicator g u * Complex.exp (-Complex.I * (c : ℂ) * (u : ℂ))) volume :=
      hg_ind.norm.mono' (hg_ind.aestronglyMeasurable.mul (by fun_prop)) (ae_of_all _ fun u ↦ by
        rw [norm_mul, show -Complex.I * (c : ℂ) * (u : ℂ) = (((-(c * u)) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one])
    have hlhs_eq : mellinL1 ((S n).indicator g) b - mellinL1 ((S n).indicator g) a =
        ∫ u : ℝ, (S n).indicator g u *
          (Complex.exp (-Complex.I * (b : ℂ) * (u : ℂ)) -
            Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ))) := by
      rw [mellinL1, mellinL1, ← integral_sub (h_exp b) (h_exp a)]
      exact integral_congr_ae (ae_of_all _ fun u ↦ by ring)
    rw [hlhs_eq]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    have hd (τ : ℝ) : HasDerivAt
        (fun t : ℝ ↦ (S n).indicator g u * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)))
        ((-Complex.I * (u : ℂ)) * (S n).indicator g u *
          Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ))) τ := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -Complex.I * (t : ℂ) * (u : ℂ))
          (-Complex.I * (u : ℂ)) τ := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul (-Complex.I)).mul_const
          (u : ℂ)
      exact (hlin.cexp.const_mul ((S n).indicator g u)).congr_deriv (by ring)
    have hc : Continuous (fun τ : ℝ ↦ (-Complex.I * (u : ℂ)) * (S n).indicator g u *
        Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ))) := by fun_prop
    rw [← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ) (hc.intervalIntegrable a b)]
    ring
  have hpt_tendsto : ∀ᵐ u : ℝ ∂volume,
      Tendsto (fun n : ℕ ↦ (S n).indicator g u) atTop (𝓝 (g u)) := by
    refine ae_of_all _ fun u ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|u|⌉₊] with n hn
    exact (indicator_of_mem (abs_le.mp ((Nat.le_ceil |u|).trans (Nat.cast_le.mpr hn))) g).symm
  have hlhs_lim (τ : ℝ) :
      Tendsto (fun n : ℕ ↦ mellinL1 ((S n).indicator g) τ) atTop (𝓝 (mellinL1 g τ)) := by
    refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖g u‖)
      (fun n ↦ ((hg₁.indicator measurableSet_Icc).aestronglyMeasurable).mul (by fun_prop))
      hg₁.norm (fun n ↦ ae_of_all _ fun u ↦ ?_) ?_
    · rw [norm_mul, show -Complex.I * (τ : ℂ) * (u : ℂ) = (((-(τ * u)) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact norm_indicator_le_norm_self g u
    · filter_upwards [hpt_tendsto] with u hu; exact hu.mul tendsto_const_nhds
  let unLp : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦ (hugn_mem n).toLp ((S n).indicator ug)
  let uLp : Lp ℂ 2 (volume : Measure ℝ) := hug₂.toLp ug
  have hug_L2_tendsto : Tendsto unLp atTop (𝓝 uLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tendsto :
        Tendsto (fun n : ℕ ↦ ∫ u : ℝ, ‖(S n).indicator ug u - ug u‖ ^ 2) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖ug u‖ ^ 2)
        (fun n ↦ (((hugn_mem n).aestronglyMeasurable.sub
          hug₂.aestronglyMeasurable).norm.pow 2))
        (hug₂.integrable_norm_pow two_ne_zero) (fun n ↦ ae_of_all _ fun u ↦ ?_) ?_
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hu : u ∈ S n <;> simp [indicator_of_mem, indicator_of_notMem, hu]
      · refine ae_of_all _ fun u ↦ tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈|u|⌉₊] with n hn
        have hu : u ∈ S n := abs_le.mp ((Nat.le_ceil |u|).trans (Nat.cast_le.mpr hn))
        simp [indicator_of_mem hu]
    have hnorm_eq (n : ℕ) :
        ‖unLp n - uLp‖ = Real.sqrt (∫ u : ℝ, ‖(S n).indicator ug u - ug u‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Lp.integral_norm_sq_eq_norm_sq]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (unLp n) uLp, (hugn_mem n).coeFn_toLp, hug₂.coeFn_toLp]
        with u hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    simp_rw [hnorm_eq]
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    rwa [Real.sqrt_zero] at hcomp
  have hF_tendsto :
      Tendsto (fun n : ℕ ↦ (𝓕 (unLp n) : Lp ℂ 2 (volume : Measure ℝ)))
        atTop (𝓝 (𝓕 uLp : Lp ℂ 2 (volume : Measure ℝ))) :=
    ((FourierTransform.fourierCLM ℂ (Lp ℂ 2 (volume : Measure ℝ))).continuous.tendsto uLp).comp
      hug_L2_tendsto
  have hrhs_lim :
      Tendsto (fun n : ℕ ↦ ∫ τ in Ioc a b, (-Complex.I * 𝓕 ((S n).indicator ug) ((2 * π)⁻¹ * τ)))
        atTop (𝓝 (∫ τ in Ioc a b, H' τ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd (n : ℕ) :
        ‖(∫ τ in Ioc a b, (-Complex.I * 𝓕 ((S n).indicator ug) ((2 * π)⁻¹ * τ))) -
            ∫ τ in Ioc a b, H' τ‖ ≤
          Real.sqrt (2 * π * (b - a)) * ‖(𝓕 (unLp n) : Lp ℂ 2 (volume : Measure ℝ)) - 𝓕 uLp‖ := by
      let Fn : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (unLp n)
      let F : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 uLp
      have hqmp : QuasiMeasurePreserving (fun τ : ℝ ↦ (2 * π)⁻¹ * τ) volume volume :=
        Measure.quasiMeasurePreserving_smul volume (show (2 * π)⁻¹ ≠ (0 : ℝ) by positivity)
      have hFn_comp := hqmp.ae_eq_comp ((hug_ind_int n).coeFn_fourier_toLp (hugn_mem n))
      have h1_int : IntegrableOn (fun τ : ℝ ↦ -Complex.I * ⇑Fn ((2 * π)⁻¹ * τ)) (Ioc a b) volume :=
        memLp_one_iff_integrable.mp
          ((((memLp_comp_two_pi_inv Fn).const_mul (-Complex.I)).restrict
            (Ioc a b)).mono_exponent one_le_two)
      have h2_int : IntegrableOn H' (Ioc a b) volume :=
        memLp_one_iff_integrable.mp
          ((((memLp_comp_two_pi_inv F).const_mul (-Complex.I)).restrict
            (Ioc a b)).mono_exponent one_le_two)
      have hcongr_n : (∫ τ in Ioc a b, (-Complex.I * 𝓕 ((S n).indicator ug) ((2 * π)⁻¹ * τ))) =
          ∫ τ in Ioc a b, (-Complex.I * ⇑Fn ((2 * π)⁻¹ * τ)) := by
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [hFn_comp] with τ hτ _
        dsimp only [Function.comp_apply] at hτ; rw [hτ]
      rw [hcongr_n, ← integral_sub h1_int h2_int]
      have hdiff_L2 : MemLp (fun τ : ℝ ↦ ⇑Fn ((2 * π)⁻¹ * τ) - ⇑F ((2 * π)⁻¹ * τ)) 2 volume :=
        (memLp_comp_two_pi_inv (Fn - F)).ae_eq (hqmp.ae_eq_comp (Lp.coeFn_sub Fn F))
      have hcs_norm :
          (∫ τ in Ioc a b, ‖(-Complex.I * ⇑Fn ((2 * π)⁻¹ * τ)) - H' τ‖) ≤
            Real.sqrt (b - a) *
              Real.sqrt (∫ τ : ℝ, ‖⇑Fn ((2 * π)⁻¹ * τ) - ⇑F ((2 * π)⁻¹ * τ)‖ ^ 2) := by
        have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        have h1_L2 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2)
            (volume.restrict (Ioc a b)) := memLp_const (1 : ℝ)
        have h2_L2 : MemLp (fun τ : ℝ ↦ ‖⇑Fn ((2 * π)⁻¹ * τ) - ⇑F ((2 * π)⁻¹ * τ)‖)
            (ENNReal.ofReal 2) (volume.restrict (Ioc a b)) := by
          rw [← h2_eq]; exact hdiff_L2.norm.restrict (Ioc a b)
        have hlhs_cs : (∫ τ in Ioc a b, ‖(-Complex.I * ⇑Fn ((2 * π)⁻¹ * τ)) - H' τ‖) =
            ∫ τ in Ioc a b, ‖(1 : ℝ)‖ * ‖‖⇑Fn ((2 * π)⁻¹ * τ) - ⇑F ((2 * π)⁻¹ * τ)‖‖ := by
          refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
          dsimp only [H']
          rw [← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_one, one_mul, norm_norm]
        rw [hlhs_cs]
        refine (MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
          Real.HolderConjugate.two_two h1_L2 h2_L2).trans ?_
        have h_one_norm : (∫ _ : ℝ in Ioc a b, ‖(1 : ℝ)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
            Real.sqrt (b - a) := by simp [Real.volume_real_Ioc_of_le hab, Real.sqrt_eq_rpow]
        have h_two_le :
            (∫ τ in Ioc a b, ‖‖⇑Fn ((2 * π)⁻¹ * τ) - ⇑F ((2 * π)⁻¹ * τ)‖‖ ^ (2 : ℝ)) ^
                (1 / (2 : ℝ)) ≤
              Real.sqrt (∫ τ : ℝ, ‖⇑Fn ((2 * π)⁻¹ * τ) - ⇑F ((2 * π)⁻¹ * τ)‖ ^ 2) := by
          rw [Real.sqrt_eq_rpow]
          refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) ?_ (by positivity)
          have h_eq : (∫ τ in Ioc a b,
                ‖‖⇑Fn ((2 * π)⁻¹ * τ) - ⇑F ((2 * π)⁻¹ * τ)‖‖ ^ (2 : ℝ)) =
              ∫ τ in Ioc a b, ‖⇑Fn ((2 * π)⁻¹ * τ) - ⇑F ((2 * π)⁻¹ * τ)‖ ^ 2 :=
            setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ by rw [norm_norm, Real.rpow_two]
          rw [h_eq]
          exact setIntegral_le_integral (hdiff_L2.integrable_norm_pow two_ne_zero)
            (ae_of_all _ fun _ ↦ sq_nonneg _)
        rw [h_one_norm]; exact mul_le_mul_of_nonneg_left h_two_le (Real.sqrt_nonneg _)
      have hchg := Measure.integral_comp_mul_left (fun ξ : ℝ ↦ ‖⇑Fn ξ - ⇑F ξ‖ ^ 2) (2 * π)⁻¹
      rw [inv_inv, abs_of_pos Real.two_pi_pos, smul_eq_mul] at hchg
      have hF_norm_sq : (∫ ξ : ℝ, ‖⇑Fn ξ - ⇑F ξ‖ ^ 2) = ‖Fn - F‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub Fn F] with ξ hξ
        rw [hξ, Pi.sub_apply]
      calc ‖∫ τ in Ioc a b, (-Complex.I * ⇑Fn ((2 * π)⁻¹ * τ) - H' τ)‖
          ≤ ∫ τ in Ioc a b, ‖(-Complex.I * ⇑Fn ((2 * π)⁻¹ * τ)) - H' τ‖ :=
            norm_integral_le_integral_norm _
        _ ≤ Real.sqrt (b - a) *
              Real.sqrt (∫ τ : ℝ, ‖⇑Fn ((2 * π)⁻¹ * τ) - ⇑F ((2 * π)⁻¹ * τ)‖ ^ 2) := hcs_norm
        _ = Real.sqrt (b - a) * Real.sqrt ((2 * π) * ‖Fn - F‖ ^ 2) := by rw [hchg, hF_norm_sq]
        _ = Real.sqrt (2 * π * (b - a)) * ‖Fn - F‖ := by
              rw [Real.sqrt_mul Real.two_pi_pos.le, Real.sqrt_sq (norm_nonneg _), ← mul_assoc,
                ← Real.sqrt_mul (sub_nonneg.mpr hab), mul_comm (b - a)]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
    have h0 := (tendsto_iff_norm_sub_tendsto_zero.mp hF_tendsto).const_mul
      (Real.sqrt (2 * π * (b - a)))
    rwa [mul_zero] at h0
  exact tendsto_nhds_unique ((hlhs_lim b).sub (hlhs_lim a))
    (hrhs_lim.congr fun n ↦ (htrunc_step n).symm)

private lemma ae_eq_of_forall_setIntegral_Ioc_eq {f₁ f₂ : ℝ → ℂ}
    (h₁ : ∀ a b : ℝ, IntegrableOn f₁ (Ioc a b) volume)
    (h₂ : ∀ a b : ℝ, IntegrableOn f₂ (Ioc a b) volume)
    (heq : ∀ a b : ℝ, a ≤ b → ∫ t in Ioc a b, f₁ t = ∫ t in Ioc a b, f₂ t) :
    f₁ =ᵐ[volume] f₂ := by
  let S : Set (Set ℝ) := {s | ∃ a b : ℝ, a < b ∧ Ioc a b = s}
  have hgen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom S := by
    rw [BorelSpace.measurable_eq (α := ℝ)]; exact borel_eq_generateFrom_Ioc ℝ
  have hpi : IsPiSystem S := by
    rintro s₁ ⟨a₁, b₁, _, rfl⟩ s₂ ⟨a₂, b₂, _, rfl⟩ hne
    rw [Ioc_inter_Ioc] at hne ⊢
    obtain ⟨x, hx⟩ := hne
    exact ⟨max a₁ a₂, min b₁ b₂, lt_of_lt_of_le hx.1 hx.2, rfl⟩
  have hspan : IsCountablySpanning S := by
    refine ⟨fun n : ℕ ↦ Ioc (-(n : ℝ) - 1) ((n : ℝ) + 1), fun n ↦ ⟨-(n : ℝ) - 1, (n : ℝ) + 1,
      by linarith [Nat.cast_nonneg (α := ℝ) n], rfl⟩, ?_⟩
    ext x; simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
    exact ⟨⌈|x|⌉₊, by linarith [neg_abs_le x, Nat.le_ceil |x|],
      by linarith [le_abs_self x, Nat.le_ceil |x|]⟩
  obtain ⟨v, hv, hcover⟩ := hspan
  have hdiff_zero : (fun t ↦ f₁ t - f₂ t) =ᵐ[volume] 0 := by
    refine TauCeti.ae_eq_zero_of_setIntegral_eq_zero_of_isPiSystem hgen hpi v hv hcover ?_ ?_
    · intro n; obtain ⟨a, b, _, hvn⟩ := hv n; exact hvn ▸ (h₁ a b).sub (h₂ a b)
    · rintro s ⟨a, b, hab, rfl⟩; rw [integral_sub (h₁ a b) (h₂ a b), heq a b hab.le, sub_self]
  exact hdiff_zero.mono fun t ht ↦ sub_eq_zero.mp ht

/-- The unitary Mellin-side phase multiplier `becknerPhaseDim d m τ` intertwining the radial modes
of `𝓕 f` and `f` on `ℝᵈ` for harmonic degree `m`. -/
def becknerPhaseDim (d m : ℕ) (τ : ℝ) : ℂ :=
  (-Complex.I) ^ m * (π : ℂ) ^ (-Complex.I * (τ : ℂ)) *
    Complex.Gamma (((d : ℂ) / 2 + (m : ℂ) + Complex.I * (τ : ℂ)) / 2) /
    Complex.Gamma (((d : ℂ) / 2 + (m : ℂ) - Complex.I * (τ : ℂ)) / 2)

/-- Definitional unfolding of `becknerPhaseDim`. -/
theorem becknerPhaseDim_def (d m : ℕ) (τ : ℝ) :
    becknerPhaseDim d m τ =
      (-Complex.I) ^ m * (π : ℂ) ^ (-Complex.I * (τ : ℂ)) *
        Complex.Gamma (((d : ℂ) / 2 + (m : ℂ) + Complex.I * (τ : ℂ)) / 2) /
        Complex.Gamma (((d : ℂ) / 2 + (m : ℂ) - Complex.I * (τ : ℂ)) / 2) := by
  unfold becknerPhaseDim; rfl

private lemma norm_becknerPhaseDim {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (τ : ℝ) :
    ‖becknerPhaseDim d m τ‖ = 1 := by
  let a : ℂ := ((d : ℂ) / 2 + (m : ℂ) + Complex.I * (τ : ℂ)) / 2
  have ha_re : a.re = ((d : ℝ) / 2 + (m : ℝ)) / 2 := by simp [a]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have ha_pos : 0 < a.re := by rw [ha_re]; positivity
  have hconj : ((d : ℂ) / 2 + (m : ℂ) - Complex.I * (τ : ℂ)) / 2 = star a := by
    simp [a, RCLike.star_def, sub_eq_add_neg]
  have hGne : ‖Complex.Gamma a‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero (Complex.nonpole_of_re_pos ha_pos))
  rw [becknerPhaseDim, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow,
    one_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    show (-Complex.I * (τ : ℂ)).re = 0 by simp, Real.rpow_zero, one_mul, hconj,
    RCLike.star_def, Complex.Gamma_conj, Complex.norm_conj, div_self hGne]

private lemma hasDerivAt_becknerPhaseDim {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (τ : ℝ) :
    HasDerivAt (becknerPhaseDim d m)
      (Complex.I *
        (((Complex.digamma (((d : ℂ) / 2 + (m : ℂ) + Complex.I * (τ : ℂ)) / 2)).re -
          Real.log π : ℝ) : ℂ) * becknerPhaseDim d m τ) τ := by
  let a : ℝ → ℂ := fun t ↦ ((d : ℂ) / 2 + (m : ℂ) + Complex.I * (t : ℂ)) / 2
  let b : ℝ → ℂ := fun t ↦ ((d : ℂ) / 2 + (m : ℂ) - Complex.I * (t : ℂ)) / 2
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have ha_pos : 0 < (a τ).re := by
    have h : (a τ).re = ((d : ℝ) / 2 + (m : ℝ)) / 2 := by simp [a]
    rw [h]; positivity
  have hb_pos : 0 < (b τ).re := by
    have h : (b τ).re = ((d : ℝ) / 2 + (m : ℝ)) / 2 := by simp [b]
    rw [h]; positivity
  have ha_d : HasDerivAt a (Complex.I / 2) τ := by
    simpa [a] using (((Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul Complex.I).const_add
      ((d : ℂ) / 2 + (m : ℂ))).div_const (2 : ℂ)
  have hb_d : HasDerivAt b (-Complex.I / 2) τ := by
    simpa [b, neg_div] using (((Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul
      Complex.I).const_sub ((d : ℂ) / 2 + (m : ℂ))).div_const (2 : ℂ)
  have hGa : HasDerivAt (fun t ↦ Complex.Gamma (a t))
      (Complex.digamma (a τ) * Complex.Gamma (a τ) * (Complex.I / 2)) τ := by
    refine ((Complex.differentiableAt_Gamma (a τ)
      (Complex.nonpole_of_re_pos ha_pos)).hasDerivAt.comp τ ha_d).congr_deriv ?_
    rw [Complex.digamma_def, logDeriv_apply,
      div_mul_cancel₀ _ (Complex.Gamma_ne_zero (Complex.nonpole_of_re_pos ha_pos))]
  have hGb : HasDerivAt (fun t ↦ Complex.Gamma (b t))
      (Complex.digamma (b τ) * Complex.Gamma (b τ) * (-Complex.I / 2)) τ := by
    refine ((Complex.differentiableAt_Gamma (b τ)
      (Complex.nonpole_of_re_pos hb_pos)).hasDerivAt.comp τ hb_d).congr_deriv ?_
    rw [Complex.digamma_def, logDeriv_apply,
      div_mul_cancel₀ _ (Complex.Gamma_ne_zero (Complex.nonpole_of_re_pos hb_pos))]
  have hpi_d : HasDerivAt (fun t : ℝ ↦ (π : ℂ) ^ (-Complex.I * (t : ℂ)))
      ((-Complex.I * (Real.log π : ℂ)) * (π : ℂ) ^ (-Complex.I * (τ : ℂ))) τ := by
    have hfun : (fun t : ℝ ↦ (π : ℂ) ^ (-Complex.I * (t : ℂ))) =
        fun t : ℝ ↦ Complex.exp ((Real.log π : ℂ) * (-Complex.I * (t : ℂ))) := by
      ext t; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
        ← Complex.ofReal_log Real.pi_pos.le]
    rw [hfun]
    have hlin : HasDerivAt (fun t : ℝ ↦ (Real.log π : ℂ) * (-Complex.I * (t : ℂ)))
        ((Real.log π : ℂ) * (-Complex.I)) τ := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul (-Complex.I)).const_mul
        (Real.log π : ℂ)
    exact hlin.cexp.congr_deriv (by rw [← congrFun hfun τ]; ring)
  have hGb_ne : Complex.Gamma (b τ) ≠ 0 :=
    Complex.Gamma_ne_zero (Complex.nonpole_of_re_pos hb_pos)
  refine (((hpi_d.const_mul ((-Complex.I) ^ m)).mul hGa).div hGb hGb_ne).congr_deriv ?_
  have hb_star : b τ = star (a τ) := by simp [a, b, RCLike.star_def, sub_eq_add_neg]
  have hpsi_sum : Complex.digamma (a τ) + Complex.digamma (b τ) =
      2 * ((Complex.digamma (a τ)).re : ℂ) := by
    rw [hb_star, Complex.digamma_conj_of_re_pos ha_pos, RCLike.star_def, Complex.add_conj]
    push_cast; ring
  have hpsi_eq : Complex.digamma (((d : ℂ) / 2 + (m : ℂ) - Complex.I * (τ : ℂ)) / 2) =
      2 * ((Complex.digamma (((d : ℂ) / 2 + (m : ℂ) + Complex.I * (τ : ℂ)) / 2)).re : ℂ) -
        Complex.digamma (((d : ℂ) / 2 + (m : ℂ) + Complex.I * (τ : ℂ)) / 2) := by
    linear_combination hpsi_sum
  simp only [Pi.mul_apply, becknerPhaseDim, a, b]
  rw [hpsi_eq]; push_cast; field_simp [hGb_ne]; ring

private lemma continuous_digamma_line {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    Continuous (fun τ : ℝ ↦
      (Complex.digamma (((d : ℂ) / 2 + (m : ℂ) + Complex.I * (τ : ℂ)) / 2)).re - Real.log π) := by
  let a : ℝ → ℂ := fun t ↦ ((d : ℂ) / 2 + (m : ℂ) + Complex.I * (t : ℂ)) / 2
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have ha_cont : Continuous a := by fun_prop
  have hdiff : Continuous fun t : ℝ ↦ Complex.digamma (a t) := by
    rw [continuous_iff_continuousAt]
    intro t
    have ha_pos : 0 < (a t).re := by
      have h : (a t).re = ((d : ℝ) / 2 + (m : ℝ)) / 2 := by simp [a]
      rw [h]; positivity
    have hG_ne : Complex.Gamma (a t) ≠ 0 := Complex.Gamma_ne_zero (Complex.nonpole_of_re_pos ha_pos)
    have hG_diff : AnalyticAt ℂ Complex.Gamma (a t) :=
      DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re})
        (fun z hz ↦ (Complex.differentiableAt_Gamma z
          (Complex.nonpole_of_re_pos hz)).differentiableWithinAt)
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds ha_pos)
    have hlogD : ContinuousAt (logDeriv Complex.Gamma) (a t) := by
      have hfun : logDeriv Complex.Gamma = fun z ↦ deriv Complex.Gamma z / Complex.Gamma z := by
        ext z; rw [logDeriv_apply]
      rw [hfun]; exact (hG_diff.deriv.continuousAt.div hG_diff.continuousAt hG_ne)
    exact (Complex.digamma_def ▸ hlogD).comp ha_cont.continuousAt
  exact (Complex.continuous_re.comp hdiff).sub continuous_const

private lemma plancherel_mellinL1_norm_sq {g : ℝ → ℂ} (hg₂ : MemLp g 2 volume)
    (hug₂ : MemLp (fun u : ℝ ↦ (u : ℂ) * g u) 2 volume) :
    Integrable (fun τ : ℝ ↦ ‖mellinL1 g τ‖ ^ 2) volume ∧
      2 * π * ∫ u : ℝ, ‖g u‖ ^ 2 = ∫ τ : ℝ, ‖mellinL1 g τ‖ ^ 2 := by
  have hg₁ : Integrable g volume := integrable_of_memLp_two_mul hg₂ hug₂
  have hf₂ : MemLp (𝓕 g) 2 volume := hg₁.memLp_fourier_two hg₂
  have hint_xi : Integrable (fun ξ : ℝ ↦ ‖mellinL1 g (2 * π * ξ)‖ ^ 2) volume :=
    (hf₂.integrable_norm_pow two_ne_zero).congr
      (ae_of_all _ fun ξ ↦ by dsimp only; rw [mellinL1_eq_fourier])
  have hint_tau : Integrable (fun τ : ℝ ↦ ‖mellinL1 g τ‖ ^ 2) volume :=
    (integrable_comp_mul_left_iff
      (g := fun τ : ℝ ↦ ‖mellinL1 g τ‖ ^ 2) Real.two_pi_pos.ne').mp hint_xi
  refine ⟨hint_tau, ?_⟩
  have hnorm_eq : ∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ 2 = ∫ u : ℝ, ‖g u‖ ^ 2 := by
    have h1 : ∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ 2 = ‖(𝓕 (hg₂.toLp g) : Lp ℂ 2 volume)‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hg₁.coeFn_fourier_toLp hg₂] with ξ hξ
      rw [hξ]
    have h2 : ∫ u : ℝ, ‖g u‖ ^ 2 = ‖hg₂.toLp g‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hg₂.coeFn_toLp] with u hu
      rw [hu]
    rw [h1, h2, Lp.norm_fourier_eq]
  have hlhs_xi : (∫ ξ : ℝ, ‖mellinL1 g (2 * π * ξ)‖ ^ 2) = ∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ 2 :=
    integral_congr_ae (ae_of_all _ fun ξ ↦ by dsimp only; rw [mellinL1_eq_fourier])
  have hscale := Measure.integral_comp_mul_left (fun τ : ℝ ↦ ‖mellinL1 g τ‖ ^ 2) (2 * π)
  rw [abs_of_pos (inv_pos.mpr Real.two_pi_pos), smul_eq_mul] at hscale
  rw [← hnorm_eq, ← hlhs_xi, hscale, mul_inv_cancel_left₀ Real.two_pi_pos.ne']

private lemma plancherel_mellinL1_log {g : ℝ → ℂ} (hg₂ : MemLp g 2 volume)
    (hug₂ : MemLp (fun u : ℝ ↦ (u : ℂ) * g u) 2 volume) :
    let H' : ℝ → ℂ := fun τ ↦
      -Complex.I * ⇑(𝓕 (hug₂.toLp fun u : ℝ ↦ (u : ℂ) * g u) : Lp ℂ 2 (volume : Measure ℝ))
        ((2 * π)⁻¹ * τ)
    Integrable (fun τ : ℝ ↦ (Complex.I * star (mellinL1 g τ) * H' τ).re) volume ∧
      2 * π * ∫ u : ℝ, u * ‖g u‖ ^ 2 =
        ∫ τ : ℝ, (Complex.I * star (mellinL1 g τ) * H' τ).re := by
  intro H'
  have hg₁ : Integrable g volume := integrable_of_memLp_two_mul hg₂ hug₂
  let ug : ℝ → ℂ := fun u ↦ (u : ℂ) * g u
  have hinner := MeasureTheory.Lp.inner_fourier_eq (hg₂.toLp g) (hug₂.toLp ug)
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at hinner
  let Fg : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (hg₂.toLp g)
  let Fug : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (hug₂.toLp ug)
  have hint_prod : Integrable (fun ξ : ℝ ↦ (star (𝓕 g ξ) * ⇑Fug ξ).re) volume := by
    have hm1 : MemLp (fun ξ : ℝ ↦ star (𝓕 g ξ)) 2 volume := by
      refine (memLp_two_iff_integrable_sq_norm
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable
          (hg₁.memLp_fourier_two hg₂).aestronglyMeasurable)).mpr ?_
      exact ((hg₁.memLp_fourier_two hg₂).integrable_norm_pow two_ne_zero).congr
        (ae_of_all _ fun ξ ↦ by simp)
    exact (hm1.integrable_mul (Lp.memLp Fug)).re
  have hpt_xi (ξ : ℝ) :
      (star (𝓕 g ξ) * ⇑Fug ξ).re =
        (Complex.I * star (mellinL1 g (2 * π * ξ)) * H' (2 * π * ξ)).re := by
    have hinv : (2 * π)⁻¹ * (2 * π * ξ) = ξ := inv_mul_cancel_left₀ Real.two_pi_pos.ne' ξ
    dsimp only [H']; rw [mellinL1_eq_fourier, hinv]; congr 1
    change star (𝓕 g ξ) * ⇑Fug ξ = Complex.I * star (𝓕 g ξ) * (-Complex.I * ⇑Fug ξ)
    ring_nf; rw [Complex.I_sq]; ring
  have hint_tau : Integrable (fun τ : ℝ ↦ (Complex.I * star (mellinL1 g τ) * H' τ).re) volume :=
    (integrable_comp_mul_left_iff
      (g := fun τ : ℝ ↦ (Complex.I * star (mellinL1 g τ) * H' τ).re)
      Real.two_pi_pos.ne').mp (hint_prod.congr (ae_of_all _ hpt_xi))
  refine ⟨hint_tau, ?_⟩
  have hre_inner := congrArg Complex.reCLM hinner
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner Fg Fug),
    ← Complex.reCLM.integral_comp_comm
      (L2.integrable_inner (hg₂.toLp g) (hug₂.toLp ug))] at hre_inner
  have hlhs_eq : (∫ ξ : ℝ, Complex.reCLM (inner ℂ (⇑Fg ξ) (⇑Fug ξ))) =
      ∫ ξ : ℝ, (Complex.I * star (mellinL1 g (2 * π * ξ)) * H' (2 * π * ξ)).re := by
    refine integral_congr_ae ?_
    filter_upwards [hg₁.coeFn_fourier_toLp hg₂] with ξ hξ
    rw [Complex.reCLM_apply, hξ, RCLike.inner_apply', ← hpt_xi]; rfl
  have hrhs_eq : (∫ u : ℝ, Complex.reCLM (inner ℂ (⇑(hg₂.toLp g) u) (⇑(hug₂.toLp ug) u))) =
      ∫ u : ℝ, u * ‖g u‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hg₂.coeFn_toLp, hug₂.coeFn_toLp] with u hu1 hu2
    dsimp only [ug]
    rw [Complex.reCLM_apply, hu1, hu2, RCLike.inner_apply', mul_left_comm,
      mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hlhs_eq, hrhs_eq] at hre_inner
  have hscale := Measure.integral_comp_mul_left
    (fun τ : ℝ ↦ (Complex.I * star (mellinL1 g τ) * H' τ).re) (2 * π)
  rw [abs_of_pos (inv_pos.mpr Real.two_pi_pos), smul_eq_mul] at hscale
  rw [← hre_inner, hscale, mul_inv_cancel_left₀ Real.two_pi_pos.ne']

/-- One-dimensional $L^2$ logarithmic uncertainty inequality for a spherical-harmonic mode pair
intertwined by `becknerPhaseDim d m`. -/
theorem beckner_mode_L2_le {d : ℕ} (hd : 1 ≤ d) (m : ℕ) {g₁ g₂ : ℝ → ℂ}
    (hg₁ : MemLp g₁ 2 volume) (hug₁ : MemLp (fun u : ℝ ↦ (u : ℂ) * g₁ u) 2 volume)
    (hg₂ : MemLp g₂ 2 volume) (hug₂ : MemLp (fun u : ℝ ↦ (u : ℂ) * g₂ u) 2 volume)
    (hintertwine : ∀ᵐ τ : ℝ ∂volume, mellinL1 g₂ (-τ) = becknerPhaseDim d m τ * mellinL1 g₁ τ) :
    ((Complex.digamma ((d : ℂ) / 4)).re - Real.log π) * (∫ u : ℝ, ‖g₁ u‖ ^ 2) ≤
      (∫ u : ℝ, u * ‖g₁ u‖ ^ 2) + (∫ u : ℝ, u * ‖g₂ u‖ ^ 2) := by
  have hg₁_L1 : Integrable g₁ volume := integrable_of_memLp_two_mul hg₁ hug₁
  have hg₂_L1 : Integrable g₂ volume := integrable_of_memLp_two_mul hg₂ hug₂
  let H : ℝ → ℂ := mellinL1 g₁
  let G : ℝ → ℂ := mellinL1 g₂
  let H' : ℝ → ℂ := fun τ ↦
    -Complex.I * ⇑(𝓕 (hug₁.toLp fun u : ℝ ↦ (u : ℂ) * g₁ u) : Lp ℂ 2 (volume : Measure ℝ))
      ((2 * π)⁻¹ * τ)
  let G' : ℝ → ℂ := fun τ ↦
    -Complex.I * ⇑(𝓕 (hug₂.toLp fun u : ℝ ↦ (u : ℂ) * g₂ u) : Lp ℂ 2 (volume : Measure ℝ))
      ((2 * π)⁻¹ * τ)
  let φ : ℝ → ℝ := fun τ ↦
    (Complex.digamma (((d : ℂ) / 2 + (m : ℂ) + Complex.I * (τ : ℂ)) / 2)).re - Real.log π
  have hH_cont : Continuous H := continuous_mellinL1 hg₁_L1
  have hG_cont : Continuous G := continuous_mellinL1 hg₂_L1
  have hΘ_cont : Continuous (becknerPhaseDim d m) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_becknerPhaseDim hd m τ).continuousAt
  have hinter_all : ∀ τ : ℝ, G (-τ) = becknerPhaseDim d m τ * H τ :=
    fun τ ↦ congrFun (Continuous.ae_eq_iff_eq (μ := volume) (hG_cont.comp continuous_neg)
      (hΘ_cont.mul hH_cont) |>.mp hintertwine) τ
  have hH'_L2 : MemLp H' 2 volume :=
    (memLp_comp_two_pi_inv (𝓕 (hug₁.toLp fun u : ℝ ↦ (u : ℂ) * g₁ u))).const_mul (-Complex.I)
  have hG'_L2 : MemLp G' 2 volume :=
    (memLp_comp_two_pi_inv (𝓕 (hug₂.toLp fun u : ℝ ↦ (u : ℂ) * g₂ u))).const_mul (-Complex.I)
  have hG'_neg_L2 : MemLp (fun τ : ℝ ↦ -G' (-τ)) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦ -G' (-τ)) volume :=
      (hG'_L2.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving).neg
    exact (memLp_two_iff_integrable_sq_norm hmeas).mpr
      (by simpa only [norm_neg] using (hG'_L2.integrable_norm_pow two_ne_zero).comp_neg)
  let Θ' : ℝ → ℂ := fun τ ↦ Complex.I * (φ τ : ℂ) * becknerPhaseDim d m τ
  have hΘ'_cont : Continuous Θ' :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_digamma_line hd m))).mul
      hΘ_cont)
  have hp2_mem : MemLp (fun τ : ℝ ↦ becknerPhaseDim d m τ * H' τ) 2 volume :=
    hH'_L2.mono (hΘ_cont.aestronglyMeasurable.mul hH'_L2.aestronglyMeasurable)
      (ae_of_all _ fun τ ↦ by rw [norm_mul, norm_becknerPhaseDim hd m τ, one_mul])
  have h1_Ioc (a b : ℝ) : IntegrableOn (fun τ : ℝ ↦ -G' (-τ)) (Ioc a b) volume :=
    memLp_one_iff_integrable.mp ((hG'_neg_L2.restrict (Ioc a b)).mono_exponent one_le_two)
  have h2_Ioc (a b : ℝ) : IntegrableOn (fun τ : ℝ ↦ Θ' τ * H τ + becknerPhaseDim d m τ * H' τ)
      (Ioc a b) volume :=
    (hΘ'_cont.mul hH_cont).integrableOn_Ioc.add
      (memLp_one_iff_integrable.mp ((hp2_mem.restrict (Ioc a b)).mono_exponent one_le_two))
  have hprod_Ioc (a b : ℝ) (hab : a ≤ b) :
      (∫ τ in Ioc a b, -G' (-τ)) = ∫ τ in Ioc a b, (Θ' τ * H τ + becknerPhaseDim d m τ * H' τ) := by
    have hG_ftc : (∫ τ in Ioc a b, -G' (-τ)) = G (-b) - G (-a) := by
      have hchg : (∫ τ in Ioc a b, -G' (-τ)) = -(∫ s in Ioc (-b) (-a), G' s) := by
        rw [integral_neg]; congr 1
        have h := intervalIntegral.integral_comp_neg (a := a) (b := b) (f := G')
        rwa [intervalIntegral.integral_of_le hab,
          intervalIntegral.integral_of_le (neg_le_neg hab)] at h
      rw [hchg, ← mellinL1_sub_eq_setIntegral_Ioc hg₂ hug₂ (neg_le_neg hab)]; ring
    have hp1 : IntegrableOn (fun τ : ℝ ↦ Θ' τ * H τ) (Ioc a b) volume :=
      (hΘ'_cont.mul hH_cont).integrableOn_Ioc
    have hp2 : IntegrableOn (fun τ : ℝ ↦ becknerPhaseDim d m τ * H' τ) (Ioc a b) volume :=
      memLp_one_iff_integrable.mp ((hp2_mem.restrict (Ioc a b)).mono_exponent one_le_two)
    have hΘ_ftc (x y : ℝ) (hxy : x ≤ y) :
        becknerPhaseDim d m y - becknerPhaseDim d m x = ∫ t in Ioc x y, Θ' t := by
      rw [← intervalIntegral.integral_of_le hxy]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_becknerPhaseDim hd m t) (hΘ'_cont.intervalIntegrable x y)).symm
    have hH_ftc (x y : ℝ) (hxy : x ≤ y) : H y - H x = ∫ s in Ioc x y, H' s :=
      mellinL1_sub_eq_setIntegral_Ioc hg₁ hug₁ hxy
    have hH'_Ioc : IntegrableOn H' (Ioc a b) volume :=
      memLp_one_iff_integrable.mp ((hH'_L2.restrict (Ioc a b)).mono_exponent one_le_two)
    have hΘ'_Ioc : IntegrableOn Θ' (Ioc a b) volume := hΘ'_cont.integrableOn_Ioc
    have hprod_int : Integrable (Function.uncurry fun t s : ℝ ↦
        (Ioc a t).indicator (fun _ ↦ Θ' t * H' s) s)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
      have hset : MeasurableSet {p : ℝ × ℝ | a < p.2 ∧ p.2 ≤ p.1} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst)
      have hm_ind : AEStronglyMeasurable
          ({p : ℝ × ℝ | a < p.2 ∧ p.2 ≤ p.1}.indicator fun p : ℝ × ℝ ↦ Θ' p.1 * H' p.2)
          ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
        (MemLp.indicator hset.nullMeasurableSet
          (memLp_one_iff_integrable.mpr (hΘ'_Ioc.mul_prod hH'_Ioc))).aestronglyMeasurable
      have hfn : Function.uncurry (fun t s : ℝ ↦ (Ioc a t).indicator (fun _ ↦ Θ' t * H' s) s) =
          {p : ℝ × ℝ | a < p.2 ∧ p.2 ≤ p.1}.indicator fun p : ℝ × ℝ ↦ Θ' p.1 * H' p.2 := by
        ext ⟨t, s⟩; by_cases hs : a < s ∧ s ≤ t <;> simp [Function.uncurry, mem_Ioc, hs]
      rw [hfn]
      refine (hΘ'_Ioc.norm.mul_prod hH'_Ioc.norm).mono' hm_ind (ae_of_all _ fun p ↦ ?_)
      by_cases hp : a < p.2 ∧ p.2 ≤ p.1
      · rw [indicator_of_mem hp, norm_mul]
      · rw [indicator_of_notMem hp, norm_zero]; positivity
    have hswap := integral_integral_swap hprod_int
    have hlhs_fub : (∫ t in Ioc a b, ∫ s in Ioc a b,
          (Ioc a t).indicator (fun _ ↦ Θ' t * H' s) s) =
        (∫ t in Ioc a b, Θ' t * H t) - (∫ t in Ioc a b, Θ' t) * H a := by
      have h1 : (∫ t in Ioc a b, ∫ s in Ioc a b,
            (Ioc a t).indicator (fun _ ↦ Θ' t * H' s) s) =
          ∫ t in Ioc a b, (Θ' t * H t - Θ' t * H a) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        have hind_eq : (fun s : ℝ ↦ (Ioc a t).indicator (fun _ ↦ Θ' t * H' s) s) =
            (Ioc a t).indicator (fun s ↦ Θ' t * H' s) := by
          ext s; by_cases hs : s ∈ Ioc a t <;> simp [hs]
        rw [hind_eq, setIntegral_indicator measurableSet_Ioc,
          inter_eq_right.mpr (Ioc_subset_Ioc_right ht.2),
          integral_const_mul, ← hH_ftc a t ht.1.le, mul_sub]
      rw [h1, integral_sub hp1 (hΘ'_Ioc.mul_const (H a)), integral_mul_const]
    have hrhs_fub : (∫ s in Ioc a b, ∫ t in Ioc a b,
          (Ioc a t).indicator (fun _ ↦ Θ' t * H' s) s) =
        becknerPhaseDim d m b * (∫ s in Ioc a b, H' s) -
          ∫ s in Ioc a b, becknerPhaseDim d m s * H' s := by
      have h2 : (∫ s in Ioc a b, ∫ t in Ioc a b,
            (Ioc a t).indicator (fun _ ↦ Θ' t * H' s) s) =
          ∫ s in Ioc a b, (becknerPhaseDim d m b * H' s - becknerPhaseDim d m s * H' s) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hind_eq : ∀ t ∈ Ioc a b,
            (Ioc a t).indicator (fun _ ↦ Θ' t * H' s) s =
              (Ici s).indicator (fun t ↦ Θ' t * H' s) t := by
          intro t _
          by_cases hst : s ≤ t
          · rw [indicator_of_mem (mem_Ioc.mpr ⟨hs.1, hst⟩), indicator_of_mem hst]
          · push Not at hst
            rw [indicator_of_notMem (fun h ↦ hst.not_ge (mem_Ioc.mp h).2),
              indicator_of_notMem (fun h ↦ hst.not_ge h)]
        have hinter_set : Ioc a b ∩ Ici s = Icc s b := by
          ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
          exact ⟨fun ⟨⟨_, htb⟩, hst⟩ ↦ ⟨hst, htb⟩,
            fun ⟨hst, htb⟩ ↦ ⟨⟨lt_of_lt_of_le hs.1 hst, htb⟩, hst⟩⟩
        rw [setIntegral_congr_fun measurableSet_Ioc hind_eq,
          setIntegral_indicator measurableSet_Ici, Measure.restrict_congr_set
            (show (Ioc a b ∩ Ici s : Set ℝ) =ᵐ[volume] Ioc s b by
              rw [hinter_set]; exact Ioc_ae_eq_Icc.symm),
          integral_mul_const, ← hΘ_ftc s b hs.2, sub_mul]
      rw [h2, integral_sub (hH'_Ioc.const_mul _) hp2, integral_const_mul]
    rw [hlhs_fub, hrhs_fub] at hswap
    rw [hG_ftc, hinter_all b, hinter_all a, integral_add hp1 hp2]
    have hΘ_eq := hΘ_ftc a b hab
    have hH_eq := hH_ftc a b hab
    linear_combination -hswap + (H a) * hΘ_eq + (becknerPhaseDim d m b) * hH_eq
  have hpt_ae : ∀ᵐ τ : ℝ ∂volume,
      (Complex.I * star (H τ) * H' τ).re + (Complex.I * star (G (-τ)) * G' (-τ)).re =
        φ τ * ‖H τ‖ ^ 2 := by
    filter_upwards [ae_eq_of_forall_setIntegral_Ioc_eq h1_Ioc h2_Ioc hprod_Ioc] with τ hτ
    have hG_eq : G' (-τ) = -(Θ' τ * H τ + becknerPhaseDim d m τ * H' τ) := by
      linear_combination -hτ
    have hΘ_sq : star (becknerPhaseDim d m τ) * becknerPhaseDim d m τ = 1 := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        norm_becknerPhaseDim hd m τ, one_pow, Complex.ofReal_one]
    have hH_sq : star (H τ) * H τ = ((‖H τ‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hC : Complex.I * star (H τ) * H' τ + Complex.I * star (G (-τ)) * G' (-τ) =
        ((φ τ * ‖H τ‖ ^ 2 : ℝ) : ℂ) := by
      rw [hinter_all τ, hG_eq, star_mul', Complex.ofReal_mul]
      dsimp only [Θ']
      calc Complex.I * star (H τ) * H' τ +
            Complex.I * (star (becknerPhaseDim d m τ) * star (H τ)) *
              (-(Complex.I * (φ τ : ℂ) * becknerPhaseDim d m τ * H τ +
                becknerPhaseDim d m τ * H' τ))
          = (-(Complex.I * Complex.I)) * (φ τ : ℂ) *
              (star (becknerPhaseDim d m τ) * becknerPhaseDim d m τ) * (star (H τ) * H τ) +
              Complex.I * star (H τ) * H' τ *
                (1 - star (becknerPhaseDim d m τ) * becknerPhaseDim d m τ) := by ring
        _ = (φ τ : ℂ) * ((‖H τ‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.I_mul_I, neg_neg, one_mul, hΘ_sq, hH_sq]; ring
    have hre := congrArg Complex.re hC; rw [Complex.add_re, Complex.ofReal_re] at hre; exact hre
  have hH_log := plancherel_mellinL1_log hg₁ hug₁
  have hG_log := plancherel_mellinL1_log hg₂ hug₂
  have hG_neg_int : Integrable (fun τ : ℝ ↦ (Complex.I * star (G (-τ)) * G' (-τ)).re) volume :=
    hG_log.1.comp_neg
  have hphi_int : Integrable (fun τ : ℝ ↦ φ τ * ‖H τ‖ ^ 2) volume :=
    (hH_log.1.add hG_neg_int).congr hpt_ae
  have hH_sq := plancherel_mellinL1_norm_sq hg₁ hug₁
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hle_pt (τ : ℝ) :
      ((Complex.digamma ((d : ℂ) / 4)).re - Real.log π) * ‖H τ‖ ^ 2 ≤ φ τ * ‖H τ‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right (sub_le_sub_right ?_ _) (sq_nonneg _)
    have hsplit : ((d : ℂ) / 2 + (m : ℂ) + Complex.I * (τ : ℂ)) / 2 =
        ((((d : ℝ) / 2 + (m : ℝ)) / 2 : ℝ) : ℂ) + ((τ / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hd4 : ((d : ℂ) / 4) = (((d : ℝ) / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [hsplit, hd4]
    exact Complex.re_digamma_ge_re_digamma_of_pos (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hint_le := integral_mono (hH_sq.1.const_mul _) hphi_int hle_pt
  rw [integral_const_mul, ← hH_sq.2] at hint_le
  have hrhs : (∫ τ : ℝ, φ τ * ‖H τ‖ ^ 2) =
      (2 * π * ∫ u : ℝ, u * ‖g₁ u‖ ^ 2) + (2 * π * ∫ u : ℝ, u * ‖g₂ u‖ ^ 2) := by
    rw [← integral_congr_ae hpt_ae, integral_add hH_log.1 hG_neg_int,
      integral_neg_eq_self (fun τ : ℝ ↦ (Complex.I * star (G τ) * G' τ).re),
      ← hH_log.2, ← hG_log.2]
  rw [hrhs] at hint_le; nlinarith [Real.two_pi_pos]

end OneDimMellinL2

end MeasureTheory

end
