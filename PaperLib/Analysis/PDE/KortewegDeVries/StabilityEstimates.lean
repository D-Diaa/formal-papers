module

public import PaperLib.Analysis.PDE.KortewegDeVries.ConservationLaws

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Difference-Energy Identity, Lipschitz Stability, and Uniqueness for the KdV Equation

This module establishes the weak-strong $L^2$ difference-flux identity, Schwartz-space
difference-operator inner-product formula and slope-controlled Lipschitz estimate, periodic $L^2$
difference energy evolution, two-sided Grönwall $L^2$ Lipschitz stability, and unconditional
forward-and-backward uniqueness for classical solutions of the Korteweg–de Vries equation
$\partial_t u + \beta \partial_x^3 u + \alpha u \partial_x u = 0$.

Notably, the exponential growth rate in the $L^2$ difference estimate depends on the spatial slope
$\|\partial_x v\|_{L^\infty}$ of only one of the two solutions, and unconditional uniqueness of
jointly $C^1$ spatially periodic classical solutions requires no external slope bound by compactness
of spacetime rectangles $[a, b] \times [0, T]$.

## Main declarations

- `PaperLib.PDE.hasDerivAt_kdvDifferenceFlux` and
  `PaperLib.PDE.kdvDifference_mul_eq_add_deriv_flux`:
  pointwise spatial difference-flux derivative identity for $C^3$ profiles.
- `PaperLib.SchwartzMap.integral_sub_mul_kdvOp_sub_eq` and
  `PaperLib.SchwartzMap.abs_integral_sub_mul_kdvOp_sub_le`:
  whole-line Schwartz difference-operator inner-product identity and Lipschitz bound.
- `PaperLib.PDE.periodicKdVDiffEnergy`, `PaperLib.PDE.periodicKdVDiffEnergy_def`,
  `PaperLib.PDE.periodicKdVDiffEnergy_self`,
  `PaperLib.PDE.periodicKdVDiffEnergy_zero_period`,
  `PaperLib.PDE.periodicKdVDiffEnergy_const`, `PaperLib.PDE.periodicKdVDiffEnergy_comm`,
  `PaperLib.PDE.periodicKdVDiffEnergy_nonneg`,
  `PaperLib.PDE.periodicKdVDiffEnergy_eq_zero_iff_eqOn_Icc`,
  `PaperLib.PDE.periodicKdVDiffEnergy_eq_zero_iff`, and
  `PaperLib.PDE.continuous_periodicKdVDiffEnergy`:
  periodic $L^2$ difference energy over $[0, T]$ and its positivity, vanishing, and continuity API.
- `PaperLib.PDE.hasDerivAt_periodicKdVDiffEnergy_of_isKdVSolutionOn` and
  `PaperLib.PDE.hasDerivAt_periodicKdVDiffEnergy`: exact time-derivative identity for the
  periodic $L^2$ difference energy along jointly $C^1$ periodic KdV solutions.
- `PaperLib.PDE.periodicKdVDiffEnergy_le_mul_exp_of_isKdVSolutionOn`,
  `PaperLib.PDE.periodicKdVDiffEnergy_le_mul_exp`, and
  `PaperLib.PDE.periodicKdVDiffEnergy_le_mul_exp_univ`:
  two-sided Grönwall $L^2$ Lipschitz stability on compact intervals and on all of $\mathbb{R}$.
- `PaperLib.PDE.eq_on_Icc_of_isKdVSolutionOn_periodic`,
  `PaperLib.PDE.eq_of_isKdVSolution_periodic_of_eq_on_Icc`,
  `PaperLib.PDE.eq_of_isKdVSolution_periodic`, and
  `PaperLib.PDE.exists_isKdVSolution_periodic_pos_diffEnergy`: unconditional
  forward-and-backward uniqueness and active separation witness.

## References

- J. L. Bona and R. Smith, *The initial-value problem for the Korteweg–de Vries equation*,
  Philos. Trans. R. Soc. Lond. Ser. A **278** (1975), no. 1287, 555–601,
  DOI `10.1098/rsta.1975.0035`.
- T. Kato, *On the Korteweg–de Vries equation*, Manuscripta Math. **28** (1979), no. 1–3, 89–99,
  DOI `10.1007/bf01647967`.
- P. D. Lax, *Integrals of nonlinear equations of evolution and solitary waves*,
  Comm. Pure Appl. Math. **21** (1968), no. 5, 467–490, DOI `10.1002/cpa.3160210503`.
- F. Linares and G. Ponce, *Introduction to Nonlinear Dispersive Equations*,
  Springer, 2014, DOI `10.1007/978-1-4939-2181-2`.
- M. A. Ablowitz and P. A. Clarkson, *Solitons, Nonlinear Evolution Equations and Inverse
  Scattering*, Cambridge University Press, 1991, DOI `10.1017/cbo9780511623998`.
- P. G. Drazin and R. S. Johnson, *Solitons: An Introduction*,
  Cambridge University Press, 1989, DOI `10.1017/cbo9781139172059`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped SchwartzMap LineDeriv ContDiff

/-! ### Pointwise spatial difference-flux identity -/

namespace PaperLib.PDE

/-- **Pointwise KdV difference-flux derivative identity.** For any `C^3` spatial profiles
`f g : ℝ → ℝ` with difference `w = f - g`, the derivative of the polynomial difference flux
$\beta w w'' - \frac{\beta}{2}(w')^2 + \frac{\alpha}{2} g w^2 + \frac{\alpha}{3} w^3$ at `x` equals
$w(x)\bigl(\beta w'''(x) + \alpha(f(x)f'(x) - g(x)g'(x))\bigr) - \frac{\alpha}{2} g'(x) w(x)^2$. -/
theorem hasDerivAt_kdvDifferenceFlux (β α : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (x : ℝ) :
    let w : ℝ → ℝ := fun y ↦ f y - g y
    HasDerivAt
      (fun y ↦ β * w y * iteratedDeriv 2 w y - (β / 2) * deriv w y ^ 2 +
        (α / 2) * g y * w y ^ 2 + (α / 3) * w y ^ 3)
      (w x * (β * iteratedDeriv 3 w x + α * (f x * deriv f x - g x * deriv g x)) -
        (α / 2) * deriv g x * w x ^ 2) x := by
  intro w
  have hw : ContDiff ℝ 3 w := hf.sub hg
  have hdf := (hf.differentiable (by norm_num) x).hasDerivAt
  have hdg := (hg.differentiable (by norm_num) x).hasDerivAt
  have hdw0 := (hw.differentiable (by norm_num) x).hasDerivAt
  have hdw1 : HasDerivAt (deriv w) (iteratedDeriv 2 w x) x := by
    rw [iteratedDeriv_succ (n := 1)]
    simpa only [iteratedDeriv_one] using
      (hw.differentiable_iteratedDeriv 1 (by norm_num) x).hasDerivAt
  have hdw2 : HasDerivAt (iteratedDeriv 2 w) (iteratedDeriv 3 w x) x := by
    rw [iteratedDeriv_succ (n := 2)]
    exact (hw.differentiable_iteratedDeriv 2 (by norm_num) x).hasDerivAt
  have hdw_eq : deriv w x = deriv f x - deriv g x := (hdf.sub hdg).deriv
  refine ((((((hdw0.const_mul β).mul hdw2).sub ((hdw1.pow 2).const_mul (β / 2))).add
    (((hdg.const_mul (α / 2)).mul (hdw0.pow 2)))).add
      ((hdw0.pow 3).const_mul (α / 3)))).congr_deriv ?_
  rw [hdw_eq]
  simp only [w, Pi.pow_apply, Nat.cast_ofNat]
  ring

/-- **Rearranged pointwise KdV difference identity.** For any `C^3` spatial profiles `f g : ℝ → ℝ`
with difference `w = f - g`, the product $w(\beta w''' + \alpha(f f' - g g'))$ decomposes as the
weak-strong quadratic term $\frac{\alpha}{2} g' w^2$ plus the exact spatial derivative of the
difference flux. -/
theorem kdvDifference_mul_eq_add_deriv_flux (β α : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (x : ℝ) :
    let w : ℝ → ℝ := fun y ↦ f y - g y
    w x * (β * iteratedDeriv 3 w x + α * (f x * deriv f x - g x * deriv g x)) =
      (α / 2) * deriv g x * w x ^ 2 +
        deriv (fun y ↦ β * w y * iteratedDeriv 2 w y - (β / 2) * deriv w y ^ 2 +
          (α / 2) * g y * w y ^ 2 + (α / 3) * w y ^ 3) x := by
  intro w
  rw [(hasDerivAt_kdvDifferenceFlux β α hf hg x).deriv]
  ring

end PaperLib.PDE

/-! ### Schwartz-space difference-operator inner product and Lipschitz bound -/

namespace PaperLib.SchwartzMap

open _root_.SchwartzMap

/-- **Schwartz KdV difference-operator inner product.** For all `f g : 𝓢(ℝ, ℝ)`, the
$L^2(\mathbb{R})$ inner product of `f - g` against `kdvOp β α f - kdvOp β α g` is independent of
the dispersion coefficient `β` and equals `-(α / 2) * ∫ x, ∂_{(1 : ℝ)} g x * (f x - g x) ^ 2`. -/
theorem integral_sub_mul_kdvOp_sub_eq (β α : ℝ) (f g : 𝓢(ℝ, ℝ)) :
    (∫ x : ℝ, (f x - g x) * (kdvOp β α f x - kdvOp β α g x)) =
      -(α / 2) * ∫ x : ℝ, ∂_{(1 : ℝ)} g x * (f x - g x) ^ 2 := by
  let m : 𝓢(ℝ, ℝ) →ₗ[ℝ] 𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℝ) := pairing (ContinuousLinearMap.mul ℝ ℝ)
  let w : 𝓢(ℝ, ℝ) := f - g; let w2 : 𝓢(ℝ, ℝ) := m w w
  let U : 𝓢(ℝ, ℝ) := m w (kdvOp β α f - kdvOp β α g)
  let R : 𝓢(ℝ, ℝ) := m (∂_{(1 : ℝ)} g) w2
  let Q : 𝓢(ℝ, ℝ) :=
    β • m w ((∂_{(1 : ℝ)})^[2] w) - (β / 2 : ℝ) • m (∂_{(1 : ℝ)} w) (∂_{(1 : ℝ)} w) +
      (α / 2 : ℝ) • m g w2 + (α / 3 : ℝ) • m w w2
  let V : 𝓢(ℝ, ℝ) := -U - (α / 2 : ℝ) • R
  have hd1_coe (h : 𝓢(ℝ, ℝ)) : ((∂_{(1 : ℝ)} h : 𝓢(ℝ, ℝ)) : ℝ → ℝ) = deriv h :=
    funext fun y ↦ by rw [lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
  have hd_iter (n : ℕ) (h : 𝓢(ℝ, ℝ)) (y : ℝ) : ((∂_{(1 : ℝ)})^[n] h) y = iteratedDeriv n h y := by
    induction n generalizing h y with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply, ih, iteratedDeriv_succ', hd1_coe h]
  have hw_coe : (w : ℝ → ℝ) = fun y ↦ f y - g y := by ext y; rfl
  have hQ_coe : (Q : ℝ → ℝ) = fun y ↦
      β * (f y - g y) * iteratedDeriv 2 (fun z ↦ f z - g z) y -
        (β / 2) * deriv (fun z ↦ f z - g z) y ^ 2 +
        (α / 2) * g y * (f y - g y) ^ 2 + (α / 3) * (f y - g y) ^ 3 := by
    ext y
    simp only [Q, m, w2, add_apply, sub_apply, smul_apply, smul_eq_mul, pairing_apply_apply,
      ContinuousLinearMap.mul_apply', hd_iter, hd1_coe, hw_coe]
    ring
  have hV_coe : (V : ℝ → ℝ) = fun y ↦
      (f y - g y) * (β * iteratedDeriv 3 (fun z ↦ f z - g z) y +
        α * (f y * deriv f y - g y * deriv g y)) -
        (α / 2) * deriv g y * (f y - g y) ^ 2 := by
    ext y
    have hd3 : iteratedDeriv 3 (fun z ↦ f z - g z) y =
        ((∂_{(1 : ℝ)})^[3] f) y - ((∂_{(1 : ℝ)})^[3] g) y := by
      rw [hd_iter, hd_iter]
      exact iteratedDeriv_sub ((f.smooth ⊤).of_le (by simp)).contDiffAt
        ((g.smooth ⊤).of_le (by simp)).contDiffAt
    simp only [V, U, R, m, w, w2, sub_apply, neg_apply, smul_apply, smul_eq_mul,
      pairing_apply_apply, ContinuousLinearMap.mul_apply', kdvOp_apply, hd1_coe]
    rw [hd3]
    ring
  have hzero : (∫ x : ℝ, V x) = 0 := by
    rw [hV_coe]
    exact MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable
      (fun x ↦ PaperLib.PDE.hasDerivAt_kdvDifferenceFlux β α
        ((f.smooth ⊤).of_le (by simp)) ((g.smooth ⊤).of_le (by simp)) x)
      (hV_coe ▸ V.integrable) (hQ_coe ▸ Q.integrable)
  have hsplit : (∫ x : ℝ, V x) = -(∫ x : ℝ, U x) - (α / 2) * ∫ x : ℝ, R x := by
    have h1 : ∀ x : ℝ, V x = -U x - (α / 2) * R x := fun _ ↦ rfl
    simp_rw [h1]
    rw [integral_sub (f := fun x ↦ -U x) (g := fun x ↦ (α / 2) * R x)
      U.integrable.neg (R.integrable.const_mul (α / 2)), integral_neg, integral_const_mul]
  have hUR : (∫ x : ℝ, U x) = -(α / 2) * ∫ x : ℝ, R x := by linarith [hzero, hsplit]
  simpa only [U, R, m, w, w2, pairing_apply_apply, ContinuousLinearMap.mul_apply', sub_apply,
    sq] using hUR

/-- **Schwartz KdV difference-operator Lipschitz estimate.** If `|∂_{(1 : ℝ)} g x| ≤ M` for all
`x : ℝ`, then the magnitude of the $L^2(\mathbb{R})$ inner product of `f - g` against
`kdvOp β α f - kdvOp β α g` is bounded above by `(|α| / 2) * M * ∫ x, (f x - g x) ^ 2`. -/
theorem abs_integral_sub_mul_kdvOp_sub_le {M : ℝ} (β α : ℝ) (f g : 𝓢(ℝ, ℝ))
    (hM : ∀ x : ℝ, |∂_{(1 : ℝ)} g x| ≤ M) :
    |∫ x : ℝ, (f x - g x) * (kdvOp β α f x - kdvOp β α g x)| ≤
      (|α| / 2) * M * ∫ x : ℝ, (f x - g x) ^ 2 := by
  let w : 𝓢(ℝ, ℝ) := f - g
  let w2 : 𝓢(ℝ, ℝ) := pairing (ContinuousLinearMap.mul ℝ ℝ) w w
  have hw2_eq : (fun x : ℝ ↦ (f x - g x) ^ 2) = (w2 : ℝ → ℝ) := by
    ext x; simp only [w2, w, pairing_apply_apply, ContinuousLinearMap.mul_apply', sub_apply, sq]
  have hw2_int : Integrable (fun x : ℝ ↦ (f x - g x) ^ 2) := hw2_eq ▸ w2.integrable
  rw [integral_sub_mul_kdvOp_sub_eq, abs_mul, abs_neg, abs_div,
    abs_of_pos (zero_lt_two : (0 : ℝ) < 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |∫ x : ℝ, ∂_{(1 : ℝ)} g x * (f x - g x) ^ 2|
      = ‖∫ x : ℝ, ∂_{(1 : ℝ)} g x * (f x - g x) ^ 2‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x : ℝ, M * (f x - g x) ^ 2 :=
        norm_integral_le_of_norm_le (hw2_int.const_mul M) (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (f x - g x))]
          exact mul_le_mul_of_nonneg_right (hM x) (sq_nonneg _))
    _ = M * ∫ x : ℝ, (f x - g x) ^ 2 := integral_const_mul M _

end PaperLib.SchwartzMap

/-! ### Periodic $L^2$ difference energy, Grönwall Lipschitz stability, and uniqueness -/

namespace PaperLib.PDE

/-- The periodic KdV $L^2$ difference energy $\int_0^T (f(x) - g(x))^2\,dx$ over `[0, T]`. -/
def periodicKdVDiffEnergy (T : ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..T, (f x - g x) ^ 2

/-- Definitional formula for `PaperLib.PDE.periodicKdVDiffEnergy`. -/
lemma periodicKdVDiffEnergy_def (T : ℝ) (f g : ℝ → ℝ) :
    periodicKdVDiffEnergy T f g = ∫ x in (0 : ℝ)..T, (f x - g x) ^ 2 := by rfl

/-- The periodic $L^2$ difference energy between any profile `f` and itself vanishes. -/
@[simp, grind =] lemma periodicKdVDiffEnergy_self (T : ℝ) (f : ℝ → ℝ) :
    periodicKdVDiffEnergy T f f = 0 := by simp [periodicKdVDiffEnergy_def]

/-- Over a degenerate period `T = 0`, `periodicKdVDiffEnergy` vanishes identically. -/
@[simp, grind =] lemma periodicKdVDiffEnergy_zero_period (f g : ℝ → ℝ) :
    periodicKdVDiffEnergy 0 f g = 0 := by simp [periodicKdVDiffEnergy_def]

/-- Exact evaluation of `periodicKdVDiffEnergy` on constant spatial profiles. -/
@[simp] lemma periodicKdVDiffEnergy_const (T c₁ c₂ : ℝ) :
    periodicKdVDiffEnergy T (fun _ ↦ c₁) (fun _ ↦ c₂) = T * (c₁ - c₂) ^ 2 := by
  simp [periodicKdVDiffEnergy_def]

/-- Symmetry of `periodicKdVDiffEnergy` in its two profile arguments. -/
lemma periodicKdVDiffEnergy_comm (T : ℝ) (f g : ℝ → ℝ) :
    periodicKdVDiffEnergy T f g = periodicKdVDiffEnergy T g f := by
  rw [periodicKdVDiffEnergy_def, periodicKdVDiffEnergy_def]
  congr 1 with x
  ring

/-- For `0 ≤ T`, the periodic $L^2$ difference energy is nonnegative. -/
lemma periodicKdVDiffEnergy_nonneg {T : ℝ} (hT : 0 ≤ T) (f g : ℝ → ℝ) :
    0 ≤ periodicKdVDiffEnergy T f g := by
  rw [periodicKdVDiffEnergy_def]
  exact intervalIntegral.integral_nonneg hT fun x _ ↦ sq_nonneg (f x - g x)

/-- For `0 < T` and profiles `f g : ℝ → ℝ` continuous on `Set.Icc 0 T`, the periodic $L^2$
difference energy vanishes if and only if `f` and `g` agree at every point of `Set.Icc 0 T`. -/
theorem periodicKdVDiffEnergy_eq_zero_iff_eqOn_Icc {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) :
    periodicKdVDiffEnergy T f g = 0 ↔ EqOn f g (Icc 0 T) := by
  constructor
  · intro h0 x hx
    by_contra hne
    have hpos : 0 < periodicKdVDiffEnergy T f g := by
      rw [periodicKdVDiffEnergy_def]
      exact intervalIntegral.integral_pos hT ((hf.sub hg).pow 2) (fun _ _ ↦ sq_nonneg _)
        ⟨x, hx, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)⟩
    linarith
  · intro heq
    rw [periodicKdVDiffEnergy_def]
    have hcongr : ∀ x ∈ uIcc (0 : ℝ) T, (f x - g x) ^ 2 = 0 := fun x hx ↦ by
      rw [uIcc_of_le hT.le] at hx
      simp [heq hx]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

/-- For `0 < T` and continuous `T`-periodic profiles `f g : ℝ → ℝ`, the periodic $L^2$ difference
energy vanishes if and only if `f = g` everywhere on `ℝ`. -/
theorem periodicKdVDiffEnergy_eq_zero_iff {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hperf : Function.Periodic f T) (hperg : Function.Periodic g T) :
    periodicKdVDiffEnergy T f g = 0 ↔ f = g := by
  constructor
  · intro h0
    have hon := (periodicKdVDiffEnergy_eq_zero_iff_eqOn_Icc hT
      hf.continuousOn hg.continuousOn).mp h0
    funext x
    obtain ⟨y, hy, hxy⟩ := (hperf.sub hperg).exists_mem_Ico₀ hT x
    have hsub : (f - g) x = 0 := by
      rw [hxy]
      exact sub_eq_zero.mpr (hon (Ico_subset_Icc_self hy))
    exact sub_eq_zero.mp hsub
  · rintro rfl
    exact periodicKdVDiffEnergy_self T f

/-- For jointly `C^1` spacetime profiles `u v : ℝ → ℝ → ℝ` and any `T : ℝ`, the time-dependent
difference energy `s ↦ periodicKdVDiffEnergy T (u s) (v s)` is continuous on `ℝ`. -/
theorem continuous_periodicKdVDiffEnergy {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hv : ContDiff ℝ 1 (Function.uncurry v)) :
    Continuous (fun s ↦ periodicKdVDiffEnergy T (u s) (v s)) := by
  refine continuous_iff_continuousAt.mpr fun s ↦ ?_
  have hG : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (u p.1 p.2 - v p.1 p.2) ^ 2) := (hu.sub hv).pow 2
  exact ((TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hG.contDiffOn
    (x₀ := s) (a := 0) (b := T) (subset_univ _)).2).continuousAt

/-- **Time derivative of periodic KdV difference energy on a time set `I`.** Along jointly `C^1`
profiles `u v : ℝ → ℝ → ℝ` solving the KdV equation on `I` and `T`-periodic at `t ∈ I`, the map
`s ↦ periodicKdVDiffEnergy T (u s) (v s)` has derivative
`-α * ∫ x in 0..T, deriv (v t) x * (u t x - v t x) ^ 2` at `t`. -/
theorem hasDerivAt_periodicKdVDiffEnergy_of_isKdVSolutionOn {T β α : ℝ} {u v : ℝ → ℝ → ℝ}
    {I : Set ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u)) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (hsolu : IsKdVSolutionOn β α u I) (hsolv : IsKdVSolutionOn β α v I) {t : ℝ} (ht : t ∈ I)
    (hperu : Function.Periodic (u t) T) (hperv : Function.Periodic (v t) T) :
    HasDerivAt (fun s ↦ periodicKdVDiffEnergy T (u s) (v s))
      (-α * ∫ x in (0 : ℝ)..T, deriv (v t) x * (u t x - v t x) ^ 2) t := by
  obtain ⟨_, hsmoothu, _⟩ := isKdVSolutionOn_iff.mp hsolu
  obtain ⟨_, hsmoothv, _⟩ := isKdVSolutionOn_iff.mp hsolv
  let G : ℝ × ℝ → ℝ := fun p ↦ (u p.1 p.2 - v p.1 p.2) ^ 2
  have hG : ContDiff ℝ 1 G := (hu.sub hv).pow 2
  obtain ⟨hint, hd⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hG.contDiffOn
    (x₀ := t) (a := 0) (b := T) (subset_univ _)
  let w : ℝ → ℝ := fun y ↦ u t y - v t y
  let q' : ℝ → ℝ := fun y ↦
    w y * (β * iteratedDeriv 3 w y + α * (u t y * deriv (u t) y - v t y * deriv (v t) y)) -
      (α / 2) * deriv (v t) y * w y ^ 2
  have hpart (x : ℝ) : HasDerivAt (fun s ↦ G (s, x))
      (-α * (deriv (v t) x * w x ^ 2) - 2 * q' x) t := by
    have hdu := hsolu.hasDerivAt_timeSlice ht x
    have hdv := hsolv.hasDerivAt_timeSlice ht x
    have hd3w : iteratedDeriv 3 w x = iteratedDeriv 3 (u t) x - iteratedDeriv 3 (v t) x :=
      iteratedDeriv_sub (hsmoothu t ht).contDiffAt (hsmoothv t ht).contDiffAt
    refine ((hdu.sub hdv).pow 2).congr_deriv ?_
    simp only [q', w, Pi.sub_apply, Nat.cast_ofNat]
    rw [hd3w]
    ring
  have hfeq (x : ℝ) :
      fderiv ℝ G (t, x) (1, 0) = -α * (deriv (v t) x * w x ^ 2) - 2 * q' x := by
    have h1 : HasDerivAt (fun s ↦ G (s, x)) (fderiv ℝ G (t, x) (1, 0)) t :=
      ((hG.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    exact h1.unique (hpart x)
  have hrhs_int : IntervalIntegrable (fun x ↦ deriv (v t) x * w x ^ 2) volume 0 T :=
    (((hsmoothv t ht).continuous_deriv (by norm_num)).mul
      ((((hsmoothu t ht).sub (hsmoothv t ht)).continuous).pow 2)).intervalIntegrable 0 T
  have hq'_eq : q' =
      fun x ↦ (-1 / 2) * (fderiv ℝ G (t, x) (1, 0) + α * (deriv (v t) x * w x ^ 2)) :=
    funext fun x ↦ by rw [hfeq x]; ring
  have hq'_int : IntervalIntegrable q' volume 0 T := by
    rw [hq'_eq]
    exact (hint.add (hrhs_int.const_mul α)).const_mul (-1 / 2)
  have hq'_zero : (∫ x in (0 : ℝ)..T, q' x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_kdvDifferenceFlux β α (hsmoothu t ht) (hsmoothv t ht) x) hq'_int]
    have hw_per : Function.Periodic (fun y ↦ u t y - v t y) T := hperu.sub hperv
    have hu0 : u t T = u t 0 := by simpa using hperu 0
    have hv0 : v t T = v t 0 := by simpa using hperv 0
    have hdw0 : deriv (fun y ↦ u t y - v t y) T = deriv (fun y ↦ u t y - v t y) 0 := by
      simpa using hw_per.deriv 0
    have hd2w0 : iteratedDeriv 2 (fun y ↦ u t y - v t y) T =
        iteratedDeriv 2 (fun y ↦ u t y - v t y) 0 := by
      simpa using (hw_per.iteratedDeriv 2) 0
    dsimp only
    rw [hu0, hv0, hdw0, hd2w0, sub_self]
  have hint_eq : (∫ x in (0 : ℝ)..T, fderiv ℝ G (t, x) (1, 0)) =
      -α * ∫ x in (0 : ℝ)..T, deriv (v t) x * (u t x - v t x) ^ 2 := by
    rw [show (fun x ↦ fderiv ℝ G (t, x) (1, 0)) =
      fun x ↦ -α * (deriv (v t) x * w x ^ 2) - 2 * q' x from funext hfeq,
      intervalIntegral.integral_sub (hrhs_int.const_mul (-α)) (hq'_int.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hq'_zero]
    simp [w]
  simpa only [periodicKdVDiffEnergy_def, G, hint_eq] using hd

/-- **Time derivative of periodic KdV difference energy.** Along jointly `C^1`, spatially
`T`-periodic classical KdV solutions `u` and `v`, `s ↦ periodicKdVDiffEnergy T (u s) (v s)` is
differentiable at every time `t` with derivative
`-α * ∫ x in 0..T, deriv (v t) x * (u t x - v t x) ^ 2`. -/
theorem hasDerivAt_periodicKdVDiffEnergy {T β α : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (hperu : ∀ t : ℝ, Function.Periodic (u t) T) (hperv : ∀ t : ℝ, Function.Periodic (v t) T)
    (hsolu : IsKdVSolution β α u) (hsolv : IsKdVSolution β α v) (t : ℝ) :
    HasDerivAt (fun s ↦ periodicKdVDiffEnergy T (u s) (v s))
      (-α * ∫ x in (0 : ℝ)..T, deriv (v t) x * (u t x - v t x) ^ 2) t :=
  hasDerivAt_periodicKdVDiffEnergy_of_isKdVSolutionOn hu hv
    (hsolu.isKdVSolutionOn univ) (hsolv.isKdVSolutionOn univ) (mem_univ t) (hperu t) (hperv t)

/-- **Two-sided Grönwall $L^2$ Lipschitz stability on `[a, b]` for interior KdV solutions.** If
`0 ≤ T`, `u` and `v` are jointly `C^1` profiles solving the KdV equation on `Set.Ioo a b` that are
`T`-periodic on `Set.Ioo a b`, and `|deriv (v t) x| ≤ M` on `Set.Ioo a b × Set.Icc 0 T`, then from
any reference time `t₀ ∈ Set.Icc a b` and for every `t ∈ Set.Icc a b`,
`periodicKdVDiffEnergy T (u t) (v t)` is bounded above by
`periodicKdVDiffEnergy T (u t₀) (v t₀) * exp (|α| * M * |t - t₀|)`. -/
theorem periodicKdVDiffEnergy_le_mul_exp_of_isKdVSolutionOn {T β α a b M t₀ : ℝ}
    {u v : ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (hperu : ∀ t ∈ Ioo a b, Function.Periodic (u t) T)
    (hperv : ∀ t ∈ Ioo a b, Function.Periodic (v t) T)
    (hsolu : IsKdVSolutionOn β α u (Ioo a b)) (hsolv : IsKdVSolutionOn β α v (Ioo a b))
    (hslope : ∀ t ∈ Ioo a b, ∀ x ∈ Icc (0 : ℝ) T, |deriv (v t) x| ≤ M)
    (ht₀ : t₀ ∈ Icc a b) :
    ∀ t ∈ Icc a b,
      periodicKdVDiffEnergy T (u t) (v t) ≤
        periodicKdVDiffEnergy T (u t₀) (v t₀) * Real.exp (|α| * M * |t - t₀|) := by
  let E : ℝ → ℝ := fun s ↦ periodicKdVDiffEnergy T (u s) (v s)
  let E' : ℝ → ℝ := fun s ↦ -α * ∫ x in (0 : ℝ)..T, deriv (v s) x * (u s x - v s x) ^ 2
  have hE_nonneg (s : ℝ) : 0 ≤ E s := periodicKdVDiffEnergy_nonneg hT (u s) (v s)
  have hE_norm (s : ℝ) : ‖E s‖ = E s := Real.norm_of_nonneg (hE_nonneg s)
  have hE_cont : ContinuousOn E (Icc a b) :=
    (continuous_periodicKdVDiffEnergy hu hv).continuousOn
  have hE_deriv : ∀ s ∈ Ioo a b, HasDerivAt E (E' s) s := fun s hs ↦
    hasDerivAt_periodicKdVDiffEnergy_of_isKdVSolutionOn hu hv hsolu hsolv hs
      (hperu s hs) (hperv s hs)
  have hE_bound : ∀ s ∈ Ioo a b, ‖E' s‖ ≤ |α| * M * ‖E s‖ + 0 := by
    intro s hs
    obtain ⟨_, hsmoothu, _⟩ := isKdVSolutionOn_iff.mp hsolu
    obtain ⟨_, hsmoothv, _⟩ := isKdVSolutionOn_iff.mp hsolv
    have hcont_w2 : Continuous (fun x ↦ (u s x - v s x) ^ 2) :=
      (((hsmoothu s hs).sub (hsmoothv s hs)).continuous).pow 2
    have hint_lhs : IntervalIntegrable
        (fun x ↦ ‖deriv (v s) x * (u s x - v s x) ^ 2‖) volume 0 T :=
      ((((hsmoothv s hs).continuous_deriv (by norm_num)).mul hcont_w2).norm).intervalIntegrable 0 T
    have hint_rhs : IntervalIntegrable (fun x ↦ M * (u s x - v s x) ^ 2) volume 0 T :=
      (continuous_const.mul hcont_w2).intervalIntegrable 0 T
    have hint_le : ‖∫ x in (0 : ℝ)..T, deriv (v s) x * (u s x - v s x) ^ 2‖ ≤ M * E s := by
      calc ‖∫ x in (0 : ℝ)..T, deriv (v s) x * (u s x - v s x) ^ 2‖
          ≤ ∫ x in (0 : ℝ)..T, ‖deriv (v s) x * (u s x - v s x) ^ 2‖ :=
            intervalIntegral.norm_integral_le_integral_norm hT
        _ ≤ ∫ x in (0 : ℝ)..T, M * (u s x - v s x) ^ 2 :=
            intervalIntegral.integral_mono_on hT hint_lhs hint_rhs fun x hx ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (u s x - v s x))]
              exact mul_le_mul_of_nonneg_right (hslope s hs x hx) (sq_nonneg _)
        _ = M * E s := by rw [intervalIntegral.integral_const_mul]; rfl
    rw [add_zero, hE_norm s]
    calc ‖E' s‖ = |α| * ‖∫ x in (0 : ℝ)..T, deriv (v s) x * (u s x - v s x) ^ 2‖ := by
          simp only [E', norm_mul, norm_neg, Real.norm_eq_abs]
      _ ≤ |α| * (M * E s) := mul_le_mul_of_nonneg_left hint_le (abs_nonneg α)
      _ = |α| * M * E s := (mul_assoc _ _ _).symm
  intro t ht
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_deriv_le ht₀ hE_cont hE_deriv
    (hE_norm t₀).le hE_bound t ht
  rwa [hE_norm t, gronwallBound_ε0] at hgron

/-- **Two-sided Grönwall $L^2$ Lipschitz stability on `[a, b]`.** For `0 ≤ T`, jointly `C^1`,
spatially `T`-periodic classical KdV solutions `u` and `v`, a spatial slope bound
`|deriv (v t) x| ≤ M` on `Set.Icc a b × Set.Icc 0 T`, and any reference time `t₀ ∈ Set.Icc a b`,
`periodicKdVDiffEnergy T (u t) (v t)` is bounded above by
`periodicKdVDiffEnergy T (u t₀) (v t₀) * exp (|α| * M * |t - t₀|)` for all `t ∈ Set.Icc a b`. -/
theorem periodicKdVDiffEnergy_le_mul_exp {T β α a b M t₀ : ℝ} {u v : ℝ → ℝ → ℝ}
    (hT : 0 ≤ T)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (hperu : ∀ t : ℝ, Function.Periodic (u t) T) (hperv : ∀ t : ℝ, Function.Periodic (v t) T)
    (hsolu : IsKdVSolution β α u) (hsolv : IsKdVSolution β α v)
    (hslope : ∀ t ∈ Icc a b, ∀ x ∈ Icc (0 : ℝ) T, |deriv (v t) x| ≤ M)
    (ht₀ : t₀ ∈ Icc a b) :
    ∀ t ∈ Icc a b,
      periodicKdVDiffEnergy T (u t) (v t) ≤
        periodicKdVDiffEnergy T (u t₀) (v t₀) * Real.exp (|α| * M * |t - t₀|) :=
  periodicKdVDiffEnergy_le_mul_exp_of_isKdVSolutionOn hT hu hv
    (fun s _ ↦ hperu s) (fun s _ ↦ hperv s)
    (hsolu.isKdVSolutionOn _) (hsolv.isKdVSolutionOn _)
    (fun s hs x hx ↦ hslope s (Ioo_subset_Icc_self hs) x hx) ht₀

/-- **Global-in-time two-sided $L^2$ Lipschitz stability.** If `0 ≤ T` and `|deriv (v t) x| ≤ M`
holds for all `t x : ℝ`, then the exponential $L^2$ Lipschitz bound holds between any two times
`t₀ t : ℝ`. -/
theorem periodicKdVDiffEnergy_le_mul_exp_univ {T β α M : ℝ} {u v : ℝ → ℝ → ℝ}
    (hT : 0 ≤ T)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (hperu : ∀ t : ℝ, Function.Periodic (u t) T) (hperv : ∀ t : ℝ, Function.Periodic (v t) T)
    (hsolu : IsKdVSolution β α u) (hsolv : IsKdVSolution β α v)
    (hslope : ∀ t x : ℝ, |deriv (v t) x| ≤ M) (t₀ t : ℝ) :
    periodicKdVDiffEnergy T (u t) (v t) ≤
      periodicKdVDiffEnergy T (u t₀) (v t₀) * Real.exp (|α| * M * |t - t₀|) :=
  periodicKdVDiffEnergy_le_mul_exp hT hu hv hperu hperv hsolu hsolv
    (fun s _ x _ ↦ hslope s x) ⟨min_le_right t t₀, le_max_right t t₀⟩
    t ⟨min_le_left t t₀, le_max_left t t₀⟩

private lemma continuous_deriv_snd_of_contDiff_uncurry {v : ℝ → ℝ → ℝ}
    (hv : ContDiff ℝ 1 (Function.uncurry v)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (v p.1) p.2) := by
  have h1 : ContDiff ℝ ((0 : WithTop ℕ∞) + 1)
      (fun q : (ℝ × ℝ) × ℝ ↦ Function.uncurry v (q.1.1, q.2)) :=
    (by simpa using hv : ContDiff ℝ ((0 : WithTop ℕ∞) + 1) (Function.uncurry v)).comp
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have h2 : ContDiff ℝ 0 (fun p : ℝ × ℝ ↦ fderiv ℝ (v p.1) p.2 1) :=
    (ContDiff.fderiv (f := fun (p : ℝ × ℝ) (y : ℝ) ↦ v p.1 y) h1 contDiff_snd le_rfl).clm_apply
      contDiff_const
  simpa only [fderiv_apply_one_eq_deriv] using h2.continuous

/-- **Forward-and-backward uniqueness on `[a, b]` for interior KdV solutions.** If `0 < T`,
`u` and `v` are jointly `C^1` profiles solving the KdV equation on `Set.Ioo a b` and `T`-periodic on
`Set.Icc a b`, and `u t₀ = v t₀` at some `t₀ ∈ Set.Icc a b`, then `u t x = v t x` for all
`t ∈ Set.Icc a b` and `x : ℝ`. -/
theorem eq_on_Icc_of_isKdVSolutionOn_periodic {T β α a b t₀ : ℝ} {u v : ℝ → ℝ → ℝ}
    (hT : 0 < T)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (hperu : ∀ t ∈ Icc a b, Function.Periodic (u t) T)
    (hperv : ∀ t ∈ Icc a b, Function.Periodic (v t) T)
    (hsolu : IsKdVSolutionOn β α u (Ioo a b)) (hsolv : IsKdVSolutionOn β α v (Ioo a b))
    (ht₀ : t₀ ∈ Icc a b) (heq : ∀ x : ℝ, u t₀ x = v t₀ x) :
    ∀ t ∈ Icc a b, ∀ x : ℝ, u t x = v t x := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b) |>.prod (isCompact_Icc (a := 0) (b := T)))
    |>.exists_bound_of_continuousOn (continuous_deriv_snd_of_contDiff_uncurry hv).continuousOn
  have hstab := periodicKdVDiffEnergy_le_mul_exp_of_isKdVSolutionOn hT.le hu hv
    (fun s hs ↦ hperu s (Ioo_subset_Icc_self hs)) (fun s hs ↦ hperv s (Ioo_subset_Icc_self hs))
    hsolu hsolv
    (fun s hs x hx ↦ by
      simpa only [Real.norm_eq_abs] using hM (s, x) ⟨Ioo_subset_Icc_self hs, hx⟩)
    ht₀
  have hinit : periodicKdVDiffEnergy T (u t₀) (v t₀) = 0 := by
    rw [funext heq, periodicKdVDiffEnergy_self]
  intro t ht
  have hle : periodicKdVDiffEnergy T (u t) (v t) ≤ 0 := by
    simpa only [hinit, zero_mul] using hstab t ht
  have hzero : periodicKdVDiffEnergy T (u t) (v t) = 0 :=
    le_antisymm hle (periodicKdVDiffEnergy_nonneg hT.le (u t) (v t))
  have hut_cont : Continuous (u t) := hu.continuous.comp (continuous_const.prodMk continuous_id)
  have hvt_cont : Continuous (v t) := hv.continuous.comp (continuous_const.prodMk continuous_id)
  exact congr_fun
    ((periodicKdVDiffEnergy_eq_zero_iff hT hut_cont hvt_cont (hperu t ht) (hperv t ht)).mp hzero)

/-- **Forward-and-backward uniqueness on `[a, b]` for periodic KdV solutions.** If `0 < T` and
jointly `C^1`, spatially `T`-periodic classical KdV solutions `u` and `v` agree at
`t₀ ∈ Set.Icc a b`, then `u t x = v t x` for all `t ∈ Set.Icc a b` and `x : ℝ`. -/
theorem eq_of_isKdVSolution_periodic_of_eq_on_Icc {T β α a b t₀ : ℝ} {u v : ℝ → ℝ → ℝ}
    (hT : 0 < T)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (hperu : ∀ t : ℝ, Function.Periodic (u t) T) (hperv : ∀ t : ℝ, Function.Periodic (v t) T)
    (hsolu : IsKdVSolution β α u) (hsolv : IsKdVSolution β α v)
    (ht₀ : t₀ ∈ Icc a b) (heq : ∀ x : ℝ, u t₀ x = v t₀ x) :
    ∀ t ∈ Icc a b, ∀ x : ℝ, u t x = v t x :=
  eq_on_Icc_of_isKdVSolutionOn_periodic hT hu hv (fun t _ ↦ hperu t) (fun t _ ↦ hperv t)
    (hsolu.isKdVSolutionOn _) (hsolv.isKdVSolutionOn _) ht₀ heq

/-- **Unconditional global-in-time uniqueness for periodic KdV solutions.** Any two jointly `C^1`,
spatially `T`-periodic (`0 < T`) classical solutions of
$\partial_t u + \beta \partial_x^3 u + \alpha u \partial_x u = 0$ that coincide at a single time
`t₀ : ℝ` are equal everywhere on `ℝ × ℝ`. -/
theorem eq_of_isKdVSolution_periodic {T β α : ℝ} (hT : 0 < T) {u v : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (hperu : ∀ t : ℝ, Function.Periodic (u t) T) (hperv : ∀ t : ℝ, Function.Periodic (v t) T)
    (hsolu : IsKdVSolution β α u) (hsolv : IsKdVSolution β α v)
    {t₀ : ℝ} (heq : ∀ x : ℝ, u t₀ x = v t₀ x) : u = v := by
  ext t x
  exact eq_of_isKdVSolution_periodic_of_eq_on_Icc hT hu hv hperu hperv hsolu hsolv
    ⟨min_le_right t t₀, le_max_right t t₀⟩ heq t ⟨min_le_left t t₀, le_max_left t t₀⟩ x

/-- **Non-vacuity separation witness for periodic KdV $L^2$ stability.** For any `0 < T` and
`β α : ℝ`, the distinct smooth `T`-periodic constant KdV solutions `u = 1` and `v = 0` satisfy
`periodicKdVDiffEnergy T (u t) (v t) = T > 0` for all `t : ℝ` and saturate the prefactor `1` in the
two-sided exponential stability estimate. -/
theorem exists_isKdVSolution_periodic_pos_diffEnergy {T : ℝ} (hT : 0 < T) (β α : ℝ) :
    ∃ u v : ℝ → ℝ → ℝ, u ≠ v ∧
      ContDiff ℝ ⊤ (Function.uncurry u) ∧ ContDiff ℝ ⊤ (Function.uncurry v) ∧
      (∀ t : ℝ, Function.Periodic (u t) T) ∧ (∀ t : ℝ, Function.Periodic (v t) T) ∧
      IsKdVSolution β α u ∧ IsKdVSolution β α v ∧
      (∀ t : ℝ, periodicKdVDiffEnergy T (u t) (v t) = T ∧
        0 < periodicKdVDiffEnergy T (u t) (v t)) ∧
      (∀ t₀ t : ℝ, periodicKdVDiffEnergy T (u t) (v t) ≤
        periodicKdVDiffEnergy T (u t₀) (v t₀) * Real.exp (|α| * 0 * |t - t₀|)) := by
  refine ⟨fun _ _ ↦ 1, fun _ _ ↦ 0, ?_, contDiff_const, contDiff_const,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, isKdVSolution_const β α 1, isKdVSolution_const β α 0,
    fun _ ↦ ?_, fun t₀ t ↦ ?_⟩
  · intro h
    have h10 : (1 : ℝ) = 0 := congr_fun (congr_fun h 0) 0
    norm_num at h10
  · have hval : periodicKdVDiffEnergy T (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) = T := by
      simp
    exact ⟨hval, by rw [hval]; exact hT⟩
  · exact periodicKdVDiffEnergy_le_mul_exp_univ hT.le contDiff_const contDiff_const
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (isKdVSolution_const β α 1) (isKdVSolution_const β α 0)
      (fun _ _ ↦ by simp) t₀ t

end PaperLib.PDE

end
