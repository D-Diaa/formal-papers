module

public import PaperLib.Dynamics.SingularPerturbation.Asymptotics
public import PaperLib.Dynamics.SingularPerturbation.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Singular Perturbation Base-Case Witnesses and Hypothesis-Sharpness Counterexamples

Unmarked positive base cases and hypothesis-sharpness counterexamples proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) accompanying
`PaperLib.Dynamics.SingularPerturbation.Basic`,
`PaperLib.Dynamics.SingularPerturbation.Asymptotics`, and
`PaperLib.Dynamics.SingularPerturbation.Persistence`:

1. **Positive base case 1 (`Dynamics.linearFastCoupling_exact_invariance`)**: the coupled linear
   slow-fast system $\epsilon \dot x = -x + \epsilon y$, $\dot y = -y$ satisfies
   `Dynamics.IsAttractingSlowFastCritical` along $h_0(y) = 0$ and admits the exact analytic slow
   manifold $h(y, \epsilon) = \frac{\epsilon}{1 - \epsilon} y$ solving
   `Dynamics.invarianceResidualPDE` identically on $\mathbb{R} \times B(0, \frac{1}{2})$, with
   first-order term $h_1(y) = y$ and quadratic remainder bound $2 |y| \epsilon^2$.
2. **Positive base case 2 (`Dynamics.linearSlowTracking_forced_witness`)**: explicit forced
   contracting trajectory $z(t) = z^* + e^{-\lambda t}(z_0 - z^*) + \frac{\epsilon}{\lambda}(1 -
   e^{-\lambda t})$ with constant forcing $r(t) = \epsilon$ on $[0, T]$, verifying uniform-in-time
   $\frac{|\epsilon|}{\lambda}$ tracking via `Dynamics.norm_sub_linearDecay_le_of_perturbation`.
3. **Sharpness counterexample 1
   (`Dynamics.not_exists_perturbedSlowManifold_without_hyperbolicity`)**: dropping normal
   hyperbolicity for $\epsilon \dot x = \epsilon$, $\dot y = 0$ (which satisfies
   `Dynamics.IsSlowFastCriticalManifold` along $h_0(y) = 0$ with zero fast eigenvalue
   $0 \in \sigma_{\mathbb{C}}$) destroys persistence of any invariant graph $h(y, \epsilon)$ over
   any neighborhood of $0$.
4. **Sharpness counterexample 2 (`Dynamics.not_contracting_of_repelling_critical`)**: weakening
   `Dynamics.IsAttractingSlowFastCritical` to `Dynamics.IsRepellingSlowFastCritical`
   ($\epsilon \dot x = x$, $\dot y = 0$, $h_0 = 0$) violates uniform forward contraction on
   arbitrary-horizon trajectories remaining inside $\|x(\tau)\| \le \delta$.

All declarations in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and are never tagged `@[megatheorem_corollary]`.

## Main declarations

* `Dynamics.linearFastCoupling_isAttractingSlowFastCritical`: fast attraction for
  $(-x + \epsilon y, -\epsilon y)$.
* `Dynamics.linearFastCoupling_exact_invariance`: exact `Dynamics.invarianceResidualPDE`,
  first-order derivative match, and uniform $O(\epsilon^2)$ Taylor bound on $B(0, \frac{1}{2})$.
* `Dynamics.linearSlowTracking_forced_witness`: uniform $O(|\epsilon|/\lambda)$ forced
  contraction tracking witness.
* `Dynamics.not_exists_perturbedSlowManifold_without_hyperbolicity`: non-hyperbolic
  drift obstruction to Fenichel persistence.
* `Dynamics.not_contracting_of_repelling_critical`: failure of uniform forward contraction for
  fast-repelling critical manifolds.
-/

@[expose] public section

namespace Dynamics

open Set Filter Topology Metric

/-! ### Positive base cases under standard Lean axioms -/

section PositiveWitnesses

/-- The coupled linear slow-fast system $\epsilon \dot x = -x + \epsilon y$, $\dot y = -y$ has
fast-attracting critical manifold $h_0(y) = 0$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem linearFastCoupling_isAttractingSlowFastCritical :
    IsAttractingSlowFastCritical
      (fun x y ε : ℝ ↦ -x + ε * y) Set.univ Set.univ (fun _ : ℝ ↦ (0 : ℝ)) := by
  refine ⟨⟨isOpen_univ, isOpen_univ, fun _ _ ↦ trivial, fun y _ ↦ by ring⟩, fun y _ ↦ ?_⟩
  have hfd : HasFDerivAt (fun x : ℝ ↦ -x + (0 : ℝ) * y)
      ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0 := by
    refine ((hasFDerivAt_id (0 : ℝ)).neg.add_const ((0 : ℝ) * y)).congr_fderiv ?_
    simp
  refine ⟨hfd.differentiableAt, fun z hz ↦ ?_⟩
  rw [hfd.fderiv] at hz
  have hzeq := eq_coe_of_mem_complexifiedSpectrum_smul_id hz
  rw [hzeq]
  norm_num

/-- **Positive base case 1**: for $\epsilon \dot x = -x + \epsilon y$, $\dot y = -y$, the
explicit rational graph $h(y, \epsilon) = \frac{\epsilon}{1 - \epsilon} y$ solves the exact
invariance PDE on $\mathbb{R} \times B(0, \frac{1}{2})$, has first-order term $h_1(y) = y$, and
satisfies $\|h(y, \epsilon) - (h_0(y) + \epsilon h_1(y))\| \le 2 |y| \epsilon^2$ on
$B(0, \frac{1}{2})$. -/
theorem linearFastCoupling_exact_invariance (y : ℝ) {ε : ℝ}
    (hε : ε ∈ Metric.ball (0 : ℝ) (1 / 2 : ℝ)) :
    let f : ℝ → ℝ → ℝ → ℝ := fun x y ε ↦ -x + ε * y
    let g : ℝ → ℝ → ℝ → ℝ := fun _ y _ ↦ -y
    let h : ℝ → ℝ → ℝ := fun y ε ↦ (ε / (1 - ε)) * y
    h y 0 = 0 ∧
      invarianceResidualPDE f g h y ε = 0 ∧
      deriv (fun t ↦ h y t) 0 = y ∧
      |h y ε - (0 + ε * y)| ≤ 2 * |y| * ε ^ 2 := by
  have hε_lt : |ε| < 1 / 2 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hε
  have h1_sub : 1 / 2 ≤ 1 - ε := by linarith [(abs_lt.mp hε_lt).2]
  have hne : 1 - ε ≠ 0 := by linarith
  have hfd_y : fderiv ℝ (fun y' : ℝ ↦ (ε / (1 - ε)) * y') y =
      (ε / (1 - ε)) • ContinuousLinearMap.id ℝ ℝ := by
    have hd : HasDerivAt (fun y' : ℝ ↦ (ε / (1 - ε)) * y') (ε / (1 - ε)) y := by
      simpa only [mul_one] using (hasDerivAt_id' y).const_mul (ε / (1 - ε))
    ext
    simp [hd.hasFDerivAt.fderiv]
  have hpde : invarianceResidualPDE (fun x y ε ↦ -x + ε * y) (fun _ y _ ↦ -y)
      (fun y ε ↦ (ε / (1 - ε)) * y) y ε = 0 := by
    rw [invarianceResidualPDE_apply, hfd_y]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    field_simp
    ring
  have hderiv0 : deriv (fun t : ℝ ↦ (t / (1 - t)) * y) 0 = y := by
    have hnum : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id' 0
    have hden : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
      simpa only [zero_sub] using (hasDerivAt_id' (0 : ℝ)).const_sub 1
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / (1 - t)) 1 0 := by
      convert hnum.div hden (by norm_num) using 1
      norm_num
    simpa only [one_mul] using (hdiv.mul_const y).deriv
  have hrem : |(ε / (1 - ε)) * y - (0 + ε * y)| ≤ 2 * |y| * ε ^ 2 := by
    have hid : (ε / (1 - ε)) * y - (0 + ε * y) = (ε ^ 2 / (1 - ε)) * y := by
      field_simp
      ring
    rw [hid, abs_mul, abs_div, abs_pow, sq_abs, abs_of_pos (by linarith : 0 < 1 - ε),
      show ε ^ 2 / (1 - ε) * |y| = |y| * ε ^ 2 * (1 / (1 - ε)) by ring]
    have hinv_le : 1 / (1 - ε) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    calc |y| * ε ^ 2 * (1 / (1 - ε))
      _ ≤ |y| * ε ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left hinv_le (mul_nonneg (abs_nonneg y) (sq_nonneg ε))
      _ = 2 * |y| * ε ^ 2 := by ring
  exact ⟨by simp, hpde, hderiv0, hrem⟩

/-- **Positive base case 2**: explicit constant-perturbation tracking witness applying
`Dynamics.norm_sub_linearDecay_le_of_perturbation` under standard Lean axioms for
$\dot z = -\lambda(z - z^*) + \epsilon$ on $[0, T]$. -/
theorem linearSlowTracking_forced_witness {lam T zStar z0 ε : ℝ} (hlam : 0 < lam)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    let z : ℝ → ℝ := fun s ↦
      zStar + Real.exp (-lam * s) * (z0 - zStar) + (ε / lam) * (1 - Real.exp (-lam * s))
    |z t - (zStar + Real.exp (-lam * t) * (z0 - zStar))| ≤
        (|ε| / lam) * (1 - Real.exp (-lam * t)) ∧
      |z t - (zStar + Real.exp (-lam * t) * (z0 - zStar))| ≤ |ε| / lam := by
  let z : ℝ → ℝ := fun s ↦
    zStar + Real.exp (-lam * s) * (z0 - zStar) + (ε / lam) * (1 - Real.exp (-lam * s))
  have hz_cont : ContinuousOn z (Set.Icc 0 T) := by
    have hexp : Continuous fun s : ℝ ↦ Real.exp (-lam * s) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    exact ((continuous_const.add (hexp.mul continuous_const)).add
      (continuous_const.mul (continuous_const.sub hexp))).continuousOn
  have hz0 : z 0 = z0 := by simp [z]
  have hz_deriv :
      ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt z (-lam • (z s - zStar) + ε) (Set.Ici s) s := by
    intro s _
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-lam * τ)) (-lam * Real.exp (-lam * s)) s := by
      simpa only [mul_one, mul_comm] using ((hasDerivAt_id' s).const_mul (-lam)).exp
    have h1 : HasDerivAt (fun τ : ℝ ↦ zStar + Real.exp (-lam * τ) * (z0 - zStar))
        ((-lam * Real.exp (-lam * s)) * (z0 - zStar)) s :=
      (hexp.mul_const (z0 - zStar)).const_add zStar
    have h2 : HasDerivAt (fun τ : ℝ ↦ (ε / lam) * (1 - Real.exp (-lam * τ)))
        ((ε / lam) * (-(-lam * Real.exp (-lam * s)))) s :=
      ((hexp.const_sub 1)).const_mul (ε / lam)
    have htot := h1.add h2
    have heq_drv : (-lam * Real.exp (-lam * s)) * (z0 - zStar) +
        (ε / lam) * (-(-lam * Real.exp (-lam * s))) = -lam • (z s - zStar) + ε := by
      simp only [z, smul_eq_mul]
      field_simp [hlam.ne']
      ring
    exact (heq_drv ▸ htot).hasDerivWithinAt
  have htr := norm_sub_linearDecay_le_of_perturbation (E := ℝ) hlam (abs_nonneg ε)
    (zStar := zStar) (z := z) (r := fun _ ↦ ε) hz_cont hz_deriv
    (fun _ _ ↦ le_rfl) ht
  simpa only [hz0, smul_eq_mul, Real.norm_eq_abs] using htr

end PositiveWitnesses

/-! ### Hypothesis-sharpness counterexamples under standard Lean axioms -/

section SharpnessCounterexamples

/-- **Sharpness counterexample 1 (necessity of fast normal hyperbolicity)**: the planar system
$\epsilon \dot x = \epsilon$, $\dot y = 0$ satisfies `Dynamics.IsSlowFastCriticalManifold` along
$h_0(y) = 0$ with $\mathrm{d}_x f = 0$ (hence fails `Dynamics.IsNormallyHyperbolicFast`), and no
function $h \colon \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ solves `Dynamics.invarianceResidualPDE`
at $y = 0$ on $B(0, \epsilon_0)$ for any $\epsilon_0 > 0$. -/
theorem not_exists_perturbedSlowManifold_without_hyperbolicity :
    let f : ℝ → ℝ → ℝ → ℝ := fun _ _ ε ↦ ε
    let g : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let h0 : ℝ → ℝ := fun _ ↦ 0
    IsSlowFastCriticalManifold f Set.univ Set.univ h0 ∧
      ¬ IsNormallyHyperbolicFast f Set.univ Set.univ h0 ∧
      ¬ ∃ (Vs : Set ℝ) (ε₀ : ℝ) (h : ℝ → ℝ → ℝ),
        0 ∈ Vs ∧ 0 < ε₀ ∧
          ∀ y ∈ Vs, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, invarianceResidualPDE f g h y ε = 0 := by
  refine ⟨⟨isOpen_univ, isOpen_univ, fun _ _ ↦ trivial, fun _ _ ↦ rfl⟩, ?_, ?_⟩
  · intro hnh
    have h0_mem : (0 : ℂ) ∈
        complexifiedSpectrum (fderiv ℝ (fun _ : ℝ ↦ (0 : ℝ)) 0).toLinearMap := by
      refine zero_mem_complexifiedSpectrum_of_ker_ne_bot (w := (1 : ℝ)) one_ne_zero ?_
      simp
    exact (hnh.2 0 trivial).2 0 h0_mem Complex.zero_re
  · rintro ⟨Vs, ε₀, h, hy, hε₀, hpde⟩
    have hmem : ε₀ / 2 ∈ Metric.ball (0 : ℝ) ε₀ := by
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε₀)]
      exact half_lt_self hε₀
    have hres := hpde 0 hy (ε₀ / 2) hmem
    simp only [invarianceResidualPDE_apply, map_zero, smul_eq_mul, mul_zero, zero_sub,
      neg_eq_zero] at hres
    linarith [half_pos hε₀]

/-- **Sharpness counterexample 2 (necessity of attracting spectrum)**: for the fast-repelling
critical manifold $h_0(y) = 0$ of $\epsilon \dot x = x$, $\dot y = 0$
(`IsRepellingSlowFastCritical`, hence `IsNormallyHyperbolicFast`), the unique slow manifold
$h = 0$ fails uniform forward exponential attraction even along trajectories remaining uniformly
inside $\{\|x(\tau)\| \le \delta\}$. -/
theorem not_contracting_of_repelling_critical :
    let f : ℝ → ℝ → ℝ → ℝ := fun x _ _ ↦ x
    let g : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let h0 : ℝ → ℝ := fun _ ↦ 0
    IsRepellingSlowFastCritical f Set.univ Set.univ h0 ∧
      ¬ ∃ (μ Cattr δ : ℝ), 0 < μ ∧ 1 ≤ Cattr ∧ 0 < δ ∧
        ∀ {x y : ℝ → ℝ} {T : ℝ},
          (∀ τ ∈ Set.Icc 0 T,
            HasDerivAt (fun s ↦ (x s, y s)) (slowFastRescale f g 0 (x τ, y τ)) τ ∧
              |x τ| ≤ δ) →
          ∀ τ ∈ Set.Icc 0 T, |x τ| ≤ Cattr * Real.exp (-μ * τ) * |x 0| := by
  refine ⟨⟨⟨isOpen_univ, isOpen_univ, fun _ _ ↦ trivial, fun _ _ ↦ rfl⟩, fun y _ ↦ ?_⟩, ?_⟩
  · have hfd : HasFDerivAt (fun x : ℝ ↦ x) ((1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0 := by
      convert (hasDerivAt_id' (0 : ℝ)).hasFDerivAt using 1
      ext
      simp
    refine ⟨hfd.differentiableAt, fun z hz ↦ ?_⟩
    rw [hfd.fderiv] at hz
    have hzeq := eq_coe_of_mem_complexifiedSpectrum_smul_id hz
    rw [hzeq]
    norm_num
  · rintro ⟨μ, Cattr, δ, hμ, hCattr, hδ, hdecay⟩
    obtain ⟨T, hT_pos, hT_large⟩ : ∃ T : ℝ, 0 < T ∧ Cattr < Real.exp T := by
      refine ⟨max 1 (Real.log (Cattr + 1)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
      calc Cattr < Cattr + 1 := lt_add_one Cattr
        _ = Real.exp (Real.log (Cattr + 1)) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (max 1 (Real.log (Cattr + 1))) := Real.exp_le_exp.mpr (le_max_right _ _)
    let x : ℝ → ℝ := fun τ ↦ δ * Real.exp (τ - T)
    let y : ℝ → ℝ := fun _ ↦ 0
    have htraj : ∀ τ ∈ Set.Icc 0 T,
        HasDerivAt (fun s ↦ (x s, y s))
            (slowFastRescale (fun x _ _ ↦ x) (fun _ _ _ ↦ 0) 0 (x τ, y τ)) τ ∧
          |x τ| ≤ δ := by
      intro τ hτ
      have hx : HasDerivAt x (x τ) τ := by
        have hlin : HasDerivAt (fun s : ℝ ↦ s - T) 1 τ := (hasDerivAt_id' τ).sub_const T
        simpa only [mul_one] using (hlin.exp).const_mul δ
      have hy : HasDerivAt y (0 : ℝ) τ := hasDerivAt_const τ (0 : ℝ)
      refine ⟨by simpa only [slowFastRescale_apply, smul_eq_mul, zero_mul] using
        HasDerivAt.prodMk hx hy, ?_⟩
      rw [abs_of_pos (mul_pos hδ (Real.exp_pos _))]
      exact mul_le_of_le_one_right hδ.le (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hτ.2))
    have hbd := hdecay htraj T ⟨hT_pos.le, le_rfl⟩
    have hxT : |x T| = δ := by simp [x, abs_of_pos hδ]
    have hx0 : |x 0| = δ * Real.exp (-T) := by simp [x, abs_of_pos hδ]
    rw [hxT, hx0] at hbd
    have hlt_one : Real.exp (-μ * T) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hμ) hT_pos)
    have hstep1 : Cattr * Real.exp (-μ * T) * (δ * Real.exp (-T)) <
        Real.exp T * 1 * (δ * Real.exp (-T)) := by
      have h1 : Cattr * Real.exp (-μ * T) < Real.exp T * 1 := by
        nlinarith [Real.exp_pos (-μ * T)]
      exact mul_lt_mul_of_pos_right h1 (mul_pos hδ (Real.exp_pos _))
    have hstep2 : Real.exp T * 1 * (δ * Real.exp (-T)) = δ := by
      rw [mul_one, ← mul_assoc, mul_comm (Real.exp T) δ, mul_assoc, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, mul_one]
    linarith

end SharpnessCounterexamples

end Dynamics
