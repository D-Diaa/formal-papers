module

public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import PaperLib.Probability.MarkovProcess.CarreDuChamp

/-!
# Pure-Jump Carré du Champ, Cattiaux–Guillin–Wang–Wu Bounds, and Saloff-Coste Local Poincaré

This module develops pure-jump Markov operators and their associated carré du champ calculus on
general state spaces, establishes the Cattiaux–Guillin–Wang–Wu (2009) convex-ratio identity,
reversible finite-state Dirichlet comparison, and Lyapunov drift complement inequality together
with a non-reversible three-cycle counterexample, and proves Saloff-Coste's (1996) path-based
Cauchy–Schwarz and finite-subset local Poincaré inequality:

1. **Pure-jump operator and jump carré du champ** (`ProbabilityTheory.jumpOp`,
   `ProbabilityTheory.jumpCarreDuChamp`): finite-type jump operator
   $(L_{\Delta,\Phi} f)(x) = \sum_i \Phi_i(x)(f(\Delta_i x) - f(x))$, algebraic identification with
   `ProbabilityTheory.bilinearCarreDuChamp`
   (`ProbabilityTheory.bilinearCarreDuChamp_jumpOp_eq_jumpCarreDuChamp`), stationary Dirichlet
   energy identity (`ProbabilityTheory.integral_jumpCarreDuChamp_eq_integral_mul_neg_jumpOp`), and
   exact bridge to `ProbabilityTheory.jumpGenerator` (`ProbabilityTheory.jumpOp_eq_jumpGenerator`).
2. **Cattiaux–Guillin–Wang–Wu (2009) convex-ratio and Lyapunov bounds**: pointwise identity
   (`ProbabilityTheory.cgww_pointwise_identity`), reversible finite-state comparison in sum and
   Bochner forms (`ProbabilityTheory.sum_measureReal_mul_sq_mul_neg_jumpGenerator_div_le`,
   `ProbabilityTheory.integral_sq_mul_neg_jumpGenerator_div_le_of_isJumpReversible`), sharp
   non-reversible three-cycle counterexample
   (`ProbabilityTheory.exists_nonreversible_cgww_ratio_gt_one`), complement-set Lyapunov bound
   (`ProbabilityTheory.integral_sq_indicator_compl_le_of_lyapunov`), and reversible finite-state
   Lyapunov $L^2$ inequality (`ProbabilityTheory.integral_sq_le_of_lyapunov_of_isJumpReversible`).
3. **Saloff-Coste (1996) path Cauchy–Schwarz and local Poincaré inequality**: recursive jump-path
   evaluation (`ProbabilityTheory.jumpPath`), path squared-difference sum
   (`ProbabilityTheory.jumpPathSqDiffSum`), recursive vertex containment
   (`ProbabilityTheory.JumpPathInSet`), path Cauchy–Schwarz bound
   (`ProbabilityTheory.sq_sub_le_length_mul_jumpPathSqDiffSum`), exact finite-set variance identity
   (`ProbabilityTheory.sum_mul_sum_sq_eq_half_sum_sq_sub`), and finite-subset local Poincaré
   inequality (`ProbabilityTheory.saloffCoste_local_poincare`).
4. **Non-vacuity and sharpness witnesses**: concrete positive and negative witnesses on `Bool` and
   `Fin 3`.

## Main declarations

* `ProbabilityTheory.jumpOp`, `ProbabilityTheory.jumpCarreDuChamp`,
  `ProbabilityTheory.bilinearCarreDuChamp_jumpOp_eq_jumpCarreDuChamp`,
  `ProbabilityTheory.integral_jumpCarreDuChamp_eq_integral_mul_neg_jumpOp`,
  `ProbabilityTheory.jumpOp_eq_jumpGenerator`: pure-jump generator, jump carré du champ,
  Dirichlet identity under stationarity, and finite-state generator bridge.
* `ProbabilityTheory.cgww_pointwise_identity`, `ProbabilityTheory.cgww_pointwise_le`,
  `ProbabilityTheory.sum_measureReal_mul_sq_mul_neg_jumpGenerator_div_le`,
  `ProbabilityTheory.integral_sq_mul_neg_jumpGenerator_div_le_of_isJumpReversible`,
  `ProbabilityTheory.exists_nonreversible_cgww_ratio_gt_one`: CGWW convex-ratio identity,
  reversible Dirichlet bound, and non-reversible three-cycle sharpness witness.
* `ProbabilityTheory.integral_sq_indicator_compl_le_of_lyapunov`,
  `ProbabilityTheory.integral_sq_le_of_lyapunov_of_isJumpReversible`: Lyapunov drift complement
  bound and reversible finite-state Lyapunov $L^2$ inequality.
* `ProbabilityTheory.jumpPath`, `ProbabilityTheory.jumpPathSqDiffSum`,
  `ProbabilityTheory.JumpPathInSet`, `ProbabilityTheory.sq_sub_le_length_mul_jumpPathSqDiffSum`,
  `ProbabilityTheory.sum_mul_sum_sq_eq_half_sum_sq_sub`,
  `ProbabilityTheory.saloffCoste_local_poincare`: Saloff-Coste path Cauchy–Schwarz, weighted
  variance identity, and finite-subset local Poincaré inequality.
-/

@[expose] public section

section PureJumpCarreDuChamp

open MeasureTheory

namespace ProbabilityTheory

section AbstractJumpOp

variable {E ι : Type*} [Fintype ι]

/-- Pure-jump Markov operator $(L_{\Delta,\Phi} f)(x) = \sum_{i \in \iota}
\Phi_i(x)\bigl(f(\Delta_i x) - f(x)\bigr)$ induced by jump maps $\Delta_i : E \to E$ and rates
$\Phi_i : E \to \mathbb{R}$. -/
noncomputable def jumpOp (Δ : ι → E → E) (Φ : ι → E → ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∑ i : ι, Φ i x * (f (Δ i x) - f x)

/-- Definitional expansion of `ProbabilityTheory.jumpOp`. -/
lemma jumpOp_def (Δ : ι → E → E) (Φ : ι → E → ℝ) (f : E → ℝ) :
    jumpOp Δ Φ f = fun x ↦ ∑ i : ι, Φ i x * (f (Δ i x) - f x) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.jumpOp`. -/
@[simp, grind =]
lemma jumpOp_apply (Δ : ι → E → E) (Φ : ι → E → ℝ) (f : E → ℝ) (x : E) :
    jumpOp Δ Φ f x = ∑ i : ι, Φ i x * (f (Δ i x) - f x) :=
  rfl

/-- `ProbabilityTheory.jumpOp` maps the zero observable to zero. -/
lemma jumpOp_zero (Δ : ι → E → E) (Φ : ι → E → ℝ) : jumpOp Δ Φ 0 = 0 := by
  ext x
  simp

/-- `ProbabilityTheory.jumpOp` annihilates constant observables. -/
lemma jumpOp_const (Δ : ι → E → E) (Φ : ι → E → ℝ) (c : ℝ) :
    jumpOp Δ Φ (fun _ ↦ c) = 0 := by
  ext x
  simp

/-- Additivity of `ProbabilityTheory.jumpOp` in the observable argument. -/
lemma jumpOp_add (Δ : ι → E → E) (Φ : ι → E → ℝ) (f g : E → ℝ) :
    jumpOp Δ Φ (f + g) = jumpOp Δ Φ f + jumpOp Δ Φ g := by
  ext x
  simpa [← Finset.sum_add_distrib] using Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Negation equivariance of `ProbabilityTheory.jumpOp` in the observable argument. -/
lemma jumpOp_neg (Δ : ι → E → E) (Φ : ι → E → ℝ) (f : E → ℝ) :
    jumpOp Δ Φ (-f) = -jumpOp Δ Φ f := by
  ext x
  simpa [← Finset.sum_neg_distrib] using Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Subtractivity of `ProbabilityTheory.jumpOp` in the observable argument. -/
lemma jumpOp_sub (Δ : ι → E → E) (Φ : ι → E → ℝ) (f g : E → ℝ) :
    jumpOp Δ Φ (f - g) = jumpOp Δ Φ f - jumpOp Δ Φ g := by
  rw [sub_eq_add_neg, jumpOp_add, jumpOp_neg, sub_eq_add_neg]

/-- Scalar homogeneity of `ProbabilityTheory.jumpOp` in the observable argument. -/
lemma jumpOp_smul (Δ : ι → E → E) (Φ : ι → E → ℝ) (c : ℝ) (f : E → ℝ) :
    jumpOp Δ Φ (c • f) = c • jumpOp Δ Φ f := by
  ext x
  simpa [Finset.mul_sum] using Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Shifting an observable by an additive constant leaves `ProbabilityTheory.jumpOp` unchanged. -/
lemma jumpOp_add_const (Δ : ι → E → E) (Φ : ι → E → ℝ) (f : E → ℝ) (c : ℝ) :
    jumpOp Δ Φ (fun y ↦ f y + c) = jumpOp Δ Φ f := by
  ext x
  simp [add_sub_add_right_eq_sub]

/-- Subtracting a constant from an observable leaves `ProbabilityTheory.jumpOp` unchanged. -/
lemma jumpOp_sub_const (Δ : ι → E → E) (Φ : ι → E → ℝ) (f : E → ℝ) (c : ℝ) :
    jumpOp Δ Φ (fun y ↦ f y - c) = jumpOp Δ Φ f := by
  ext x
  simp [sub_sub_sub_cancel_right]

/-- Diagonal jump carré du champ $\Gamma_{\Delta,\Phi}(f)(x) = \frac{1}{2} \sum_{i \in \iota}
\Phi_i(x)\bigl(f(\Delta_i x) - f(x)\bigr)^2$. -/
noncomputable def jumpCarreDuChamp (Δ : ι → E → E) (Φ : ι → E → ℝ) (f : E → ℝ) (x : E) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, Φ i x * (f (Δ i x) - f x) ^ 2

/-- Definitional expansion of `ProbabilityTheory.jumpCarreDuChamp`. -/
lemma jumpCarreDuChamp_def (Δ : ι → E → E) (Φ : ι → E → ℝ) (f : E → ℝ) :
    jumpCarreDuChamp Δ Φ f = fun x ↦ (1 / 2 : ℝ) * ∑ i : ι, Φ i x * (f (Δ i x) - f x) ^ 2 :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.jumpCarreDuChamp`. -/
@[simp, grind =]
lemma jumpCarreDuChamp_apply (Δ : ι → E → E) (Φ : ι → E → ℝ) (f : E → ℝ) (x : E) :
    jumpCarreDuChamp Δ Φ f x = (1 / 2 : ℝ) * ∑ i : ι, Φ i x * (f (Δ i x) - f x) ^ 2 :=
  rfl

/-- Twice `ProbabilityTheory.jumpCarreDuChamp` equals the unscaled jump squared-difference sum. -/
lemma two_mul_jumpCarreDuChamp_eq (Δ : ι → E → E) (Φ : ι → E → ℝ) (f : E → ℝ) (x : E) :
    2 * jumpCarreDuChamp Δ Φ f x = ∑ i : ι, Φ i x * (f (Δ i x) - f x) ^ 2 := by
  rw [jumpCarreDuChamp_apply]
  ring

/-- Polarized bilinear carré du champ formula for `ProbabilityTheory.jumpOp`:
$\Gamma_{L_{\Delta,\Phi}}(f, g)(x) =
\frac{1}{2}\sum_i \Phi_i(x)(f(\Delta_i x) - f(x))(g(\Delta_i x) - g(x))$. -/
lemma bilinearCarreDuChamp_jumpOp_eq (Δ : ι → E → E) (Φ : ι → E → ℝ) (f g : E → ℝ) (x : E) :
    bilinearCarreDuChamp (jumpOp Δ Φ) f g x =
      (1 / 2 : ℝ) * ∑ i : ι, Φ i x * ((f (Δ i x) - f x) * (g (Δ i x) - g x)) := by
  rw [bilinearCarreDuChamp_apply, jumpOp_apply, jumpOp_apply, jumpOp_apply,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.mul_apply]
  ring

/-- The diagonal algebraic carré du champ `ProbabilityTheory.bilinearCarreDuChamp` of
`ProbabilityTheory.jumpOp` coincides with `ProbabilityTheory.jumpCarreDuChamp`. -/
lemma bilinearCarreDuChamp_jumpOp_eq_jumpCarreDuChamp (Δ : ι → E → E) (Φ : ι → E → ℝ)
    (f : E → ℝ) (x : E) :
    bilinearCarreDuChamp (jumpOp Δ Φ) f f x = jumpCarreDuChamp Δ Φ f x := by
  rw [bilinearCarreDuChamp_jumpOp_eq, jumpCarreDuChamp_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Nonnegativity of `ProbabilityTheory.jumpCarreDuChamp` at states where all jump rates $\Phi_i(x)$
are nonnegative. -/
lemma jumpCarreDuChamp_nonneg (Δ : ι → E → E) {Φ : ι → E → ℝ} {x : E}
    (hΦ : ∀ i, 0 ≤ Φ i x) (f : E → ℝ) : 0 ≤ jumpCarreDuChamp Δ Φ f x :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hΦ i) (sq_nonneg _))

/-- `ProbabilityTheory.jumpCarreDuChamp` vanishes on the zero observable. -/
lemma jumpCarreDuChamp_zero (Δ : ι → E → E) (Φ : ι → E → ℝ) :
    jumpCarreDuChamp Δ Φ 0 = 0 := by
  ext x
  simp

/-- `ProbabilityTheory.jumpCarreDuChamp` vanishes on constant observables. -/
lemma jumpCarreDuChamp_const (Δ : ι → E → E) (Φ : ι → E → ℝ) (c : ℝ) :
    jumpCarreDuChamp Δ Φ (fun _ ↦ c) = 0 := by
  ext x
  simp

/-- Shifting an observable by an additive constant leaves `ProbabilityTheory.jumpCarreDuChamp`
unchanged. -/
lemma jumpCarreDuChamp_add_const (Δ : ι → E → E) (Φ : ι → E → ℝ) (f : E → ℝ) (c : ℝ) :
    jumpCarreDuChamp Δ Φ (fun y ↦ f y + c) = jumpCarreDuChamp Δ Φ f := by
  ext x
  simp [add_sub_add_right_eq_sub]

/-- Subtracting a constant from an observable leaves `ProbabilityTheory.jumpCarreDuChamp`
unchanged. -/
lemma jumpCarreDuChamp_sub_const (Δ : ι → E → E) (Φ : ι → E → ℝ) (f : E → ℝ) (c : ℝ) :
    jumpCarreDuChamp Δ Φ (fun y ↦ f y - c) = jumpCarreDuChamp Δ Φ f := by
  ext x
  simp [sub_sub_sub_cancel_right]

/-- `ProbabilityTheory.jumpCarreDuChamp` is invariant under negation of the observable. -/
lemma jumpCarreDuChamp_neg (Δ : ι → E → E) (Φ : ι → E → ℝ) (f : E → ℝ) :
    jumpCarreDuChamp Δ Φ (-f) = jumpCarreDuChamp Δ Φ f := by
  ext x
  simp only [jumpCarreDuChamp_apply, Pi.neg_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Quadratic homogeneity of `ProbabilityTheory.jumpCarreDuChamp` under scalar multiplication. -/
lemma jumpCarreDuChamp_smul (Δ : ι → E → E) (Φ : ι → E → ℝ) (c : ℝ) (f : E → ℝ) :
    jumpCarreDuChamp Δ Φ (c • f) = (c ^ 2) • jumpCarreDuChamp Δ Φ f := by
  ext x
  simp only [jumpCarreDuChamp_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Dirichlet energy identity under stationarity: if $\int L_{\Delta,\Phi}(f^2)\,\mathrm{d}\mu = 0$
with integrable $L_{\Delta,\Phi}(f^2)$ and $f\,L_{\Delta,\Phi} f$, then
$\int \Gamma_{\Delta,\Phi}(f)\,\mathrm{d}\mu = \int f\,(-L_{\Delta,\Phi} f)\,\mathrm{d}\mu$. -/
theorem integral_jumpCarreDuChamp_eq_integral_mul_neg_jumpOp [MeasurableSpace E] (μ : Measure E)
    (Δ : ι → E → E) (Φ : ι → E → ℝ) {f : E → ℝ}
    (h_int_sq : Integrable (fun x ↦ jumpOp Δ Φ (fun y ↦ f y ^ 2) x) μ)
    (h_int_mul : Integrable (fun x ↦ f x * jumpOp Δ Φ f x) μ)
    (h_stat : ∫ x, jumpOp Δ Φ (fun y ↦ f y ^ 2) x ∂μ = 0) :
    ∫ x, jumpCarreDuChamp Δ Φ f x ∂μ = ∫ x, f x * (-jumpOp Δ Φ f x) ∂μ := by
  have hpt : ∀ x : E, jumpCarreDuChamp Δ Φ f x =
      (1 / 2 : ℝ) * jumpOp Δ Φ (fun y ↦ f y ^ 2) x + f x * (-jumpOp Δ Φ f x) := by
    intro x
    have h1 := bilinearCarreDuChamp_jumpOp_eq_jumpCarreDuChamp Δ Φ f x
    have h2 := bilinearCarreDuChamp_self_eq (jumpOp Δ Φ) f x
    have hpow : f ^ 2 = fun y ↦ f y ^ 2 := rfl
    rw [← h1, h2, hpow]
    ring
  have h_neg_mul : Integrable (fun x ↦ f x * (-jumpOp Δ Φ f x)) μ := by
    simpa [mul_neg] using h_int_mul.neg
  rw [integral_congr_ae (ae_of_all _ hpt),
    integral_add (h_int_sq.const_mul (1 / 2 : ℝ)) h_neg_mul,
    integral_const_mul, h_stat, mul_zero, zero_add]

end AbstractJumpOp

section JumpGeneratorBridge

/-- Specialization of `ProbabilityTheory.jumpOp` to finite-state Markov jump generators when
$\Delta_i x = i$ and $\Phi_i(x) = q(x, i)$. -/
lemma jumpOp_eq_jumpGenerator {S : Type*} [Fintype S] (q : S → S → ℝ) (f : S → ℝ) :
    jumpOp (fun i _ ↦ i) (fun i x ↦ q x i) f = jumpGenerator q f := by
  ext x
  rw [jumpOp_apply, jumpGenerator_apply]

/-- General congruence bridge identifying `ProbabilityTheory.jumpOp Δ Φ` with
`ProbabilityTheory.jumpGenerator q` whenever $\Delta_i x = i$ and $\Phi_i(x) = q(x, i)$. -/
lemma jumpOp_eq_jumpGenerator_of_eq {S : Type*} [Fintype S] (Δ : S → S → S) (Φ q : S → S → ℝ)
    (hΔ : ∀ i x, Δ i x = i) (hΦ : ∀ i x, Φ i x = q x i) (f : S → ℝ) :
    jumpOp Δ Φ f = jumpGenerator q f := by
  ext x
  rw [jumpOp_apply, jumpGenerator_apply]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [hΔ i x, hΦ i x]

/-- Diagonal algebraic carré du champ formula for `ProbabilityTheory.jumpGenerator`. -/
lemma bilinearCarreDuChamp_jumpGenerator_eq {S : Type*} [Fintype S] (q : S → S → ℝ)
    (f : S → ℝ) (x : S) :
    bilinearCarreDuChamp (jumpGenerator q) f f x =
      (1 / 2 : ℝ) * ∑ y : S, q x y * (f y - f x) ^ 2 := by
  have hop : jumpGenerator q = jumpOp (fun i _ ↦ i) (fun i x ↦ q x i) :=
    funext fun g ↦ (jumpOp_eq_jumpGenerator q g).symm
  rw [hop, bilinearCarreDuChamp_jumpOp_eq_jumpCarreDuChamp, jumpCarreDuChamp_apply]

/-- Dirichlet energy identity for an invariant finite-state jump generator `jumpGenerator q`. -/
theorem integral_bilinearCarreDuChamp_jumpGenerator_eq {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {μ : Measure S} [IsFiniteMeasure μ] {q : S → S → ℝ}
    (hμ : IsJumpInvariant μ q) (f : S → ℝ) :
    ∫ x, bilinearCarreDuChamp (jumpGenerator q) f f x ∂μ =
      ∫ x, f x * (-jumpGenerator q f x) ∂μ := by
  have hop : jumpGenerator q = jumpOp (fun i _ ↦ i) (fun i x ↦ q x i) :=
    funext fun g ↦ (jumpOp_eq_jumpGenerator q g).symm
  have h1 : (fun x ↦ bilinearCarreDuChamp (jumpGenerator q) f f x) =
      jumpCarreDuChamp (fun i _ ↦ i) (fun i x ↦ q x i) f := by
    ext x
    rw [hop, bilinearCarreDuChamp_jumpOp_eq_jumpCarreDuChamp]
  rw [h1, hop]
  refine integral_jumpCarreDuChamp_eq_integral_mul_neg_jumpOp μ _ _ Integrable.of_finite
    Integrable.of_finite ?_
  rw [← hop]
  exact hμ (fun y ↦ f y ^ 2)

end JumpGeneratorBridge

end ProbabilityTheory

end PureJumpCarreDuChamp

section CattiauxGuillinWangWu

open MeasureTheory

namespace ProbabilityTheory

/-- Cattiaux–Guillin–Wang–Wu (2009) pointwise convex-ratio square identity: for $u, v > 0$ and
$a, b \in \mathbb{R}$,
$a^2(1 - v/u) + b^2(1 - u/v) = (a - b)^2 - (a\sqrt{v/u} - b\sqrt{u/v})^2$. -/
lemma cgww_pointwise_identity {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (a b : ℝ) :
    a ^ 2 * (1 - v / u) + b ^ 2 * (1 - u / v) =
      (a - b) ^ 2 - (a * Real.sqrt (v / u) - b * Real.sqrt (u / v)) ^ 2 := by
  have huv : Real.sqrt (v / u) * Real.sqrt (u / v) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hv.le hu.le), div_mul_div_cancel₀ hu.ne',
      div_self hv.ne', Real.sqrt_one]
  have hsq1 : Real.sqrt (v / u) ^ 2 = v / u := Real.sq_sqrt (div_nonneg hv.le hu.le)
  have hsq2 : Real.sqrt (u / v) ^ 2 = u / v := Real.sq_sqrt (div_nonneg hu.le hv.le)
  calc
    a ^ 2 * (1 - v / u) + b ^ 2 * (1 - u / v)
      = (a - b) ^ 2 - (a ^ 2 * (v / u) - 2 * (a * b) * 1 + b ^ 2 * (u / v)) := by ring
    _ = (a - b) ^ 2 - (a ^ 2 * Real.sqrt (v / u) ^ 2 -
          2 * (a * b) * (Real.sqrt (v / u) * Real.sqrt (u / v)) +
          b ^ 2 * Real.sqrt (u / v) ^ 2) := by rw [hsq1, hsq2, huv]
    _ = (a - b) ^ 2 - (a * Real.sqrt (v / u) - b * Real.sqrt (u / v)) ^ 2 := by ring

/-- Pointwise CGWW inequality $a^2(1 - v/u) + b^2(1 - u/v) \le (a - b)^2$ for $u, v > 0$. -/
lemma cgww_pointwise_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (a b : ℝ) :
    a ^ 2 * (1 - v / u) + b ^ 2 * (1 - u / v) ≤ (a - b) ^ 2 := by
  rw [cgww_pointwise_identity hu hv a b]
  exact sub_le_self _ (sq_nonneg _)

private lemma sum_measureReal_mul_neg_jumpGenerator_eq_half_sq {S : Type*} [Fintype S]
    [MeasurableSpace S] (μ : Measure S) {q : S → S → ℝ} (hrev : IsJumpReversible μ q)
    (f : S → ℝ) :
    ∑ x : S, μ.real {x} * (f x * (-jumpGenerator q f x)) =
      (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, μ.real {x} * q x y * (f x - f y) ^ 2 := by
  have hL : ∀ x : S, μ.real {x} * (f x * (-jumpGenerator q f x)) =
      ∑ y : S, μ.real {x} * q x y * (f x * (f x - f y)) := by
    intro x
    rw [jumpGenerator_apply, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  have hR : ∑ x : S, ∑ y : S, μ.real {x} * q x y * (f y * (f y - f x)) =
      ∑ x : S, ∑ y : S, μ.real {x} * q x y * (f x * (f x - f y)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [hrev (Ne.symm hxy)]
  have hsplit : ∑ x : S, ∑ y : S, μ.real {x} * q x y * (f x - f y) ^ 2 =
      (∑ x : S, ∑ y : S, μ.real {x} * q x y * (f x * (f x - f y))) +
        ∑ x : S, ∑ y : S, μ.real {x} * q x y * (f y * (f y - f x)) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  simp_rw [hL]
  rw [hsplit, hR]
  ring

/-- Reversible finite-state Cattiaux–Guillin–Wang–Wu convex-ratio bound in finite-sum form: if $q$
has nonnegative off-diagonal entries and is $\mu$-reversible, and $U > 0$ pointwise, then
$\sum_x \mu(\{x\})\, f(x)^2 (-L_q U(x) / U(x)) \le \sum_x \mu(\{x\})\, f(x)(-L_q f(x))$. -/
theorem sum_measureReal_mul_sq_mul_neg_jumpGenerator_div_le {S : Type*} [Fintype S]
    [MeasurableSpace S] (μ : Measure S) {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    (hrev : IsJumpReversible μ q) {U : S → ℝ} (hU : ∀ x, 0 < U x) (f : S → ℝ) :
    ∑ x : S, μ.real {x} * (f x ^ 2 * (-jumpGenerator q U x / U x)) ≤
      ∑ x : S, μ.real {x} * (f x * (-jumpGenerator q f x)) := by
  have hLHS_term : ∀ x : S, μ.real {x} * (f x ^ 2 * (-jumpGenerator q U x / U x)) =
      ∑ y : S, μ.real {x} * q x y * (f x ^ 2 * (1 - U y / U x)) := by
    intro x
    rw [jumpGenerator_apply, ← Finset.sum_neg_distrib, Finset.sum_div, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hxne : U x ≠ 0 := (hU x).ne'
    field_simp
    ring
  have hLHS_sym : ∑ x : S, ∑ y : S, μ.real {x} * q x y * (f x ^ 2 * (1 - U y / U x)) =
      (1 / 2 : ℝ) * ∑ x : S, ∑ y : S,
        μ.real {x} * q x y * (f x ^ 2 * (1 - U y / U x) + f y ^ 2 * (1 - U x / U y)) := by
    have hswap : ∑ x : S, ∑ y : S, μ.real {x} * q x y * (f y ^ 2 * (1 - U x / U y)) =
        ∑ x : S, ∑ y : S, μ.real {x} * q x y * (f x ^ 2 * (1 - U y / U x)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [hrev (Ne.symm hxy)]
    have hadd : ∑ x : S, ∑ y : S,
          μ.real {x} * q x y * (f x ^ 2 * (1 - U y / U x) + f y ^ 2 * (1 - U x / U y)) =
        (∑ x : S, ∑ y : S, μ.real {x} * q x y * (f x ^ 2 * (1 - U y / U x))) +
          ∑ x : S, ∑ y : S, μ.real {x} * q x y * (f y ^ 2 * (1 - U x / U y)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hadd, hswap]
    ring
  simp_rw [hLHS_term]
  rw [hLHS_sym, sum_measureReal_mul_neg_jumpGenerator_eq_half_sq μ hrev f]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_)
    (by norm_num)
  by_cases hxy : x = y
  · subst hxy
    simp [(hU x).ne']
  · exact mul_le_mul_of_nonneg_left (cgww_pointwise_le (hU x) (hU y) (f x) (f y))
      (mul_nonneg measureReal_nonneg (hq hxy))

/-- Reversible finite-state Cattiaux–Guillin–Wang–Wu convex-ratio bound in Bochner integral form
over a finite measure $\mu$ with measurable singletons. -/
theorem integral_sq_mul_neg_jumpGenerator_div_le_of_isJumpReversible {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {μ : Measure S} [IsFiniteMeasure μ]
    {q : S → S → ℝ} (hq : HasNonnegOffDiag q) (hrev : IsJumpReversible μ q) {U : S → ℝ}
    (hU : ∀ x, 0 < U x) (f : S → ℝ) :
    ∫ x, f x ^ 2 * (-jumpGenerator q U x / U x) ∂μ ≤ ∫ x, f x * (-jumpGenerator q f x) ∂μ := by
  simpa only [smul_eq_mul] using
    (integral_fintype Integrable.of_finite).trans_le
      ((sum_measureReal_mul_sq_mul_neg_jumpGenerator_div_le μ hq hrev hU f).trans_eq
        (integral_fintype Integrable.of_finite).symm)

/-- Sharpness counterexample for the Cattiaux–Guillin–Wang–Wu convex-ratio bound without
reversibility: on `Fin 3` with the uniform probability measure and cyclic rate
$0 \to 1 \to 2 \to 0$, $\mu$ is jump-invariant (but not reversible), $U = [1, 16, 4] \ge 1$, and
$f = [0, 1, 1]$ violates the Dirichlet ratio bound strictly ($1/2 > 1/3$). -/
theorem exists_nonreversible_cgww_ratio_gt_one :
    ∃ (μ : Measure (Fin 3)) (q : Fin 3 → Fin 3 → ℝ) (U f : Fin 3 → ℝ),
      IsProbabilityMeasure μ ∧ HasNonnegOffDiag q ∧ IsJumpInvariant μ q ∧
        ¬ IsJumpReversible μ q ∧ (∀ x, 1 ≤ U x) ∧
        ∑ x : Fin 3, μ.real {x} * (f x * (-jumpGenerator q f x)) <
          ∑ x : Fin 3, μ.real {x} * (f x ^ 2 * (-jumpGenerator q U x / U x)) := by
  let μ : Measure (Fin 3) :=
    (3⁻¹ : ENNReal) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2)
  let q : Fin 3 → Fin 3 → ℝ := fun x y ↦ if y = x + 1 then 1 else 0
  let U : Fin 3 → ℝ := ![1, 16, 4]
  let f : Fin 3 → ℝ := ![0, 1, 1]
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply' _ .univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    have hsum : (1 : ENNReal) + 1 + 1 = 3 := by norm_num
    rw [hsum, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hμ_real : ∀ x : Fin 3, μ.real {x} = 1 / 3 := by
    intro x
    fin_cases x <;>
      simp [μ, measureReal_def, Fin.reduceEq, ENNReal.toReal_inv, one_div]
  have hinv : IsJumpInvariant μ q := by
    intro g
    rw [integral_fintype Integrable.of_finite]
    simp_rw [smul_eq_mul, hμ_real, jumpGenerator_apply, Fin.sum_univ_three]
    simp [q]
    ring
  have hnonrev : ¬ IsJumpReversible μ q := by
    intro hrev
    have h01 := hrev (by decide : (0 : Fin 3) ≠ 1)
    rw [hμ_real 0, hμ_real 1] at h01
    norm_num [q] at h01
  refine ⟨μ, q, U, f, hprob, fun _ _ _ ↦ by dsimp only [q]; split_ifs <;> norm_num,
    hinv, hnonrev, fun x ↦ by fin_cases x <;> norm_num [U], ?_⟩
  simp_rw [hμ_real, jumpGenerator_apply, Fin.sum_univ_three]
  norm_num [q, U, f]

private lemma ae_restrict_le_of_forall_mem {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {s : Set E} {h₁ h₂ : E → ℝ} (hh₁ : AEStronglyMeasurable h₁ (μ.restrict s))
    (hh₂ : AEStronglyMeasurable h₂ (μ.restrict s)) (hle : ∀ x ∈ s, h₁ x ≤ h₂ x) :
    h₁ ≤ᵐ[μ.restrict s] h₂ := by
  let ν := μ.restrict s
  let h₁' := hh₁.mk h₁
  let h₂' := hh₂.mk h₂
  let N := {x | h₁ x ≠ h₁' x} ∪ {x | h₂ x ≠ h₂' x}
  let M := toMeasurable ν N
  let A := {x | h₂' x < h₁' x}
  have hN : ν N = 0 := measure_union_null (ae_iff.mp hh₁.ae_eq_mk) (ae_iff.mp hh₂.ae_eq_mk)
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable ν N
  have hM_null : ν M = 0 := (measure_toMeasurable N).trans hN
  have hA_meas : MeasurableSet A := measurableSet_lt hh₂.measurable_mk hh₁.measurable_mk
  have hAM_empty : (A \ M) ∩ s = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and]
    intro ⟨hxA, hxM⟩ hxs
    have hxN : x ∉ N := fun h ↦ hxM (subset_toMeasurable ν N h)
    simp only [N, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hxN
    have hlt : h₂ x < h₁ x := by
      simpa [A, hxN.1, hxN.2] using hxA
    exact absurd (hle x hxs) (not_le.mpr hlt)
  have hAM_null : ν (A \ M) = 0 := by
    rw [show ν = μ.restrict s from rfl, Measure.restrict_apply (hA_meas.diff hM_meas), hAM_empty,
      measure_empty]
  have hsub : {x | ¬ (h₁ x ≤ h₂ x)} ⊆ (A \ M) ∪ M := by
    intro x hx
    by_cases hxM : x ∈ M
    · exact Or.inr hxM
    · left
      have hxN : x ∉ N := fun h ↦ hxM (subset_toMeasurable ν N h)
      simp only [N, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hxN
      refine ⟨?_, hxM⟩
      simpa [A, hxN.1, hxN.2] using not_le.mp hx
  exact ae_iff.mpr (measure_mono_null hsub (measure_union_null hAM_null hM_null))

/-- Lyapunov drift complement bound: if $V \ge 1$ and
$L V \le -\vartheta V + b \mathbf{1}_B$ with $\vartheta > 0$ and $B \subseteq D$, then
$\int_{D^c} f^2\,\mathrm{d}\mu \le \frac{1}{\vartheta} \int_{D^c} f^2 (-L V / V)\,\mathrm{d}\mu$. -/
theorem integral_sq_indicator_compl_le_of_lyapunov {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (L : (E → ℝ) → E → ℝ) {V : E → ℝ} (hV : ∀ x, 1 ≤ V x) {ϑ : ℝ}
    (hϑ : 0 < ϑ) (b : ℝ) {B D : Set E} (hBD : B ⊆ D)
    (hdrift : ∀ x, L V x ≤ -ϑ * V x + b * B.indicator (fun _ ↦ 1) x) {f : E → ℝ}
    (hf_int : IntegrableOn (fun x ↦ f x ^ 2) Dᶜ μ)
    (hLV_int : IntegrableOn (fun x ↦ f x ^ 2 * (-L V x / V x)) Dᶜ μ) :
    ∫ x in Dᶜ, f x ^ 2 ∂μ ≤ (1 / ϑ) * ∫ x in Dᶜ, f x ^ 2 * (-L V x / V x) ∂μ := by
  have hle_on : ∀ x ∈ Dᶜ, ϑ * f x ^ 2 ≤ f x ^ 2 * (-L V x / V x) := by
    intro x hxDc
    have hxB : x ∉ B := fun hxB ↦ hxDc (hBD hxB)
    have hdx := hdrift x
    rw [Set.indicator_of_notMem hxB, mul_zero, add_zero] at hdx
    have hVpos : 0 < V x := zero_lt_one.trans_le (hV x)
    have hratio : ϑ ≤ -L V x / V x := by
      rw [le_div_iff₀ hVpos]
      linarith
    calc
      ϑ * f x ^ 2 = f x ^ 2 * ϑ := mul_comm _ _
      _ ≤ f x ^ 2 * (-L V x / V x) := mul_le_mul_of_nonneg_left hratio (sq_nonneg _)
  have hae : (fun x ↦ ϑ * f x ^ 2) ≤ᵐ[μ.restrict Dᶜ] fun x ↦ f x ^ 2 * (-L V x / V x) :=
    ae_restrict_le_of_forall_mem μ (hf_int.const_mul ϑ).aestronglyMeasurable
      hLV_int.aestronglyMeasurable hle_on
  have hint := setIntegral_mono_ae_restrict (hf_int.const_mul ϑ) hLV_int hae
  rw [integral_const_mul] at hint
  calc
    ∫ x in Dᶜ, f x ^ 2 ∂μ = (1 / ϑ) * (ϑ * ∫ x in Dᶜ, f x ^ 2 ∂μ) := by
      field_simp
    _ ≤ (1 / ϑ) * ∫ x in Dᶜ, f x ^ 2 * (-L V x / V x) ∂μ :=
      mul_le_mul_of_nonneg_left hint (div_nonneg zero_le_one hϑ.le)

/-- Reversible finite-state Lyapunov $L^2$ inequality combining the Cattiaux–Guillin–Wang–Wu
convex-ratio Dirichlet bound with a global Lyapunov drift condition
$L_q V \le -\vartheta V + b \mathbf{1}_B$ ($b \ge 0$, $\vartheta > 0$, $V \ge 1$). -/
theorem integral_sq_le_of_lyapunov_of_isJumpReversible {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {μ : Measure S} [IsFiniteMeasure μ]
    {q : S → S → ℝ} (hq : HasNonnegOffDiag q) (hrev : IsJumpReversible μ q) {V : S → ℝ}
    (hV : ∀ x, 1 ≤ V x) {ϑ b : ℝ} (hϑ : 0 < ϑ) (hb : 0 ≤ b) {B : Set S}
    (hdrift : ∀ x, jumpGenerator q V x ≤ -ϑ * V x + b * B.indicator (fun _ ↦ 1) x) (f : S → ℝ) :
    ∫ x, f x ^ 2 ∂μ ≤
      (1 / ϑ) * ∫ x, f x * (-jumpGenerator q f x) ∂μ + (b / ϑ) * ∫ x in B, f x ^ 2 ∂μ := by
  have hpt : ∀ x : S,
      ϑ * f x ^ 2 ≤
        f x ^ 2 * (-jumpGenerator q V x / V x) + b * B.indicator (fun y ↦ f y ^ 2) x := by
    intro x
    have hVpos : 0 < V x := zero_lt_one.trans_le (hV x)
    have h1 : ϑ * V x ≤ -jumpGenerator q V x + b * B.indicator (fun _ ↦ 1) x := by
      linarith [hdrift x]
    have h2 : ϑ ≤ -jumpGenerator q V x / V x + b * B.indicator (fun _ ↦ 1) x / V x := by
      rw [← add_div, le_div_iff₀ hVpos]
      exact h1
    have h3 : b * B.indicator (fun _ ↦ 1) x / V x ≤ b * B.indicator (fun _ ↦ 1) x :=
      div_le_self (mul_nonneg hb (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)) (hV x)
    have h4 : ϑ ≤ -jumpGenerator q V x / V x + b * B.indicator (fun _ ↦ 1) x :=
      h2.trans (by linarith)
    have h5 : f x ^ 2 * ϑ ≤
        f x ^ 2 * (-jumpGenerator q V x / V x + b * B.indicator (fun _ ↦ 1) x) :=
      mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    have hind : f x ^ 2 * (b * B.indicator (fun _ ↦ 1) x) =
        b * B.indicator (fun y ↦ f y ^ 2) x := by
      by_cases hx : x ∈ B <;> simp [hx, mul_comm]
    linarith
  have hB_meas : MeasurableSet B := (Set.toFinite B).measurableSet
  have hint := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite hpt
  rw [integral_const_mul, integral_add (μ := μ) Integrable.of_finite Integrable.of_finite,
    integral_const_mul, integral_indicator hB_meas] at hint
  have hcgww := integral_sq_mul_neg_jumpGenerator_div_le_of_isJumpReversible hq hrev
    (fun x ↦ zero_lt_one.trans_le (hV x)) f
  have hcomb : ϑ * ∫ x, f x ^ 2 ∂μ ≤
      ∫ x, f x * (-jumpGenerator q f x) ∂μ + b * ∫ x in B, f x ^ 2 ∂μ := by
    linarith
  calc
    ∫ x, f x ^ 2 ∂μ = (1 / ϑ) * (ϑ * ∫ x, f x ^ 2 ∂μ) := by field_simp
    _ ≤ (1 / ϑ) * (∫ x, f x * (-jumpGenerator q f x) ∂μ + b * ∫ x in B, f x ^ 2 ∂μ) :=
      mul_le_mul_of_nonneg_left hcomb (div_nonneg zero_le_one hϑ.le)
    _ = (1 / ϑ) * ∫ x, f x * (-jumpGenerator q f x) ∂μ + (b / ϑ) * ∫ x in B, f x ^ 2 ∂μ := by
      ring

end ProbabilityTheory

end CattiauxGuillinWangWu

section SaloffCosteLocalPoincare

namespace ProbabilityTheory

section JumpPath

variable {E ι : Type*}

/-- Recursive evaluation of a sequence of jump moves `l : List ι` starting from state `x : E` under
the transition family `Δ : ι → E → E`. -/
def jumpPath (Δ : ι → E → E) (x : E) : List ι → E
  | [] => x
  | i :: l => jumpPath Δ (Δ i x) l

/-- Definitional expansion of `ProbabilityTheory.jumpPath`. -/
lemma jumpPath_def (Δ : ι → E → E) (x : E) (l : List ι) :
    jumpPath Δ x l = l.foldl (fun y i ↦ Δ i y) x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp [jumpPath, ih]

/-- Evaluating `ProbabilityTheory.jumpPath` along the empty list returns the starting state. -/
@[simp, grind =]
lemma jumpPath_nil (Δ : ι → E → E) (x : E) : jumpPath Δ x [] = x :=
  rfl

/-- Evaluating `ProbabilityTheory.jumpPath` along `i :: l` steps to `Δ i x` first and then
continues along `l`. -/
@[simp, grind =]
lemma jumpPath_cons (Δ : ι → E → E) (x : E) (i : ι) (l : List ι) :
    jumpPath Δ x (i :: l) = jumpPath Δ (Δ i x) l :=
  rfl

/-- Concatenating two jump-move lists composes the corresponding `ProbabilityTheory.jumpPath`
evaluations. -/
lemma jumpPath_append (Δ : ι → E → E) (x : E) (l₁ l₂ : List ι) :
    jumpPath Δ x (l₁ ++ l₂) = jumpPath Δ (jumpPath Δ x l₁) l₂ := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons i l₁ ih => simp [jumpPath_cons, ih]

/-- Recursive sum of squared observable differences along a jump path `l : List ι` starting at
`x : E`. -/
noncomputable def jumpPathSqDiffSum (Δ : ι → E → E) (f : E → ℝ) (x : E) : List ι → ℝ
  | [] => 0
  | i :: l => (f (Δ i x) - f x) ^ 2 + jumpPathSqDiffSum Δ f (Δ i x) l

/-- Definitional expansion of `ProbabilityTheory.jumpPathSqDiffSum`. -/
lemma jumpPathSqDiffSum_def (Δ : ι → E → E) (f : E → ℝ) (x : E) (l : List ι) :
    jumpPathSqDiffSum Δ f x l =
      match l with
      | [] => 0
      | i :: rest => (f (Δ i x) - f x) ^ 2 + jumpPathSqDiffSum Δ f (Δ i x) rest := by
  cases l <;> rfl

/-- The squared-difference sum along the empty path is $0$. -/
@[simp, grind =]
lemma jumpPathSqDiffSum_nil (Δ : ι → E → E) (f : E → ℝ) (x : E) :
    jumpPathSqDiffSum Δ f x [] = 0 :=
  rfl

/-- Step recurrence for `ProbabilityTheory.jumpPathSqDiffSum`. -/
@[simp, grind =]
lemma jumpPathSqDiffSum_cons (Δ : ι → E → E) (f : E → ℝ) (x : E) (i : ι) (l : List ι) :
    jumpPathSqDiffSum Δ f x (i :: l) =
      (f (Δ i x) - f x) ^ 2 + jumpPathSqDiffSum Δ f (Δ i x) l :=
  rfl

/-- Nonnegativity of `ProbabilityTheory.jumpPathSqDiffSum`. -/
lemma jumpPathSqDiffSum_nonneg (Δ : ι → E → E) (f : E → ℝ) (x : E) (l : List ι) :
    0 ≤ jumpPathSqDiffSum Δ f x l := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    rw [jumpPathSqDiffSum_cons]
    exact add_nonneg (sq_nonneg _) (ih (Δ i x))

/-- Additivity of `ProbabilityTheory.jumpPathSqDiffSum` under list concatenation. -/
lemma jumpPathSqDiffSum_append (Δ : ι → E → E) (f : E → ℝ) (x : E) (l₁ l₂ : List ι) :
    jumpPathSqDiffSum Δ f x (l₁ ++ l₂) =
      jumpPathSqDiffSum Δ f x l₁ + jumpPathSqDiffSum Δ f (jumpPath Δ x l₁) l₂ := by
  induction l₁ generalizing x with
  | nil => simp
  | cons i l₁ ih =>
    simp only [List.cons_append, jumpPathSqDiffSum_cons, jumpPath_cons, ih (Δ i x), add_assoc]

/-- Recursive vertex containment predicate `JumpPathInSet Δ D x l` asserting that every vertex
visited by the jump path `l` starting at `x` belongs to `D`. -/
def JumpPathInSet (Δ : ι → E → E) (D : Set E) (x : E) : List ι → Prop
  | [] => x ∈ D
  | i :: l => x ∈ D ∧ JumpPathInSet Δ D (Δ i x) l

/-- Definitional expansion of `ProbabilityTheory.JumpPathInSet`. -/
lemma jumpPathInSet_def (Δ : ι → E → E) (D : Set E) (x : E) (l : List ι) :
    JumpPathInSet Δ D x l =
      match l with
      | [] => x ∈ D
      | i :: rest => x ∈ D ∧ JumpPathInSet Δ D (Δ i x) rest := by
  cases l <;> rfl

/-- Containment of the empty jump path reduces to membership of its starting vertex. -/
@[simp, grind =]
lemma jumpPathInSet_nil (Δ : ι → E → E) (D : Set E) (x : E) :
    JumpPathInSet Δ D x [] ↔ x ∈ D :=
  Iff.rfl

/-- Step characterization of `ProbabilityTheory.JumpPathInSet`. -/
@[simp, grind =]
lemma jumpPathInSet_cons (Δ : ι → E → E) (D : Set E) (x : E) (i : ι) (l : List ι) :
    JumpPathInSet Δ D x (i :: l) ↔ x ∈ D ∧ JumpPathInSet Δ D (Δ i x) l :=
  Iff.rfl

/-- The starting vertex of a path satisfying `ProbabilityTheory.JumpPathInSet` lies in `D`. -/
lemma JumpPathInSet.mem_start {Δ : ι → E → E} {D : Set E} {x : E} {l : List ι}
    (h : JumpPathInSet Δ D x l) : x ∈ D := by
  cases l with
  | nil => exact h
  | cons i l => exact h.1

/-- The terminal vertex of a path satisfying `ProbabilityTheory.JumpPathInSet` lies in `D`. -/
lemma JumpPathInSet.mem_jumpPath {Δ : ι → E → E} {D : Set E} {x : E} {l : List ι}
    (h : JumpPathInSet Δ D x l) : jumpPath Δ x l ∈ D := by
  induction l generalizing x with
  | nil => exact h
  | cons i l ih => exact ih h.2

/-- Characterization of `ProbabilityTheory.JumpPathInSet` under list concatenation. -/
lemma jumpPathInSet_append (Δ : ι → E → E) (D : Set E) (x : E) (l₁ l₂ : List ι) :
    JumpPathInSet Δ D x (l₁ ++ l₂) ↔
      JumpPathInSet Δ D x l₁ ∧ JumpPathInSet Δ D (jumpPath Δ x l₁) l₂ := by
  induction l₁ generalizing x with
  | nil =>
    simp only [List.nil_append, jumpPathInSet_nil, jumpPath_nil]
    exact ⟨fun h ↦ ⟨h.mem_start, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | cons i l₁ ih =>
    simp only [List.cons_append, jumpPathInSet_cons, jumpPath_cons, ih (Δ i x), and_assoc]

/-- Path Cauchy–Schwarz inequality: along any jump path $l$ starting at $x$,
$(f(\mathrm{jumpPath}\,\Delta\,x\,l) - f(x))^2 \le
|l| \cdot \mathrm{jumpPathSqDiffSum}\,\Delta\,f\,x\,l$. -/
theorem sq_sub_le_length_mul_jumpPathSqDiffSum (Δ : ι → E → E) (f : E → ℝ) (x : E)
    (l : List ι) :
    (f (jumpPath Δ x l) - f x) ^ 2 ≤ (l.length : ℝ) * jumpPathSqDiffSum Δ f x l := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    cases l with
    | nil => simp
    | cons j l' =>
      set rest := j :: l'
      set a := f (Δ i x) - f x
      set b := f (jumpPath Δ (Δ i x) rest) - f (Δ i x)
      set S := jumpPathSqDiffSum Δ f (Δ i x) rest
      have hih : b ^ 2 ≤ (rest.length : ℝ) * S := ih (Δ i x)
      have hk_pos : (0 : ℝ) < (rest.length : ℝ) := by
        simp only [rest, List.length_cons, Nat.cast_succ]
        positivity
      have hid : (rest.length : ℝ) * (((rest.length : ℝ) + 1) * (a ^ 2 + S) - (a + b) ^ 2) =
          ((rest.length : ℝ) * a - b) ^ 2 +
            ((rest.length : ℝ) + 1) * ((rest.length : ℝ) * S - b ^ 2) := by
        ring
      have hrhs_nn : 0 ≤ ((rest.length : ℝ) * a - b) ^ 2 +
          ((rest.length : ℝ) + 1) * ((rest.length : ℝ) * S - b ^ 2) :=
        add_nonneg (sq_nonneg _)
          (mul_nonneg (by linarith) (sub_nonneg.mpr hih))
      have hprod_nn : 0 ≤ (rest.length : ℝ) *
          (((rest.length : ℝ) + 1) * (a ^ 2 + S) - (a + b) ^ 2) :=
        hid.symm ▸ hrhs_nn
      have hdiff_nn : 0 ≤ ((rest.length : ℝ) + 1) * (a ^ 2 + S) - (a + b) ^ 2 :=
        nonneg_of_mul_nonneg_right hprod_nn hk_pos
      have hab : f (jumpPath Δ x (i :: rest)) - f x = a + b := by
        simp only [jumpPath_cons, a, b]
        ring
      rw [hab, jumpPathSqDiffSum_cons, List.length_cons, Nat.cast_succ]
      linarith

end JumpPath

section VarianceAndLocalPoincare

/-- General weighted finite-set variance identity: for any $D$ and weights $w : E \to \mathbb{R}$,
$\bigl(\sum_{x \in D} w(x)\bigr)\sum_{x \in D} w(x) f(x)^2 -
\bigl(\sum_{x \in D} w(x) f(x)\bigr)^2 =
\frac{1}{2}\sum_{x, y \in D} w(x) w(y)\bigl(f(x) - f(y)\bigr)^2$. -/
theorem sum_mul_sum_sq_sub_sq_eq_half_sum_sq_sub {E : Type*} (D : Finset E) (w f : E → ℝ) :
    (∑ x ∈ D, w x) * ∑ x ∈ D, w x * f x ^ 2 - (∑ x ∈ D, w x * f x) ^ 2 =
      (1 / 2 : ℝ) * ∑ x ∈ D, ∑ y ∈ D, w x * w y * (f x - f y) ^ 2 := by
  have hexp : ∀ x y : E,
      w x * w y * (f x - f y) ^ 2 =
        (w x * f x ^ 2) * w y - 2 * ((w x * f x) * (w y * f y)) + w x * (w y * f y ^ 2) := by
    intro x y
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

/-- Centered weighted finite-set variance identity: if $\sum_{x \in D} w(x) f(x) = 0$, then
$\bigl(\sum_{x \in D} w(x)\bigr)\sum_{x \in D} w(x) f(x)^2 =
\frac{1}{2}\sum_{x, y \in D} w(x) w(y)\bigl(f(x) - f(y)\bigr)^2$. -/
theorem sum_mul_sum_sq_eq_half_sum_sq_sub {E : Type*} (D : Finset E) (w f : E → ℝ)
    (hmean : ∑ x ∈ D, w x * f x = 0) :
    (∑ x ∈ D, w x) * ∑ x ∈ D, w x * f x ^ 2 =
      (1 / 2 : ℝ) * ∑ x ∈ D, ∑ y ∈ D, w x * w y * (f x - f y) ^ 2 := by
  have h := sum_mul_sum_sq_sub_sq_eq_half_sum_sq_sub D w f
  rw [hmean, sq, zero_mul, sub_zero] at h
  exact h

private lemma jumpPathSqDiffSum_le_length_mul_sum_jumpCarreDuChamp {E ι : Type*} [Fintype ι]
    (Δ : ι → E → E) (Φ : ι → E → ℝ) (D : Finset E) {δ : ℝ} (hδ : 0 < δ)
    (hΦ : ∀ x ∈ D, ∀ i : ι, δ ≤ Φ i x) (f : E → ℝ) {x : E} {l : List ι}
    (hl : JumpPathInSet Δ (D : Set E) x l) :
    jumpPathSqDiffSum Δ f x l ≤
      (l.length : ℝ) * ((2 / δ) * ∑ z ∈ D, jumpCarreDuChamp Δ Φ f z) := by
  have hstep : ∀ z ∈ D, ∀ i : ι,
      (f (Δ i z) - f z) ^ 2 ≤ (2 / δ) * ∑ u ∈ D, jumpCarreDuChamp Δ Φ f u := by
    intro z hz i
    have hΦz : ∀ j : ι, 0 ≤ Φ j z := fun j ↦ hδ.le.trans (hΦ z hz j)
    have hle1 : δ * (f (Δ i z) - f z) ^ 2 ≤ Φ i z * (f (Δ i z) - f z) ^ 2 :=
      mul_le_mul_of_nonneg_right (hΦ z hz i) (sq_nonneg _)
    have hle2 : Φ i z * (f (Δ i z) - f z) ^ 2 ≤ 2 * jumpCarreDuChamp Δ Φ f z := by
      rw [two_mul_jumpCarreDuChamp_eq]
      exact Finset.single_le_sum (f := fun j : ι ↦ Φ j z * (f (Δ j z) - f z) ^ 2)
        (fun j _ ↦ mul_nonneg (hΦz j) (sq_nonneg _)) (Finset.mem_univ i)
    have hle3 : jumpCarreDuChamp Δ Φ f z ≤ ∑ u ∈ D, jumpCarreDuChamp Δ Φ f u :=
      Finset.single_le_sum
        (fun u hu ↦ jumpCarreDuChamp_nonneg Δ (fun j ↦ hδ.le.trans (hΦ u hu j)) f) hz
    have hδ_le : δ * (f (Δ i z) - f z) ^ 2 ≤ 2 * ∑ u ∈ D, jumpCarreDuChamp Δ Φ f u := by
      linarith
    calc
      (f (Δ i z) - f z) ^ 2 = (1 / δ) * (δ * (f (Δ i z) - f z) ^ 2) := by field_simp
      _ ≤ (1 / δ) * (2 * ∑ u ∈ D, jumpCarreDuChamp Δ Φ f u) :=
        mul_le_mul_of_nonneg_left hδ_le (div_nonneg zero_le_one hδ.le)
      _ = (2 / δ) * ∑ u ∈ D, jumpCarreDuChamp Δ Φ f u := by ring
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    rw [jumpPathInSet_cons] at hl
    rw [jumpPathSqDiffSum_cons, List.length_cons, Nat.cast_succ]
    have h1 := hstep x hl.1 i
    have h2 := ih hl.2
    linarith

/-- Saloff-Coste (1996) finite-subset local Poincaré inequality in uncentered variance form: if
$D \subseteq E$ is finite, $w(x) \ge w_{\min} > 0$ on $D$, $\Phi_i(x) \ge \delta > 0$ on $D$, and
every $x, y \in D$ is connected inside $D$ by `path x y` of length at most $L_{\max}$, then
\[
  \Bigl(\sum_{x \in D} w(x)\Bigr)\sum_{x \in D} w(x) f(x)^2 -
    \Bigl(\sum_{x \in D} w(x) f(x)\Bigr)^2 \le
  \frac{\bigl(\sum_{x \in D} w(x)\bigr)^2 L_{\max}^2}{\delta w_{\min}}
    \sum_{z \in D} w(z)\,\Gamma_{\Delta,\Phi}(f)(z).
\] -/
theorem saloffCoste_local_poincare_var {E ι : Type*} [Fintype ι] (Δ : ι → E → E)
    (Φ : ι → E → ℝ) (D : Finset E) (w f : E → ℝ) (path : E → E → List ι) (L_max : ℕ)
    (w_min δ : ℝ) (hw_min : 0 < w_min) (hw : ∀ x ∈ D, w_min ≤ w x) (hδ : 0 < δ)
    (hΦ : ∀ x ∈ D, ∀ i : ι, δ ≤ Φ i x)
    (hpath_end : ∀ x ∈ D, ∀ y ∈ D, jumpPath Δ x (path x y) = y)
    (hpath_in : ∀ x ∈ D, ∀ y ∈ D, JumpPathInSet Δ (D : Set E) x (path x y))
    (hpath_len : ∀ x ∈ D, ∀ y ∈ D, (path x y).length ≤ L_max) :
    (∑ x ∈ D, w x) * ∑ x ∈ D, w x * f x ^ 2 - (∑ x ∈ D, w x * f x) ^ 2 ≤
      ((∑ x ∈ D, w x) ^ 2 * (L_max : ℝ) ^ 2 / (δ * w_min)) *
        ∑ z ∈ D, w z * jumpCarreDuChamp Δ Φ f z := by
  have hw_nn : ∀ x ∈ D, 0 ≤ w x := fun x hx ↦ hw_min.le.trans (hw x hx)
  have hΓ_nn : ∀ z ∈ D, 0 ≤ jumpCarreDuChamp Δ Φ f z := fun z hz ↦
    jumpCarreDuChamp_nonneg Δ (fun i ↦ hδ.le.trans (hΦ z hz i)) f
  have hSumΓ_nn : 0 ≤ ∑ z ∈ D, jumpCarreDuChamp Δ Φ f z :=
    Finset.sum_nonneg fun z hz ↦ hΓ_nn z hz
  have hpair : ∀ x ∈ D, ∀ y ∈ D,
      w x * w y * (f x - f y) ^ 2 ≤
        w x * w y * ((L_max : ℝ) ^ 2 * ((2 / δ) * ∑ z ∈ D, jumpCarreDuChamp Δ Φ f z)) := by
    intro x hx y hy
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw_nn x hx) (hw_nn y hy))
    have hsq_sub : (f x - f y) ^ 2 = (f (jumpPath Δ x (path x y)) - f x) ^ 2 := by
      rw [hpath_end x hx y hy]
      ring
    have hcs := sq_sub_le_length_mul_jumpPathSqDiffSum Δ f x (path x y)
    have hpath_le := jumpPathSqDiffSum_le_length_mul_sum_jumpCarreDuChamp Δ Φ D hδ hΦ f
      (hpath_in x hx y hy)
    have hlen : ((path x y).length : ℝ) ≤ (L_max : ℝ) := by
      exact_mod_cast hpath_len x hx y hy
    have hlen_sq : ((path x y).length : ℝ) * ((path x y).length : ℝ) ≤ (L_max : ℝ) ^ 2 := by
      rw [sq]
      exact mul_le_mul hlen hlen (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc
      (f x - f y) ^ 2 = (f (jumpPath Δ x (path x y)) - f x) ^ 2 := hsq_sub
      _ ≤ ((path x y).length : ℝ) * jumpPathSqDiffSum Δ f x (path x y) := hcs
      _ ≤ ((path x y).length : ℝ) *
            (((path x y).length : ℝ) * ((2 / δ) * ∑ z ∈ D, jumpCarreDuChamp Δ Φ f z)) :=
        mul_le_mul_of_nonneg_left hpath_le (Nat.cast_nonneg _)
      _ = (((path x y).length : ℝ) * ((path x y).length : ℝ)) *
            ((2 / δ) * ∑ z ∈ D, jumpCarreDuChamp Δ Φ f z) := by ring
      _ ≤ (L_max : ℝ) ^ 2 * ((2 / δ) * ∑ z ∈ D, jumpCarreDuChamp Δ Φ f z) :=
        mul_le_mul_of_nonneg_right hlen_sq
          (mul_nonneg (div_nonneg (by norm_num) hδ.le) hSumΓ_nn)
  have hsum_pair :
      (1 / 2 : ℝ) * ∑ x ∈ D, ∑ y ∈ D, w x * w y * (f x - f y) ^ 2 ≤
        ((∑ x ∈ D, w x) ^ 2 * (L_max : ℝ) ^ 2 / δ) * ∑ z ∈ D, jumpCarreDuChamp Δ Φ f z := by
    have h1 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ hpair x hx y hy)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hfac :
        (1 / 2 : ℝ) * ∑ x ∈ D, ∑ y ∈ D,
            w x * w y * ((L_max : ℝ) ^ 2 * ((2 / δ) * ∑ z ∈ D, jumpCarreDuChamp Δ Φ f z)) =
          ((∑ x ∈ D, w x) ^ 2 * (L_max : ℝ) ^ 2 / δ) * ∑ z ∈ D, jumpCarreDuChamp Δ Φ f z := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      field_simp
    exact h1.trans_eq hfac
  have hw_Γ : ∑ z ∈ D, jumpCarreDuChamp Δ Φ f z ≤
      (1 / w_min) * ∑ z ∈ D, w z * jumpCarreDuChamp Δ Φ f z := by
    have hle : ∑ z ∈ D, w_min * jumpCarreDuChamp Δ Φ f z ≤
        ∑ z ∈ D, w z * jumpCarreDuChamp Δ Φ f z :=
      Finset.sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_right (hw z hz) (hΓ_nn z hz)
    rw [← Finset.mul_sum] at hle
    calc
      ∑ z ∈ D, jumpCarreDuChamp Δ Φ f z =
          (1 / w_min) * (w_min * ∑ z ∈ D, jumpCarreDuChamp Δ Φ f z) := by field_simp
      _ ≤ (1 / w_min) * ∑ z ∈ D, w z * jumpCarreDuChamp Δ Φ f z :=
        mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_one hw_min.le)
  have hW_coeff : 0 ≤ (∑ x ∈ D, w x) ^ 2 * (L_max : ℝ) ^ 2 / δ :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hδ.le
  rw [sum_mul_sum_sq_sub_sq_eq_half_sum_sq_sub]
  calc
    (1 / 2 : ℝ) * ∑ x ∈ D, ∑ y ∈ D, w x * w y * (f x - f y) ^ 2
      ≤ ((∑ x ∈ D, w x) ^ 2 * (L_max : ℝ) ^ 2 / δ) * ∑ z ∈ D, jumpCarreDuChamp Δ Φ f z :=
        hsum_pair
    _ ≤ ((∑ x ∈ D, w x) ^ 2 * (L_max : ℝ) ^ 2 / δ) *
          ((1 / w_min) * ∑ z ∈ D, w z * jumpCarreDuChamp Δ Φ f z) :=
        mul_le_mul_of_nonneg_left hw_Γ hW_coeff
    _ = ((∑ x ∈ D, w x) ^ 2 * (L_max : ℝ) ^ 2 / (δ * w_min)) *
          ∑ z ∈ D, w z * jumpCarreDuChamp Δ Φ f z := by
        field_simp

/-- Saloff-Coste (1996) finite-subset local Poincaré inequality for $w$-centered observables: if
$\sum_{x \in D} w(x) f(x) = 0$ on a finite set $D$ with $w(x) \ge w_{\min} > 0$,
$\Phi_i(x) \ge \delta > 0$, and connecting paths inside $D$ of length at most $L_{\max}$, then
\[
  \sum_{x \in D} w(x) f(x)^2 \le
  \frac{\bigl(\sum_{x \in D} w(x)\bigr) L_{\max}^2}{\delta w_{\min}}
    \sum_{z \in D} w(z)\,\Gamma_{\Delta,\Phi}(f)(z).
\] -/
theorem saloffCoste_local_poincare {E ι : Type*} [Fintype ι] (Δ : ι → E → E)
    (Φ : ι → E → ℝ) (D : Finset E) (w f : E → ℝ) (path : E → E → List ι) (L_max : ℕ)
    (w_min δ : ℝ) (hw_min : 0 < w_min) (hw : ∀ x ∈ D, w_min ≤ w x) (hδ : 0 < δ)
    (hΦ : ∀ x ∈ D, ∀ i : ι, δ ≤ Φ i x)
    (hpath_end : ∀ x ∈ D, ∀ y ∈ D, jumpPath Δ x (path x y) = y)
    (hpath_in : ∀ x ∈ D, ∀ y ∈ D, JumpPathInSet Δ (D : Set E) x (path x y))
    (hpath_len : ∀ x ∈ D, ∀ y ∈ D, (path x y).length ≤ L_max)
    (hmean : ∑ x ∈ D, w x * f x = 0) :
    ∑ x ∈ D, w x * f x ^ 2 ≤
      ((∑ x ∈ D, w x) * (L_max : ℝ) ^ 2 / (δ * w_min)) *
        ∑ z ∈ D, w z * jumpCarreDuChamp Δ Φ f z := by
  by_cases hD : D.Nonempty
  · have hW_pos : 0 < ∑ x ∈ D, w x :=
      Finset.sum_pos (fun x hx ↦ hw_min.trans_le (hw x hx)) hD
    have hvar := saloffCoste_local_poincare_var Δ Φ D w f path L_max w_min δ hw_min hw hδ hΦ
      hpath_end hpath_in hpath_len
    rw [hmean, sq, zero_mul, sub_zero] at hvar
    have hrhs_eq :
        ((∑ x ∈ D, w x) ^ 2 * (L_max : ℝ) ^ 2 / (δ * w_min)) *
            ∑ z ∈ D, w z * jumpCarreDuChamp Δ Φ f z =
          (∑ x ∈ D, w x) *
            (((∑ x ∈ D, w x) * (L_max : ℝ) ^ 2 / (δ * w_min)) *
              ∑ z ∈ D, w z * jumpCarreDuChamp Δ Φ f z) := by
      ring
    rw [hrhs_eq] at hvar
    exact le_of_mul_le_mul_left hvar hW_pos
  · rw [Finset.not_nonempty_iff_eq_empty.mp hD]
    simp

end VarianceAndLocalPoincare

end ProbabilityTheory

end SaloffCosteLocalPoincare

section NonVacuityWitnesses

open MeasureTheory

namespace ProbabilityTheory

private lemma isProbabilityMeasure_boolUniform :
    IsProbabilityMeasure ((2⁻¹ : ENNReal) • (Measure.dirac false + Measure.dirac true)) := by
  refine ⟨?_⟩
  simp only [smul_apply, add_apply, Measure.dirac_apply' _ .univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul]
  have hsum : (1 : ENNReal) + 1 = 2 := by norm_num
  rw [hsum, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private lemma measureReal_boolUniform_singleton (b : Bool) :
    ((2⁻¹ : ENNReal) • (Measure.dirac false + Measure.dirac true)).real {b} = 1 / 2 := by
  cases b <;> simp [measureReal_def, ENNReal.toReal_inv, one_div]

/-- Positive witness for `ProbabilityTheory.jumpCarreDuChamp` and the stationary Dirichlet
identity on `Bool`: with symmetric flip map `Δ _ b = !b` and rate `Φ _ _ = 1 / 2`, the indicator
`f b = if b then 1 else 0` satisfies `jumpCarreDuChamp Δ Φ f false = 1 / 4 > 0` and
`∫ b, jumpCarreDuChamp Δ Φ f b ∂μ = ∫ b, f b * (-jumpOp Δ Φ f b) ∂μ = 1 / 4` under the
uniform probability measure on `Bool`. -/
theorem jumpCarreDuChamp_bool_pos :
    let μ : Measure Bool := (2⁻¹ : ENNReal) • (Measure.dirac false + Measure.dirac true)
    let Δ : Unit → Bool → Bool := fun _ b ↦ !b
    let Φ : Unit → Bool → ℝ := fun _ _ ↦ 1 / 2
    let f : Bool → ℝ := fun b ↦ if b then 1 else 0
    0 < jumpCarreDuChamp Δ Φ f false ∧
      ∫ b, jumpCarreDuChamp Δ Φ f b ∂μ = ∫ b, f b * (-jumpOp Δ Φ f b) ∂μ := by
  intro μ Δ Φ f
  have : IsProbabilityMeasure μ := isProbabilityMeasure_boolUniform
  have hstat : ∫ b, jumpOp Δ Φ (fun y ↦ f y ^ 2) b ∂μ = 0 := by
    rw [integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul, jumpOp_apply, Fintype.sum_unique, Fintype.sum_bool]
    rw [show μ.real {true} = 1 / 2 from measureReal_boolUniform_singleton true,
      show μ.real {false} = 1 / 2 from measureReal_boolUniform_singleton false]
    norm_num [Δ, Φ, f]
  have hdir := integral_jumpCarreDuChamp_eq_integral_mul_neg_jumpOp μ Δ Φ (f := f)
    Integrable.of_finite Integrable.of_finite hstat
  refine ⟨?_, hdir⟩
  norm_num [jumpCarreDuChamp_apply, Δ, Φ, f]

/-- Negative witness showing `ProbabilityTheory.jumpCarreDuChamp` can be strictly negative when
rates $\Phi_i(x)$ take negative values. -/
theorem exists_jumpCarreDuChamp_neg :
    ∃ (Δ : Unit → Bool → Bool) (Φ : Unit → Bool → ℝ) (f : Bool → ℝ) (x : Bool),
      jumpCarreDuChamp Δ Φ f x < 0 := by
  refine ⟨fun _ b ↦ !b, fun _ _ ↦ -1, fun b ↦ if b then 1 else 0, false, ?_⟩
  norm_num [jumpCarreDuChamp_apply]

/-- Positive witness on `Bool` actively satisfying every hypothesis of
`ProbabilityTheory.integral_sq_mul_neg_jumpGenerator_div_le_of_isJumpReversible`. -/
theorem exists_reversible_cgww_witness :
    ∃ (μ : Measure Bool) (q : Bool → Bool → ℝ) (U f : Bool → ℝ),
      IsProbabilityMeasure μ ∧ HasNonnegOffDiag q ∧ IsJumpReversible μ q ∧ (∀ x, 0 < U x) ∧
        ∫ x, f x ^ 2 * (-jumpGenerator q U x / U x) ∂μ ≤
          ∫ x, f x * (-jumpGenerator q f x) ∂μ := by
  let μ : Measure Bool := (2⁻¹ : ENNReal) • (Measure.dirac false + Measure.dirac true)
  let q : Bool → Bool → ℝ := fun x y ↦ if x = y then 0 else 1
  let U : Bool → ℝ := fun b ↦ if b then 2 else 1
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_boolUniform
  have hq : HasNonnegOffDiag q := fun _ _ _ ↦ by dsimp only [q]; split_ifs <;> norm_num
  have hrev : IsJumpReversible μ q := by
    intro x y hxy
    rw [measureReal_boolUniform_singleton x, measureReal_boolUniform_singleton y]
    simp [q, hxy, hxy.symm]
  have hU : ∀ b : Bool, 0 < U b := fun b ↦ by cases b <;> norm_num [U]
  exact ⟨μ, q, U, f, hprob, hq, hrev, hU,
    integral_sq_mul_neg_jumpGenerator_div_le_of_isJumpReversible hq hrev hU f⟩

/-- Positive witness on `Bool` actively satisfying every hypothesis of
`ProbabilityTheory.integral_sq_indicator_compl_le_of_lyapunov`. -/
theorem exists_lyapunov_drift_witness :
    ∃ (μ : Measure Bool) (q : Bool → Bool → ℝ) (V f : Bool → ℝ) (ϑ b : ℝ) (B D : Set Bool),
      IsProbabilityMeasure μ ∧ (∀ x, 1 ≤ V x) ∧ 0 < ϑ ∧ B ⊆ D ∧
        (∀ x, jumpGenerator q V x ≤ -ϑ * V x + b * B.indicator (fun _ ↦ 1) x) ∧
        IntegrableOn (fun x ↦ f x ^ 2) Dᶜ μ ∧
        IntegrableOn (fun x ↦ f x ^ 2 * (-jumpGenerator q V x / V x)) Dᶜ μ ∧
        ∫ x in Dᶜ, f x ^ 2 ∂μ ≤
          (1 / ϑ) * ∫ x in Dᶜ, f x ^ 2 * (-jumpGenerator q V x / V x) ∂μ := by
  let μ : Measure Bool := (2⁻¹ : ENNReal) • (Measure.dirac false + Measure.dirac true)
  let q : Bool → Bool → ℝ := fun x y ↦ if x = y then 0 else if x then 2 else 1
  let V : Bool → ℝ := fun x ↦ if x then 3 else 1
  let f : Bool → ℝ := fun x ↦ if x then 1 else 0
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_boolUniform
  have hV : ∀ x, 1 ≤ V x := fun x ↦ by cases x <;> norm_num [V]
  have hdrift : ∀ x, jumpGenerator q V x ≤
      -(1 : ℝ) * V x + 3 * ({false} : Set Bool).indicator (fun _ ↦ 1) x := by
    intro x
    cases x <;> norm_num [jumpGenerator_apply, q, V]
  have hf_int : IntegrableOn (fun x ↦ f x ^ 2) ({false} : Set Bool)ᶜ μ :=
    Integrable.of_finite.integrableOn
  have hLV_int : IntegrableOn (fun x ↦ f x ^ 2 * (-jumpGenerator q V x / V x))
      ({false} : Set Bool)ᶜ μ :=
    Integrable.of_finite.integrableOn
  refine ⟨μ, q, V, f, 1, 3, {false}, {false}, hprob, hV, zero_lt_one, Set.Subset.rfl, hdrift,
    hf_int, hLV_int,
    integral_sq_indicator_compl_le_of_lyapunov μ (jumpGenerator q) hV zero_lt_one 3
      Set.Subset.rfl hdrift hf_int hLV_int⟩

/-- Positive witness for `ProbabilityTheory.JumpPathInSet`: a one-step loop at `false` stays
inside `{false}`. -/
theorem exists_jumpPathInSet_witness :
    ∃ (Δ : Unit → Bool → Bool) (D : Set Bool) (x : Bool) (l : List Unit),
      JumpPathInSet Δ D x l :=
  ⟨fun _ _ ↦ false, {false}, false, [()], by simp⟩

/-- Negative witness for `ProbabilityTheory.JumpPathInSet`: flipping from `false` to `true`
exits `{false}`. -/
theorem exists_not_jumpPathInSet_witness :
    ∃ (Δ : Unit → Bool → Bool) (D : Set Bool) (x : Bool) (l : List Unit),
      ¬ JumpPathInSet Δ D x l :=
  ⟨fun _ b ↦ !b, {false}, false, [()], by simp⟩

/-- Positive witness for `ProbabilityTheory.saloffCoste_local_poincare` on the three-vertex path
$0 \leftrightarrow 1 \leftrightarrow 2$ (`Fin 3`) with `L_max = 2` and non-zero centered observable
`f = ![-1, 0, 1]`. -/
theorem exists_saloffCoste_local_poincare_witness :
    ∃ (Δ : Bool → Fin 3 → Fin 3) (Φ : Bool → Fin 3 → ℝ) (D : Finset (Fin 3))
      (w f : Fin 3 → ℝ),
      0 < ∑ x ∈ D, w x * f x ^ 2 ∧
        ∑ x ∈ D, w x * f x = 0 ∧
        ∑ x ∈ D, w x * f x ^ 2 ≤
          ((∑ x ∈ D, w x) * ((2 : ℕ) : ℝ) ^ 2 / (1 * 1)) *
            ∑ z ∈ D, w z * jumpCarreDuChamp Δ Φ f z := by
  let Δ : Bool → Fin 3 → Fin 3 := fun b x ↦
    match b, x with
    | false, 0 => 0
    | false, 1 => 0
    | false, 2 => 1
    | true, 0 => 1
    | true, 1 => 2
    | true, 2 => 2
  let Φ : Bool → Fin 3 → ℝ := fun _ _ ↦ 1
  let D : Finset (Fin 3) := Finset.univ
  let w : Fin 3 → ℝ := fun _ ↦ 1
  let f : Fin 3 → ℝ := ![-1, 0, 1]
  let path : Fin 3 → Fin 3 → List Bool := fun x y ↦
    match x, y with
    | 0, 0 => []
    | 0, 1 => [true]
    | 0, 2 => [true, true]
    | 1, 0 => [false]
    | 1, 1 => []
    | 1, 2 => [true]
    | 2, 0 => [false, false]
    | 2, 1 => [false]
    | 2, 2 => []
  have hmean : ∑ x ∈ D, w x * f x = 0 := by
    simp [D, w, f, Fin.sum_univ_three]
  have hpos : 0 < ∑ x ∈ D, w x * f x ^ 2 := by
    norm_num [D, w, f, Fin.sum_univ_three]
  have hpoinc := saloffCoste_local_poincare Δ Φ D w f path 2 1 1 zero_lt_one
    (fun _ _ ↦ le_rfl) zero_lt_one (fun _ _ _ ↦ le_rfl)
    (fun x _ y _ ↦ by fin_cases x <;> fin_cases y <;> decide)
    (fun x _ y _ ↦ by fin_cases x <;> fin_cases y <;> simp [D, path, Δ])
    (fun x _ y _ ↦ by fin_cases x <;> fin_cases y <;> decide)
    hmean
  exact ⟨Δ, Φ, D, w, f, hpos, hmean, hpoinc⟩

end ProbabilityTheory

end NonVacuityWitnesses
